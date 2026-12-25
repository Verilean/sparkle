# BitNet unit-to-unit I/O as named structures

Review finding: "use named structures for inputs/outputs; code that depends on positional order cannot be debugged."
This note (1) inventories every positional connection of the BitNet datapath at commit 2a3a79b7 (the head of the branch this work starts from),
(2) records which Sparkle mechanism is used for named structures, (3) shows before/after, (4) records the verification.
Sections 3 and 4 are filled in by the later commits of this branch; every number in them is labelled *measured* (tool output) or *estimate* (arithmetic).

## 1. Inventory (before the refactor, file:line at 2a3a79b7)

Legend: **Prod** = nested `A × (B × …)` type read with `Signal.fst/snd` chains; **bundle2** = `Signal.bundle2` nesting that builds one;
**wide** = one wide `BitVec` read with `extractLsb'` / `fld` at constant offsets; **args** = positional parameter list of 8 or more similarly typed `Signal`s.

| # | Connection | Where defined | Form today | Consumers reading by position |
|---|---|---|---|---|
| 1 | `genTopL` output (457 bit) | `IP/BitNet/Seq/GenTop.lean:36-42` (type), `:98` (`bundle2` chain) | Prod of 5 blocks, then flattened by the JIT / Verilog writer into ONE `out` port: sequencer 0..194, SDRAM 195..282, binding 283..364, KV arbiter 365..369, KV port 370..456 | `Tests/BitNet/GenDriver.lean:174-223` (21 lines of `fld out <offset> <width>`), `:407-409`; `Tests/BitNet/KvTest.lean:156`; `fpga/tangNano20k/bitnet_top.v:97-123` (`gt[233]`, `gt[227:196]`, `gt[282:280]`, `gt[266]`, `gt[363:362]` …); `scripts/bitnet/rtl_sim/tb_top.sv:143,173-174` (`dut.gt[229]`, `dut.gt[362:361]`) |
| 2 | `genTopL` inputs | `GenTop.lean:36-41` | **args**: 6 sequencer/pin inputs + 8 loader inputs (`ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady`) | `Tests/BitNet/BoardVerilog.lean:20-47` (4 wrappers repeat the 14 parameters), `GenerateTest.lean:36-68` (`_gen_startTok …`), `bitnet_top.v:104-107` (`._gen_ldReqV(…)`) |
| 3 | feedback of the 4 units inside `genTopL` | `GenTop.lean:43` (`Signal.loop`, α = `(BitVec 87 × SeqOutT) × (BitVec 88 × (BitVec 82 × BitVec 5))`), `:44-97` | Prod + **wide** with magic offsets: binding bits 0..31 wData, 32 wValid, 33 ack, 34 sReady, 35 reqV, 36..56 addr, 57..78 len, 81 idle (`:51-58`); KV arbiter bit 0/1/2 (`:60-62`); KV port 86/85/61..84/37..60/36/35/3..34 (`:64-70`); SDRAM bit 38/33/37/0, 1..32 (`:79-83`) | itself |
| 4 | `SeqOutT` (sequencer bundle) | `GenTop.lean:27-28` (type), `LayerSeq.lean:1105-1122` (16 nested `bundle2`) | Prod of 16: reqHasHdr, reqHdr, reqValid, reqBase, reqLen, wReady, trV, trLayer, trTag, trIdx, trVal, tokV, tokOut, busy, pc, layer, cycles, rmsReady | `GenTop.lean:72-77` (`Signal.fst (Signal.snd (Signal.snd …))` 6 deep), `LayerSeqTest.lean:221-264` (14 lines of `fld n <offset>`), `GenDriver.lean:174-223` |
| 5 | sequencer KV port | `LayerSeq.lean:217-227,1102-1104` | **wide** 87 bit built with `++`: reqValid 86, reqWrite 85, addr 61..84, len 37..60, rReady 36, wValid 35, wData 3..34, status 0..2 | `GenTop.lean:64-70` (`extractLsb' 86 1` …), `GenDriver.lean:187-190,405` |
| 6 | `layerSeqKV` inputs | `LayerSeq.lean:223-227` | **args** (12): startTok tokIn selfFeed seqReset reqAck wValid wData dbgFault kvAck kvRValid kvRData kvWReady; the weight stream (`reqAck wValid wData`) and the KV stream (`kvAck kvRValid kvRData kvWReady`) are only distinguished by name | `GenTop.lean:85`, `LayerSeqTest.lean`, `KvTest.lean` |
| 7 | `sdramTop` output (88 bit) | `IP/BitNet/SDRAM/Controller.lean:57-60` (type), `:270-271` (`++` chain) | **wide**: done 0, sData 1..32, sValid 33, initDone 34, rdLast 35, rdValid 36, wReady 37, reqReady 38, dqOut 39..70, oe 71, addr 72..82, ba 83..84, cmd 85..87 | `GenTop.lean:79-83`, `GenDriver.lean:174-176,188-189`, `Tests/BitNet/SdramBench.lean:62-75` (13 `fld o <offset> <width>`), `SdramTest.lean`, `SdramWriteTest.lean`, `bitnet_top.v:111-121` |
| 8 | `sdramTop` inputs | `Controller.lean:57-60`, wrappers `:274-295` | **args** (10): actCmd reqValid reqWriteIn reqAddrIn reqLenIn wValid wData sReady dqIn legacyDone; request fields, write-data fields and stream-ready are separate positional signals | `GenTop.lean:90-95` (the loader multiplexer: 8 `Signal.mux ldSel …` in positional order), `BoardVerilog.lean:62`, `SdramBench.lean:26-56` |
| 9 | `weightBind` output (82 bit) | `IP/BitNet/Seq/WeightBind.lean:40-44` (type), `:112` (`++` chain) | **wide**: wData 0..31, wValid 32, ack 33, sdReady 34, sdReqValid 35, sdAddr 36..56, sdLen 57..78, status 79..80, idle 81 | `GenTop.lean:51-58`, `GenDriver.lean:181-183`, `WeightBindTest.lean:33,57-58`, `BoardVerilog.lean:70-75` (`bitnetMemPath`) |
| 10 | `weightBind` inputs | `WeightBind.lean:40-43` | **args** (9): sqValid sqBase sqLen sqHdr sqHasHdr sqWReady sdReqReady sdValid sdData; the first six are the sequencer's weight request/stream, the last three the controller's response | `GenTop.lean:87`, `WeightBindTest.lean`, `BoardVerilog.lean:73` |
| 11 | `kvPort` output (5 bit) | `IP/BitNet/Seq/KvPort.lean:30-31`, `:50` | **wide**: ack 0, driveReq 1, owns 2, status 3..4 | `GenTop.lean:60-62`, `GenDriver.lean:185-190` |
| 12 | `kvPort` inputs | `KvPort.lean:30-31` | **args**: kvReqV kvAddr kvLen weightReq wbIdle sdReqReady sdDone | `GenTop.lean:88` |
| 13 | loader port (SDRAM request/stream seen from the board link) | `GenTop.lean:36-41` (inputs), `bitnet_top.v:94-97` (outputs read at `gt[233,232,228,227:196,195]`), `fpga/tangNano20k/bitnet_link.v:28-29` | 8 positional inputs + 5 outputs taken out of the wide SDRAM bundle | `bitnet_top.v`, `bitnet_link.v` |
| 14 | `tiledLinear` / `headLinear` output | `IP/BitNet/BitLinear/TiledLinear.lean:84-94,250`; `HeadLinear.lean:55-65,230` | Prod of 7: wReady, actAddr, outValid, outData, outRow, busy, cycles; inputs **args** (10 / 9) | `LayerSeq.lean:46,84-88` (`LinOut`, `linReady … linRow` = `fst/snd` chains), `:567-601` (loop α `BitVec 288 × (LinOut × (LinOut × Bool))`, `Signal.fst (Signal.snd banksLoop)`), `TiledLinearTest.lean:85-121,239-255` (`o.out.toNat`, `extractLsb' 82 16` …), `UnitVerilog.lean:17-27` |
| 15 | `rmsNormUnit` output | `IP/BitNet/Nonlinear/RmsNorm.lean:34-37` | Prod of 5: ready, wAddr, outValid, outY, outLast | `LayerSeq.lean:47,648-659` (`Signal.fst (Signal.snd (Signal.snd …))`), `NonlinearTest.lean` |
| 16 | `softmaxPVUnit` output | `IP/BitNet/Nonlinear/Softmax.lean:34-38` | Prod of 6: ready, kvT, kvDd, outValid, outY, outLast | `LayerSeq.lean:48,804-827` |
| 17 | `recipUnit` / `rsqrtUnit` / `expUnit` / `reluSqUnit` / `ropeUnit` / `ropeCore` outputs | `Nonlinear/Units.lean:65-66,71-72,79-80,106-107,133-135,152-154` | Prod of 2-3 (valid × value [× value]) | `LayerSeq.lean:615-616,688-690,752-754` (`Signal.fst/snd`), `NonlinearTest.lean`, `UnitVerilog.lean:35-45` |
| 18 | `Placed` / `SeqCfg` | `IP/BitNet/Seq/Placed.lean:6-24`, `Seq/Config.lean` | plain Lean records of `Nat` (addresses, sizes); fields already named, built by name | none positional — **no change needed** (no `Signal` connection) |
| 19 | SDRAM pin side → behavioural model | `IP/BitNet/SDRAM/Model.lean:131` (`Pins` record), fed in `GenDriver.lean:175` by `fld sd 85 3 …` | the model already has a named `Pins` record; the offsets are in the test's unpack of #7 | covered by #7 |
| 20 | Board top / link ABI | `fpga/tangNano20k/bitnet_top.v:97-123`, `bitnet_link.v:17-29`, `fpga/tangNano20k/io/bitnet_top.spec.json`, `scripts/bitnet/gen_stub.v` | the wrapper reads the generated module through one `wire [456:0] gt` and `._gen_*` input names | `bitnet_top.v`, `tb_top.sv`, `run_bitnet_controls.sh` (port list of the stand-in must match) |

Counts at 2a3a79b7 (**measured by grep**): 21 lines with `fld out <offset>` in `GenDriver.lean`, 14 with `fld n` in `LayerSeqTest.lean`, 13 with `fld o` in `SdramBench.lean`, 25 `extractLsb'` offset reads in `GenTop.lean`,
9 lines with `gt[...]` in `bitnet_top.v`, 3 in `tb_top.sv`.

External layouts that must NOT change: the UART frame bytes of the host protocol (`bitnet_link.v`, `pc_host.py`) and the SDRAM pin protocol (cmd/ba/addr/dq/oe wires of the board).

## 2. Which Sparkle mechanism

Found in the repository (searched `structure … (dom : DomainConfig)`, `declare_signal_state`, `splitReturnLeaves`, `HasDomain`):

* **Record of `Signal` fields as a module result or argument** (`structure X (dom : DomainConfig) where f : Signal dom T …`): used by Crypto (`SHA256Stream.StreamOut`),
  UART (`UART.RxOut`), Ethernet, Memcached. `Sparkle/Compiler/Elab.lean` `splitReturnLeaves` (≈4022-4125) turns a result record into one Verilog output port per leaf field
  (nested records get the prefix `outer_inner`), and the "open record parameters at the synth boundary" step does the same for record arguments;
  `#sim` then generates a `SimOutput` with one named field per port (`Elab.lean` ≈5030-5060). No new framework is needed.
* **`declare_signal_state`** (`Sparkle/Core/StateMacro.lean`): a *named* bundle for a `Signal.loop` state or a value carried through a loop: named accessors (`S.field sig`) and a named
  constructor (`S.mk (field := sig) …`) are generated from ONE declaration, so the pack/unpack is written once and never by offset. Used by `SeqState` in `LayerSeq.lean:90` already.

Limits (measured by reading the elaborator): a record of `Signal`s cannot be the type argument of `Signal.loop` (the loop needs one `Signal α`).
Every feedback loop of this design (`genTopL` unit loop, `banksLoop`, `rmsLoop`, `smLoop`) therefore carries a `declare_signal_state` bundle, and
a module-port record is built from the bundle by name at the module boundary.

Chosen structure (applied in the commits that follow):

1. Unit outputs that cross a feedback loop or another unit: `declare_signal_state` bundle with meaningful field names (`SdramOut`, `WeightBindOut`, `KvArbOut`, `SeqPortOut`, `SeqKvOut`, `LinOut`, `RmsOut`, `SmOut`, …).
2. Unit inputs that belong together: plain Lean `structure` of `Signal`s (`SdramReq`, `SdramWrite`, `WeightReq`, …), built by field name at the call site.
3. Module port boundary of the Verilog tops (`genTopL`, the unit-Verilog tops, `sdramTopD`…): a record of `Signal`s with the same field names, built from the bundle by name by ONE adapter function per boundary
   (the external-ABI adapter). `bitnet_top.v` / `tb_top.sv` / the tests then connect by port NAME (`seq_busy`, `sdram_cmd`, …), not by bit range.

## 3. Before / after (representative)

### 3.1 SDRAM controller: request, write data, response

Before (`Controller.lean`): ten positional signals, one 88-bit result.
```lean
def sdramTop (p : SdramParams) (actCmd : Signal defaultDomain (BitVec 3))
    (reqValid : Signal defaultDomain Bool) (reqWriteIn : Signal defaultDomain Bool) (reqAddrIn : Signal defaultDomain (BitVec 21)) (reqLenIn : Signal defaultDomain (BitVec 22))
    (wValid : Signal defaultDomain Bool) (wData : Signal defaultDomain (BitVec 32)) (sReady : Signal defaultDomain Bool) (dqIn : Signal defaultDomain (BitVec 32))
    (legacyDone : Signal defaultDomain (BitVec 1)) : Signal defaultDomain (BitVec 88) := ...
    return (cmdR ++ (baR ++ (addrR ++ (dqOeR ++ (dqOutR ++ (b1 reqReadyS ++ (b1 wRdyOut ++ (rdVR ++ (rdLastR ++ (b1 run ++ (b1 sValid ++ (sData ++ b1 doneS)))))))))))
-- reader (SdramBench.lean): def oReqReady (o : Nat) : Bool := fld o 38 1 == 1 ; def oCmd (o : Nat) : Nat := fld o 85 3 ; ...
```
After:
```lean
declare_signal_state SdramReq        | valid : Bool | write : Bool | addr : BitVec 21 | len : BitVec 22
declare_signal_state SdramWriteData  | valid : Bool | data : BitVec 32
declare_signal_state SdramOut        | done | sData | sValid | initDone | rdLast | rdValid | wReady | reqReady | dqOut | dqOe | addr | ba | cmd   -- (with types)
def sdramTop (p : SdramParams) (actCmd : Signal defaultDomain (BitVec 3)) (req : Signal defaultDomain SdramReq) (wr : Signal defaultDomain SdramWriteData)
    (sReady : Signal defaultDomain Bool) (dqIn : Signal defaultDomain (BitVec 32)) (legacyDone : Signal defaultDomain (BitVec 1)) : Signal defaultDomain SdramOut := ...
    return SdramOut.mk (done := doneS) (sData := sData) (sValid := sValid) (initDone := run) ... (cmd := cmdR)
-- reader: o.reqReady, o.cmd (SimOutput field of the Verilog output port `reqReady` / `cmd`)
```

### 3.2 The generation top: the loop and the loader multiplexer

Before (`GenTop.lean`): the unit bundles are split with bit offsets, and the controller call is a positional list of eleven arguments.
```lean
let bWValid : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 32 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
let kReqV   : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 86 1 ·) kvO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
let sqLen := Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd seqO))))
let sdN := sdramTop p (kk 3 cACT) (Signal.mux ldSel ldReqV rqV) (Signal.mux ldSel ldWrite rqW) (Signal.mux ldSel ldAddr rqA)
  (Signal.mux ldSel ldLen rqL) (Signal.mux ldSel ldWValid kWV) (Signal.mux ldSel ldWData kWD) (Signal.mux ldSel ldSReady rqS) dqIn (kk 1 0)
```
After:
```lean
let bnN := weightBind
  (WeightReq.mk (valid := SeqOut.reqValid seqO &&& (~~~kOwns)) (base := SeqOut.reqBase seqO) (len := SeqOut.reqLen seqO)
    (hdr := SeqOut.reqHdr seqO) (hasHdr := SeqOut.reqHasHdr seqO) (wReady := SeqOut.wReady seqO))
  (BindSdramIn.mk (reqReady := sdReqReady &&& (~~~kOwns)) (sValid := sdValid &&& (~~~kOwns)) (sData := sdData))
let sdReq := SdramReq.mk (valid := Signal.mux sel (LoaderReq.reqValid ld) rqV) (write := Signal.mux sel (LoaderReq.write ld) rqW)
  (addr := Signal.mux sel (LoaderReq.addr ld) rqA) (len := Signal.mux sel (LoaderReq.len ld) rqL)
let sdN := sdramTop p (kk 3 cACT) sdReq sdWr (Signal.mux sel (LoaderReq.sReady ld) rqS) dqIn (kk 1 0)
```
The loop's single signal is split into the four unit bundles in four local lets (`seqO sdO bnO kpO`, `GenTop.lean` `genTopCore`); the four bundle types differ, so a mix-up does not type-check.

### 3.3 The module ports (the 457-bit output) and the board wrapper

Before: one output `out` of 457 bits; `bitnet_top.v`:
```verilog
wire [456:0] gt;
`GENTOP u_gen(... , .out(gt));
assign seq_done = gt[60];  assign seq_tokout = gt[59:44];  assign init_done = gt[229];
assign O_sdram_ba = gt[279:278];  assign IO_sdram_dq = gt[266] ? gt[265:234] : 32'bz;  ... (|gt[363:362])
```
After: 52 output ports named `<unit>_<field>` (`GenPins`), connected by name:
```verilog
`GENTOP u_gen(... , .seq_tokV(seq_tokV), .seq_tokOut(seq_tokOut), .sdram_initDone(sdram_initDone), .sdram_dqOe(sdram_dqOe), .sdram_cmd(sdram_cmd), ...
              .sdram_done(sdram_done), .bind_status(bind_status));
assign seq_done = seq_tokV;  assign O_sdram_ba = sdram_ba;  assign IO_sdram_dq = sdram_dqOe ? sdram_dqOut : 32'bz;
```
The generated header: `output logic seq_tokV, output logic [15:0] seq_tokOut, ..., output logic [2:0] sdram_cmd, ... output logic [1:0] bind_status` (26 `seq_*`, 13 `sdram_*`, 9 `bind_*`, 4 `kvArb_*`).

### 3.4 Test side (read by name)

Before (`GenDriver.lean`): `let sd := fld out 195 88`, `fld bn 79 2`, `fld out 405 1`, `fld out 169 1`, `fld out 119 1` … (21 lines).
After: `GenObs` has one field per output port (`out.sdram_cmd`, `out.bind_status`, `out.seq_kvWValid`, `out.seq_reqValid`, `out.seq_trV` …), filled by one macro from the JIT's named `SimOutput`; the inputs of a cycle are a `GenIn` record.

### 3.5 Linear / nonlinear units

Before: `Signal dom (Bool × (BitVec 16 × (Bool × (BitVec 32 × (BitVec 16 × (Bool × BitVec 32))))))` and `linAddr o = Signal.fst (Signal.snd o)`, `Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd rmsO))))`.
After: `LinOut`, `RmsOut`, `SmOut`, `NormInterpOut`, `ExpOut`, `ReluOut`, `RopeOut` (`declare_signal_state` bundles): `LinOut.actAddr hd`, `RmsOut.outY rmsO`, `SmOut.kvT r`, `NormInterpOut.n rc`.

## 3.6 What is NOT converted

* The **internal register state tuples** of the units (e.g. the 19- and 30-field `Signal.loop` state of `rmsNormUnit` / `softmaxPVUnit` and the 18-field state of `tiledLinear` / `headLinear`, written with `Signal.fst/snd` chains over `_restN`): they are not unit-to-unit I/O and were left as they are (follow-up: `declare_signal_state` for each, as `SeqState` already does).
* The three small local loops of `LayerSeq` (`banksLoop`, `rmsLoop`, `smLoop`) still carry a 2- or 3-tuple of (memory read data, unit bundle[, flag]); they are read with `Signal.fst/snd` on these 2-3 elements (the unit bundles inside them are named).
* Record-of-`Signal` **inputs** cannot be projected inside an inlined unit by the synthesis elaborator (measured: `Cannot instantiate SdramReq.valid`; the compiler opens record parameters only at the top). Unit inputs are therefore `declare_signal_state` bundles
  (`SdramReq`, `WeightReq`, …) built by field name at the call site; the Verilog tops keep one named port per signal (`_gen_startTok` …).

## 4. Verification

All results below are **measured** unless marked *estimate*. "Before" = `2a3a79b7` (built and run unchanged in a separate tree for the numbers that are not recorded in `integration.md`); "after" = the head of this branch. The commits of the branch build only together
(the controller commit changes `sdramTop`, which `GenTop.lean` consumes; the generation-top commit completes the chain); the verification is of the head.

### 4.1 Behaviour unchanged

| test | before | after |
|---|---|---|
| `sdram-test`, `bitnet-sdram-write-test`, `bitnet-weightbind-test` (all cases), `bitnet-memmap-test` (23 checks) | ALL PASS | ALL PASS |
| `layer-seq-test` (every intermediate vector bit-exact with fxref; cycles per token) | ALL PASS, `#[20169, 20505, 20841, 21177, 21513, 21849, 22185, 22521]` | ALL PASS, the same cycle list |
| `tiled-linear-test`, `bitnet-nonlinear-test` | ALL PASS | ALL PASS |
| `bitnet-generate-test` (whole model through the SDRAM path, synthetic config) | ALL PASS; 185018 cycles, 200 requests, ACT 863 PRE 864 REF 625 RD 7741; cycles per token `#[20664, 21029, 21362, 21699, 22017, 22362, 22690, 23029]` | the same |
| `bitnet-kv-test` | ALL PASS; 1427099 cycles, 1125 weight requests, 720 KV requests, ACT 6615 PRE 6616 REF 4958 RD 60093 | the same |
| whole-top RTL `short` (iverilog, pinned tools) | 120 checks, 0 errors, 2,326,591 cycles (`integration.md`) | 120 checks, 0 errors, 2,326,591 cycles |
| whole-top RTL `controls` (inverted weights, corrupted expected response, tRCD+1, loader flip, loader drop) | all detected | all detected |
| whole-top RTL `load` (whole synthetic image over the UART into an empty SDRAM model, CHECKSUM, READBACK) | 2,163 checks, 0 errors, 6,169,849 cycles (`integration.md`) | 2,163 checks, 0 errors, 6,169,849 cycles |

The cycle counts are equal to the cycle, so the schedule is unchanged; the golden data of the tests were not touched.
`bitnet-generate-real` (local evidence, needs an image and an fxref reference) **builds** on the new ports; it was not run (no real model in the repository, and the seeded synthetic run takes ~1.4 M cycles per token).
Test-bench change that is a correction, not a rename: `tb_top.sv` read `dut.gt[362:361]` for "binding violation bits"; with the old layout that range was status bit 0 plus the top bit of the request length (bits 361 / 362 of the 457-bit bus; the status flags are 362..363).
It now reads `dut.bind_status` (both flags).

### 4.2 No duplicated stateful calls (generated RTL of the board configuration, `bitnetGenRealKv`; the generator emits one flat module)

| count | before | after |
|---|---|---|
| module count | 1 | 1 |
| register signals (assigned in `always_ff`) | 292 | 292 |
| `always_ff` blocks | 333 | 333 |
| non-blocking assignments | 670 | 670 |
| memory arrays | 41 | 41 (same widths and depths; only the generated temp names differ) |
| memory bits | 17,632,360 | 17,632,360 |
| `*` multipliers | 44 | 44 |
| `assign` statements | 1364 | 1413 (+49 = the 52 named output ports instead of one) |
| output ports | 1 (`out`, 457 bit) | 52 (`seq_*` 26, `sdram_*` 13, `bind_*` 9, `kvArb_*` 4) |

The same four counts are equal for `bitnetGenReal`, `bitnetGenSmall`, `bitnetGenSmallKv`. Because every unit is still instantiated once (the loop carries the four bundles; no unit is called twice) the counts cannot grow;
the measurement confirms it.

### 4.3 Synthesis of the board netlist (yosys 0.55 `synth_gowin -nowidelut`, the flow of `run_bitnet_controls.sh`; pinned flake)

| cell | before | after |
|---|---|---|
| DFF (all flavours: DFF, DFFE, DFFP, DFFR, DFFRE, DFFS, DFFSE) | 4029 | 4029 |
| block RAM (DPX9B + SDPX9B) | 24 + 11 | 24 + 11 |
| RAM16SDP4 | 180 | 180 |
| multiplier / DSP cells | 0 | 0 |
| ALU | 4980 | 4971 |
| LUT1 / LUT2 / LUT3 / LUT4 | 77 / 4337 / 13208 / 10052 | 77 / 4309 / 13261 / 10045 |
| LUT total (LUT1..4) | 27,674 | 27,692 (+18, +0.07 %) |
| cells total | 36,970 | 36,979 |

Registers, block RAM and multipliers are identical; the logic-cell differences (LUT +18, ALU -9) are the logic optimiser's result on a different netlist text (other wire names and a different order of the same operators; the cause was not isolated further), not extra registers, memories or multipliers.
Place-and-route was **not** re-run (long; nextpnr is seed-sensitive for this design, see `fit.md` / `board-top.md`): *estimate*: the fit is unchanged within the placement noise, because the registers, block RAMs and multipliers are identical and the LUT count changes by 0.07 %.

### 4.4 I/O boundary (yosys, `fpga/tangNano20k/controls/run_bitnet_controls.sh` on the full netlist of the new top)

Required rules C1, C2, C5, C6 PASS on the board top as committed; the stand-in passes the same rules; the 10 negative controls (synchronous press, release gate without LOCK / debounce / press-capture, one release stage, raw button as core reset, LOCK read directly, LOCK on an LED pin, one RX stage) all FAIL the rule they must fail: `bitnet controls: ALL PASS`.
The stand-in generator (`scripts/bitnet/gen_stub.v`) has the input ports of the generated module and the output ports `bitnet_top.v` connects, by name.

### 4.5 What is not done

* Place-and-route and a bitstream were not re-run; nothing was flashed.
* The internal register-state tuples of the units and the three small local loops of `LayerSeq` (section 3.6) are unchanged.
* `bitnet-generate-real` was built, not run; no real model.
* The individual commits do not build alone (section 4 header); the head is what was verified.

## 5. Phase 2: state and loop tuples on the board path

User instruction: BitNet code must not depend on positional order; inputs, outputs and state must be named. Phase 1 (sections 1-4) named the unit-to-unit I/O; section 3.6 left the unit-internal register-state tuples and the three local loops of `LayerSeq`. Phase 2 removes them on the board path (the files reached from `genTopL`).
Base = `413181d31` (head of phase 1), after = the head of this branch. All numbers are *measured* (tool output).

### 5.1 Mechanism

`declare_signal_state` (`Sparkle/Core/StateMacro.lean`) cannot be used where a field type depends on a unit parameter (`BitVec ssW`, `BitVec (2 * L)`) or is itself a bundle (`LinOut`, `RmsOut`): its default value and `fromWires` need a literal `BitVec n` / `Bool`. A second macro with the same generated surface (`Name p`, `Name.field s`, `Name.mk (field := sig) ...`, accessors via `projN!`) is added in `IP/BitNet/ParamState.lean` (`declare_param_state Name (p : Nat)* | field : T ...`, 60 lines, no defaults/wire names because these states are not module ports). `Sparkle/*` is untouched. The tuple shape of every state is exactly the old nested tuple (the macro builds the same `T0 × (T1 × ...)` and the same `bundle2` chain), which is why the generated RTL is the same.

### 5.2 Before / after

`Nonlinear/RmsNorm.lean` (19 registers; `Softmax.lean` 31, `TiledLinear.lean` / `HeadLinear.lean` 18 are done the same way):
```lean
-- before
let st := Signal.loop (dom := dom)
  (α := BitVec 2 × (BitVec 11 × (BitVec 11 × (BitVec ssW × (BitVec 13 × ... × (Bool × (BitVec 18 × Bool))...))))
  fun self =>
  let ph := Signal.fst self
  let _rest0 := Signal.snd self
  let cnt := Signal.fst _rest0
  let _rest1 := Signal.snd _rest0 ...                -- 38 lines of fst/snd
  bundle2 (Signal.register 0#2 ph') (bundle2 (Signal.register 0#11 cnt') (bundle2 ... ))   -- 19 nested bundle2
let eIdx := Signal.fst _rest5 ; let ov := Signal.fst _rest16 ; let oy := Signal.fst _rest17 ...  -- after the loop, 6 deep
-- after
declare_param_state RmsState (ssW : Nat)
  | ph : BitVec 2 | cnt : BitVec 11 | nLast : BitVec 11 | ss : BitVec ssW | rr : BitVec 13 | ... | ov : Bool | oy : BitVec 18 | ol : Bool
let st := Signal.loop (dom := dom) (α := RmsState ssW) fun self =>
  let ph := RmsState.ph self
  let cnt := RmsState.cnt self ...
  RmsState.mk (ph := Signal.register 0#2 ph') (cnt := Signal.register 0#11 cnt') ... (ol := Signal.register false ol')
RmsOut.mk (ready := ph0) (wAddr := RmsState.eIdx st) (outValid := RmsState.ov st) (outY := RmsState.oy st) (outLast := RmsState.ol st)
```
`LayerSeq.lean` local loops and `GenTop.lean` loop:
```lean
-- before
Signal.loop (α := BitVec 288 × (LinOut × (LinOut × Bool))) fun bself => ... Signal.snd (Signal.snd (Signal.snd bself)) ... bundle2 (catAt ..) (bundle2 tl (bundle2 hd selNext))
let tl := Signal.fst (Signal.snd banksLoop) ; let hd := Signal.fst (Signal.snd (Signal.snd banksLoop))
Signal.loop (α := SeqOut × (SdramOut × (WeightBindOut × KvArbOut))) ... bundle2 seqN (bundle2 sdN (bundle2 bnN kpN))
{ seq := seqPins (Signal.fst u), sdram := sdramPins (Signal.fst (Signal.snd u)), bind := weightBindPins (Signal.fst (Signal.snd (Signal.snd u))), ... }
-- after
declare_param_state BanksLoop | bankData : BitVec 288 | tl : LinOut | hd : LinOut | selHi : Bool
BanksLoop.mk (bankData := catAt 288 18 0 banks) (tl := tl) (hd := hd) (selHi := selNext) ; BanksLoop.tl banksLoop ; BanksLoop.selHi bself
declare_param_state GenUnits | seq : SeqOut | sdram : SdramOut | bind : WeightBindOut | kvArb : KvArbOut
GenUnits.mk (seq := seqN) (sdram := sdN) (bind := bnN) (kvArb := kpN) ;  { seq := seqPins (GenUnits.seq u), sdram := sdramPins (GenUnits.sdram u), ... }
```
Also `RmsLoop` (wq, unit), `SmLoop` (vq, va, unit), `MemPathUnits` (sdram, bind; `Tests/BitNet/BoardVerilog.lean`, the memory-path top of `bitnet_mem_top.v`). No unit is called twice: each loop body is the same expression with the same `Signal.register`s, only the tuple access is by name.

### 5.3 Verification

| check | base `413181d31` | after |
|---|---|---|
| nine Lean tests (`sdram-test`, `bitnet-sdram-write-test`, `bitnet-weightbind-test`, `bitnet-memmap-test`, `layer-seq-test`, `tiled-linear-test`, `bitnet-nonlinear-test`, `bitnet-generate-test`, `bitnet-kv-test`) | all pass | all pass; the last 25 output lines of every test (per-token cycle lists, request and command counts: kv-test 1427099 cycles, 1125 weight / 720 KV requests, ACT 6615 PRE 6616 REF 4958 RD 60093) are byte-identical (`diff` empty, 225 lines) |
| whole-top RTL `short` (Icarus 12.0, `run_top.sh`) | 120 checks, 0 errors, 2,326,591 cycles | 120 checks, 0 errors, 2,326,591 cycles |
| whole-top RTL `controls` | 31 checks, 0 errors, 129,343 cycles, ALL DETECTED | same |
| whole-top RTL `load` | 2163 checks, 0 errors, 6,169,849 cycles | same |
| generated RTL (`bitnetGenSmall`, `SmallKv`, `Real`, `RealKv`), one module each | `always_ff` 329 / 333 / 329 / 333, non-blocking assignments 661 / 670 / 661 / 670, register signals 288 / 292 / 288 / 292, memory arrays 41 (bits 148,794 / 244,058 / 1,282,120 / 17,632,360), lines containing a `*` operator 40 / 38 / 40 / 38, `assign` 1414 / 1408 / 1415 / 1413, output ports 52 | all equal |
| yosys 0.55 `synth_gowin -nowidelut`, board top (RealKv) | DFF 4029, BRAM 24+11, RAM16SDP4 180, multiplier/DSP 0, ALU 4971, LUT1-4 27,692 (77/4309/13261/10045), cells 37,082 | DFF 4029, BRAM 24+11, RAM16SDP4 180, multiplier/DSP 0, ALU 4978, LUT1-4 27,718 (78/4300/13270/10070, +26 = +0.09 %), cells 37,115 |
| I/O boundary checker `run_bitnet_controls.sh` | (phase 1: ALL PASS) | C1, C2, C5, C6 PASS on the board top; 10 negative controls fail as required; `bitnet controls: ALL PASS` |

Registers, block RAM, multipliers and the memory path are identical; only the LUT/ALU totals move by the optimiser's noise on a netlist with different temporary names (as in 4.3; not isolated further). The DRC001 "combinational loop" warnings of the generator (5 per run) are the same before and after. Place-and-route not re-run (*estimate*: fit unchanged within placement noise, LUT +0.09 %).

### 5.4 Remaining positional tuples (file:line at the head of this branch)

On the board path none of `Signal.fst`, `Signal.snd`, `.1`, `.2`, `bundle2`, `Prod` (` × `) remains in `Seq/GenTop.lean`, `Seq/LayerSeq.lean`, `Seq/KvPort.lean`, `Seq/WeightBind.lean`, `SDRAM/Controller.lean`, `BitLinear/TiledLinear.lean`, `BitLinear/HeadLinear.lean`, `Nonlinear/RmsNorm.lean`, `Nonlinear/Softmax.lean`, `Nonlinear/Units.lean`, except:

* The macros generate the nested tuple type and `bundle2` chain internally (`Sparkle/Core/StateMacro.lean`, `IP/BitNet/ParamState.lean`): the encoding is hidden behind named fields, nobody writes or reads it by position. It is also what the synthesis elaborator needs.
* `IP/BitNet/BitLinear/TimeMux.lean` (9 lines with `Signal.fst/snd`, `:37-42,101-113`), `WeightStreamer.lean` (11: `:53-56,100-103,128-140`), `Parallel.lean` (6: `:54-55,92-104`): **not on the board path** — nothing imported by `genTopL`, `layerSeqKV`, `GenTop` reaches them (they are used by `SoC/*`, `Attention/TimeMux`, other tests), and the brief says not to touch code off the board path. Left unchanged.
* Doc comments containing the character `×` (`TiledLinear.lean:63,128`, `HeadLinear.lean:33,87`) are text, not code.
* Tests (`Tests/BitNet/*`) outside `BoardVerilog.lean` were not edited; they read results by name since phase 1.

### 5.5 What is not done

* Place-and-route / bitstream not re-run.
* `TimeMux`, `WeightStreamer`, `Parallel` (off the board path, above).
* `bitnet-generate-real` not run (no real model).

## 6. Phase 3: unit inputs as named bundles

Review of PR #260 at `63c948831` (P2-1): phases 1-2 named the unit outputs and loop states, but the board path still called
`layerSeqKV` (`GenTop.lean`) with twelve positional signals, two of them same-typed ack / valid streams, and `tiledLinear`,
`headLinear`, `rmsNormUnit`, `softmaxPVUnit` (`LayerSeq.lean:621,622,691,848` at that commit) with long positional lists.
Base = `63c948831`, after = the head of this branch.

### 6.1 The input bundles

| unit | inputs (bundle: fields) | file |
|---|---|---|
| `layerSeqKV` | `HostCmd`: startTok tokIn selfFeed seqReset dbgFault; `SeqWeightIn`: ack valid data; `SeqKvIn`: ack rValid rData wReady | `Seq/LayerSeq.lean` (`HostCmd` moved here from `GenTop.lean`) |
| `layerSeq` (internal KV cache) | `HostCmd`, `SeqWeightIn`; the KV response is tied off inside | `Seq/LayerSeq.lean` |
| `tiledLinear L` | `LinCmd`: start m k; `WordIn`: valid data; `TiledAct L`: data absmax; `LinShape`: nM1 kwM1 totalW hiB | `BitLinear/TiledLinear.lean` |
| `headLinear L AW` | `LinCmd`, `WordIn`, `actData` (one vector, `AW * L` bits), `LinShape` | `BitLinear/HeadLinear.lean` |
| `rmsNormUnit inW ssW` | `RmsIn inW`: valid x last; `RmsAux`: eps wq | `Nonlinear/RmsNorm.lean` |
| `softmaxPVUnit` | `SmIn`: valid score last nD1; `SmV`: vq va | `Nonlinear/Softmax.lean` |

Fixed-width bundles use `declare_signal_state`, the two with a width parameter (`TiledAct L`, `RmsIn inW`) use
`declare_param_state` (section 5.1). No new mechanism. Each unit reads its bundle once at the top of its body under the old
local names, so the body is unchanged. The external adapters stay one per boundary: `genTopL` (module ports to bundles) and
the test tops (`seqTop`, `linPins (tiledLinear ...)`, `rmsA0`, ...), which now build the bundles by field name.

```lean
-- before (GenTop.lean)
let seqN := layerSeqKV cfg (HostCmd.startTok host) (HostCmd.tokIn host) (HostCmd.selfFeed host) (HostCmd.seqReset host)
  (WeightBindOut.ack bnO) (WeightBindOut.wValid bnO) (WeightBindOut.wData bnO) (HostCmd.dbgFault host)
  (KvArbOut.ack kpO) (sdValid &&& kOwns) sdData (SdramOut.wReady sdO)
-- after
let seqN := layerSeqKV cfg host
  (SeqWeightIn.mk (ack := WeightBindOut.ack bnO) (valid := WeightBindOut.wValid bnO) (data := WeightBindOut.wData bnO))
  (SeqKvIn.mk (ack := KvArbOut.ack kpO) (rValid := sdValid &&& kOwns) (rData := sdData) (wReady := SdramOut.wReady sdO))
-- before (LayerSeq.lean)
let tl := tiledLinear 8 mvStart tlWValid wData act64 aX mReg kReg opNM1 opKwM1 opTotalW opHiB
-- after
let tl := tiledLinear 8 (LinCmd.mk (start := mvStart) (m := mReg) (k := kReg)) (WordIn.mk (valid := tlWValid) (data := wData))
  (TiledAct.mk (data := act64) (absmax := aX)) linShape
```

### 6.2 Verification (measured on this host; Lean v4.36.0, the same commands for base and after)

| check | base `63c948831` | after |
|---|---|---|
| build of the nine test executables | exit 0; DRC001 combinational-loop warnings per file: GenerateTest 56, LayerSeqTest 29, NonlinearTest 21, TiledLinearTest 7, KvTest / SdramTest / SdramBench 1 | exit 0; the same counts in the same files |
| nine Lean tests (`sdram-test`, `bitnet-sdram-write-test`, `bitnet-weightbind-test`, `bitnet-memmap-test`, `layer-seq-test`, `tiled-linear-test`, `bitnet-nonlinear-test`, `bitnet-generate-test`, `bitnet-kv-test`) | all exit 0 | all exit 0; every result line identical (PASS lines, per-token cycle lists, request and SDRAM command counts, e.g. kv-test 1,427,099 cycles, 1125 weight / 720 KV requests, ACT 6615 PRE 6616 REF 4958 RD 60093). The only differing lines are in the Verilog text some tests print (alias wires for the bundle fields) |
| generated RTL `bitnetGenSmall` / `SmallKv` / `Real` / `RealKv` | `always_ff` 329 / 333 / 329 / 333, non-blocking assignments 661 / 670 / 661 / 670, memory arrays 46 / 46 / 43 / 43, lines with `*` 40 / 38 / 40 / 38, ports 68, `assign` 1414 / 1408 / 1415 / 1413 | all equal except `assign` and `logic` declarations, +14 each (alias wires of bundle fields) |
| `bitnet_mem_path.v`, `bitnet_uart_rx.v`, `bitnet_uart_tx.v` | | byte-identical |
| `lake build BitNetUnitVerilog` (per-unit Verilog, call sites changed) | | builds, 0 errors |
| whole-top RTL `short` (Icarus 12.0, `run_top.sh`) | 120 checks, 0 errors, 2,326,591 cycles (section 5.3) | 120 checks, 0 errors, 2,326,591 cycles, ALL PASS |
| whole-top RTL `controls` (Icarus 12.0, `run_top.sh`) | 31 checks, 0 errors, 129,343 cycles, ALL DETECTED (section 5.3) | 31 checks, 0 errors, 129,343 cycles; all five controls detected (`controls: ALL DETECTED`) |
| yosys 0.55 `synth_gowin -nowidelut`, board top (RealKv), via `run_bitnet_controls.sh` | DFF 4029, BRAM 35 (DPX9B 24, SDPX9B 11), RAM16SDP4 180, multiplier 0, ALU 4978, LUT1-4 27,718 (78/4300/13270/10070), cells 37,012 (equal to section 5.3) | DFF 4029, BRAM 35 (DPX9B 24, SDPX9B 11), RAM16SDP4 180, multiplier 0, ALU 4972, LUT1-4 27,779 (77/4321/13195/10186), cells 37,067 |
| I/O boundary checker `run_bitnet_controls.sh` | `bitnet controls: ALL PASS` | `bitnet controls: ALL PASS` |

Registers, block RAMs, distributed RAMs and multipliers are identical; LUT +61 (+0.22 %) and ALU -6 are the optimiser's result on a netlist
with more alias wires, as in sections 4.3 and 5.3. No unit is instantiated twice: each unit call takes its bundles and is called once.

### 6.3 Remaining positional inputs on the board path

* `reluSqUnit`, `recipUnit`, `rsqrtUnit`, `expUnit` (`Nonlinear/Units.lean`): two inputs each, a valid bit and one data word of a
  different type; they cannot be swapped silently and were left as they are.
* The external adapters keep one positional list each by design: `genTopL` / `genTop` (the module ports of the generated Verilog,
  named by the argument names) and the test tops.

### 6.4 What is not done

* Place-and-route and a bitstream of this head were not made; the bitstream of `TUTORIAL.md` section 5 is from `dad8418e1`.
* `bitnet-generate-real` was not re-run on this head (the behaviour is shown unchanged by the checks above); the real-weight
  comparison is from `542f6679a` (`integration.md` section 8.3).
* Gate-level simulation was not re-run.
