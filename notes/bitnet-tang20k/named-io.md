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

*(filled in by the commit that completes the refactor)*

## 4. Verification

*(filled in by the verification commit)*
