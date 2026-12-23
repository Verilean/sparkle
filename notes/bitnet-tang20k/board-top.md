# BitNet board top: synthesis / fit, UART + SLIP + reset top, I/O boundary checks, whole-top RTL test

> **Superseded values (integration, `integration.md` / `clock.md`)**: the board clock is now 40.5 MHz (rPLL IDIV 1 / FBDIV 2 / ODIV 16), `BITDIV` 351, `DBN` 405,000, SDRAM cycle counts of the 40.5 MHz profile; the 99 MHz / 100 MHz figures below are those of the earlier head.  The whole board top does not place and route yet (`integration.md` section 4).

Issue sparkle-bitnet-generate, branch `bitnet/top` (on `bitnet/generate`, PR #256).  Read with `generate.md`, `sdram.md`, `memmap.md`, `feasibility.md`;
the reset / UART design and the checker come from `notes/pqc/io-boundary-top.md` (PR #255; **the review of its checker, PR #239, is not complete: the checker is used here as a tool under test, not as a passed gate**).

Labels used in every table: **[synth]** = output of the pinned yosys on the generated Verilog (no placement); **[pnr]** = nextpnr report; **[sim]** = RTL simulation result of this
branch; **[struct]** = structural check of a netlist; **[est]** = arithmetic or reading of a netlist, not a tool result; **[assumed]** = a parameter with no primary source.
**Nothing was run on a board; no bitstream was packed or flashed.**

Pinned tools (the repository flake `fpga/tangNano20k/nix`, nixpkgs 25.11): yosys 0.55, nextpnr-himbaechel 0.9 (apycula chipdb of that package), Icarus Verilog 12.0.
Verilator is not in the pinned flake; the whole-top test uses Icarus (as `scripts/pqc/rtl_sim`).  Device: GW2AR-LV18QN88C8/I7 (Tang Nano 20K): 20,736 LUT4, 15,552 flip-flops, 46 BSRAM (18 Kbit each), 48 MULT18X18.

## Summary

| question | answer |
|---|---|
| Does the sequencer + binding + SDRAM controller fit as generated? | **No** [synth, pnr]: 46.4 k LUT4 (224 % of 20,736) and 1,377 BSRAM primitives (30 x the 46 available); nextpnr stops at the first BSRAM it cannot place |
| After sizing the sequencer's memories to the data they hold (not to 2^16 words) | BSRAM 74 (KV cache internal, 16 positions) or 32 (KV cache out of the device); **LUT4 still 37.9 k / 37.7 k (183 %)** [synth, an experiment on the generated Verilog, not functionally re-verified] |
| Largest contributors to the logic | RoPE cos/sin tables written as multiplexer chains (about 30 %), then the multiply-accumulate / normalisation / softmax datapaths with 64-bit operands [est, cone attribution] |
| UART + SLIP + CRC + reset/LOCK top | written (`fpga/tangNano20k/bitnet_top.v`, `bitnet_link.v`), whole-top RTL test (before the merge **68 checks, 0 errors**; unchanged after it, section 0; with the loader and domain cases added **114 checks, 0 errors, 1,773,223 cycles**, SDRAM model 0 violations), small synthetic configuration, tokens bit-exact with the PC protocol [sim] |
| Model loader over the UART (added) | LOAD / CHECK / READBACK frames, `pc_host.py --load IMAGE`; the synthetic image is loaded into an EMPTY SDRAM model through the UART, FPGA checksum = host CRC-32, readback equal, tokens = fxref, **515 checks, 0 errors** [sim, section 3.1]; a corrupted or missing frame is detected by the checksum (controls) |
| SDRAM pins (added) | the 55 port names are those of the pinned chip database and are bound to fixed IOB sites by the pinned nextpnr (section 2.3); I/O standard, clock phase and the part's timing are NOT confirmed |
| I/O boundary checks on the synthesised top | C1, C2, C5, C6 PASS on the full netlist; 9 negative controls fail as required [struct]; two blind spots of the checker found (section 4) |
| P&R / Fmax | the whole top does not fit, so **no place-and-route result exists for it**; the memory path (binding + SDRAM controller + stream reader) alone routes at 232 MHz before and 203 MHz after the merge with bitnet/generate [pnr]; the sequencer's longest path has 34 LUT levels [struct], which makes 100 MHz not plausible without pipelining [est] |

## 0. After the merge with `bitnet/generate` (re-verification and additions, 2026-12-23)

Branch `bitnet/top` at `35efea807` = PR #258 head `a244a410` merged with `bitnet/generate` `e3759f64` (PR #256 review fixes, the SDRAM controller's new done condition with the `legacyDone` generator argument, the GenDriver drain / run-domain checks).  Tools as above (pinned flake, `nix develop --fallback`
was needed because the cache lookups of this host failed; the store paths are the pinned ones: yosys 0.55, nextpnr 0.9, Icarus 12.0, apycula 0.28).  Labels as in the header.  **No board was touched; nothing was flashed or packed.**

**What the merge broke (one thing).** `Tests/BitNet/BoardVerilog.lean` `bitnetMemPath` called `sdramTop` with the old argument list; the Lean build stopped at its `#writeVerilogDesign` (`Cannot instantiate sorryAx`) after `genTop`, UART RX / TX had been written.
Fix (commit `507a47198`): pass `(kk 1 0)` as `legacyDone`, as `GenTop.lean` does.  Nothing else needed a change; the PROMPT-side checks of `bitnet_link.v` already equal the GenDriver run-domain (section 3.2).

| check (merged state, `507a47198`) | before the merge | after the merge |
|---|---|---|
| Verilog regeneration `lake build BitNetBoardVerilog` | ok | ok after the fix above (`genTop` small / real, UART RX / TX, memory path written) |
| whole-top RTL, `short` [sim] | 68 checks, 0 errors, 1,229,326 cycles | **68 checks, 0 errors, 1,229,326 cycles** (same; c00 145,364 cycles; SDRAM model 0 violations, largest refresh gap 711) |
| `full` (board bit period) [sim] | 11 checks, 0 errors, 688,415 cycles | **11 checks, 0 errors, 688,415 cycles** |
| `controls` (inverted weight words, corrupted expected response, tRCD 4 model) [sim] | all detected | **all detected** (the baseline passes, each control ends with FAIL) |
| I/O boundary C1 C2 C5 C6 on the re-synthesised full netlist [struct] | PASS | **PASS** (netlist sha256 `89bd5fbf94074a2d7ead24825311ec51498f0bfa7437afed3498d68015e2b771`); negative controls: the 9 controls on the stand-in sequencer all fail the listed rule, `bitnet controls: ALL PASS` |
| `bitnet-generate-test` (Lean, `genTop`) after the `genTopL` change | -- | ALL PASS |

Netlist identity (sha256 of the generated Verilog files, merged state): `bitnet_gen_small.v` `ae93c1f2b7d5b810834fe749537b4d61b4107ce0f167a5d6f7dca34826cbb43d`, `bitnet_gen_real.v` `2d17d496a8f30bbee6e1149f3adf688855796d452cbb33b60e22fc6cf257d96f`, `bitnet_uart_rx.v` `88a7fd06...8c02`, `bitnet_uart_tx.v` `ca110128...55ec`;
`bitnet_mem_path.v` `2fd40463afb9ee11...638e` (written by the later build with the loader port: `bitnetMemPath` is unchanged by it, so this is the merged-state file; the first, failing build never wrote it); `bitnet_top.v` `605ba330...7b66`, `bitnet_link.v` `7327eb01...6587` (unchanged by the merge).

**Synthesis numbers moved slightly** [synth, `synth_gowin -nowidelut`, same flow as 1.1; the order of magnitude is unchanged, the design still does not fit]:

| design | LUT4 (before -> after) | ALU | flip-flops | BSRAM prim. | RAM16SDP4 |
|---|---|---|---|---|---|
| `genTop` small | 46,460 -> **46,436** | 4,276 -> 4,313 | 3,117 -> 3,117 | 1,377 -> 1,377 | 16 |
| `genTop` real (16 KV positions) | 46,438 -> **46,364** | 4,283 -> 4,308 | 3,115 -> 3,115 | 1,377 | 16 |
| `bitnet_top` (small + link + UART + reset + PLL) | 48,457 -> **48,349** | 4,661 -> 4,667 | 3,411 -> 3,411 | 1,377 | 24 |
| memory path alone `bitnet_mem_top` [pnr, `--freq 99`] | 457 -> **472** (2 %) | 358 -> 358 | 413 -> 413 | 0 | 16 |

Memory-path timing [pnr]: **Max frequency 202.88 MHz post-route (194.97 MHz after placement), PASS at 99 MHz** (was 231.96 MHz; the new done condition adds logic; one run, default seed, setup paths only, I/O unconstrained).  The SDRAM controller is still not the limit.

**Added after the merge (this section only lists; details in 2.2, 2.3, 3.1, 3.2):**
* UART model loader in the board link: LOAD / CHECK (FPGA-side CRC-32) / READBACK frames, written through the controller's own write path (`genTopL` loader port), `pc_host.py --load IMAGE`; whole-top test: the image is loaded over the UART into an empty SDRAM model, checksum / readback match, tokens equal fxref; a corrupted load is detected by the checksum.
* SDRAM port names and fixed IOB sites from the pinned toolchain; the list of what is still unconfirmed (2.3).
* Cost of the loader [synth]: `bitnet_link` alone 841 -> 4,569 LUT4 and 303 -> 1,462 flip-flops (the 32-word frame buffer is 1,024 flip-flops with their read multiplexers); `bitnet_top` 48,349 -> 52,201 LUT4 and 3,411 -> 4,614 flip-flops (BSRAM unchanged at 1,377).  That is **[est] mostly avoidable**: a one-burst (8-word) buffer would cut the buffer to a quarter
  (frame 32 data bytes instead of 128: about 44 % instead of 11 % framing overhead on the wire), or the buffer can be written as a single-write-port memory so that it maps to RAM16SDP4 / BSRAM.  Not done here (the whole top does not fit the device in either case).

## 1. Synthesis and fit

Flow: `lake build BitNetBoardVerilog` (`Tests/BitNet/BoardVerilog.lean`: `genTop` for the small synthetic configuration and for the real configuration with 16 KV positions, `bitnetMemPath`,
UART RX/TX) then `yosys -p "read_verilog -sv ...; synth_gowin -nowidelut -top TOP -json OUT"` (the flow of `pqc_*_build.sh`), then nextpnr where stated.  Sparkle emits `genTop` as one module (7 k lines).

### 1.1 As generated  [synth]

| design | LUT4 (LUT1..4) | ALU | flip-flops | BSRAM primitives (DPB + DPX9B) | RAM16SDP4 | DSP (MULT*) |
|---|---|---|---|---|---|---|
| `genTop`, small synthetic configuration | 46,460 | 4,276 | 3,117 | 1,377 (284 + 1,093) | 16 | 0 |
| `genTop`, real configuration, 16 KV positions | 46,438 | 4,283 | 3,115 | 1,377 | 16 | 0 |
| device | 20,736 | (15,552) | 15,552 | 46 | 648 | 48 |
| `bitnet_top` (genTop small + link + UART + reset + PLL + pins) | 48,457 | 4,661 | 3,411 | 1,377 | 24 | 0 |

nextpnr on `bitnet_top` [pnr]: `LUT4: 48553/20736 234%`, `BSRAM: 1377/46 2993%`, `ALU 5056/15552`, `DFF 3411/15552`, `MULT*: 0`, then `ERROR: Unable to place cell ... no BELs remaining to implement cell type 'DP'`.
The two configurations differ by 22 LUTs because the generated memories are 2^16 words deep in both (the configuration only changes constants).  Flip-flops are not the problem (21 %).

Why 1,377 block RAMs: the sequencer declares every activation memory with a 16-bit address (`Signal.memory (addrWidth := 16)`), i.e. 65,536 words, and yosys maps exactly what is declared.
The 30 declared memories hold **28.2 Mbit** [synth, `memory_collect` dump] against 0.85 Mbit of BSRAM in the device.  The data they have to hold for the real configuration (D 320, FFN 1280, 8 layers, 16 positions) [est]:

| memory (generated name) | declared | needed [est] | block RAM if sized to need [est] |
|---|---|---|---|
| activation / norm / buffer: `_gen_xRd` `_gen_rd` `_gen_bufRd` `_gen_yRd` (19/19/18/16 bit) | 4 x 65,536 words | 2,048 words each (FFN 1280) | about 8 |
| 16 quantised-activation banks `_tmp_s_15x9..` (18 bit) | 16 x 65,536 | 128 words each (FFN/16 = 80) | about 16 (one narrow bank each) |
| K / V int8 caches `_gen_kqRd` `_gen_vqRd` | 2 x 65,536 x 8 bit | L x MAXPOS x D = 40,960 words each (656 Kbit together) | **36 of the 46 blocks** |
| K / V / Q scale memories `_gen_kaRd` `_gen_vaRd` `_gen_qaRd` (15 bit) | 3 x 65,536 | 1,024 / 1,024 / 8 words | 2 |
| `_gen_qqRd`, Softmax and RMSNorm local memories, FIFO | small | small | 3 |

### 1.2 Experiment: memories sized to need (not a committed change)  [synth]

The depth of the 26 oversized arrays was edited in a scratch copy of the generated Verilog (`[0:65535]` -> the "needed" depths above; the addresses the sequencer uses stay below them).
Not simulated; the experiment shows resources only.

| variant | LUT4 | ALU | flip-flops | BSRAM primitives |
|---|---|---|---|---|
| as generated | 46,438 | 4,283 | 3,115 | 1,377 |
| memories sized to need, K/V caches internal (16 positions) | 37,949 | 4,226 | 3,041 | 74 (exceeds 46 because of the K/V caches) |
| memories sized to need, K/V caches out of the device (depth 16 left in place as a stand-in) | 37,703 | 4,133 | 3,007 | 32 |

So the block-RAM problem is solved by sizing **plus** moving the K/V caches to the SDRAM (the sibling job's step), and **the LUT problem is not**: 37.7 k LUT4 is 182 % of the device.

### 1.3 Largest contributors  [est]

`scripts/bitnet/cone_attrib.py` charges every LUT / ALU of the netlist (variant "K/V removed", 41,836 combinational cells) to the registers, memory ports and outputs in whose fan-in cone it lies (shared logic split equally).
It is a reading of the netlist, not a per-unit synthesis; names are those of the generated signals, the owner is from the source.

| group (signal) | cells | owner (source) |
|---|---|---|
| `co1`, `sn1` (RoPE cos / sin) | 5,508 + 5,473 | `Nonlinear/Units.lean`: `romTree` of `Tables.ropeEntries` = 5,120 entries x 14 bit each, written as nested multiplexers (two assigns of 200 KB each in the Verilog) |
| `ropeO1` | 1,502 | RoPE rotation (`Units.lean`, `LayerSeq.lean` 630) |
| `_tmp_b`, `_tmp_a` | 5,188 + 2,451 | anonymous temporaries (not traced to a unit) |
| `acc`, `pReg`, `odata`, `hData`, `out` | 2,944 + 1,096 + 1,217 + 2,121 + 2,400 | accumulate / dequantise / output datapath of the tiled and head linear units (`TiledLinear`, `HeadLinear`, `LayerSeq` 486); `acc` and `out` also occur elsewhere |
| `u64`, `idx1`, `low1`, `fb1` | 1,219 + 547 + 534 + 248 | `Units.lean` (reciprocal / square-root helpers) |
| `oy`, `p2s`, `ss`, `smY`, `mx`, `memS` data | 1,177 + 749 + 239 + 698 + 986 + 966 | RMSNorm and Softmax |
| `xqD`, `kvD`, `rlU2`, ... | 532, 508, 749 | sequencer glue |

Multipliers: after width reduction yosys sees 32 `$mul`; one is 64 x 64, three are 14 x 64 (sign-extended operands whose real range is about 20 bit), the rest are 8..40 bit.  **No DSP block is used**
(`synth_gowin` of yosys 0.55 has no DSP option; the 48 MULT18X18 are idle): all multiplies are built from LUTs and ALUs.  The longest register-to-register path of the generated design has **34 LUT levels
plus 37 carry hops** (`scripts/bitnet/lut_depth.py`, structural).

### 1.4 Proposals (local, arithmetic unchanged; none applied here, `LayerSeq.lean` is another job's file)

1. **Size every `Signal.memory` to what it holds** (`addrWidth` 11 / 7 / 10 instead of 16 for the activation memories): 1,377 -> 74 block RAM [synth, experiment 1.2], and with the K/V caches in the SDRAM about 32 [synth].  This is the largest single gain and needs only constants.
2. **RoPE tables into block RAM** instead of multiplexer chains: 2 x 5,120 x 14 bit = 143 Kbit = about 8 blocks [est], removes about 11 k LUT-equivalents (26 % of the logic) [est from 1.3].  Needs a registered read (one more cycle in the RoPE op, a cycle-count change, no arithmetic change) and a `memoryComboRead`-free ROM form.  With the K/V caches out, block RAM would be about 32 + 8 = 40 of 46 [est].
3. **Time-multiplex the wide datapaths**: 16 weight lanes x accumulator (`acc`, `pReg`, `odata`) are used for one op at a time; the 14 x 64 and 64 x 64 products need only their real operand widths (about 20 bit) -- a type-width fix, not a change of values; with the real widths 32 products fit the 48 MULT18X18 [est] if they are instantiated as DSP primitives (the pinned `synth_gowin` does not infer them).
4. **Pipeline**: 34 LUT levels have to be cut to about 12 for 100 MHz [est]; registers between the multiply and the round / shift stages do not change values, they add cycles.
5. Even after 1-3 the remaining logic is about 37.7 k - 11 k = 26 k LUT4 [est: the removed amount is the cone attribution, not a measurement] before any sharing, still above 20.7 k.  Whether the linear units are already shared across Q/K/V/O/up/down was not examined here; the next measurement should be a per-unit synthesis (each unit as its own module) to replace the cone attribution.
   If the sum cannot be brought under the device by 1-4, the remaining option is a narrower configuration (fewer lanes / time-multiplexed lanes), which changes throughput, not arithmetic.

## 2. Board top

Files: `fpga/tangNano20k/bitnet_top.v` (clock, reset, UART, pins), `bitnet_link.v` (host link), `bitnet.cst`, generated blocks from `Tests/BitNet/BoardVerilog.lean`
(`bitnetGenSmall` / `bitnetGenReal` = `genTop`, `bitnetUartRx` = `uartRxHWChk`, the receiver with the start-bit mid-point re-check, taken from PR #255 together with the checker; `bitnetUartTx`).
The Sparkle SLIP / CRC IP (`IP/Net/SLIP.lean`, `CRC32.lean`) was read but **not instantiated**: the frame layer (deframer, CRC-32 check, PROMPT parser, token loop, response builder with escaping and CRC) is hand-written Verilog in
`bitnet_link.v`, the style of the PQC wrapper, because the Sparkle deframer has no frame-error output and the framer's frame-end handshake did not match a response that is built while the tokens are generated.  The wire format is the one of `generate/pc_host.py`.

### 2.1 Reset and LOCK gating (design of PR #255, state per block)

```
press = ~rst                         raw pin 88, active low, IBUF -> one inverter -> PRESET pins only
p1,p2 : DFFP on clk_div, PRESET = press      press capture; ASYNC set, cleared by two clk_div edges
dcnt  : 20 bit, sync                 clk_div cycles since the key was last seen released (cleared while p2)
lock_s: 2 plain flip-flops (LOCK)    lcnt: 8 bit sync, consecutive cycles with synchronised LOCK
gate  = (dcnt == DBN) & (lcnt == LKN) & ~p2
r1,r2 : DFFP on clk_div, PRESET = press      r1 <= ~gate, r2 <= r1;  rst_core = r2   (ASYNC assert, SYNC deassert)
```

| block | reset input | async or sync | on a press with a clock | with the clock stopped |
|---|---|---|---|---|
| `p1,p2,r1,r2` | pin (PRESET) | async assert, sync release | at once | at once |
| `dcnt`, `lcnt`, `lock_s`, `rxsync` | none (cleared by `p2` / LOCK) | sync | at the next edge | not until the clock runs |
| UART RX / TX, frame link, SDRAM controller + sequencer (all Sparkle blocks and `bitnet_link`) | `rst_core` | **sync** (Sparkle registers: synchronous reset) | at the next edge after `rst_core` rises | not cleared; **TX holds its last level** |
| SDRAM pins / SDRAM chip | -- | -- | the controller restarts its power-up sequence (initWait 20,000 cycles); **the SDRAM chip is not reset** | -- |

`DBN` = 990,000 cycles (10 ms at 99 MHz, **[assumed]** bounce bound as in PR #255, not measured on this key), `LKN` = 255 (design choice).  Clock: rPLL 27 MHz x 11 / 3 = 99 MHz, VCO 792 MHz
(`PLL_IDIV 2, PLL_FBDIV 10, PLL_ODIV 8`; VCO limits of the device **not checked**); `genTop`'s SDRAM parameters assume 100 MHz; the clock is a parameter and **the sequencer does not reach it (section 5)**:
**a lower clock needs the `SdramParams` regenerated** (refresh interval 700 cycles = 7 us at 100 MHz is 23 us at 30 MHz > the 7.8 us assumed limit).

**Finding (reset policy):** a key press resets the SDRAM controller, not the chip; the chip is not refreshed from the press until the controller has finished the init sequence (>= 10 ms debounce + 20,000 cycles + the time the key is held).
The bench measures the interruption (21,038 cycles with the bench's debounce count) and requires it below an **assumed** 60 ms retention; on the board a press longer than the real retention loses the weight image.

### 2.2 Link (UART + SLIP + CRC, as `pc_host.py`)

115200 8N1 at BITDIV 859 (99 MHz).  `END type seq len16 payload crc32 END`, escapes DB DC / DB DD, CRC-32 over type..payload (the receiver checks the residue 0xDEBB20E3).  PROMPT (type 1): max_new, then ids; GENERATED (type 2) is built while the tokens
are produced (length 2 x max_new known up front, a 16-entry id buffer decouples the 14 k-cycle token from the UART); ERROR (type 7F) with the texts of the simulation driver.  Requests: ids < VOCAB, ids - 1 + max_new <= MAXPOS (16), max_new >= 1;
bytes that arrive while a request is served are dropped (the host waits for the response).  A new request restarts the sequencer position (`seqReset`).  No resend, no flow control.
The run-request domain is the one of `Tests/BitNet/GenDriver.lean` `Opts.check` (zero steps, steps / prompt beyond the KV positions, empty prompt, id outside the vocabulary, a prompt that leaves no generated token) -- see section 3.2.

**Model loader (added after the merge, section 3.1).** Frames of the same layer (all addresses and counts are 32-bit WORDS, the SDRAM has 2^21 of them, words are little-endian):

| type | name | payload | response |
|---|---|---|---|
| 0x10 | LOAD | addr(4), n words, n = 8, 16, 24 or 32, addr a multiple of 8, addr + n <= 2^21 | 0x11 LOADED: addr(4), n(4) |
| 0x12 | CHECK | addr(4), n(4); n a multiple of 8, n >= 8 (up to the whole SDRAM) | 0x13 CHECKSUM: addr(4), n(4), crc(4) |
| 0x14 | READBACK | addr(4), n(4); n = 8, 16, 24 or 32 | 0x15 DATA: addr(4), n words |

`crc` is the IEEE CRC-32 (`zlib.crc32`) of the 4 n bytes of the range, computed **by the FPGA from what the SDRAM controller reads back** (a 32-bit-per-cycle update of the same CRC the frame layer uses), so a word that did not reach the SDRAM, or reached it wrong, changes it.
**[changed in integration.md section 4.6: the buffer is 8 words in a flip-flop shift register, LOAD / READBACK frames are exactly 8 words, CHECK reads in bursts of 8 words; the text below describes the earlier 32-word version]** A LOAD frame is buffered (32 words in four byte lanes) and written **only after its frame CRC has been checked**; the response is sent after the controller has taken all beats and is done (`done` = no request, no beats on the pins).  Size / alignment violations answer
`bad loader frame (size or alignment)`, range violations `loader range outside the SDRAM` (error type 0x7F); a bad frame CRC answers `bad frame (length or CRC)` and writes nothing.  A loader frame is only served while no generation runs (the link serves one request at a time).
**Write path:** `bitnet/kv-sdram` (PR #259, the write FIFO) is not on this branch.  The controller already has a write port (`reqWrite`, `wValid`, `wData`: the data of beat 0 is consumed in the cycle the WRITE is decided, the following beats in the cycles in which its `wReady` output is high) which `genTop` tied off;
`genTopL` (`IP/BitNet/Seq/GenTop.lean`) adds a loader port: while `ldSel` is high the controller's request, write-data and stream-ready inputs come from the link instead of the weight binding (idle then); the read stream behaviour of the binding is unchanged (`genTop` = `genTopL` with the port tied off).
The link drives `wData` from its 32-word buffer indexed by the number of beats already taken.  **Merge note:** PR #259 changes the same controller instantiation in `GenTop.lean`; the conflict is mechanical (one more request source at the controller input), the loader port should become a third requester of that arbiter.

### 2.3 SDRAM pins  (rewritten after the merge; the earlier text said the names were "from memory")

**Source (offline, in the pinned toolchain):** the chip database of the pinned apycula 0.28 (`GW2A-18C.pickle`, the database the pinned nextpnr-himbaechel 0.9 uses for `GW2AR-LV18QN88C8/I7`) contains exactly the 55 port names of the embedded SDRAM
(`O_sdram_clk`, `O_sdram_cke`, `O_sdram_cs_n`, `O_sdram_cas_n`, `O_sdram_ras_n`, `O_sdram_wen_n`, `O_sdram_dqm[0..3]`, `O_sdram_addr[0..10]`, `O_sdram_ba[0..1]`, `IO_sdram_dq[0..31]`; `strings` of the decompressed file; the same list is
`SDRAM_PARAMS["GW2A-18C"]` in `chipdb_builder.py` of apycula 0.32, which is also in the nix store but is not the pinned one).  These names are the ones used in `bitnet_top.v`, so the top's port list matches the database (it was written from memory before).
The die-internal pads are not package pins, so there are **no pin numbers to give and no `IO_LOC` lines are needed**: the pinned nextpnr binds each named port to a fixed IOB site.  Experiment [pnr, small test design with all 55 ports, no constraint for them, clock and one input constrained]:
the sites below were produced, and are **identical for two placer seeds** (default and `--seed 12345`), so they come from the database, not from the placer:

| port | IOB sites (X, Y, A or B) |
|---|---|
| `IO_sdram_dq[0..15]` | X55Y8 A,B (0,1); X0Y10 B,A (2,3); X0Y8 B,A (4,5); X0Y7 B (6); X55Y43 B,A (7,8); X0Y7 A (9); X55Y17 B,A (10,11); X55Y16 B (12); X55Y15 B,A (13,14); X55Y16 A (15) |
| `IO_sdram_dq[16..31]` | X0Y17 B (16); X0Y19 A (17); X0Y29 A,B (18,19); X0Y2 B (20); X0Y34 A,B (21,22); X0Y38 A,B (23,24); X55Y2 A,B (25,26); X55Y3 B (27); X55Y4 A (28); X55Y5 A (29); X55Y4 B (30); X0Y2 A (31) |
| `O_sdram_addr[0..10]` | X0Y14 A,B (0,1); X0Y16 A (2); X0Y15 A (3); X0Y16 B (4); X0Y15 B (5); X55Y14 A (6); X55Y13 B (7); X55Y11 B (8); X55Y12 B (9); X55Y13 A (10) |
| `O_sdram_ba[0,1]` | X55Y11 A; X55Y12 A |
| `O_sdram_clk`, `cke`, `cs_n`, `cas_n`, `ras_n`, `wen_n` | X55Y10 B; X0Y12 A; X0Y13 B; X0Y13 A; X0Y12 B; X0Y11 B |
| `O_sdram_dqm[0..3]` | X55Y14 B; X0Y17 A; X55Y10 A; X0Y11 A |

How apycula got the sites: `find_sdram_pins.py` of the package traces them from the fuzzed routing (it is a derived result of that project, not a vendor table).  **Not verified on a board; the pad-to-SDRAM-die wiring inside the package is taken on trust.**
The whole-top and memory-path nextpnr runs therefore place the SDRAM ports at these sites (the earlier remark that their placement was "meaningless" is withdrawn); `bitnet.cst` / `bitnet_mem.cst` keep no lines for them on purpose (comment updated).

**What must still be confirmed before any bitstream goes to the board (no offline source in the repository or the pinned toolchain):**
1. The I/O standard and bank voltage of the SDRAM pads (apycula 0.32 lists `LVCMOS33` for them; the pinned 0.28 has no such field; the Gowin documentation was not available offline).
2. The SDRAM part: density / organisation (the 2^21 x 32 bit = 64 Mbit and the row 11 / bank 2 / column 8 split of the controller are **[assumed]**, from the port widths and `sdram.md`), CAS latency, tRCD / tRP / tRAS / tRC / tRFC / tWR / tMRD, refresh interval, power-up wait: all `SdramParams` values are **[assumed]**.
3. The phase of `O_sdram_clk` relative to the controller clock (`bitnet_top.v` drives it with the controller clock; the rPLL has phase-shifted outputs, none is used) and the capture of `IO_sdram_dq` (no timing constraint exists; the I/O boundary checker does not see the DQ path, section 4).
4. Whether `O_sdram_dqm` low means "write enabled" for this part, and that `cke`/`cs_n` tied high/low are right (as in `sdram.md`, from the controller design, not from a datasheet).
5. A clock the sequencer can actually reach (section 5): the SDRAM parameters were derived for 100 MHz.

## 3. Whole-top RTL test  [sim]

`scripts/bitnet/rtl_sim/{run_top.sh,tb_top.sv,sdram_model.v,make_vectors.py}`; `run_top.sh GEN OUT [short|full|controls]` (Icarus 12.0, zero-delay RTL).  Real: the generated sequencer + binding + SDRAM controller (small **synthetic** configuration, seed-7 data of `layer-seq-test`),
UART RX/TX, `bitnet_link`, the reset logic.  Stubs: the rPLL (`CLKOUT = CLKIN & run`, LOCK from the bench) and the SDRAM (`sdram_model.v`: a Verilog counterpart of `Model.lean` for ACT/READ/PRE/REF/MRS with the same **assumed** timings, not a vendor model; image `golden/layer_seq_sdram/image.txt`).
The PC side is the byte stream of `pc_host.py` (the vectors are built with its functions; the positive responses are its `make_frame`).  Bit period 16 cycles (`short`) / 860 cycles (`full`), debounce count 400 in the bench build (the board value is 990,000).

| section | result |
|---|---|
| S0 power-on: key released, LOCK low -> stays in reset; LOCK rises -> release 259 cycles later (LKN + 4) | pass |
| c00 prompt [5,17,33] max_new 6 -> GENERATED [38,58,59,16,59,35] = fxref tokens, response frame byte-equal to `pc_host.make_frame`; 145,364 cycles from the first request byte | pass |
| c01 same request again (sequencer restarted), c02/c03 sequence byte 0xC0 / 0xDB (END and ESC escaped in request and response), prefix lengths 3 and 1 | pass |
| c04..c16 errors: bad CRC, wrong type, odd length, max_new 0, id 64, 17 positions, 17 ids, length field too large, malformed escape, END END, garbage closed by END; each followed by a good request | pass (ERROR frames with the expected text and sequence byte) |
| SDRAM model after the 17 cases | ACT 2,743, PRE 2,744, REF 1,048, RD bursts 38,586, largest refresh gap 711 (limit 780), **0 violations** |
| R1 key pressed in the middle of a generation | `rst_core` high 1 ns after the press; link and controller restart; next request correct; refresh interrupted for 21,038 cycles (below the assumed retention); 0 violations |
| R2 LOCK lost | `rst_core` high within 8 cycles; a request sent meanwhile gets no response; release LKN + 4 after LOCK returns; next request correct |
| R3 key pressed with the clock stopped | `rst_core` high without a clock; release after the clock returns |
| R4 idle-line glitches (1 cycle, a quarter bit) | no frame started; next request correct |
| monitors | M1 every release has key high >= DBN and LOCK high >= LKN cycles; M2 `rst_core` high 1 ns after every press |

`short`: **68 checks, 0 errors, 1,229,326 cycles**.  `full` (board bit period, cases c00 and c03): **11 checks, 0 errors, 688,415 cycles**; c00 takes 154,800 cycles to send the request and the response is complete 378,358 cycles after its first byte (at 99 MHz about 3.8 ms; the serial line, 17 + 22 bytes, is about 3.4 ms of it).
Controls (`run_top.sh ... controls`, each must fail and does, baseline passes): all weight words of layer 0 / q and layer 0 / up inverted in the image (**one** flipped word was *not* detected: the bench compares the generated tokens, not every intermediate vector, which the Lean test does), a one-bit corrupted expected response, a model with tRCD 4 (the controller issues READ after tRCD 3: `VIOLATION tRCD` and FAIL).

The real configuration was **not** simulated through the board top (the RTL simulation of the 46 k-LUT design runs at about 8 k cycles/s; a real token is 850 k cycles; the per-token evidence of the real model is `generate.md` section 3, from the Lean JIT).
The Sparkle DRC reports `DRC001 combinational loop` for `genTop` and `bitnetMemPath` (through `Signal.loop` of the binding and the controller); yosys `check` reports 0 problems on the flattened netlists and the simulations run, so it is treated as a false positive of the Sparkle check, **not proven**.

### 3.1 Model loader over the UART  [sim]  (added after the merge)

`run_top.sh GEN OUT load`: the SDRAM model starts **without** the image (every word 0xA5A5A5A5, no `$readmemh`); the bench sends the 7,944-word synthetic image (`Tests/BitNet/golden/layer_seq_sdram/image.txt`) in 249 LOAD frames (248 x 32 words + one of 8 words) through the real UART RX, link, `genTopL`
and SDRAM controller into the model; then CHECK of the whole range, three READBACKs, then the prompt [5,17,33] with max_new 6.  The expected bytes are built with the functions of `pc_host.py` (`load_payload`, `words_crc` = `zlib.crc32` over the little-endian bytes, `make_frame`).
Bit period 8 cycles (`BD` 7; the receiver and transmitter are the generated ones).

| item | result |
|---|---|
| 249 LOAD frames, each answered by LOADED (address, count) | pass |
| CHECKSUM of words 0..7943 (7,944 words): length and CRC-32 equal the host's `zlib.crc32` of the image bytes; 11,886 cycles from the request's first byte to the end of the response | pass |
| READBACK words 0..31, 4000..4031, 7936..7943 equal the image | pass |
| generation from the image loaded over the UART: GENERATED [38,58,59,16,59,35] = the fxref tokens, response frame byte-equal to `pc_host.make_frame` | pass |
| SDRAM model | 993 WRITE bursts (= 7,944 / 8), 0 violations (timing of the new `tWR` / `writeTrunc` / `wrToRd` / `writeOverlap` checks of the model included), largest refresh gap 712 (limit 780) |
| totals | **515 checks, 0 errors, 3,464,922 cycles** (about 13 min of Icarus time) |

Loader controls (`run_top.sh GEN OUT controls`, 64 words loaded into the empty model through the same path; each must make the bench FAIL, the unmodified run must pass):
(a) the unmodified 64-word load passes (loader baseline: 2 LOADs, CHECKSUM, READBACK, a LOAD with a **wrong frame CRC and different data** answered with the frame error and then a CHECKSUM that is unchanged = nothing was written);
(b) **one data byte flipped before the frame CRC was computed** (a valid frame carrying wrong data, as a corrupted source image or host bug would produce): the FPGA's CHECKSUM differs from the host's and the READBACK differs -- detected;
(c) one LOAD frame never sent (the host believes it was loaded): CHECKSUM and READBACK differ -- detected.  A byte corrupted *on the wire* is already caught by the frame CRC (answered with `bad frame (length or CRC)`, nothing written).
`pc_host.py --selftest` runs the same host flow (`load_image`) against a software model of the board (bit-exact frame rules) with a corrupted word and with a frame acknowledged but not written: both are reported as `checksum mismatch`.

Short-suite loader cases (preloaded image, so every read can be compared; the LOAD rewrites words 0..31 with the same data): CHECKSUM of 64 words, READBACK of 32 words and of the last 8 words of the image, CHECKSUM with sequence byte 0xC0 (END escaped in the response), and the rejections
(7 words, address 4, 40 words, address 2^21 - 8 + 16 words, CHECK of 0 / 12 words, of 2^21 - 8 + 16 words and of 0xFFFFFFF8 words (32-bit wrap), READBACK of 40 words, CHECK with a 9-byte payload, LOAD with a bad frame CRC): all with the expected error text, each followed by a correct request.  The SDRAM model counts **4 WRITE bursts** in the whole short run = the one accepted 32-word LOAD; every rejected frame (size, alignment, range, bad CRC with different data) wrote nothing.

### 3.2 Run-request domain (item 4)  [sim]

`Tests/BitNet/GenDriver.lean` `Opts.check` (steps 1..KV positions, non-empty prompt of at most the KV positions, ids inside the vocabulary, the prompt leaves a generated token) against `bitnet_link.v`: a PROMPT frame carries `max_new` and the ids, so steps = ids - 1 + max_new; zero steps and "prompt leaves no generated token" cannot be expressed
(max_new >= 1 is required, 0 is rejected: case c08), steps beyond the KV positions are rejected (c10, c11), an empty prompt is rejected (`len < 4`), prompt longer than the KV positions (c11, id buffer), ids outside the vocabulary (c09).  One gap was **examined, not found**: the comparison `ids - 1 + max_new > MAXPOS` is evaluated in 32 bits
(the parameter MAXPOS makes the context 32-bit), so `max_new` = 65535 / 65534 with 3 ids does not wrap; new cases c17 / c18 (and c19 empty prompt, c20 a good request afterwards) pin this.  No change to `bitnet_link.v` was needed for item 4; `pc_host.py` is unchanged for it.

## 4. I/O boundary checks on the synthesised netlist  [struct]

Netlist checked: wrapper `bitnet_top.v` sha256 `605ba330...7b66`, `bitnet_link.v` `7327eb01...6587`, yosys JSON `f7384823...c61e` (generated Verilog of the small configuration, Lean build of this branch).  `scripts/fpga/io_boundary.py` (PR #255, unchanged) with `fpga/tangNano20k/io/bitnet_top.spec.json` on `synth_gowin -nowidelut -top bitnet_top -json` of the full top (small configuration):

| rule | result |
|---|---|
| C1 `uart_rx_line`: IBUF -> DFFS -> DFFS on `clk_div` | PASS |
| C2 `uart_tx`: DFFSE.Q -> OBUF | PASS |
| C5 whole design: every flip-flop on `clk_div`, every input pin / LOCK behind two flip-flops or the async reset pin only into PRESET | PASS (after one fix: the first netlist **failed** C5 because `lock` also drove an LED pin directly; the LED now shows the synchronised LOCK) |
| C6 async-assert reset: `rst` -> IBUF -> inverter -> PRESET of 4 flip-flops, 2-stage capture, 2-stage release, gate = counters at target and capture clear | PASS (needed `(* keep *)` on `rst_core`: without it flattening renames the net and the checker reports `net 'rst_core' not found`) |

`fpga/tangNano20k/controls/run_bitnet_controls.sh GEN OUT`: the above on the full netlist, then 9 negative controls on a stand-in for the sequencer (`scripts/bitnet/gen_stub.v`, same ports; the controls only change the wrapper):
synchronous press, no LOCK count, no debounce count, no capture term, one release stage, raw button as reset, LOCK read directly, LOCK also on an LED pin, one RX stage: **all fail the listed rule, "bitnet controls: ALL PASS"**.  `test_io_boundary.py`: ALL PASS (its own 65 fixtures).

**What the checker does not see (tool-under-test findings):** (a) `IO_sdram_dq` is an `inout` port (`IOBUF`); C5 iterates over `input` ports only, so the 32 DQ capture paths are **not examined at all** -- the SDRAM data input is source-synchronous
and has no synchroniser by design, so its check is a timing constraint, which does not exist yet; (b) the SDRAM command / address outputs are not covered by C2 (only the listed pins); in this netlist they are combinational functions of controller registers,
not registered in I/O cells.  Recovery / removal of the asynchronous-preset pins is not checked (as in PR #255); here `rst_core` drives only synchronous resets and the four preset flops, so the problem of PR #255 (thousands of async-clear pins) does not arise.

**After the merge, on the loader netlist** (`genTopL` small + the loader link + wrapper, final tree): C1, C2, C5, C6 PASS, netlist sha256 `9f3118bf18776a3368f988ff56aa852e0ae89af7bfd4a066503755369782ea68`, wrapper `11cb4e13...4e44`, link `05e3c29c...4236`; negative controls: **not re-run on this tree before the report** -- the stand-in sequencer `scripts/bitnet/gen_stub.v` lacked the loader ports (fixed afterwards) and the re-run was blocked by the host's store garbage collection (the pinned yosys path was removed and could not be re-fetched in time); the 9 controls passed on the merged state without the loader (section 0), and the loader changes only add the `ld_*` wiring to the wrapper, not its reset / UART / LOCK logic.  **To be re-run: `fpga/tangNano20k/controls/run_bitnet_controls.sh`.**
The loader adds no input pin and no clock: the checker's findings (a), (b) above are unchanged; the loader does not touch the reset or LOCK paths.

## 5. Place and route / Fmax

* Whole top: does not fit (section 1), no routed result, **no Fmax**.
* Memory path alone (`bitnet_mem_top.v`: binding + SDRAM controller + stream reader of `bitnetMemPath`, a request generator instead of the sequencer, same PLL/reset, `--freq 99`) [pnr]: LUT4 457 (2 %), ALU 358, DFF 413, BSRAM 0, 16 RAM16SDP4;
  **Max frequency 231.96 MHz post-route (PASS at 99 MHz)** (setup paths only; I/O and the SDRAM data pins unconstrained; one run, default seed).  So the SDRAM controller is not the limit.
* Sequencer [est]: longest path 34 LUT levels + 37 carry hops [struct].  The memory-path run gives 0.6-0.7 ns per LUT level (6 levels, 4.3 ns period) in a nearly empty device; applied to 34 levels plus carries this gives about 25-40 MHz,
  an **optimistic** figure (the design is 2.3 x the device).  The 100 MHz of `sdram.md` / `feasibility.md` would need about 12 levels.  At 30 MHz a token (850 k cycles) takes 28 ms, at 100 MHz 8.5 ms [est].

## 6. Not done

* The design does not fit; no P&R of the whole top, no timing of it, no bitstream.
* K/V cache through the SDRAM (PR #259, `bitnet/kv-sdram`; its write FIFO / arbiter is not on this branch, the loader port of `genTopL` is a minimal stand-in and will need to become a requester of that arbiter), sizing of the memories, RoPE into block RAM, DSP use: proposals only.
* The loader buffer is 32 words in flip-flops (about 3.7 k LUT4, section 0); a smaller or RAM-mapped buffer is a proposal, not done.
* SDRAM: I/O standard / bank voltage, clock phase and I/O timing, the part's timing (all `SdramParams` are assumed): unconfirmed, list in 2.3.  No timing constraint exists.
* The loader was simulated with the small synthetic image (7,944 words) and the zero-delay Icarus model with assumed SDRAM timing; the real model's image (megabytes; at 115200 baud about 11.5 KB/s [est]) was not loaded; no board, no serial hardware: `pc_host.py --load` over `--port` was only exercised against its software model of the board.
* No resend / flow control on the link; a LOAD is acknowledged only after the controller has taken it, the host must wait for the answer of each frame.
* Real configuration through the board top in RTL; Verilator; board.
* Per-unit synthesis (the contributor table is a cone attribution).
* **Board writes need the user's confirmation of the target and the programming action first.**

Update: the fit work of branch `bitnet/fit` (memories sized, RoPE rows from the SDRAM, exact-width multipliers, DSP mapping flow, block-RAM packing) is in `fit.md`: the sequencer + binding + SDRAM controller places and routes (LUT4 49 %, 44 / 46 BSRAM, 44 MULT18X18, 50.8 MHz [pnr]).  The numbers above are those of `bitnet/top`.
