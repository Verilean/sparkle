# BitNet fit: from 224 % of the device to a placed and routed design

Branch `bitnet/fit` (= `bitnet/kv-sdram` merged with `bitnet/top`).  Goal: the generated sequencer + weight binding + SDRAM controller fits the GW2AR-18 (20,736 LUT4, 15,552 FF, 46 BSRAM, 48 MULT18X18)
without changing any arithmetic: every test that compares with fxref stays bit-exact.

Labels: **[synth]** = pinned yosys 0.55 (`synth_gowin -nowidelut`) on the generated Verilog, no placement; **[pnr]** = pinned nextpnr-himbaechel 0.9; **[sim]** = simulation / test result;
**[struct]** = structural reading of a netlist; **[est]** = arithmetic estimate.  "LUT4" = LUT1..LUT4 cells of the yosys report, "ALU" = carry cells (each occupies a LUT slot; nextpnr prints both).
Design measured: `bitnetGenRealKv` (real configuration D 320, FFN 1280, 8 layers, vocabulary 4096, 256 positions, KV cache in the SDRAM, `Tests/BitNet/BoardVerilog.lean`).

## 1. Result

| stage (commit) | LUT4 | ALU | FF | BSRAM | RAM16SDP4 | MULT18X18 | what changed |
|---|---|---|---|---|---|---|---|
| as generated, `genTop` (board-top.md, small configuration) [synth] | 46,460 | 4,276 | 3,117 | 1,377 | 16 | 0 | every sequencer memory 2^16 deep, RoPE tables as mux chains, 64-bit multipliers |
| steps 1 + 2 (`7c3f8c42`) [synth] | 27,550 | 4,350 | 3,341 | 47 | 180 | 0 | memories sized to need (step 1, `83f44ba1`); RoPE cos/sin of the current position loaded once per token from the SDRAM row into two 16-word RAMs (step 2) |
| + exact-width multipliers, no DSP mapping (`5bf1bc72`) [synth] | 27,432 | 4,519 | 3,341 | 47 | 180 | 0 | `mulSU` / `mulSS`; yosys had already trimmed most constant-zero operand bits, so the gain is small (see 2.3) |
| + DSP mapping flow [synth] | 9,538 | 4,745 | 3,341 | 47 | 180 | 47 | `scripts/bitnet/synth_fit.sh` |
| + K/V head buffers split in two memories, score multiplier 32 x 18 (`cc577fe7`) [synth] | 9,638 | 4,725 | 3,346 | 41 | 180 | 47 | |
| + activation banks as 8 memories of two lanes (`58d50c92`; numbers of the final commit `6b8e1006`) [synth] | 9,835 | 4,766 | 3,384 | 33 | 180 | 44 | |
| same, `-nolutram` (needed for place and route, 2.5) [synth] | 10,657 | 4,760 | 4,733 | 44 | 0 | 44 | |
| same without the DSP flow, for reference [synth] | 27,525 | 4,532 | 3,384 | 33 | 180 | 0 | |

Placed and routed [pnr] (`scripts/bitnet/pnr_fit.sh`, wrapper `scripts/bitnet/fit_top.v`: 4 pins, inputs from a shift register, the output bits that `bitnet_top.v` uses XOR-reduced into one pin; design of `58d50c92`, `-nolutram`, DSP flow):
LUT4 10,213 / 20,736 (49 %), ALU 5,304 / 15,552 (34 %), DFF 4,656 / 15,552 (29 %), BSRAM 44 / 46 (95 %), RAM16SDP4 0, all 44 MULT18X18 placed.
LUT4 + ALU = 15,517 of 20,736 LUT slots = **75 %** [pnr].
**Fmax: 56.8 MHz after placement, 50.8 MHz after routing at a 99 MHz target (FAIL at 99 MHz)** [pnr, estimate: no timing constraints beyond the single clock, no I/O timing, default seed].

Against the goal: LUT4 <= ~85 %: met (49 % LUT4 only, 75 % with the carry cells).  BSRAM <= 46: met with a margin of 2 blocks (44).  DSP within the device: 44 of 48.  **Timing at 99 MHz: not met** (section 4).

## 2. What was done

### 2.1 Step 1: memories sized to need (`83f44ba1`)
Every `Signal.memory` of the sequencer gets the address width of the data it holds (configuration-derived: `awD`, `awDF`, `awBank`, `awKV`, ...).  1,377 -> 74 BSRAM in the experiment of board-top.md 1.2 [synth, experiment];
the committed step alone was **not** re-synthesised separately (its numbers are included in the "steps 1 + 2" row).

### 2.2 Step 2: RoPE tables (`7c3f8c42`)
The two 5,120-entry tables (143 Kbit, ~11 k LUT-equivalents as mux chains: `unit_rope` alone is 13,724 LUT4 [synth, unit]) are not in the device at all.  The placement table already holds the RoPE rows
(`Placement.Table.rope_addr`, one row of 20 words per position); a new op `kROPELD` (`cfg.ropeExt`) reads the row of the current position once per token (20 words) into a cos RAM and a sin RAM (16 x 32 bit).
`ropeCore` (the rotation) is shared with the old ROM unit.  Cost: one op of 20 words per token (cycle counts of the small configuration: 13,449 for token 0, unchanged order of magnitude; layer-seq-test checks every intermediate vector against fxref).
Real configuration: the RoPE rows are part of the SDRAM image (`memmap`).

### 2.3 Step 3: operand widths and DSP use
* `mulSU` / `mulSS` (`IP/BitNet/SignalHelpers.lean`): exact signed x unsigned / signed x signed products at n+m bits (unsigned product of the zero-extended operands minus the sign corrections).  Used in the tiled and head linear engines (20 x 20, 40 x 16, 32 x 16), RMS (x^2: 19 x 19 instead of 64 x 64),
  the interpolation of recip / rsqrt / exp (14 x W instead of 64 x 64: `low` is a W-bit value), the attention score (32 x 18 instead of 64 x 64: `g < 2^18` because both scales are < 2^15 and `CS < 2^18`).
  The 64-bit rounding add, shift and clamp stay 64 bit: the C simulation backend (`signedCastType`) sign-extends an arithmetic shift only for the widths 8 / 16 / 32 / 64 (found when a 58-bit version failed 139 of 256 rows; hardware semantics were not the problem).
* **The pinned `synth_gowin` (yosys 0.55) infers no DSP** (no `-dsp` option; the 48 MULT18X18 are idle).  `scripts/bitnet/synth_fit.sh MODE=dsp` runs `synth_gowin -run begin:coarse`, then `techmap -map +/mul2dsp.v` (18 x 18, operands >= 8 bit), `techmap scripts/bitnet/gowin_dsp_map.v`
  (`$__MUL18X18` -> `MULT18X18`, combinational: AREG = BREG = OUT_REG = 0), `chtype -set $mul t:$__soft_mul` (the leftovers go back to soft logic), then `synth_gowin -run coarse:`.  Sparkle has no way to instantiate a primitive, so this is a synthesis-flow step, not a Verilog change.
* Effect [synth]: 27.4 k -> 9.5 k LUT4.  Per unit (`Tests/BitNet/UnitVerilog.lean`, each unit its own module, free inputs): tiled linear 3,911 -> 1,325 LUT4 (4 MULT18X18), head linear 2,973 -> 1,620 (2).
  Unit sizes without DSP: rms 5,038, softmax 4,264, ropecore 2,764, rsqrt 1,915, recip 1,038, exp 673, relu 673 (rope unit with internal ROM 13,724).

**Equivalence of the mapping** [sim]: `scripts/bitnet/dsp_equiv.sh` simulates the generated RTL and the mapped gate netlist (cells of yosys + the behavioural `scripts/bitnet/mult18x18_sim.v`) with the same random inputs, every output bit every cycle.
PASS (6,000 cycles each) for the units tiled16, head16, rms, softmax, ropecore, recip, rsqrt, exp, relu, and for `mul_probe.v` (the multiplier shapes of the datapath, 20,000 cycles).
**Negative control**: with `ASIGN` forced to 0 in the wrapper the probe FAILS (13,569 mismatches).  The unit tests alone are weak (random inputs rarely start a run of the engines); the probe is the real control.  The whole netlist was not simulated.

### 2.4 Block RAM (step 1 follow-up)
* K / V head buffers: 2,560 words of 32 bit were declared as 4,096 deep = 8 blocks each; `splitMem32` (`LayerSeq.lean`) makes them two memories (2,048 + 512 words) = 5 blocks each: -6 BSRAM.
* The 16 per-lane activation banks (18 bit x 128, one block each, 2 Kbit used per block) are 8 memories of two lanes (36 bit): the even element is held for one write and stored with its odd neighbour (vectors are written in index order): -8 BSRAM.
* Backend fix (`Sparkle/IR/Optimize.lean`): the read-data wire of a memory nothing reads lost its declaration while the memory stayed (the dead head buffers of the internal-KV build): iverilog rejected the whole-top test; yosys accepted it as an implicit 1-bit wire.  The declaration is kept.

### 2.5 LUT RAM and the placer
With LUT RAM (RAM16SDP4, 180 cells: the K/V staging buffers 128, the score / cos / sin RAMs) **nextpnr fails to legalise the RAM16SDP4 cells** ("Unable to find legal placement", two seeds, LUT4 48 %, ALU 34 %): the cells are legalised after the LUTs and no free CLS is left.
`-nolutram` (`SYNTH_OPTS=-nolutram`) maps all memories to block RAM or flip-flops: BSRAM 44, FF 4.7 k, and the design places and routes.  The 44 / 46 block RAMs are therefore the figure to watch; the staging buffers (8 x 1 Kbit) are the next candidate to shrink.

## 3. Tests [sim]
layer-seq-test, bitnet-kv-test, bitnet-generate-test, bitnet-nonlinear-test, tiled-linear-test, bitnet-memmap-test (BSRAM 42/46 of its own placement), bitnet-sdram-write-test, sdram-test: ALL PASS after the final commit (see the report for the exact commit).
Whole-top RTL test (`scripts/bitnet/rtl_sim/run_top.sh GEN OUT short`, Icarus, small synthetic configuration, generated Verilog of `804fae81`): **68 checks, 0 errors, ALL PASS** (1,233,009 cycles, SDRAM model: 0 violations); `controls`: the baseline passes (22 response bytes after 145,879 cycles), inverted weight words / corrupted response / tRCD 4 are each detected.
The bench needed two fixes first: it loaded only 8,192 words of the 8,584-word image (the RoPE rows at its end were X: the sequencer answered with an error frame), and `bitnet_top.v` still connected the 364-bit output layout of before the KV-port merge.  I/O boundary checks (`fpga/tangNano20k/controls/run_bitnet_controls.sh`): C1, C2, C5, C6 PASS on the full netlist, 9 negative controls fail as required.

## 4. Timing  [struct, pnr]
* LUT levels (`scripts/bitnet/lut_depth.py`, structural): longest register-to-register path **34 -> 25** (generated realkv) / 22 (fit wrapper).  The deepest endpoints are `low1` / `idx1` of the recip / rsqrt interpolation (leading-one search, shift, table lookup, subtract).
* nextpnr critical path (50.8 MHz after routing): the same unit: `idx1` -> table mux (`lutList`) -> `dT = t0 - t1` -> carry chain -> the interpolation multiplier input.
* **Step 5 (pipelining) was not done.**  The nonlinear units have a fixed latency (2 register stages) that the sequencer's wait counters and the golden cycle traces depend on; a register between the table and the multiplier changes that latency in recip / rsqrt / exp and with it the op schedule.
  It is a contained change (one more stage in `normInterp` / `expUnit`, one more wait cycle per call) but it is not free of risk and was left for a decision.  The DSP multipliers are used combinationally (no input / output registers): enabling `AREG / BREG / OUT_REG` is the other lever.
* The SDRAM parameters of `genTop` assume a 100 MHz controller clock (sdram.md); at ~50 MHz the controller would have to be re-parameterised (`clk_div` of the top).  No timing constraint of the SDRAM pins exists.

## 5. What is NOT done
* Step 5 pipelining (above); Fmax 50.8 MHz instead of 99 MHz.
* The board top (`bitnet_top.v`) still instantiates the internal-KV top (`bitnetGenReal`, 16 positions) or `bitnetGenSmall`; switching it to `bitnetGenRealKv` (256 positions, KV through the SDRAM) was not done.  Only its output layout was updated to the 457-bit `genTop` (binding status flags at 362..363).  A place-and-route of the full board top was not run (only `fit_top.v`).
* Real-configuration whole-top RTL simulation (850 k cycles per token).
* The DSP-mapped netlist as a whole was not simulated (units and the multiplier probe were); the step-1-only synthesis numbers were not re-measured.
* A narrower configuration was not needed for fit and is not proposed.
