# Tiled ternary linear engine (Sparkle, simulation only)

Issue sparkle-bitnet-tiled-linear, on top of the fixed-point reference (`fixedpoint.md`, `fixedpoint/fxref.py`).
Code: `IP/BitNet/BitLinear/TiledLinear.lean` (engine), `Tests/BitNet/TiledLinearTest.lean` (JIT test, exe
`tiled-linear-test`, registered in `.github/workflows/ip-tests.yml` group `bitnet`), golden generator
`tiledlinear/gen_golden.py`, golden vectors `Tests/BitNet/golden/tiled_linear/` (71 KB). Tags: **(measured)** = JIT simulation run.

## Interface

`tiledLinear L start wValid wData actData aIn mIn kIn nM1 kwM1 totalW hiB` (`L` lanes, `L | 16`, the only elaboration-time parameter).

| port | dir | width | meaning |
|---|---|---|---|
| start | in | 1 | pulse while idle starts one layer |
| wValid / wData | in | 1 / 32 | weight word stream; word is taken in a cycle where `wValid && wReady` |
| wReady | out | 1 | function of registers only (ready/valid, no combinational path from wValid) |
| actAddr / actData | out / in | 16 / 8L | activation buffer read port, BSRAM style: `actData` in cycle t+1 = `buf[actAddr of cycle t]`; chunk c = `x[cL .. cL+L-1]`, lane i in bits `[8i+7:8i]` |
| aIn, mIn, kIn | in | 20, 16, 6 | per-layer constants of `fxref.FX.blin`: `a` = absmax of the layer input, mantissa `M`, shift `k` (held during the run) |
| nM1, kwM1, totalW, hiB | in | 16, 16, 24, 32 | N-1, K/16-1, N*K/16 (words of the stream), positive saturation bound `2^(outW-1)-1` (lower bound `-hiB-1`) |
| outValid / outData / outRow | out | 1 / 32 / 16 | one result per row, in row order; `outData` = clamped value sign-extended to 32 bits |
| busy, cycles | out | 1, 32 | busy flag, busy-cycle counter (start to last output) |

**Supported domain** (the engine equals `FX.blin` on this domain, not generically): K in {320, 1280}; L in {16, 8, 4, 1}; N in 1..65536 with
`totalW = N*K/16` exactly; activations int8 in [-128, 127] (fxref quantises to [-127, 127], -128 is still covered); `a` < 2^20; `M` < 2^16;
shift `k` in 1..62; `outW` in 2..32; all per-layer inputs constant during a run. The test validates every configuration against this
domain before converting to `BitVec` and checks that out-of-domain configurations (e.g. K=8192) are rejected.
Why 20 bits: |acc| <= 1280 x 128 = 163,840 < 2^18 (negative endpoint 1280 x (-128) = -163,840 >= -2^18), so 19 signed bits suffice
(range -262,144..262,143) and the 20-bit accumulator has one bit of margin; |P| < 2^38 fits the 40-bit register; |P*M| + half < 2^62 fits 64 bits.

Arithmetic (`FX.blin` on that domain): `acc = sum_k w[n,k]*xq[k]` (20-bit signed), `P = acc*a` (40 bit),
`out = clamp_outW(rshr(P*M, k))`, `rshr(x,k) = (x + 2^(k-1)) >>s k` (round half up, 64-bit product). The clamp width is
the layer's register width from `rec_cfg` (q/k/v 15, up 17, o/down 19 bits).

## Weight packing (this engine's 2-bit format)

`model_packed.bin` stores weights base-3, 5 per byte (1.6 bit/weight); that format is not used by the engine. The 2-bit stream is
derived from the same ternary values (`fixedpoint/fref.parse` -> `states in {-1,0,1}`, shape (N out, K in)) by `gen_golden.py:pack`:

* row-major, one row = one output n, `K/16` words per row, row n starts at word `n*K/16`;
* word j of row n holds `k = 16j .. 16j+15`; weight `k = 16j+i` sits in bits `[2i+1 : 2i]` of the little-endian 32-bit word;
* code `10` = +1, `01` = 0, `00` = -1 (same codes as `IP/BitNet/Types.lean`; `11` is treated as 0).

## Datapath and timing

Stage 1: word register -> `actAddr = wordInRow*(16/L) + sub`, slice of 2L weight bits (a word is consumed over 16/L cycles);
stage 2: L lanes (code -> +x / -x / 0) -> adder tree -> accumulate (act data arrives one cycle after the address); stage 3: `P = acc*a`;
stage 4: scale multiply + shift + saturation, registered. A new word is accepted in the cycle in which the previous one issues its last
chunk, so with `L=16` the engine consumes one word per cycle with no bubble, also across row boundaries. Fixed overhead per layer start = 5 cycles
(word register, stage 2, stage 3, stage 4, output register) **(measured)**.

## Results (JIT, `#sim`; all output bits compared with fxref) (measured)

Two golden sets, both produced by `gen_golden.py` through the same fxref forward (recommended setting, 3 tokens, the last token's
block-0 BitLinear inputs captured):
- **Committed (CI)**: `gen_golden.py INPUT_DIR OUT synth`. Every ternary tensor is replaced by a seeded random ternary matrix with the
  same shape and zero fraction, so the repository holds **no model weights**; the pinned model's per-tensor scales and norms still set
  the scale/shift values. CI result: all rows bit-exact, 0 mismatches.
- **Real weights (local evidence, not committed)**: the model's own block-0 weights; full q/up/down run locally with 0 mismatches (table).

| layer | shape | rows run | words | cycles | overhead | lane utilisation | mismatches |
|---|---|---|---|---|---|---|---|
| q | K=320 -> N=320 | 320 (full) | 6,400 | 6,405 | 5 | 0.999 | 0 |
| up | K=320 -> N=1280 | 1280 (full, local run) / 256 (committed) | 25,600 / 5,120 | 25,605 / 5,125 | 5 | 1.000 / 0.999 | 0 |
| down | K=1280 -> N=320 | 320 (full, local run) / 64 (committed) | 25,600 / 5,120 | 25,605 / 5,125 | 5 | 1.000 / 0.999 | 0 |

Golden size: the full files are 240 KB (limit 200 KB), so the committed golden is the full q layer plus the first 256 rows of up and the
first 64 rows of down; the full up/down runs above were done with files regenerated by `gen_golden.py ... full` and passed with 0 mismatches
(`tiled-linear-test DIR` runs any directory in this format). Lane utilisation = N*K/L / cycles.

Other lane counts (first 24 rows of q): L=16 485 cycles, L=8 965, L=4 1,925, L=1 7,685 (ideal 480/960/1,920/7,680; overhead 5), 0 mismatches.
Saturation: with `outW = 10`, 174 of 320 q outputs clamp on the real weights and 80 of 320 on the committed synthetic golden; both match an
independent Lean integer model (which itself equals the fxref golden).

**Bandwidth-bound case** (q, L=16; memory model offers a word only in some cycles, engine back-pressures through `wReady`; no word is lost):

| memory | cycles | cycles/word | lane utilisation | mismatches |
|---|---|---|---|---|
| 1 word/cycle | 6,405 | 1.001 | 0.999 | 0 |
| 1 word / 2 cycles | 12,805 | 2.001 | 0.500 | 0 |
| 1 word / 4 cycles | 25,603 | 4.000 | 0.250 | 0 |
| 1 word / 8 cycles | 51,203 | 8.000 | 0.125 | 0 |
| 50 % pseudo-random waits | 12,812 | 2.002 | 0.500 | 0 |

So the engine is limited by the weight stream only: cycles ~ words x (cycles per word) + 5 for L=16 (approximate and phase-dependent: the 4- and 8-cycle results differ from the formula by a few cycles).

**Comparison with `feasibility.md`**: body = 9,830,400 terms/token = 614,400 words (4 x 6,400 + 25,600 + 25,600 = 76,800 words per block x 8).
At one word per cycle and L=16 this is 614,400 cycles + 48 layer starts x 5 = 614,640 cycles = 6.146 ms at 100 MHz, i.e. the 6.144 ms lane-bound
figure of the feasibility estimate plus 0.002 ms of start overhead (projection from the measured per-layer overhead; not a run of all 48 layers,
no layer sequencing, no head, no nonlinear units). A 1 word/2-cycle memory gives about 1.23 M cycles, 1 word/4 cycles about 2.46 M.

## Negative controls (measured)

* weight stream shifted by one word (`words[i+1]`, last = 0): 320/320 rows mismatch -> detected;
* wrong shift amount (`k+1`): 320/320 rows mismatch -> detected.
(The test fails if either control does not produce a mismatch.)

## Synthesis check

`#synthesizeVerilog eng16` (L=16 instance) in the test file generates Verilog; `#sim` also compiles the engine through the same IR path. The DRC
note "output driven by combinational logic" is expected (outputs are decoded from registers). Resource/timing numbers were not measured; the 64-bit
`P*M` product, the 20-bit accumulator and the L-lane adder tree are written for clarity, not timing.

## Not covered

SDRAM controller and real memory latency (the memory model is a ready/valid word stream with configurable waits), sequencing of the 48 layers and
the activation buffer fill, input quantiser (`xq`, `a` are inputs), RMSNorm / RoPE / softmax / squared-ReLU / residual units, the 4096-row head (K=320, same engine shape),
layers other than block 0 (same shapes, other weights), L > 16 (would need two words per cycle), timing closure, board.
