# Narrow Keccak-f[1600]: slice-parallel, 16 slices per cycle (unapproved candidate)

Status: **candidate, not approved.** `keccakF1600HW` (IP/Crypto/Keccak256HW.lean, one round per cycle)
stays the baseline and the reference. This core is a separate module with its own tests; nothing here
changes the baseline. Context: notes/pqc/fit-report.md (the baseline core alone did not finish routing
within the recorded limits). Sign/keygen times below are **model estimates** from contract.md section 4
permutation counts, not measurements.

## 1. Choice and reason

Slice-parallel, **16 slices per cycle** (4 windows of 16 slices per round). Reason: the combinational
logic is proportional to the window width (the baseline is 64 slices); 16 is a quarter of it, 32 would be
half. The baseline's problem is routing, so the smaller logic is preferred over fewer cycles. Cost: 4 cycles
per round instead of 1. 32 slices (2 cycles per round) is the same structure with `W = 32` and was not built.

A naive slice-parallel core keeps the state in fixed registers and reads "the slices of window p". Rho moves
bit z of lane (x,y) to z + r(x,y), with a different r per lane, so the window of source slices is different for
every lane and for every p: a 4:1 (or 64:1 per bit) selection per lane bit, which is the wide mux we want to
avoid. This design avoids it with **rotating rings**, so every tap is a constant wire (section 3).

## 2. Definitions

- State: 25 lanes `A[x + 5y]`, 64 bits; bit z of a lane is slice z. Slice z = the 25 bits `A[x,y,z]`.
- Window p (p = 0..3): output slices z in [16p, 16p+16). One cycle computes the 16 output slices of all 25
  lanes of one round.
- Chi and pi are slice-local. Theta needs `C[x][z]` (parity of column x at slice z) and `C[x][z-1]`. Rho
  needs source slice z - r. So the only cross-slice data are theta's z-1 and rho's z - r.

## 3. Datapath (no 1600-bit mux)

Registers:

| reg | per | width | total | role |
|---|---|---|---|---|
| X_s | lane s (25) | 64 | 1600 | old state, the output lanes; rotates right by 16 every pass cycle |
| N_k | lane k (25) | 48 | 1200 | new state shift-in: 3 chunks collected, the 4th is the combinational output |
| Cr_x | column x (5) | 64 | 320 | theta parities C of the old state; rotates like X |
| CN_x | column x (5) | 48 | 240 | parities of the new state, collected like N |
| control | | | 12 | busy, prep, done, p (2), round (5), plus the 0..24 output counter derived |

About **3,372 flip-flops** (baseline: 1,600 lane + 6 control; fit-report measured 1,671 FF with wrapper).

How each step is handled:

- **Ring rotation, constant taps.** In pass cycle p, X_s holds the old lane rotated so that bit t = old slice
  16p + t. So the window of the *old* lane is always bits 0..15 of the same register. Rotating right by 16 each
  cycle is a fixed wiring permutation (no mux; the register input mux below only chooses rotate / load /
  new data).
- **Rho.** Output slice z of lane s needs old slice z - r_s. With the rotation above that is bit t - r_s of
  X_s, i.e. `rotL(X_s, r_s)[15:0]`: a constant 16-bit tap per lane. This is rho as wiring.
- **Theta column parity.** Cr_x is a ring of the old parities, rotated the same way. For lane s (column x):
  `D[x][s'] = C[x-1][s'] xor C[x+1][s'-1]` at the rho-shifted source slice s' = z - r_s, so the two taps are
  `rotL(Cr_{x-1}, r_s)[15:0]` and `rotL(Cr_{x+1}, r_s + 1)[15:0]`. Again constant wires; 3-input xor per bit
  with the lane window.
- **Pi.** Slice-local, a fixed relabelling of which source lane feeds which chi input (same table as the
  baseline).
- **Chi, iota.** Chi on 16 slices x 25 lanes (rows of 5 lanes at the same slice). Iota xors a 16-bit chunk of
  the round constant (chunk p of `keccakRcHW round`) into lane 0.
- **Collecting the new state.** New lane k chunk p is shifted into N_k (top of a 48-bit register, shifted down
  16 per cycle). In cycle 3 the new state is `{chunk3, N_k}`; it is written into X_k at the end of that cycle.
  So the old state is never overwritten while it is still needed, and no copy cycle is needed.
- **Next round's parities.** The new parities for the window are the xor over y of the 5 new lanes of
  column x (same slice). They are collected in CN_x the same way and written to Cr_x in cycle 3. So the
  parities of the next round are ready at its cycle 0: no bubble between rounds.
- **Prep pass** (once per call). The loaded state has no parities yet. Four cycles rotate X without changing it
  and compute the parities from the window of X (no rho), collecting them in CN, written to Cr at the end.

Selection logic (all narrow): X_s input = load `in` / last-cycle `{chunk3,N}` / rotate / hold (a 4-way select
with common control signals, per bit); Cr_x = last / rotate; N, CN free-running shift (no select); parity
source = prep or chi (80 bits, 2:1); round-constant chunk = 4:1 of 16 bits; window counter and round counter.
No variable-index read mux: no lane or bit position is chosen by a run-time index, and every
rho/theta tap is a constant wire. What remains are fixed-position selects, driven by shared control
signals (the window counter and the phase), never by data:

- per lane: each of the 25 64-bit lanes (1,600 state bits) has the 4-way load / new / rotate / hold select on
  every bit;
- parity bank: the parity ring holds 5 columns of 16 bits (Cr_x for x = 0..4, 80 bits in total). Its input
  is the 2:1 choice prep or chi (80 bits), and each Cr_x register has a last / rotate select, 16 bits per
  column. This is a separate, 80-bit bank, not a select narrower than a lane that replaces the per-lane ones;
- round constant: the 4:1 choice of a 16-bit chunk.

## 4. Cycle table (one permutation, start cycle = cycle 0)

| cycles | what | count |
|---|---|---|
| 0 | start accepted, input lanes captured into X (**load**) | 1 |
| 1..4 | prep pass: parities of the loaded state (**boundary overhead**) | 4 |
| 5..100 | 24 rounds x 4 windows | 96 (4 per round) |
| 101 | `done` visible, lanes valid (registered, **boundary**) | |

- **Store cycles: none.** The 25 result lanes are the X registers, read in parallel at `done`.
- Start to `done`: **101 cycles** (fixed). Start to the next accepted start (back to back, start on the
  `done` cycle): **101 cycles per permutation** (baseline: 25).
- Per round: 4. Rounds only: 96. Round part plus the one-time prep and load: 101.
- Throughput ratio against the baseline: 101 / 25 = 4.04.

## 5. Interface contract

Same port names and widths as `keccakF1600HW`: `start`, `in0..in24` (64 bit) in; `l0..l24` (64 bit), `round`
(5 bit), `done` out, via the same `KeccakFOut`. What differs:

- **Latency:** 101 cycles from the start cycle to `done` (baseline 25), fixed.
- **start / busy / done:**
  - `busy` is internal (not a port): high from the cycle after an accepted start through the last round
    cycle (cycles 1..100).
  - **A `start` while busy is ignored.** (The baseline lets `start` win and restart the permutation; this core
    does not. Callers that never pulse `start` while busy see no difference.)
  - `start` on the `done` cycle is accepted (back to back).
  - `done` is a one-cycle pulse, exactly 101 cycles after the accepted start.
- **Input capture:** the 25 input lanes are sampled **only on the cycle where `start` is high and the core is
  not busy**. They may change afterwards.
- **Outputs:** `l0..l24` are valid and stable from `done` until the next accepted start (they change from
  the cycle after the start cycle). **While busy they are intermediate ring contents and must not be
  used.** `round` reads 0 outside the round phase and 1..24 while rounds run (informational).
- **Reset:** synchronous, same as the baseline's registers: all registers go to 0, so the core is idle, `done`
  is low and the lanes read 0. A reset in the middle of a run abandons it (no `done`) and the next `start`
  runs a full permutation from scratch (no state needed from before).
- **Back to back:** two calls with any gap, including none, give each call its own full result; nothing from
  the previous call leaks (rings are overwritten by the load and the prep pass).

## 6. Size estimate (from the structure; the yosys result is in fit-report.md: 5,594 LUT4, 3,444 FF)

- State: 3,372 FF (section 3).
- Round logic: lane window xor3 (theta) 25 x 16 = 400 LUT; chi 400 LUT (+16 iota); parity trees from the chi
  outputs 5 x 16 x xor5 about 160; prep parities about 160 + 80 select; round constant chunk about 60.
  About 1.3k LUT.
- Register input selection: X 1,600 bits x 1 to 2 LUT, Cr 320 bits x 1: about 1.9k to 3.5k LUT (largest term).
- Total guess: **about 3k to 5k LUT4**, against 5.9k for the baseline core alone (fit-report). This is
  a modest saving on logic and about 2x on flip-flops; whether it routes is exactly what the fit run decides.
  The estimate in fit-report.md (1.5k to 3k) was for a core without these mux and ring costs and is too low.
- Temporary storage beyond the state: N and CN (1,440 FF) only; no memory blocks.

## 7. Model estimate of sign / keygen time (permutation only, not measured)

Permutations from contract.md section 4: sign about 85k, keygen about 629k. At 13.5 MHz, cycles per
permutation c:

| core | c | sign (85k) | keygen (629k) |
|---|---|---|---|
| baseline | 25 (start to start) | 0.157 s | 1.16 s |
| this candidate | 101 | 0.636 s | 4.71 s |

Absorb/squeeze loading, control and transfer are not included, and the 100 ms / 1 s targets stay unmet by
this core alone (the contract's other adjustments - higher clock, several cores - are separate). The point
of this candidate is only whether a smaller core routes.

## 8. Tests (all pass)

- `kjob lake exe keccakf-narrow-jit-test`: 19 states (zero, all ones, one bit per lane, 0..24, the Keccak-256 blocks
  of "" and "abc", chained, slice-boundary patterns, 10 seeded random) equal to `keccakF`, to `keccakF1600HW` run in
  the same process, and the two digests' first lanes; fixed latency 101 (baseline 25); done once; stable; back to back
  with three gap schedules; start while busy ignored at nine offsets; reset after 2, 5, 40, 100 and 101 cycles; the
  harness' negative controls.
- Icarus (pinned flake, iverilog 12): `scripts/pqc/rtl_sim/keccak_narrow.sh` with an independent Python permutation
  (checked against hashlib SHA3-256 and the Keccak-256 empty-string digest): 21 vectors back to back, start while
  busy, reset mid-run. A mutated rotation in the RTL is flagged (negative control).
