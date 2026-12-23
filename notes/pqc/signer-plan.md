# leanSPHINCS signer: unit plan (Issue sparkle-pqc-signer)

Status: plan plus unit 1 (WOTS sign) implemented. Base: PR #243 head bae6abae4 (keygen units 1 and 2).

Labels used throughout: **measured** = a JIT or RTL simulation result in this tree; **estimate** =
arithmetic from measured unit costs or from the spec, not run. Nothing here is a fit, speed, board or
100 ms claim. VERIFY-only place-and-route results (`notes/pqc/fit-report.md`) are not signer fit.

Scope rules (contract.md): fixed Standard profile (n 20, layers 5/5/20, FORS k 17 a 10, WOTS+C V 40
w 16 T 375, b 10), the reference is `IP/PQC/LeanSphincs.lean` `sign`, the shared Keccak-f/SHAKE256 sponge
(`IP.PQC.SpongeHW`, optionally the narrow candidate) is reused, no new hash or scheme, and no signing
step is done on the CPU. The host only moves bytes (frame of contract.md section 5).

## 1. What `sign` does, per reference

`sign sk m` (LeanSphincs.lean):
1. `o = keccak256(prf || P || FRAME || m)` (120 B, 1 permutation) seeds the randomizer counter R.
2. Randomizer search: `digest(R, P, root, m)` = keccak256 of 120 B (1 permutation) until the top-tree leaf
   `(position index 2).2 < 2^b`. Probability per try 2^b / 2^20 = 2^-10, so about 1024 tries
   (**estimate**, the mean of a geometric distribution; the count is data dependent and unbounded
   but for the 2^32 cap). It yields R, `index` (30 bits used) and the 17 FORS indices (10 bits each).
3. FORS sign on (tree, leaf of layer 0): for each of 17 trees, 1024 secrets (SHAKE256, 20,480 B), 1024
   leaf hashes, 1023 node hashes, auth path of 10 nodes and the opened secret; then one hash of the 17
   roots (382 B, 3 blocks) gives M0.
4. Layer 0 and 1 (5 levels each): WOTS sign of M (encoding search for the counter, then 40 chains to
   the digits), the 32 WOTS public keys of the tree (32 x `wotsPk`), 31 node hashes, 5-node auth path.
   The tree root is the next M.
5. Layer 2: WOTS sign, auth path (10 nodes) read from the kept top-tree memory, then the 10 surrogate
   nodes (`sk.surrogates`, stored by keygen).
6. Signature = R || FORS (17 x 220 B) || 3 x (4 + 800 + 20 h) = 6772 B (contract sizes).

## 2. Hardware units

All units share ONE sponge (one Keccak-f); a controller serialises them. Costs below use the measured
unit costs: `wotsPk` 73,371 cycles for 614 permutations (about 119.5 cycles per permutation including
byte feeding, baseline core, measured, keygen-report) and the WOTS sign unit measured here
(3,722 cycles fixed + 113 cycles per chain step; section 4). The narrow core would be about 1.6x of
those (keygen-report: 119,959 cycles per `wotsPk`, measured).

| # | unit | does | order | status |
|---|---|---|---|---|
| 1 | `WotsSignHW` | secrets, chain each digit from step 0 to its length, 40 x 20 B in a scratch memory | first | implemented, JIT-tested |
| 2 | `ForsSignHW` | per FORS tree: SHAKE secrets streamed, leaf hash, treehash with a node stack (no full tree stored), auth path and opened secret written into the signature buffer, root appended to the roots buffer; final roots hash | second | not started |
| 3 | `DigestHW` | message randomizer seed `o`, digest and index search, FORS indices, position split | third | not started |
| 4 | `WotsEncodeHW` | the counter search: keccak256 of 66 B per counter until the digit sum is T (this is `wotsCounter`; unit 1 takes counter and digits as loaded values) | fourth | not started |
| 5 | `LayerSignHW` | layers 0/1: for 32 leaves run `WotsHW` (existing) for the lower tree, Merkle with a stack, auth path; layer 2: unit 1 plus auth path from `KeygenHW` kept memory plus surrogates | fifth | not started |
| 6 | `SigStreamHW` | the 6772 B signature buffer, commit before output (contract 5.2), byte stream out with ready/valid, clear | last | not started |

Why this order: unit 1 is the smallest and proves the digit-bounded chain reuse; FORS (unit 2) is about
45 % of all permutations; digest and encode are small sequencers that need the sponge in Keccak-256 mode
only; layers need unit 1 plus the existing WOTS-pk FSM; the stream/frame comes when all parts exist.
Units 3 and 4 only feed values to units 2 and 1; until they exist the tests feed reference values.

### Memory per unit (all 8-bit wide; BSRAM = one 18-kbit block = 2,304 B; Tang20K has 46)

Counts are **estimates**, not a fit; the keygen report's measured 33 BSRAM for the kept array is the only
mapped figure (16K x 1 layout, 41,392 B used).

| memory | bytes | ports | latency | BSRAM (estimate) | owner |
|---|---|---|---|---|---|
| WOTS scratch (40 x 20 B) | 800 (1 KiB declared) | 1 write, 1 read | read 1 cycle (measured) | 1 | unit 1, `WotsHW` (shared by time) |
| kept top-tree nodes, surrogates, P, prf, root | 41,392 | 1 read port used by the signer (rdLevel / rdIdx), keygen writes | 2 edges (measured, keygen-report) | 33 (measured mapping, wrapper-level) | keygen, read by unit 5 |
| FORS node stack | 10 x 20 = 200 | 1 w, 1 r | 1 | 1 (or LUT RAM) | unit 2 |
| FORS roots buffer | 17 x 20 = 340 | 1 w, 1 r | 1 | in the signature buffer or 1 | unit 2 |
| lower-tree stack (layers 0/1) | 5 x 20 = 100 (+ the 40 x 20 chain scratch) | 1 w, 1 r | 1 | shared with the WOTS scratch | unit 5 |
| signature buffer | 6,772 | 1 w (units), 1 r (stream) | 1 | 3 (2,304 x 3 = 6,912 B), to be verified | unit 6 |

Estimated total about 33 + 1 + 1 + 3 = 38 of 46 BSRAM, leaving about 8; the 8 BSRAM saving of a 3 x 16,384
kept depth (keygen-report) is not taken. This does not check the sponge, the 1,600-bit state, routing or
timing; whether it fits is for the fit unit, not claimed here.
Alternative if the signature buffer cannot be kept: stream each part as soon as it is final, which
conflicts with commit-before-output (contract 5.2) and is not planned.

### Cycle estimates (arithmetic, labelled **estimate**)

Permutation counts (spec, contract section 4; `th` = 1 block, WOTS pk 7 blocks, secrets 1 absorb plus
squeeze blocks of 136 B):

| part | permutations | basis |
|---|---|---|
| randomizer + `o` | about 1,025 | 1 + 1024 expected tries |
| FORS secrets | 17 x 151 = 2,567 | 20,480 B / 136 B, rounded up |
| FORS leaves and nodes | 17 x (1,024 + 1,023) = 34,799 | 1 block each |
| FORS roots hash | 3 | 382 B |
| layers 0 and 1: 32 `wotsPk` each | 2 x 32 x 614 = 39,296 | measured 614 per `wotsPk` |
| layers 0 and 1: nodes | 2 x 31 = 62 | |
| WOTS signs, 3 layers | about 3 x (6 + 375) = 1,143 | chain steps = T = 375 for a valid sign, plus secrets |
| encoding search, 3 layers | 3 x (tries per counter), 20..1,300 tries seen in tests (counters 31, 189, 197, 818, 1286) | data dependent |
| **total** | about 79 k to 85 k, in line with the contract's 78-85 k | |

Cycle conversion at the measured cost per permutation of the baseline core (about 119.5 cycles incl.
feeding): about 9.4 M to 10.2 M cycles, i.e. about 0.7 s at 13.5 MHz (**estimate**). The pure
24-cycle-per-permutation figure of contract.md (about 2.04 M cycles) is a lower bound that the
byte-serial feeder does not reach; closing that gap (word feeding, a faster feeder, several sponges)
is a later unit. This plan does not claim signing in 100 ms. With the narrow core every figure is
about 1.6 times higher (estimate).

Warm and cold: a **warm** sign needs the kept memory, P, prf, root and surrogates from keygen.
**Cold** adds keygen first: 75,309,890 cycles measured in RTL at b = 10 for the baseline core
(keygen-report), narrow about 123 M (estimate). Warm and cold are reported separately; the cold cost
is paid once per key and is not part of a sign.

### What the signer reuses from keygen

- warm: `P`, `prf`, `root`, the kept nodes of levels 0..b-1 (auth path of the top-tree leaf), the
  surrogates (20-b = 10 nodes), through the keygen read port (latency 2 edges, measured); `S` stays
  loaded for the secrets;
- not reused: the lower trees of layers 0/1 and the FORS trees depend on the message (tree index), so
  they are computed per signature; they are not cached.
- `WotsHW` (wotsPk) is reused as-is for the leaves of layers 0/1, and `WotsSignHW` is the same chain
  FSM with the digit as the stop length.

## 3. Test plan per unit

Every test uses test seeds only (the synthetic seed `80 81 .. 9f` of `LeanSphincsRef`) and is compared
with the reference; acceptance predicate plus meta-controls (the predicate must reject mutated
outputs) plus negative controls (changed input gives a changed output equal to the reference of the
changed input), reset mid-run, back to back runs.

1. `WotsSignHW`: done, section 4.
2. `ForsSignHW`: JIT against `forsSign` for several (tree, leaf, indices) including index 0 and 1023;
   the opening, the 10 path nodes and the roots hash compared byte by byte; a 2-tree variant first to
   keep the JIT run short (a parameter), the full 17 trees in RTL.
3. `DigestHW`: against `digest` and `randomizer` with the attempt cap lowered by the test-only
   `attemptCap` (contract 5.2) so the cap exit path runs; R, index and indices compared.
4. `WotsEncodeHW`: against `wotsCounter`, counters seen at several levels, and the cap path.
5. `LayerSignHW`: against `signLayer` for layers 0, 1 and 2 (layer 2 reading the kept memory of a
   keygen run at small b first, then b = 10 in RTL).
6. `SigStreamHW` and the whole signer: 6,772 B equal to `sign` for the official vector (seed, message)
   and for the vectors of `Tests/PQC/FoundryVectors.lean` where a seed is known; the status/limit/
   attempts error paths of contract 5.2 and 5.3; stall with data stable.
Full-signer JIT is long; the whole signature is compared in the RTL bench (Icarus), as for keygen.

## 4. Unit 1: WOTS sign (implemented)

- Files: generator `scripts/pqc/gen_wots_sign_hw.py` -> `IP/PQC/WotsSignHW.lean`; test
  `Tests/PQC/WotsSignHWJIT.lean`, target `pqc-wots-sign-hw-jit-test` (ip-tests group `pqc`, next to
  `pqc-wots-hw-jit-test`). The narrow variant is selectable (`--core narrow`) and has not been built.
- Inputs: P || S (52 B shifted in while idle, as `WotsHW`), 40 digits + 4-byte counter (24 B, shifted in
  through `loadDigEn`), layer/tree/leaf, read address. The counter search (unit 4) and the check that the
  digits sum to T are not in this unit; the test takes counter and digits from the reference
  `wotsCounter`, and also uses digit vectors that do not sum to T to reach 0 and 15 everywhere.
- Output: the counter, and 800 chain bytes in the memory, readable through `rdAddr` / `rdData` only
  after a completed run.
- **Measured (JIT, baseline core)**: 11 cases pass. Five real positions (0,0,0), (0,3,17), (1,5,31),
  (2,0,0), (2,0,1023) with reference counters 197, 31, 1286, 818, 189 (digit sum 375): each 46,097
  cycles for 375 chain steps. Forced digit vectors: all 0 3,722 cycles (0 steps), all 15 71,522 (600),
  ramp 34,006 (268), alternating 0/15 37,622 (300), a single 15 at digit 0 or 39 5,417 (15). These fit
  **cycles = 3,722 + 113 x chain steps** exactly for all 11 runs (measured, arithmetic fit). Coverage:
  digit 0 in 144 chains and digit 15 in 90 chains over the run.
- Controls: acceptance predicate with 9 meta-controls (accepts the original; rejects first/middle/last
  byte flipped, wrong counter, short, long, two values swapped); negative controls (one digit changed,
  one bit of S flipped, another leaf: output differs from the original and equals the reference for the
  changed input); read gating (rdOk low and rdData 0 mid-run, after a reset, right after start).
- Estimate for a layer sign: about 3,722 + 375 x 113 = 46,097 cycles at the baseline core; plus the
  counter search not included.

## 5. Secret-handling contract (all signer units)

1. **No debug exposure of seed-derived values.** No output port, probe, stage or status shows S, a WOTS or
   FORS secret, a chain value before the point it is part of the signature, or a sponge state. Unit 1
   gates its only data read port (`rdData`) with `rdOk`: it is 0 while a run is in progress, after a
   reset and after the next start (tested). The `stage` output shows only the FSM state. The signature
   body (chain values at the digits, including a digit-0 secret, FORS openings) is public by design but
   is not released before the whole signature exists (commit before output, contract 5.2).
2. **Reset clears.** Registers (S, P, `cur`, digits, sponge state, counters) are reset by the reset
   signal. The inferred block RAMs have no reset (keygen-report): after a reset the scratch memory can
   still hold secrets. So (a) every read port of such a memory is gated by a completion flag that a
   reset clears (done in unit 1), and (b) the frame's Clear phase (contract 5.1) must sweep the scratch
   and signature memories to 0 before Idle; this sweep (about 800 + 6,772 writes) is a unit-6 item and
   is **not done**. The kept memory keeps public-by-derivation values (P, nodes, surrogates, root) and
   the long-term `prf` and `S`; it is cleared only by the reset sweep of unit 6 and by `KEYGEN` (contract
   5.4). `prf` and `S` are secret; their handling in the kept map is part of unit 6 (read-port gating).
3. **Retry and error.** The attempt caps (randomizer and each WOTS counter, 2^32) end in status
   `attempts` with no signature byte sent; a failed or capped sign still consumed its counter
   reservation (contract 5.3). A retry is a new request and starts from clean temporary state; no value
   of a failed attempt is reused. Test-only `attemptCap` makes the cap path run in simulation.
4. **No CPU involvement.** The host loads P, S, digits and (for a sign) the message and reads
   bytes; hashing and chaining are on the sponge. In the unit-1 test the digits and counter come from the
   reference because unit 4 does not exist yet; that is a test harness, not a design offload, and the
   final signer has no such input.
5. Seeds in tests are the fixed synthetic test seed only.

## 6. Not done

FORS, digest, encoding, layers, stream and frame units; any RTL (Icarus) bench of unit 1; the narrow
build of unit 1; signer fit, timing, speed, the 100 ms target, board operation; the memory sweep.
