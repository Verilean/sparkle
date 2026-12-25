# leanSPHINCS signer: unit plan (Issue sparkle-pqc-signer)

Status: plan plus units 1 (WOTS sign), 2 (FORS sign), 3 (digest), 4 (WOTS encoding), 5 (hypertree layer, as a wired composition) and 6 (whole-signature top with signature buffer, commit and byte stream, section 12) implemented, JIT-tested (units, and the top at reduced parameters) and run in Icarus RTL (the top at reduced parameters and at the official profile).
Base: PR #243 head bae6abae4 (keygen units 1 and 2).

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

**Plan at the time of writing (old estimate basis, not the implementation):** all units share ONE sponge (one Keccak-f); a controller serialises them. **Current implementation:** the units are not sharing a sponge; the whole top has seven Keccak-f sponges (section 12). The costs below are per-unit measurements and arithmetic and do not depend on the sharing. Costs below use the measured
unit costs: `wotsPk` 73,371 cycles for 614 permutations (about 119.5 cycles per permutation including
byte feeding, baseline core, measured, keygen-report) and the WOTS sign unit measured here
(3,722 cycles fixed + 113 cycles per chain step; section 4). The narrow core would be about 1.6x of
those (keygen-report: 119,959 cycles per `wotsPk`, measured).

| # | unit | does | order | status |
|---|---|---|---|---|
| 1 | `WotsSignHW` | secrets, chain each digit from step 0 to its length, 40 x 20 B in a scratch memory | first | implemented, JIT-tested |
| 2 | `ForsSignHW` | per FORS tree: secrets squeezed in chunks of 256 into a buffer (one sponge, see section 7), leaf hash, treehash with a node stack (no full tree stored), auth path and opened secret written into the signature memory, root appended to the roots buffer; final roots hash | second | implemented, JIT-tested (section 7) |
| 3 | `DigestHW` | message randomizer seed `o`, digest and index search, FORS indices, position split | third | implemented, JIT-tested (section 10) |
| 4 | `WotsEncodeHW` | the counter search: keccak256 of 66 B per counter until the digit sum is T (this is `wotsCounter`; unit 1 takes counter and digits as loaded values) | fourth (built second, it is small) | implemented, JIT-tested (section 8) |
| 5 | `HtLayerHW` | layers 0/1: encoding (unit 4) -> WOTS sign (unit 1) -> 2^h `WotsHW` leaves, node stack, auth path, root; layer 2: encoding and sign, then auth path and surrogates read from the `KeygenHW` kept memory | fifth | implemented as a wiring of the existing units, JIT-tested (section 11) |
| 6 | `SignerTopHW` | top sequencer over keygen, digest, FORS and the layer unit; the 6772 B signature buffer, commit before output (contract 5.2), byte stream out with ready/valid, sweep | last | implemented, JIT-tested at reduced parameters, RTL-run at the profile (section 12) |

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
   was **not done** when this section was written (old statement); the current state is the table in section 12 item 3: the top sweeps its signature buffer and some registers, and the unit-internal memories and the kept memory are only gated. The kept memory keeps public-by-derivation values (P, nodes, surrogates, root) and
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

(Status after section 12; the first version of this list named the whole-signature sequencer, the RTL bench and the sweep, which now exist.) Still not done: one shared sponge for the units (the whole top has seven Keccak-f sponges, section 12); the narrow builds of units 1 to 5 and of the top (the generators accept `--core narrow` for units 1 to 4, only generated, not built; the layer unit and the top have no narrow variant); a sweep of the unit-internal memories and of the kept memory (documented gating instead, section 12); the host frame of contract.md section 5 around the top (the top has its own byte stream and commands, not the frame); signer fit, timing, speed, the 100 ms target, board operation.

## 7. Unit 2: FORS sign (implemented)

- Files: generator `scripts/pqc/gen_fors_sign_hw.py` -> `IP/PQC/ForsSignHW.lean`; test
  `Tests/PQC/ForsSignHWJIT.lean`, target `pqc-fors-sign-hw-jit-test` (ip-tests group `pqc`, next to the
  WOTS tests). Argument `full` runs only the 17-tree case.
- Correction to the plan of section 2: "SHAKE secrets streamed" is not possible with ONE sponge, because the
  SHAKE stream of a tree (20,480 B) cannot stay open while the leaf hashes use the same permutation. The unit
  therefore squeezes the secrets of a chunk of CH leaves into a buffer, and a later chunk squeezes the stream
  again from its start, discarding the earlier bytes (generator parameter `--chunk`, default CH = 256). The
  alternatives were a 20,480 B buffer for the whole tree (**estimate** 9 BSRAM, with the 33 for the kept memory
  and the rest above the 46 of Tang20K) or a second sponge. Cost of the chunking: 38 + 75 + 113 + 151 = 377
  squeeze permutations per tree instead of 151 (**estimate**, arithmetic), about +226 permutations per tree.
- Datapath (all per tree c with selected leaf s): secrets chunk -> secBuf; leaf j: if j = s the secret is
  copied to the signature; leaf hash; node events with a stack (one waiting left node per level, 10 x 20 B);
  a node (z, i) with i = (s >> z) xor 1 is written to the signature path; the root (z = 10) goes to the
  roots buffer; after the last tree the roots hash gives the FORS public key (20 B). No full tree is stored.
- Inputs: P || S (52 B, as WotsHW); 17 indices shifted in (always 17, only the first nT are used); tree (64
  bits), leaf (32 bits), nT (1..17, a size parameter: with fewer trees the reference is `forsSign` on the
  shorter index list), read address. Outputs: the public key, `rdOk` and the gated read port for the
  nT x 220 signature bytes (tree c at 220 c: opened secret, then the path nodes of level 0..9).
- Memory (**estimate**, not a fit): secBuf 5,120 B used (8,192 declared, 1 write 1 read port, read 1 cycle) = 4
  BSRAM; wk (stack 200 B at 20 z, roots at 256 + 20 c up to 596 B; 1,024 declared) = 1; sig (3,740 B used,
  4,096 declared) = 2 (it is the FORS part of the 6,772 B signature buffer of unit 6, so only the 5 of secBuf
  and wk are new). Revised total with section 2: 33 (kept) + 1 (WOTS scratch) + 5 + 3 (signature buffer) =
  about 42 of 46 BSRAM (the plan said about 38), leaving about 4. With CH = 1,024 the secret buffer would be
  15 BSRAM and does not fit this budget.
- **Measured (JIT, baseline core)**: 2 trees 769,013 cycles, 3 trees 1,153,472 cycles, i.e. 384,459 cycles per
  tree plus about 95 (two points, arithmetic fit). Full 17 trees (`full` argument, indices 0, ..., 1023, tree 0,
  leaf 0): **6,535,950 cycles**, 3,740 signature bytes and the public key equal `forsSign`.
- Measured vs estimate: section 2 estimated FORS as 2,567 + 34,799 + 3 = 37,369 permutations, i.e. about
  4.47 M cycles at 119.5 cycles per permutation (**estimate**). Measured 6.54 M, 1.46 times. Arithmetic
  explanation, not a measured breakdown: the chunking adds 226 x 17 = 3,842 squeeze permutations and the
  discard of the earlier bytes costs one cycle per byte; each tree-hash step has a few control cycles and the
  push/path writes (20 cycles each) around its sponge call, so a hash step is about 150 cycles instead of 119.5.
  The estimate of the whole signer moves from about 9.4-10.2 M cycles to about 11.5-12.3 M (estimate:
  +2.07 M), i.e. about 0.85-0.9 s at 13.5 MHz. This is an estimate, and not a speed or 100 ms claim.
- Tests (all vs the reference `forsSign`, test seed only, public key and every signature byte compared):
  [0, 1023], [1023, 0] (index 0 and the maximum in both tree positions), [255, 256, 511] (chunk borders) at
  tree 5, leaf 3, [700, 700] at tree 2^40 + 9, leaf 1023, and the 17-tree case. Acceptance predicate with 8
  meta-controls (accepts the original; rejects first/middle/last byte flipped, two path nodes swapped, short,
  long, wrong public key). Negative controls: index 1000 -> 1001, index 3 -> 2, one bit of S, another leaf,
  another tree (output differs and equals the reference for the changed input). Read gating: rdOk low and
  rdData 0 in mid-run, after a reset mid-run, right after a start.
- Secret handling (section 5): S, the secrets in secBuf and the sponge state have no output; secBuf has no
  read port to outside; the signature memory is read only through `rdOk`. The reset sweep is not done (unit 6).

## 8. Unit 4: WOTS encoding (implemented)

- Files: generator `scripts/pqc/gen_wots_encode_hw.py` -> `IP/PQC/WotsEncodeHW.lean`; test
  `Tests/PQC/WotsEncodeHWJIT.lean`, target `pqc-wots-encode-hw-jit-test`.
- Function: for c = 0, 1, ...: keccak256(P || adrs(layer, tree, ENCODING, leaf) || M || be 4 c) (66 B in, the
  first 20 output bytes squeezed); digits are the 40 nibbles of those bytes; stop at the first digit sum T.
  The sum is accumulated from the output bytes as they stream. Outputs: counter and the 20 digit bytes in
  the order of unit 1's `loadDigEn` stream, `found`, and `fail` when the (test-only) `attemptCap` is reached.
- **Measured (JIT)**: 117 cycles per attempt (a counter c costs 117 (c + 1) cycles: counter 31 -> 3,746,
  189 -> 22,232, 197 -> 23,168, 626 -> 73,361, 818 -> 95,825). Counter and all 40 digits equal `wotsCounter`
  for the cases above and for changed message byte and changed P byte (counters 2,218 and 664 in those runs).
- Controls: predicate with meta-controls (rejects found = false, wrong counter, one digit changed, two digits
  swapped with the same sum, short list), cap path (cap = counter -> `fail` and not found; cap = counter + 1
  -> found; a run after a failed run is correct; cap 1), reset mid-run.
- Estimate (arithmetic, not measured): the digit sum of 40 uniform nibbles has mean 300 and sd about 29.2, so
  P(sum = 375) is about 5e-4 (normal approximation) and about 2,000 attempts are expected, about 233 k cycles
  per layer and about 0.7 M cycles for the three layers. Section 2 counted the three searches as "data
  dependent"; this adds about 0.7 M cycles to the signer estimate (about 12.2-13.0 M cycles in total, estimate).
  The search is open-ended; the counters in the committed test (31..818; 1,286 and 4,651 in development runs) show the spread.
- Not wired to unit 1 yet: the layer unit (unit 5) passes the counter and digit bytes from unit 4 to the
  `loadDigEn` stream of unit 1.

## 9. Test run times (simulation host time, not hardware cycles)

Measured wall time of one run of each JIT test in this environment: `pqc-wots-encode-hw-jit-test` about
8 minutes, `pqc-fors-sign-hw-jit-test` about 8 minutes (about 25 tree signatures, 9 in the cases and the
rest in the controls), the `full` 17-tree run about 8.5 minutes. Most of it is the interpreted reference.
`pqc-digest-hw-jit-test` about 6.5 minutes, `pqc-ht-layer-hw-jit-test` about 6.7 minutes (default) and about 6.5 minutes (`full`).

## 10. Unit 3: digest and randomizer (implemented)

- Files: generator `scripts/pqc/gen_digest_hw.py` -> `IP/PQC/DigestHW.lean`; test `Tests/PQC/DigestHWJIT.lean`,
  target `pqc-digest-hw-jit-test` (ip-tests group `pqc`).
- Function (the fixed profile, `sign` / `randomizer` / `digest` / `position`): `o = keccak256(prf || P ||
  FRAME || m)` (112 B, first 20 B are R0), then for R = R0, R0 + 1, ... (mod 2^160) `d = keccak256(be 20 R ||
  P || root || FRAME || m)` (120 B) until `index[29:10] < 2^b` (the top-tree leaf below 2^b). Outputs: R, the
  number of tries, the 30-bit index, the first 22 digest bytes (the 17 ten-bit FORS indices), and the three
  layer positions (layer 0: tree = index >> 5, leaf = index & 31; layer 1: tree = index >> 10, leaf =
  (index >> 5) & 31; layer 2: leaf = index >> 10, 20 bits). The outputs read 0 unless `found`, so the value
  derived from `prf` (o, the R counter) is not readable during the search; prf has no output.
- `bIn` (5 bits, latched at start) is the profile's b; the product ties it to 10. The test varies it so that
  the search is short. `attemptCap` is the test-only cap of contract 5.2.
- **Measured (JIT, baseline core)**: the official vector (`P`, `prf`, `root`, message of
  `Tests/PQC/LeanSphincsRef.lean`, b = 10): 877 tries (the randomizer of the official signature, R0 + 876),
  **156,270 cycles**, R, index and the 17 indices equal the reference. Other runs: 1 try 342 cycles, 4 tries
  876, 16 tries 3,012, 335 tries 59,794 (about 178 cycles per try, including the seed hash).
- Measured vs estimate: section 2 counted about 1,025 permutations for the search, i.e. about 122 k cycles at
  119.5 cycles per permutation (**estimate**); the measured 877-try run is 156 k cycles (1.28 times the
  estimate for that count of tries, 1.40 times for 877 permutations). The search length is data dependent
  (geometric, mean 1,024 at b = 10, **estimate**); the official vector's 877 is one sample.
- Controls: acceptance predicate with 8 meta-controls (accepts the unmutated result; rejects wrong R, wrong
  index, wrong FORS index, short index list, wrong try count, wrong position, found = false); negative
  controls (one byte of m, P, root, prf changed: different output equal to the reference for the changed
  input); cap path (cap = tries - 1 fails, cap = tries finds, a run after a failed run is correct, cap = 1);
  read gating (outputs 0 mid-run, after a reset, right after a start); reset mid-run.
- Test run time: about 6.5 minutes in this environment (the interpreted reference and 8 hardware runs).

## 11. Unit 5: hypertree layer (implemented as a wiring of units 4, 1 and WotsHW)

- Files: generator `scripts/pqc/gen_ht_layer_hw.py` -> `IP/PQC/HtLayerHW.lean`; test
  `Tests/PQC/HtLayerHWJIT.lean`, target `pqc-ht-layer-hw-jit-test` (ip-tests group `pqc`); argument `full`
  runs the profile height 5 for layers 0 and 1 against `signLayer`.
- Wiring: `WotsEncodeHW` (counter search on P || M) -> `WotsSignHW` (digits and counter streamed in by the
  layer FSM, 24 bytes; then the 4 + 800 bytes copied into the layer signature memory) -> layers 0/1: for each
  leaf of the lower tree `WotsHW` gives the WOTS public key, a stack treehash (5 x 20 B node stack in
  registers) combines it with the layer's own node-hash sponge, the node `(z, (leaf >> z) xor 1)` is written to
  the signature memory, the root is the next M. Layer 2: the path (levels 0..b-1) and the 20 - b surrogates
  are read through the keygen read port (`kRdLevel/kRdIdx/kRdByte` out, `kRdData` in, 4 cycles per byte), then
  the kept root (entry 14).
- Reused from keygen (warm): the kept nodes, the surrogates and the root of layer 2 come from the keygen
  unit's kept memory, not recomputed. Layers 0 and 1 are not in the keygen memory (they depend on the message
  tree index) and are computed per signature (cold as to any cache; there is none). A cold sign adds keygen
  (75,309,890 cycles at b = 10, measured in RTL, keygen-report) once per key.
- Sponge count: this composition has four sponges (one in each of the three units plus the layer's node
  hash), i.e. four Keccak-f cores, not the single shared sponge of section 2. It is a simulation-level
  composition: sharing one sponge between the units is a later step, and no area or fit is claimed.
- Layer 2 test: the layer unit and `KeygenHW` (b = 2, run first) are two JIT instances stepped in lock step,
  the layer's `kRd*` outputs wired to the keygen read port and its read data back to the layer; the reference is
  `signLayer` on `keygen S 2`. Layers 0 and 1 use P of that key and S of the test seed.
- **Measured (JIT, baseline core)**: layer 0 (tree 3, leaf 1) and layer 1 (tree 5, leaf 2) with a reduced tree
  height h = 2 (a port, the reference is the same code with that height): 355,885 and 355,300 cycles (encoding
  counters 127 and 122), 844 signature bytes and root equal. Layer 2 at b = 2 (leaf 3, counter 28): 52,065
  cycles, 1,204 bytes (4 + 800 + 2 path + 8 surrogate nodes) and the kept root equal `signLayer`; the keygen
  that fills the kept memory took 297,433 cycles. **Profile height, `full` run, compared with `signLayer`**:
  layer 0 (tree 0, leaf 0, counter 148) **2,416,626 cycles**, layer 1 (tree 5, leaf 31, counter 28)
  **2,402,586 cycles**, 904 bytes and root equal.
- Measured vs estimate: the arithmetic of section 2 was 32 x 614 permutations for the leaves plus the sign
  chains; with the measured unit costs it is 32 x 73,371 + 46,097 + 117 (c + 1) = 2,411,402 for counter 148, and
  the layer run is 2,416,626, so the control, copy, node-hash and path overhead outside the units is about 5.2 k
  cycles (0.2 %, arithmetic difference, not a breakdown). The leaf WOTS keys are 97 % of a layer.
- Estimate (arithmetic, not run): at the profile a layer 0/1 costs about 2.35 M (leaves) + 46 k (sign) +
  about 0.23 M (encoding, about 2,000 attempts expected) + 5 k = about 2.63 M cycles, layer 2 about 0.28 M
  (46 k sign + 0.23 M encoding + 2 k reads). With the measured FORS (6.54 M) and digest (about 0.16-0.18 M) the
  whole signer is about 0.18 + 6.54 + 2 x 2.63 + 0.28 = about 12.3 M cycles (estimate, as the last plan
  figure of 12.2-13.0 M); at the time of this unit no whole-signature run existed (old statement; the whole-signature runs are in section 12), and this is not a speed or 100 ms claim.
- Controls: acceptance predicate with 9 meta-controls on the layer-2 signature (accepts; rejects first,
  middle, last byte flipped, short, long, two path nodes swapped, wrong root, rdOk = false); negative controls
  (another message, one bit of S, another leaf at layer 0, another leaf at layer 2: the output differs and
  equals the reference of the changed input); encoding cap (cap = counter: `fail`, no rdOk, no signature byte
  readable, zero root; cap = counter + 1 finds); read gating (rdOk low and rdData/root 0 mid-run, after a reset,
  right after a start); reset mid-run then a clean run.
- Test run time: default about 6.7 minutes (7 layer runs of 0.2-0.36 M cycles, keygen b = 2, the controls);
  the `full` run (two h = 5 layers) about 6.5 minutes in this environment.
- Secret handling: S is inside the sub-units only (no output); the layer signature memory and the root are
  read only through `rdOk`, which a reset and a start clear; the sub-units' own secret memories have no read
  path from the layer. The reset sweep of the memories was left to unit 6 (old statement; what unit 6 actually clears and what it only gates is the table in section 12 item 3).

## 12. Unit 6: whole-signature top (implemented)

Labels as at the top: **measured** = a JIT or Icarus RTL simulation result of this tree; **estimate** = arithmetic.
Nothing here is a signer fit, speed, 100 ms or board claim; VERIFY-only place-and-route is not signer fit.

- Files: generator `scripts/pqc/gen_signer_top_hw.py` -> `IP/PQC/SignerTopHW.lean`; Verilog `Tests/PQC/SignerTopHWVerilog.lean`
  (modules `signerTop` with the reduction ports and `signerProfile` with them tied to the profile); JIT test
  `Tests/PQC/SignerTopHWJIT.lean`, target `pqc-signer-top-hw-jit-test` (ip-tests group `pqc`); reference side
  `Tests/PQC/SignerRef.lean`, target `pqc-signer-ref` (`dump`, `official`, `verify`); RTL bench
  `scripts/pqc/rtl_sim/tb_signer.sv`, `run_signer.sh`, `kept_image.py`.
- Wiring (one clock): `KeygenHW` (kept memory, cold start), `DigestHW`, `ForsSignHW` and ONE `HtLayerHW` that is run three
  times (layers 0, 1, 2; layer 2 reads the keygen kept memory through the keygen read port, warm). **Sponge count: seven
  Keccak-f sponges** (keygen 1, digest 1, FORS 1, layer 4); the plan's single shared sponge (section 2) is not done. The
  layer <-> keygen read loop is closed through one extra register (`kdR`), so the layer sees 3 edges of read latency
  (the 4-cycle-per-byte read of the layer tolerates it; measured by the runs below).
- Sequence of a sign (all in hardware, the host moves bytes only): read P, root, prf from the kept memory (288 cycles) ->
  load the digest chain (prf, P, root, message) and the FORS chain (P, S) -> digest search -> load the 17 FORS indices ->
  FORS sign -> copy R and the FORS part into the 6,772 B signature buffer -> for layer 0, 1, 2: load P, S and M (the FORS
  public key, then the root of the layer below), run the layer, copy its bytes -> **commit** (the stage register reaches
  the stream state only then) -> byte stream with ready/valid (`outValid`, `outData`, `outLast`, 4 cycles per byte) ->
  sweep. Output order: R (20) || FORS (220 nT) || layer 0 || layer 1 || layer 2 = 6,772 bytes at the profile.
- Host commands (only while `busy` = 0): S bytes through `loadEn`, message bytes through `mLoadEn`, `kgStart` (cold
  keygen at `bIn`), `signStart`, `clr`. Errors: `err` with code 1 (digest cap), 2 (layer encoding cap), 3 (sign refused: no valid key, or a seed byte in the same
  cycle), 4 (keygen refused: no complete new seed); no byte is sent after an error, the buffer is swept.
- Reduction ports for tests (the profile top ties them): `bIn` (key b), `bDig` (randomizer b), `hIn` (height of layers 0/1),
  `nTIn` (FORS trees), `attemptCap`. When they are reduced the top masks the layer leaf to `hIn` / `bIn` bits so that the
  reduced trees exist; at the profile the mask is the identity. The reference `refSign` applies the same moduli and
  otherwise calls the code of `sign` (`randomizer`, `forsSign`, `signLayer`, the code of `signLayer` at height h).
- Secret-handling contract (section 5) in this unit:
  1. No debug exposure: the outputs are the FSM stage, flags, the byte stream and the public key P || root of the keygen.
     S, prf, the message copy, secrets and sponge states have no output; the kept-memory read port and every unit read
     port are driven only by this top.
  2. Read gating and commit before output: `outValid` is 0 and `outData` is 0 in every state except the stream state, which
     is entered only after the layer-2 copy is complete (checked every cycle in the JIT and RTL runs: no valid outside the
     stream state, data 0 when not valid, the byte held while valid and not ready).
  3. Clear, retain, sweep, gate (as implemented; this is the full statement, no wider claim is made). "Cleared" = the
     register or memory content is written with 0 by the design. "Gate" = the content stays but is readable only through
     a port behind a flag, with no path to a top-level output. A gate is not a clear and is not reported as one.

     | item | reset | normal end (stream, then sweep) | error (then sweep) | `clr` (then sweep) |
     |---|---|---|---|---|
     | signature buffer (8,192 B inferred RAM) | gate (no reset; swept right after reset) | **swept** (8,192 cycles) | **swept** | **swept** |
     | S (`sR`) | cleared (register reset) | **retained** (warm key) | **retained** | **cleared** (wipe flag, at the sweep) |
     | prf copy (`prfR`), message, `mCur`, R (`rR`), index shift | cleared (reset) | cleared by the sweep | cleared by the sweep | cleared by the sweep |
     | P and root copies (`pR`, `rootR`) | cleared (reset) | cleared by the sweep (added in this revision) | cleared by the sweep | cleared by the sweep |
     | `keyValid` | cleared (reset) | stays 1 | stays 1 | cleared; also cleared by every loaded seed byte, by `kgStart` |
     | seed-byte counter (`seedCntR`) | cleared | unchanged | unchanged | cleared (a new keygen needs 32 new bytes) |
     | keygen kept memory (P, nodes, surrogates, root, prf, S-derived) | **not cleared** (no reset); gate: read only by this top | retained (warm key) | retained | **not cleared**; gate; `keyValid` = 0 so no sign reads it |
     | keygen-internal copy of S | not cleared | retained | retained | **not cleared**; never reused as a seed, because a keygen after `clr` needs a complete new seed load (error code 4 otherwise) |
     | unit-internal memories (WOTS scratch, FORS secret buffer and signature part, layer signature memory) | not cleared; gate (completion flag cleared by reset and the next start) | not cleared; gate | not cleared; gate | **not cleared**: `clr` does not reach the sub-units; gate |
     | sub-unit registers and sponge states | cleared (reset) | not cleared by the top; restart at their own `start` | same | same (no propagation of `clr`) |
     | public key outputs (`pHi`..`rootLo`, keygen outputs) | cleared (reset) | unchanged | unchanged | unchanged (public values; not a secret leak by themselves) |

     So the contract's "clear before idle" is met for the signature buffer and the top's registers (S only by `clr`), and
     **is not met** for the unit-internal memories and the kept memory: they are gated, not cleared. Accepting this
     unit as a simulation signer core is limited to that statement. **Follow-up acceptance conditions that remain open**
     (not claimed here): (a) a clear of the unit-internal memories and of the kept memory (a unit change, or a clear
     command into the sub-units), including `clr` reaching the sub-units; (b) the host frame and the counter
     reservation of contract.md section 5 around the top; (c) no secret-bearing public-port exposure in the single unit
     `ForsSignHW`: the FORS public-key ports are now gated on the completion flag (commit 54058c7a, merged into this chain
     by 013599f8); the top itself is unchanged by it.
  3a. Seed and key generation (review P2-1, this revision). The loaded seed, the kept memory and the key flag now share a
     generation: the first seed byte loaded while idle drops `keyValid` (the kept memory and the old root, P, prf belong
     to the old seed). A sign needs `keyValid` and no `loadEn` in the same cycle (else error code 3, no byte); a warm
     sign needs no seed reload. A new seed needs a new `kgStart`, which needs 32 bytes loaded since reset, `clr` or the
     last `kgStart` and no `loadEn` in its cycle, else error code 4 (nothing started; the old key flag is unchanged by the refusal itself, but a `loadEn` in the same cycle still clears it, like every loaded seed byte). The b of
     the key is latched at `kgStart` only; `signStart` does not latch `bIn` again, so the b of layer 2 is the b of the
     keygen that filled the kept memory. After `clr` the keygen-internal seed is never reused (above).
  4. Retry and error: a new request starts from clean unit state (each unit restarts at its own `start`); the caps make a
     run end in `err` without a byte.
  5. No CPU involvement in signing: the host loads S and the message and reads bytes; the digest, indices, positions, all
     hashing, the layer chaining and the byte order are in hardware. The test bench supplies P/root/prf only through the
     keygen (cold) or, in the warm run below, by loading the kept memory (a simulation backdoor).
- **Measured, JIT at reduced parameters (b = 1, bDig = 14, h = 1, nT = 1)**, `pqc-signer-top-hw-jit-test`, 17 checks: reset
  sweep 8,192 cycles; sign without a key -> code 3; keygen 150,520 cycles with the public key equal; attempt cap 1 -> error
  (code 2: the first randomizer try of this message is accepted, so the cap stops the layer-0 encoding; the digest cap
  itself, code 1, is tested in the digest unit test); the whole 3,092-byte stream equals `refSign` (commit at 1,455,824
  cycles, last byte 1,472,468, with back-pressure); a one-bit-changed message gives a different stream equal to the
  reference of the changed input (warm, no second keygen); 8 meta-controls of the predicate (accepts the original; rejects
  first / middle / last byte flipped, short, long, two bytes swapped, empty); reset mid-run (idle after the sweep, key
  invalid, no byte); `clr`. Test time 6 min 19 s (about 6 min of it is the start-up of the reference module and the
  reference computation).
- **Measured, Icarus 12.0 RTL, same reduced parameters** (`run_signer.sh`, generated Verilog `/tmp/pqc_signer_hw.sv`): cold
  keygen 150,521 cycles and public key equal; 3,092 bytes equal the reference; commit 1,455,825, last byte 1,472,467 (one
  edge of counting difference with the JIT); about 5 min wall. Controls: expected stream with the first byte corrupted ->
  FAIL (1 byte differs); changed message (cold) -> PASS against the reference of the changed message (commit 1,477,663)
  and FAIL (2,698 bytes differ) against the unchanged message's reference.
- **Measured, Icarus 12.0 RTL at the official profile** (`signerProfile`: b = bDig = 10, h = 5, nT = 17; message and seed
  of `Tests/PQC/LeanSphincsRef.lean`; back-pressure pattern on the stream), generated Verilog sha256
  `d621965bbb18cd6df98111459b4f2f0bb9a8c406727b06cbc84dc730b335cae9` (from the head recorded in the Job report):
  - **warm run** (kept memory loaded by `$readmemh` from an image made by `kept_image.py` with the independent Python
    reference; the keygen's latched b and the key-valid register are set by a hierarchical write; the keygen is NOT run in
    this simulation): **all 6,772 bytes equal the reference stream**, which equals the official signature of the
    committed vector (`pqc-signer-ref dump 10 10 5 17` recomputed `sign` in Lean and compared: equal; the kept image
    equals the Lean `keygen S 10` image byte for byte). Sign cycles from the `signStart` edge to the first output byte
    (commit): **11,804,281**; to the last byte with the back-pressure pattern: 11,840,738; wall 1,967 s (about 33 min).
    Phase cycles (from the stage log): read P/root/prf 288; digest and FORS chain loads 164; digest search 156,270 (877
    tries, equal to the unit test); FORS indices 17; FORS sign 6,535,950 (equal to the unit test); R and FORS copy
    14,980; layer 0 2,605,465 + copy 3,616; layer 1 2,406,214 + copy 3,616; layer 2 72,658 + copy 4,816; per-layer loads 72
    each. The first warm attempt failed in layer 2 only (bytes 6,392..6,571): the backdoor had not set the keygen's latched b,
    so the read-port address map of the kept memory was wrong for levels >= 1; a bench error, not a design change (the
    cold run sets b itself).
  - verifier reference (`verify pk m sig` on the captured 6,772 bytes, `pqc-signer-ref verify`): true.
  - **cold run** (measured, same Verilog sha256, Icarus 12.0, stall pattern): the b = 10 keygen runs inside the same
    simulation (75,309,892 cycles, public key output equals the reference), then the sign: commit at 11,804,281 cycles
    after the sign start, last byte at 11,840,738, all 6,772 bytes equal the reference, 0 mismatches, `verify pk m sig`
    true on the captured stream. Wall time 257 min 38 s (one simulation, about 87 M cycles). The kept memory dumped after
    the keygen equals the reference image at every address the keygen wrote (41,212 bytes); the other addresses stay
    undefined in the simulation and are zero padding in the reference file (never read by the sign). The phase cycles
    equal the warm run. Logs are outside the source tree.
- **Review follow-up (P2-1, P2-2, P2-3), measured after the change to the top (this revision).** The RTL changed (seed
  generation, `bIn` latched at keygen only, P/root cleared by the sweep), so the numbers of the profile runs above belong to
  the earlier Verilog (sha256 above), not to this revision; the profile warm run is listed below as not repeated if no
  result is given there.
  - JIT, reduced parameters, `pqc-signer-top-hw-jit-test`: ALL PASS. New: acceptance `streamOk` (done seen, no err, bytes equal,
    outLast on the final handshake only, valid/data/last stable while stalled, no output after the last byte, idle again
    within the sweep bound); 11 injections into the observed record rejected (done suppressed, outLast early / missing /
    on a wrong valid cycle, sweep stall, late output, instability under stall, err with the right bytes, not finished,
    output before commit, data while not valid); seed controls: keygen after `clr` without a seed -> code 4; a changed
    seed byte drops keyValid, the sign is refused (code 3, no byte), keygen again, the stream equals the reference of the
    new seed, and again for the original seed; a second keygen without a new seed -> code 4 with the key kept; load and
    sign in the same cycle -> code 3; keygen after 5 seed bytes -> code 4; the warm signs no longer reload the seed.
    Whole signature 3,092 bytes, commit 1,455,824 cycles, last byte 1,480,660 with the stall pattern (measured).
  - Icarus 12.0 RTL, same reduced parameters, `run_signer.sh --stall --seedcheck`: PASS, keygen 150,521 cycles, 3,092
    bytes equal the reference, commit 1,455,825, last byte 1,472,467, sweep 8,192 cycles back to idle, one done, no late
    output; after the stream a changed seed byte dropped keyValid and the sign was refused (code 3, no byte); 280 s wall.
    The bench now requires done (timeout is a failure), checks outLast only on the final handshake, stall stability of
    valid/data/last, a bounded return to idle after the stream, and no output after the last byte.
  - Icarus negative controls (same Verilog, same reference via `--ref`, `--inject N`; the injection changes the signals the
    bench observes, so it shows that the acceptance of the bench rejects the fault, not that the DUT has it): 1 done
    suppressed -> FAIL (done seen 0 times); 2 outLast early -> FAIL (outLast wrong, 2 cycles); 3 outLast never -> FAIL;
    4 busy stuck after the stream (sweep stall) -> FAIL (busy 20,000 cycles after the stream); 5 three late valid bytes
    after done -> FAIL (stream length 3,095, output after the last byte); 6 stale key after a seed load -> FAIL (keyValid
    still 1, sign not refused); 7 data flip while stalled -> FAIL (valid/data/last changed while stalled, 950 cycles).
    All seven exit with RESULT FAIL.
  - Icarus 12.0, official profile, **warm** run of this revision (generated Verilog sha256
    `deb9b0b6f84782fa2db928598b826b8f673b3296d22772b33df29b3f279b7bc9`, stall pattern, `--seedcheck`): all 6,772 bytes equal
    the reference stream, verifier reference `verify pk m sig` true; commit 11,804,281 cycles and last byte 11,840,738
    (identical to the earlier Verilog: the change adds no cycles to a sign); sweep 8,192; then the seed-change check
    (keyValid dropped, sign refused with code 3, no byte); wall 1,960 s (about 33 min). The kept memory and the key flag are
    set by backdoor (the keygen is not run in this simulation). Because `bIn` is no longer latched at sign, the warm
    backdoor now also sets the top's own b register (found by `run_signer.sh` as `KGB2`); a first warm attempt without it
    gave 1,195 wrong bytes in layer 2 (b = 0 in the top), a bench error, not a design fault. The profile cold run (about 4 h)
    was not repeated; the cold keygen path of this revision is covered by the reduced-parameter runs above.
- Measured vs estimate: the last whole-signer estimate (section 11) was about 12.3 M cycles (estimate); measured
  11.80 M at commit (0.96 of the estimate). The terms: digest 156,270 (estimate 0.16-0.18 M), FORS 6,535,950 (6.54 M),
  layers 0 and 1 2.61 M and 2.41 M (estimate 2.63 M each: the difference is the data-dependent encoding search, about
  1,760 and 60 attempts at 117 cycles, arithmetic from the unit costs), layer 2 72,658 (estimate 0.28 M: about 200
  attempts), copies and loads about 0.04 M (the 4-cycle-per-byte copy of 6,772 bytes is 27 k of that). So the sum of the
  unit costs predicts the whole run; the top adds about 0.4 % (arithmetic: 11,804,281 minus the sum of the unit
  measurements). The encoding searches are the data-dependent part: a different message changes the total by the
  counters of three layers (this vector: 1,760 / 60 / 200 attempts, estimate mean about 2,000 each). At 13.5 MHz the
  number is about 0.87 s per signature (arithmetic only: no frequency, fit or timing result exists for this design).
- Warm and cold are kept separate: warm = the sign above; cold adds the keygen (75,309,890 cycles at b = 10, baseline core,
  keygen-report) once per key.
- Not done (this unit): sharing of the seven sponges; the narrow core in the top; sweeping of the unit-internal and kept
  memories (gated only, table in item 3; a full clear is an open acceptance condition); the host frame of contract.md section 5 and the multi-key / counter-reservation rules; a pipelined copy (4
  cycles per byte); fit, timing, board; speed beyond the cycle counts above.

## 13. Sharing the sponge (stage C, partial)

See notes/pqc/shared-sponge.md: digest and FORS on one shared narrow sponge (JIT 37 checks, Icarus reduced run PASS, Lean transparency theorem of the arbiter, synthesis 67,098 LUT4 / 31,065 FF / 47 BSRAM against 77,607 / 32,503 / 47 unshared); the other five sponges are still private; not a fit.
Revision 2 (same note, section 10): all seven sponges on the one shared narrow sponge (JIT whole-signature 3,092 bytes equal, Icarus reduced PASS / mutate FAIL), the keygen kept memory as three 16,384 x 8 banks (BSRAM 47 -> 39), yosys 16.0 k LUT4 / 14.9 k FF / 39 BSRAM (measured), place and route failed (nextpnr 0.11.1: no legal placement at 96 % of the FFs; 0.9 did not finish), the 1.6x slower first byte (measured, JIT).
