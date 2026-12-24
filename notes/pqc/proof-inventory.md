# PQC signer: proof inventory and Tang Nano 20K fit plan

Issue sparkle-pqc-release, job pqc-demo-6abc. Base: branch `pqc/sign-demo` at `03e89c5d27a5f3a0cf0f1bcce807b11d3d39d68a`
(draft PR #262). Research and plan only: no design change, no build, no simulation was run for this note.

Labels used throughout:
- **read**: stated by a file I read in this job (cited), not re-run here.
- **measured**: a tool or simulation result recorded in an earlier note of this tree (cited; not re-run here).
- **estimate**: arithmetic from measured numbers.
- **proved** is used only for a Lean theorem (no `sorry`, no extra axiom) that is built by a build target. A test
  vector, a JIT run, an RTL run or a reading argument is never called proved.

Summary of the result (details below):
1. The official scheme has machine-checked theorems, but they are about the **specification** (security, correctness,
   costs). Nothing in this repository imports or builds them.
2. This repository contains **zero Lean theorems** about the leanSPHINCS reference, the Keccak/SHAKE reference or any
   PQC hardware unit (grep, section 2.1). Every link from the spec down to the Verilog is vector agreement.
3. The signer top does not fit the device (3.7x LUT, 2.1x FF, one BSRAM over; measured). The first plan is one
   shared narrow sponge; it needs a request/response port on every unit, and that port is also the first place
   where a real proof can be started.

## 1. The official specification

### 1.1 How it is pinned (read)

- Upstream repository: the lean-sphincs project, commit `8cc0d76056d9a102bb08fd245d96bb08e77b3e0a` (contract.md §1).
- **Not vendored.** There is no copy of upstream `formal/` in this tree, no `require` for it in `lakefile.lean`, and
  `lake-manifest.json` has no entry for it, for VCVio or for Mathlib (grep). The only upstream material in the tree is
  committed test data (vectors) and the `IP/PQC/LeanSphincs.lean` transcription, which cites `Spec.lean` line numbers.
- The `pqc/spec` and `pqc/ref` branches (tips `5ba8437e1` on `pqc/ref`; `pqc/spec` is merged into it) hold the contract
  note and the reference; neither holds upstream proofs.
- Upstream's own Lean toolchain (`formal/lean-toolchain`) is `leanprover/lean4:v4.36.0`, the same as this repository's
  `lean-toolchain`. So importing the upstream spec as a Lake dependency is not blocked by a toolchain mismatch; the
  cost is its dependency on VCVio (pinned there by revision) and Mathlib, which the root `lake build` of this
  repository deliberately does not pay for (compare the sidecar package `proofs/`, whose README says the same about
  Mathlib).

### 1.2 What upstream proves (read from upstream files at the pinned commit)

**Reproduced build (added after the first version of this note):** upstream `formal/` at
`8cc0d76056d9a102bb08fd245d96bb08e77b3e0a` was cloned outside this tree and built on the cluster with Lean v4.36.0
(`lake exe cache get` for Mathlib, then `lake build` of the default targets `leanSphincs`, `Checks`, `Tests`):
"Build completed successfully (11441 jobs)", 79 min wall (first build, no cache for VCVio and upstream `Proof/`).
`Checks` = `AxiomsCheck` + `StatementsCheck` with `warningAsError` (a `sorry` fails them), so the axiom sets in the
table below (`#guard_msgs` of `#print axioms`) and the headline statements are confirmed by our build of upstream, not
only read. `lake comparator` (`Challenge.lean`) was not run. This is a one-off reproduction; our CI does not build upstream.

Sources read: upstream `formal/README.md`, `formal/lakefile.toml`, `formal/Statements/{Correctness,Costs,Security}.lean`,
`formal/AxiomsCheck.lean`, `formal/Challenge.lean`, `formal/Scheme/Spec.lean` (306 lines).

| upstream theorem (file) | statement, short | upstream status |
|---|---|---|
| `correctness` (Statements/Correctness.lean) | for an adversarially chosen seed and message after q oracle calls, the signer returns a signature that verifies, except with probability q^2 / 2^436; "a signature that the signer returns always verifies" | proved by upstream; axioms `propext, Classical.choice, Quot.sound` (AxiomsCheck) |
| `unforgeabilityStandardUsers`, `unforgeabilityAutomatedUsers`, `multiUserUnforgeability{Standard,Automated}SignMode` (Statements/Security.lean) | SUF-CMA in the random permutation model, 159 bits (one user); multi-user variants | same |
| `fixedCostsStandardUsers`, `fixedCostsAutomatedUsers` | keygen at most 628,748 permutation calls, verify at most 920 (Standard) | same |
| `signingCostStandardUsers`, `signingCostAutomatedUsers` | a signature within 355,857 calls (Standard), except with probability (q+1)*2^-160 | same |
| `randomPermutationModelEquiv`, `..._prEvent`; `seedRecovery*`; `qrpmUnforgeability*`, `multiUserQrpmUnforgeability*` | model equivalence, seed recovery, quantum-oracle variants | same (AxiomsCheck lists the first ones; `Challenge.lean` states 17 headline theorems) |
| `Spec.keygen`, `Spec.sign`, `Spec.verify` | the executable algorithms | AxiomsCheck asserts they depend only on `propext, Quot.sound` (not `Classical.choice`) |
| `Challenge.lean` | restates the 17 headline theorems **with `sorry`** on purpose, for the sandboxed `lake comparator` check against `Proof/` | stated, not proved there; its own file is excluded from `defaultTargets` and from `AxiomsCheck` (lakefile comment) |
| Tests (`formal/Tests/*.lean`) | Keccak-256 and SHAKE256 known answers, the two official signature triples and negatives, `#guard` | checked by upstream's `Tests` library; these are vectors, not theorems |

Reading of the table:
- **Proved upstream, about the spec:** security, correctness (probabilistic), cost bounds. Upstream's CI claim is that
  `lake build`, `AxiomsCheck`, `StatementsCheck` and `lake comparator` pass. I did not check upstream's CI.
- **No statement about hardware, about another implementation, or about byte-for-byte equality with any other code.**
  The spec's executable `sign` is the object our units must equal; upstream proves properties of it, not that
  anything equals it.
- **Stated but not proved (in the sense of this note):** `Challenge.lean` (by design). Nothing else in the files I
  read is left unproved; I did not read `Proof/` (so I do not know of other `sorry` there; upstream's AxiomsCheck
  says there is none that reaches the headline theorems or any module of the library).
- **Tested only:** the official vectors (two triples in `Tests/Spec.lean`, the Keccak/SHAKE known answers, and the ten
  Foundry vectors in the EVM tests, contract.md §1). Concrete Keccak-f is part of the spec's `Scheme/Keccak.lean`
  (a spec of Keccak-f, Keccak-256 and SHAKE256, per upstream README); the random-permutation model is used for the
  security theorems. So **the theorems are stated over a model with a permutation oracle, while our hardware computes
  the concrete Keccak-f**: instantiating the oracle with the concrete permutation is a modelling step that the security
  theorems do not cover and that this repository does not claim to cover.
- **Does our build check them?** No. `.github/workflows/ip-tests.yml` builds only `lean_exe` test targets; the
  `lean_lib IP.PQC` of `lakefile.lean:2512` contains no upstream code. No workflow I found builds upstream `formal/`.

## 2. Reference port

### 2.1 What exists (read)

- Lean: `IP/PQC/LeanSphincs.lean` (261 lines), `IP/PQC/Shake256.lean` (53), over `IP/Crypto/Proof/Keccak256.lean`
  (236, the concrete `keccakF`, `padEthereum`, `keccak256OfBytes`). Header of LeanSphincs.lean: "line-by-line
  transcription of `formal/Scheme/Spec.lean`", "it is not itself a proof of equivalence with Spec.lean".
- Lean test side: `Tests/PQC/LeanSphincsRef.lean`, `Tests/PQC/HashKat.lean`, `Tests/PQC/FoundryVectors.lean`,
  `Tests/PQC/SignerRef.lean` (`refSign`, a dump/verify tool; a reduced-parameter variant).
- Python: `scripts/pqc/rtl_sim/pqc_ref.py`, `kept_image.py` (independent keygen/kept-memory image) and
  `scripts/pqc/sign_demo.py` (verifier written for the demo, sign-demo.md §3).
- Theorem count: `grep -nE '^\s*(theorem|lemma)|sorry|axiom'` over `IP/PQC/*.lean`, `IP/Crypto/Keccak256*.lean`,
  `IP/Crypto/Proof/Keccak256.lean` returns **no match at all** (read at `03e89c5d`). The file named `Proof/Keccak256.lean`
  is a pure definition file; "Proof" is a directory name, not a claim. The only theorem files that mention hashing
  neighbours are the P-256 / Ed25519 field files, which are unrelated to PQC.

### 2.2 Per function: proved equal to the spec, or vector agreement only

| our function | spec function | status | evidence |
|---|---|---|---|
| `keccakF` (permutation) | upstream `Scheme/Keccak.lean` Keccak-f | **vector only** | known answers copied from upstream `Tests/Vectors.lean` in `Tests/PQC/HashKat.lean` (pqc-hash-kat-test, CI group `pqc`); no theorem; different code and a different language of definition (BitVec lanes vs upstream's) |
| `keccak256OfBytes`, `padEthereum` | upstream Keccak-256 | vector only | same test, boundary lengths around 136 B |
| `Shake256.sponge` | upstream SHAKE256 | vector only | same test, with mutated controls (lakefile comment at pqc-hash-kat-test) |
| `th`, `chain`, `wotsPk`, `wotsCounter`, `digits`, `wotsSign`, `signLayer`, `forsSign`, `randomizer`, `digest`, `position`, `keygen`, `verify`, `sign` (all in LeanSphincs.lean) | the same-named `Spec.*` | **vector only** | pqc-leansphincs-ref-test on the two official triples (`full` also runs Standard keygen + sign and compares all bytes); pqc-foundry-vectors-test: ten valid vectors with one-bit-flip controls (both in CI group `pqc`). The ten vectors only exercise `verify`; `sign` is compared byte for byte on the official vector (6,772 B equal, sign-demo.md) |
| the whole Standard `sign` | `Spec.sign` | vector only, **one** message/key | contract.md §6 lists more intended cases; the committed official vector is the only full-signature comparison I found. Randomizer and counter searches are data dependent: the single vector pins 1,760 / 60 / 200 attempts (signer-plan.md §12); other counter values are covered only by reduced-parameter and unit tests |
| Python `pqc_ref.py`, `kept_image.py`, `sign_demo.py` | Spec / the Lean reference | vector only | they agree with the Lean reference on the same vector and on the 2,060 kept entries (keygen-report.md); an independent implementation, which is why it is useful as a cross-check, and it is not a proof |

Missing link L1 (spec ↔ reference): **no theorem exists**. The reference reads like the spec, but nothing is
checked by the kernel.

## 3. Hardware units

Meaning of the columns: "JIT" is the Lean-generated simulation of the same Signal IR (`#sim`/JIT in `Tests/PQC/*JIT.lean`),
so it checks the Signal definition against the reference but shares the compiler with the Verilog. "RTL" is Icarus 12.0 on
the generated Verilog (not independent of the generator either, but independent of the Lean-side simulator).
No unit has a Lean theorem about its Signal semantics. No gate-level or formal equivalence check of generated
Verilog against the Signal semantics exists in this tree (none cited in any pqc note).

| unit (file) | spec function | proof status | evidence (measured; not re-run here) |
|---|---|---|---|
| Keccak-f baseline `keccakF1600HW` (`IP/Crypto/Keccak256HW.lean`) | Keccak-f[1600] | vector only | `Tests/IP/Crypto/KeccakFHWJITTest.lean`, `Keccak256HWTest.lean`; no theorem in the file |
| Keccak-f narrow `Keccak256Narrow` (candidate, unapproved) | Keccak-f[1600] | vector only | `keccakf-narrow-jit-test`: 19 states vs `keccakF` and vs the baseline core; Icarus on the generated Verilog (`scripts/pqc/rtl_sim/keccak_narrow.sh`) (keccak-narrow.md). The one-start-while-busy contract is by reading (sponge-narrow.md §1), no assertion in RTL |
| Sponge `SpongeHW` / `SpongeHWNarrow` | Keccak-256 and SHAKE256 absorb/squeeze | vector only | pqc-sponge-hw-jit-test, pqc-sponge-hw-narrow-jit-test: every block boundary, leanSPHINCS sizes, stalls, back to back, wrong-domain-byte control, vs `Shake256.sponge` (CI groups `pqc`, `pqc-narrow`); Icarus (`run.sh`/`tb.sv`) |
| `WotsHW` (wots pk) | `wotsPk` | vector only | pqc-wots-hw-jit-test (CI `pqc`), narrow variant in `pqc-narrow`; Icarus `run_wots.sh`: 73,371 cycles per `wotsPk`, equal to JIT (keygen-report.md) |
| `WotsSignHW` | `wotsSign` / `chain` | vector only | pqc-wots-sign-hw-jit-test (CI `pqc`); no RTL run of its own that I found |
| `WotsEncodeHW` | `wotsCounter` / `digits` | vector only | pqc-wots-encode-hw-jit-test (CI `pqc`); counters 31, 189, 197, 818, 1286 seen (signer-plan.md §8) |
| `DigestHW` | `randomizer`, `digest`, `position` | vector only | pqc-digest-hw-jit-test (CI `pqc`) |
| `ForsSignHW` | `forsSign` | vector only | pqc-fors-sign-hw-jit-test (CI `pqc`) |
| `HtLayerHW` | `signLayer` | vector only | pqc-ht-layer-hw-jit-test (CI `pqc`), reduced and profile height |
| `KeygenHW` (baseline; narrow = `KeygenHWNarrow`) | `keygen S b` | vector only | JIT at b = 1, 2, 3 (`pqc-keygen-hw-jit-test`, narrow: `pqc-keygen-hw-narrow-jit-test`); Icarus b = 10: 75,309,890 cycles, pk and the 2,060 kept entries equal the Python reference (keygen-report.md). **Neither keygen JIT target is listed in `ip-tests.yml`** (grep: no `keygen` in the workflow), so CI does not run them |
| `SignerTopHW` | `sign` (Standard profile with a pre-made key) | vector only | pqc-signer-top-hw-jit-test (CI `pqc`) at reduced parameters; Icarus at the profile, warm: 6,772 bytes equal the committed official signature, verifier accepts; whole-top over UART, warm and cold (sign-demo.md, commits `6b61ae03e`, `03e89c5d`). One key, one message |
| `VerifierHW` / `VerifierFrame` (+ narrow) | `verify` and the frame of contract §5.1 | vector only | official triples and the ten Foundry vectors plus a flipped control (CI `pqc`, `pqc-narrow`); Icarus frame bench, 16 vectors and 3 error cases; whole-top RTL is only for the sign top |
| `pqc_sign_frame.v` (hand-written Verilog, not Sparkle-generated) | frame of contract §5.1 (SIGN subset) | none | Icarus whole-top test, error frames with a stub signer (sign-demo.md §2); not generated, so no Signal semantics exists for it at all |
| board top, reset gate (`io-boundary-top.md`) | not a spec function | structural check | the I/O boundary checker C1, C2, C5, C6 on the synthesised netlist; C6 "gate proved" is a checker result on the netlist (a script, not a Lean theorem) and the checker's own review (PR #239) is open. Not part of the spec chain |

What is "proved" in the hardware column: nothing, in the sense fixed at the top. The generic Sparkle theorems that exist
(`Sparkle/Verification/SignalDSLProps.lean`: for example `alu_signal_add`; `SparkleProof/Core.lean`) are about other
circuits and a different layer, and none mentions a PQC unit. They do not make a PQC unit proved.

## 4. The chain from the spec to the Verilog, with the missing links

```
L0  upstream spec (Spec.keygen/sign/verify; theorems about it)       proved upstream; not built by us
 |  L1  spec == our reference (IP/PQC/LeanSphincs.lean)             MISSING (vectors: 2 official triples + 10 Foundry, 1 full sign)
L1' our Keccak-f / SHAKE256 reference == spec's Keccak-f / SHAKE    MISSING (known answers only); the spec's theorems are
 |                                                                   over a permutation oracle, ours is the concrete Keccak-f
 |  L2  unit Signal semantics == reference function                 MISSING for every unit (JIT vectors only)
 |       (needs: the Signal semantics of each unit, i.e. a proof about a sequential FSM of 150-390 lines, generated by
 |        a Python script; and a handshake/latency contract per unit, which today is prose in the notes)
 |  L3  generated Verilog == Signal semantics                       MISSING (no per-design equivalence check; no
 |       general compiler-correctness theorem is claimed by any pqc note; Icarus runs are tests)
 |  L4  Verilog -> bitstream -> board                                NOT DONE (no bitstream for the signer; no flashing)
 |  L5  hand-written frame / board top / reset gate                  outside the Signal chain (checker + simulation only)
```

Additional gaps that are not links but matter for any "equal to the spec" statement:
- **Only one full-sign vector.** Counters and attempt counts depend on the message; the signature of one message is
  equal. Randomizer and counter search termination (`attempts` status) is tested with a reduced `attemptCap`, not proved.
- **Generated code.** The unit files are generated by `scripts/pqc/gen_*.py`; any proof must be about the generator's
  output (or the generator would have to be proved). A proof over the committed `.lean` is reproducible only as long as
  the committed file equals the generator output, which the generators' "reproduce byte for byte" option checks for the
  narrow variants (sponge-narrow.md).
- **What the headline upstream theorems would give even if all links existed:** the signature our hardware outputs would
  be the one the spec's `sign` returns, hence valid for `verify` (upstream `correctness`: "a signature that the signer
  returns always verifies"). Security of the output requires the model-to-concrete step of L1' to be accepted, which is
  upstream's modelling choice, not ours.
- **A weaker, cheaper end-to-end check that does exist:** an independent verifier (the Lean `verify`, the Python
  verifier) accepts the produced signature and rejects bit flips (measured, sign-demo.md). It detects a wrong
  signature for the tested inputs; it does not prove the unit correct for others.

Ranking of the missing links by how much each can be attacked with the current infrastructure (estimate, judgement):
L1 and L1' are pure functional programs in the same Lean version as upstream, so they are the cheapest to start
(import upstream, prove equality of functions). L2 is a proof about Signal FSMs; the cheapest start is an interface
lemma (a handshake/arbiter) rather than a whole unit. L3 needs either a compiler-level theorem or a per-design
equivalence check outside Lean; no decision on the route is made in this note.

## 5. Fit plan for the GW2AR-18

Device (GW2AR-LV18): 20,736 LUT4, 15,552 FF, 46 BSRAM (18 kbit, 2,304 B each), 48 MULT18X18.

### 5.1 Area measured so far (all yosys `synth_gowin` unless said otherwise)

| item | LUT4 | FF | BSRAM | source |
|---|---|---|---|---|
| baseline Keccak-f core alone (wrapper) | 6,428 to 6,448 | 1,671 to 1,680 | 0 | fit-report.md; did **not** route in 15 and 60 min caps |
| narrow Keccak-f core alone (wrapper) | 5,594 | 3,444 | 0 | fit-report.md; 15 min router2: not routed (171 overused wires, falling) |
| baseline sponge + core (wrapper) | about 10,800 | 3,300 | 0 | fit-report.md; did not route in 60 min |
| **narrow sponge + core (variant A, wrapper)** | **9,895** | **5,082** | 0 | fit-report.md:253,303: **routed, 184 s, Fmax 96.77 MHz** (nextpnr 0.9, one seed; nextpnr's own estimate, not a measured clock) |
| VERIFY-only board top on the narrow core | 10,168 (49 %) | 6,065 | 4 | fit-report.md:351,376: routed, 13.5 MHz met |
| keygen unit, narrow core, **b wired to 2** (wrapper) | 9,172 | about 6,100 (about 1 k above the 5,082 sponge+core, keygen-report.md:390) | 33 | keygen-report.md:16: routed Fmax 116.54 MHz. Not a b = 10 result: its kept array at b = 10 is 33 BSRAM by the separate mapping measurement |
| signer top, 7 baseline sponges, whole (`signerProfile`) | 77,556 | 32,496 | 47 | sign-demo.md §1: does **not** fit (3.74x, 2.09x, one over) |
| same, full board top (`pqc_sign_top`, `-nowidelut`) | 71,770 | 32,655 | 47 | sign-demo.md §1: 3.46x, 2.1x |
| signer top without the 7 sponges (control + feeders) | about 2k to 3k | not separated | most of the 47 | **estimate**: 77,556 - 7 x 10,800 is about 2,000; sign-demo.md says about 3k |

Per-unit breakdown inside the signer netlist does not exist (the generator inlines all units, sign-demo.md §1); unit
rows in the budget below are therefore estimates, except the sponge/core rows.

### 5.2 Budget per unit for the shared-sponge design (estimate, arithmetic from the table above)

| block | LUT4 | FF | BSRAM | basis |
|---|---|---|---|---|
| one narrow sponge + core | 9,900 | 5,100 | 0 | measured wrapper (above) |
| request/response port and arbiter (new) | 300 to 800 | 100 to 300 | 0 | **estimate**: a 1,600-bit state is not duplicated; the port carries a byte stream (8 data + control), so the cost is selects on about 20 signals per client and a grant register; 7 clients |
| keygen control + tree/kept addressing | 800 | 600 | 33 (kept 41,392 B, measured mapping) | estimate from the keygen wrapper minus sponge+core |
| WOTS / chain / encode / digest / FORS / layer sequencers, scratch, signature buffer | 1,200 to 2,200 | 1,500 to 2,500 | 1 + 1 + 3 + 1 (= 6) | signer-plan.md §2 memory table (estimates); remaining difference of the 77.6k/32.5k totals |
| frame, UART, reset gate, PLL top | 1,800 | 1,600 | 0 | fit-report.md: verifier + frame + UARTs about 1.8k LUT; whole VERIFY top FF 1.6k outside the core |
| **total (estimate)** | **about 14,000 to 15,500 (68 to 75 %)** | **about 9,000 to 10,500 (58 to 68 %)** | **about 39 to 42** | sum of the rows; margin of about 5k LUT for routing |

Two things to keep apart: this sum fits the device as arithmetic. Whether it **routes** is open: the narrow core alone
did not complete routing in 15 min; sponge + narrow core did (184 s); the board top at 49 % did; a 75 % design with a
33-block kept memory has no routed precedent.
Current measured BSRAM of the unshared top is 47 (one over). Sharing the sponge does not change BSRAM by itself; the
estimate of 42 above (not 47) assumes the signature buffer and scratch are re-packed as in signer-plan.md §7 / §2. The
three-way 16,384-deep kept packing named there (about 8 BSRAM less, estimate) is the available lever if 47 stays.

### 5.3 Candidates

**Candidate A (priority): one shared, time-multiplexed narrow sponge.**
- Design: every unit's `spongeHW` instance is replaced by a port (`req valid/ready, mode, byte in, last` ->
  `resp byte valid/ready`, `busy`). The units already run one after another in `SignerTopHW` (digest, FORS, layers;
  keygen idle during a warm sign; sign-demo.md §1), so the arbiter never has two live requests; it can be a priority
  mux with an "owned until last response byte" grant. The combinational loop through the sponge is the real work: the
  Signal DSL needs a register on the loop (as the keygen read loop needed `kdR`, signer-plan.md §12).
- Area: section 5.2 (**estimate**, 14 to 15.5k LUT, 9 to 10.5k FF, 39 to 42 BSRAM).
- Cycles (**estimate**, arithmetic from measured numbers): warm sign today 11.8 M signer cycles on the baseline
  core with seven sponges (measured, sign-demo.md). The narrow core adds 76 cycles per permutation (measured,
  sponge-narrow.md); with about 85 k permutations (contract.md §4, a count taken from the spec, not from a trace)
  that is +6.5 M, so about 18.3 M cycles, about 1.4 s at 13.5 MHz and about 0.19 s at 96.77 MHz if that estimate of the
  clock held for the whole design (it is nextpnr's estimate for the wrapper only). Per-request handshakes add a few
  cycles each (about 1 to 3, estimate) over about 85 k requests: below 0.3 M. Cold keygen: 75.3 M measured with the
  baseline core; narrow `wotsPk` is 119,959 against 73,371 cycles (measured, keygen-report.md), so keygen is about
  123 M cycles (estimate), about 9.1 s at 13.5 MHz, about 1.3 s at 96.77 MHz. The 100 ms and 1 s targets are not met
  by this arithmetic at any of these clocks; they stay unmeasured targets (contract.md §4).
- Proof path (what must be proved to connect it to the spec): (a) per unit, L2 with the sponge replaced by an abstract
  service: "given a service that answers each request with `Shake256.sponge` of the bytes sent, the unit's output equals
  the reference function" (this is also the cheapest L2 target because the 1,600-bit state is out of the unit's
  proof); (b) the sponge, once: its Signal semantics equals `Shake256.sponge` (the largest single obligation; vectors
  today); (c) the arbiter/port: **transparency lemma**, for a sequence of non-overlapping requests the response stream
  seen by a client equals the stream of a private sponge (state reset between requests); (d) L1, L1', L3 as in section 4.
  Link (c) is new work that the unshared design never needed, and it is exactly the "state correspondence before and
  after sharing" the review asked for.

**Candidate B: kept memory and buffers in BSRAM (already the plan; not a separate design).**
- Keep the 41,392 B kept array in 33 BSRAM (measured mapping), signature buffer 3, scratch 1 + 1 + 1. Memory waits
  already appear as fixed read latencies (2 to 3 edges, measured, keygen-report.md and signer-plan.md §12).
- Proof path: the memory is a read/write array with a latency; the lemma needed is "a read returns the last write"
  (for the layer read of kept nodes, with the stated latency). Generic and small compared with the units; no theorem
  exists now.

**Candidate C (comparison only): a small microcontroller sequencing the units.**
- Contract check, stated first. contract.md §5.5: "The CPU or host only moves bytes in and out and checks results against
  the reference. No part of signing or keygen is offloaded to it." A CPU that only issues "start unit X, wait for done,
  copy N bytes" commands and executes **no hash arithmetic** moves the sequencing of the scheme into software.
  Sequencing includes data-dependent decisions of the scheme itself: the randomizer search (loop until the leaf index
  is below 2^b, about 1,024 tries expected), the WOTS counter search (loop until the digit sum equals 375), the
  split of the digest into FORS indices and layer positions, the treehash order, and the `attempts`/`limit` status.
  If every such decision stays in hardware and the CPU only sees opaque go/done/status bits and fixed lists of
  transfers (a replayed command list with no branch on any hash-derived data), it is arguably inside the contract.
  If the firmware branches on a hash-derived value or computes an index or a digit sum, **it is a contract change**.
  I did not decide this; it is the user's decision, and no decision file was written in this job.
- Area (**estimate**, no soft core of this tree was synthesised for this purpose): the repository has an RV32 core
  (`IP/RV32/Core.lean`, 551 lines) of unknown LUT count in this flow; a minimal RV32I plus 1 to 2 BSRAM of firmware is
  commonly 2k to 4k LUT; so total about 16k to 20k LUT with one narrow sponge (77 to 97 %). It saves nothing on the
  sponge, which is the dominant block, and it does not shrink the unit sequencers unless they are moved into firmware
  (which is the contract question above). It is a smaller-area option only if units are replaced by firmware, i.e. only
  if hash-derived control moves into software.
- Cycles (estimate): sequencing overhead of firmware commands per permutation request is dominated by the 101-cycle
  narrow permutation; if the CPU drives per-block requests it could add tens of cycles each, i.e. a 20 to 50 % slowdown
  over A; if it drives whole-unit commands the overhead is small. Not measured.
- Proof path (what must be proved on top of A): the ISA semantics of the core, the firmware (a verified compilation of
  a small program, or a hand-checked command list), the bus/MMIO contract between CPU and units, and a theorem that
  the program's effect equals the spec's control flow. None of these exist for the RV32 core of this tree as far as
  I read (the generic `SignalDSLProps` theorems cover ALU operations only). So C is strictly more proof work than A:
  everything in A, plus the CPU/firmware layer. Recommendation: do not start C unless A cannot fit; if it is needed, the
  command-list-with-status-bits form is the only one I would present to the user as inside the contract.

### 5.4 Fit risks that decide between A and C (read from the notes)

- Routing of the 1,600-bit state is the demonstrated pain point; the narrow variant moved the wrapper from "not routed"
  to "routed" at the sponge level. A 70 % design is untested.
- BSRAM is nearly full (47 of 46 measured unshared; about 42 estimated shared).
- Timing: no whole-signer clock exists; 96.77 MHz is for the wrapper.

## 6. First small unit to build next

Goal: the smallest step that reduces area and also creates the first real proof in the chain.

**`SpongePort`: a two-client arbiter in front of one sponge, used by `DigestHW` and `ForsSignHW`** (two of the seven
sponges; they run one after another in the sign sequence, signer-plan.md §12).

Why this one:
- It removes one sponge (**estimate**: about 9.9k LUT on the narrow core, about 10.8k on the baseline) without touching
  the unit algorithms.
- It forces the interface decision (request/response protocol, grant until last byte, one register on the loop) that
  every later sharing step needs; if it is wrong, only two units change.
- Its proof obligation is the arbiter transparency lemma (5.3 A (c)), which is small, sequential, and independent of
  Keccak, so it is the first theorem the PQC chain can have.

Plan:
1. Write the port protocol as a short spec (state, transition, the lemma statement), reviewed before code.
2. Generator change (`scripts/pqc/gen_digest_hw.py`, `gen_fors_sign_hw.py`): an option that replaces the internal
   sponge by the port, default off, with the off output byte-equal to the committed file (the same discipline as
   `--core narrow`, sponge-narrow.md).
3. Tests (JIT, `kjob lake exe`): the existing `pqc-digest-hw-jit-test` and `pqc-fors-sign-hw-jit-test` run unchanged
   against the shared top: outputs equal the reference and the cycles equal the unshared cycles plus the handshake
   latency (record the difference). New: a sequence that interleaves requests of both clients (digest, then FORS, then
   digest) to show state does not leak between clients. Controls: (a) a mutated arbiter that grants a second client
   while the first has not sent its last byte must fail the test; (b) a flipped bit in the response must fail.
4. RTL: the same shared top through Icarus with the existing `run_*.sh` runners; yosys `synth_gowin` of the pair
   before and after, to turn the saving estimate into a measured number.
5. Proof (Lean, in the same change if possible): the transparency lemma over the Signal semantics of the arbiter, with
   the sponge as an abstract service (a relation on request/response streams, assumption stated explicitly and
   discharged later by link L2(b)). No `sorry`, `#print axioms` recorded, a build target in CI.
6. Only then extend to the other five sponges, and start L1 (import the upstream spec as a dependency and prove the
   reference equals `Spec.verify` on the pure functions, the cheapest link).

Not in this step: the narrow core in the top, the 33-BSRAM re-packing, a clock or timing claim, any board work.

## 7. Not done by this note

- No upstream build: upstream theorem statuses are as read from its files at the pinned commit.
- No `Proof/` directory of upstream was read, so internal `sorry` or axiom use there other than what AxiomsCheck
  states is unchecked by me.
- No synthesis, simulation or JIT run in this job; all "measured" numbers are from earlier notes at the cited commits.
- Area of the per-unit rows in 5.2, the arbiter cost, the soft-core size, and all cycle conversions are estimates.
- The contract question of candidate C is not decided.
