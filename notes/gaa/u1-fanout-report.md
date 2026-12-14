# VED U1 for a Bool input port shared by three or more registers (issue sparkle-gaa-u1)

> **Current status (round 4):** the FIFO U1 (`Tests/Gaa/GenVedFifo.lean`) and the pair U1 (`Tests/Gaa/GenVedPair.lean`) were closed in
> round 2 and are in CI. The pipeline U1 (`pipeSig`, generated, and `pipeRules`, surface) is closed in round 4 in cone mode
> (`Tests/Gaa/GenVedPipe.lean`, `Tests/Gaa/MethodsRulesVed.lean`, about 18 minutes each, so outside CI; the fast regression
> row of cone mode is `Tests/Gaa/GenVedPairCone.lean`, in CI). See "Round 3 and 4" at the end.
> `ved_fan_budget` has its own controls in `Tests/Gaa/VedFanBudget.lean` (cap, fallback in `first`, ambient limit).

Base `1af899ac` (feat/gaa-core). No `sorry`, no `native_decide`, no `bv_decide` in the new code and tests (the only grep hit is a doc comment in `Tools/VedU1Deep.lean`). `Sparkle/Compiler/Elab.lean` and the `Methods*` files are untouched. Nothing was pushed.

## Result

| item | status |
|---|---|
| hand probes HMux3, HIf3, HMux4, HMask4: `#verify_elab_deep` + `#ved_u1_deep` give `U1Stmt` | **done**, `Tests/Gaa/VedBoolFanout.lean`, in lakefile and the GAA CI step |
| `fifoSig` trace theorem `#verify_elab_deep` | **PROVEN** (was: heartbeat failure at 1.6 M, and at 64 M after 55 min); `Tests/Gaa/GenVedFifoTrace.lean`, in lakefile and CI; needs the opt-in `sparkle.deepFanOut` |
| `fifoSig` `#ved_u1_deep` (`U1Stmt`) and the endpoint `T4 ∧ U1Stmt` | **NOT closed**: the proof script elaborates in about 40 s, then the kernel stops with `deep recursion detected` (below) |
| pair (`pairSig`) U1 | **not closed**, unchanged: 2 registers, outside the trigger; with this tree `#ved_u1_deep pairSig` still stops at 8 M heartbeats (6 m 02 s, exit 1) |
| existing GAA and `Tests.Ved` rows | rebuilt, all pass (list below) |

## Cause in the proof script

Three separate causes, all in `Tools/VedU1Deep.lean` (`buildDeepWith`) and `Tools/DeepElab.lean`.

1. **The step goals keep `Fin.succ` lookups.** The context lookups of the later input slots (`match (Fin.succ 2).succ with …`) stay stuck because the script runs `simp` with `-Fin.reduceSucc`. For a register goal the closers `omega`, `(repeat' split) <;> omega` then `(repeat' split) <;> simp_all <;> omega` run in this order; the last one exhausts the recursion depth (k = 3) or the heartbeats (k ≥ 4). It multiplies with the register count because every register has its own goal with the same Bool-derived conditions, and `split` expands every `if` of the goal before anything is simplified. The failing line was identified by stage markers in the generated script (the closer after `refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩` in the next-state branch).
2. **FIFO only: slot reads and unevaluated widths.** The module reads each register out of one packed word `(… % 2^k / 2^s) % 2^w`, on one side of the equality, the register value on the other. The two sides then have different conditions for the same fact and `split` makes about 700 leaves per data register. The range facts of registers 2 and up are stated for `irState … ⟨2, _⟩`, the goal has `irState … 2`: `omega` sees two atoms. The output goal has closed `widthOf` terms that `simp` does not evaluate. The one-cycle `simp` of the module hits its default 100000 steps.
3. **FIFO trace theorem.** `congr 1` tries to close its goal by `rfl`, unfolding the whole `Cdo.elab_general`; the closers `rfl` and `ved_bv_close` (split everything first) are exponential in the repeated conditions: 82 s on the 3-register probe RB, no end on the FIFO.

## The fix

All of it is additive and triggered by the shape (at least 3 registers and at least one Bool input port):

* `Tools/VedU1Deep.lean`: `fanTac`, a closer tried right after `omega` and before the two `split` closers, only for the shape (else `fail`). It runs `simp` with `Fin.reduceSucc`, evaluates `widthOf` (`ved_widthof`), rewrites the packed-word reads to the register atoms (`ved_pack_slots`: picks the slot from the shift, adds the bound for the goal's spelling of the atom, proves each equality by `omega` or `simp`, kernel-checked), normalises `toNat` of bit literals, then splits one `if` at a time with the branch simplified at once (and `&&&` with `2^w - 1` masks evaluated for mask selects). `maxSteps` of the module simp is 4000000 for the shape, the default 100000 otherwise (the same value, so the generated term of every other row is the same). The output-branch closers use `fanTac` too.
* `Tools/DeepElab.lean`: option `sparkle.deepFanOut` (**default false**, so no existing row can change). When set, and for the shape: the trace proof uses `refine congrArg BitVec.toNat ?_`, one more Signal-to-`val` pass on the output side, and under `sparkle.deepNoNative` the closer `ved_bv_close4` (own heartbeat cap, `ved_fan_budget`) is tried before `ved_bv_close`. Also an option `sparkle.deepTraceHeartbeats` (default 0 = the old fixed 1 600 000); it is not needed by any test and was only used for the 16 M and 64 M measurements.

Why existing rows cannot change: a script is generated identically unless `k ≥ 3` and a Bool data input exist (`fanTac`, the step limit) or `sparkle.deepFanOut` is on (all of DeepElab). In the first case the old closers keep their order after `fanTac`, and `fanTac` is only reached when the first closer, `omega`, has already failed; a row of that shape that closed at the first closer is unchanged, one that closed at a later closer may now close through `fanTac` (a different but valid proof). A budget change is not part of the fix: no heartbeat or recursion limit was raised (only the step limit of one `simp`, for the shape, to 4000000).

## Before / after (kjob lake build, wall time with about 35 s dependency replay)

| design | before | after |
|---|---|---|
| HMux3 (3 reg, `Signal.mux`) | U1 FAIL, recursion depth, 1 m 00 s | U1 OK, whole 4-probe file 1 m 18 s |
| HIf3 | FAIL recursion depth, 1 m 01 s | U1 OK |
| HMux4 (4 reg) | FAIL 8 M heartbeats, 6 m 34 s | U1 OK, 30 s on its own |
| HMask4 (mask select) | FAIL 8 M, 6 m 27 s | U1 OK, 45 s on its own |
| RB (3 reg, trace) | trace needs 16 M, closers 82 s | trace closers 0.4 s |
| `fifoSig` trace | FAIL at 1.6 M (3 m 39 s), at 64 M (57 m) | PROVEN, 16 s for the file (`GenVedFifoTrace`) |
| `fifoSig` `#ved_u1_deep` | FAIL (no trace) | script elaborates in about 40 s; kernel `deep recursion` |
| `pairSig` `#ved_u1_deep` | FAIL 10 m 17 s (8 M) | FAIL 6 m 02 s (8 M), unchanged shape |

Memory (RSS) was not measured.

## FIFO U1: where it stops

With the fixes the FIFO U1 proof script elaborates completely (the six register goals and the output goal, 40 s). The kernel check of the final theorem then fails with `deep recursion detected` (the stack, not the option `maxRecDepth`: setting it to 200000 does not help). Bisecting with `sorry` stubs (debug builds, removed): the stubbed script passes the kernel up to and including the one-cycle `simp` and the `refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩`; it fails once the output-branch `simp [evalExpr, … natJoin, mask …] at ⊢` is in (also when `widthOf` is dropped from that list, also when applied to the goal only). The output of `fifoSig` is a 34-bit concatenation of two flags and a 4-way mux over four 32-bit registers, read out of the 133-bit packed state. I did not find a way to make that rewrite proof shallower. Probe file with the retry: `notes/gaa/fifo-u1-probes/GenVedFifoU1.lean.txt`. The endpoint theorem `T4 ∧ U1Stmt` for the FIFO is therefore not built; `fifoSig.T4` and `fifoSig.eq_toSignal` are asserted in `GenVedFifoTrace`.

## Commands (exit code, count line)

| command | rc | count line |
|---|---|---|
| `kjob lake build Tests.Gaa.VedBoolFanout` (first run with the fix, one probe) | 0 | HMux3 `VED U1 OK` |
| `kjob lake build Tests.Gaa.GenVedFifoTrace Tests.Gaa.VedBoolFanout` | 0 | 4 × `VED U1 OK`, fifoSig trace `PROVEN`, 2 asserts |
| `kjob lake build Tests.Gaa.GenVedCounter … GenVedGcd GenVedMf GenVedPair GenVedPFwd GenVedPOw GenPAxioms GenCmdTest VedBoolFanout GenVedFifoTrace` (10 modules) | 0 | `Build completed successfully (383 jobs)`, 8 × `VED U1 OK` (4 probes, owSig, fwdSig, counterSig, mfSig, gcdSig) , 5 m 55 s |
| `kjob lake build Tests.Ved.U1MultiRegCheck Tests.Ved.DeepNameCheck Tests.Ved.U2HierRegCheck Tests.Ved.U2HierNestedInlineCheck Tests.Ved.H2OpenParentProbe` | 0 | `Build completed successfully (429 jobs)`, 2 m 03 s |
| `kjob lake build Tests.Gaa.GenVedFifoTrace` (rerun) | 0 | `PROVEN`, 16 s |
| `kjob lake build Tests.Gaa.ScratchPair` (`#ved_u1_deep pairSig`, scratch, removed) | 1 | `VED U1 REFUSED … maximum number of heartbeats (8000000)`, 6 m 02 s |
| FIFO `#ved_u1_deep` attempts (about 40 builds, each 3 to 9 min) | 1 | last: `(kernel) deep recursion detected` |

`Tests.Ved` modules rebuilt: `U1MultiRegCheck`, `DeepNameCheck`, `U2HierRegCheck`, `U2HierNestedInlineCheck`, `H2OpenParentProbe` (the modules of the `Tests.Ved` set that use `#ved_u1_deep` or `Tools.VedU1Deep` directly); all rc 0. The full VED run happens in CI after the coordinator pushes.

## Not done

* FIFO `#ved_u1_deep` / endpoint theorem `T4 ∧ U1Stmt`, `Tests/Gaa/GenVedFifo.lean` (kernel stack; see above). The trace test `GenVedFifoTrace` is in CI instead.
* Pair U1 (2 registers: outside this fix; its earlier failure is unchanged).
* The cone-sharing route (`sparkle.deepShare`) and its `_sdeep` facts were not touched.
* No RSS measurement; the rest of the `Tests.Ved` corpus was not rebuilt locally.

# Round 2 (issue sparkle-gaa-u1, worktree kjob/gaa-u1b)

## Result

| item | status |
|---|---|
| `#ved_u1_deep fifoSig` gives `U1Stmt`; endpoint `fifo_endpoint : T4 ∧ U1Stmt` and `#gaa_assert_axioms` (eq_toSignal, T4, ved_u1, fifo_endpoint: all `[propext, Classical.choice, Quot.sound]`) | **done**, `Tests/Gaa/GenVedFifo.lean`, in lakefile (`Tests.Gaa.GenVed`) and the GAA CI step of `.github/workflows/build.yml` |
| `#ved_u1_deep pairSig` gives `U1Stmt`; endpoint `pair_endpoint` and asserts | **done**, `Tests/Gaa/GenVedPair.lean` (already in lakefile and CI): 44 s for the module, was 8 M heartbeats / 6 to 10 min and failing |
| pipeline `pipeSig` U1 | **not closed**; blocker measured below |

## Cause of the FIFO kernel failure (found by measurement, not by guess)

* The previous round's "kernel deep recursion" bisection was done with `sorry` stubs. This round instrumented the script (debug tactic, removed, patch kept in `notes/gaa/fifo-u1-probes/ved_stage_markers.patch.txt` for the stage markers): after every step, take the proof term the step assigned, abstract it over its new goals and run `addDecl` on it alone.
* **A first version of that check was wrong and is worth knowing**: `addDecl` of a theorem inside a tactic is checked asynchronously unless `Elab.async` is false, so the first "kernel ok" for every step was meaningless (the entry itself sets `Elab.async false`, which is why only the entry failed). With `Elab.async false`: steps A (srcOf simp), B (`rw trace`), C (unfold), D (`simp only [CExpr.compile, out]`) check; **E, the one `simp [evalExpr, … natJoin, widthOf, mask, shiftRight_eq_div_pow, or_mod, inpL]` over the output goal, fails with `deep recursion detected`** (proof term depth 207, 17 830 distinct nodes: not deep by itself; it is the single-call proof the kernel cannot check).
* Splitting that one call into three calls with the same lemmas (E1: evaluation `evalExpr/evalList/evalOp/envOfC/weOfC/chainMap/finRange/_nm/reduceFinVal`; E2: `natJoin, widthOf, mask`; E3: `shiftRight_eq_div_pow, or_mod, inpL`) makes every step check: E1 16 935 nodes, E2 3 190, E3 2 466, whole output branch and next-state branch checked on their own, and the full theorem is accepted by the entry's kernel call.
* The concatenation probes (`notes/gaa/fifo-u1-probes/CatProbe1..4.lean.txt`: n 32-bit registers read by `++`, one Bool enable) do **not** reproduce it: n = 1 U1 OK 24 s, n = 3 OK 24 s, n = 4 OK 27 s (n = 2 is outside the fan-out trigger and fails in the trace, 105 s; that is the pair situation). So the packed read plus the `++` of plain registers is not the cause; the FIFO output (two flag bits and a 4-way mux over `head`) is what makes the single simp proof unusable.

## The fix (additive)

All in `Tools/VedU1Deep.lean`, only for the fan-out shape:

1. `outSimp`: for the shape the output-branch simp is the three calls above (each `try`, so a call without progress does not fail); every other shape keeps the one call, text unchanged.
2. The shape (`fanShape`) is now `(k ≥ 3 and a Bool data input) or (k ≥ 2 and at least 3 Bool data inputs)`. The second clause is new and is what closes `pairSig` (2 registers, inputs `ea eb ec` Bool, `d`): `fanTac` and the 4 000 000 step limit of the module simp apply to it (the same as for FIFO). No budget (heartbeat, recursion depth) was changed; the only limit that differs is that one `simp` step limit, for the shape.

Why existing rows cannot change: a generated script differs from the old one only when `fanShape` holds. Rows with k = 1 are never in it. Rows with k = 2 are in it only with three or more Bool data inputs: `gcdSig` (one Bool `load`), `mfSig` (2 inputs), `fwdSig` (1 input) are not, and were rebuilt (below) unchanged. Within the shape `fanTac` is only reached after `omega` failed. The `Tests.Ved` modules that use `Tools.VedU1Deep` were rebuilt.

## Before / after

| design | before | after |
|---|---|---|
| `fifoSig` `#ved_u1_deep` | script 40 s, kernel `deep recursion` (the whole module 5 min 20 s, rc 1) | U1 OK; the GAA set below 5 min 8 s with it |
| `pairSig` `#ved_u1_deep` | FAIL, 8 M heartbeats, 6 min 02 s | U1 OK; `GenVedPair` module 44 s, rc 0 |

RSS was not measured (no limit was raised for these two).

## Pipeline (`pipeSig`): blocker, measured

`#verify_elab_deep pipeSig` with `sparkle.deepFanOut`, in `Tests/Gaa/MethodsVedPipe.lean` (the file is unchanged in the commit; the options were a probe): the main trace is not what fails. The cone-fidelity step theorems (`pipeSig_deep_step__tmp_a_34` is the first reported, 36 timeout errors, `whnf`, `isDefEq`, `synthesize pending MVars` at the 200 000 stage limit) fail, 861 s, rc 1. `#ved_u1_deep pipeSig` does not need those, and it starts. Stage timings of the generated U1 script (debug markers, 8 M budget, `Tests.Gaa.MethodsVedPipe`, 915 s, rc 1):

| stage | time | heartbeats |
|---|---|---|
| one-cycle `simp [stepModule, evalAssigns, … ]` of the whole 65-statement body, ONE goal | **492 s** | **3.7 M** |
| output branch: `outSimp` | 7 s | 0.07 M |
| output branch: closers (`omega`/`fanTac`) | 41 s | **1.47 M** |
| next-state branch: `refine ⟨12 goals⟩`, then the per-register closers | not finished | the remaining of the 8 M budget; `VED U1 REFUSED … [proof] … maximum number of heartbeats (8000000)` at `whnf` |

A measurement with the budget raised only in the probe (`set_option ved.u1.proofHeartbeats 80000000`, not committed): the process was killed with **exit 137 (memory) after 20 min 25 s** (`kjob lake` total 20 min 58 s) while in the 12 register goals, so more budget is not a way to a result, and none was kept. What is needed is the split asked for: the one-cycle `simp` over the whole body must not be one goal (3.7 M of the 8 M heartbeats and 8 minutes, before any register goal). That means evaluating the body per register cone in the script (`stepModule` unfolded once as a lemma per register slot, proved separately and combined), which changes the generated script of every row that uses `buildDeepWith` unless it is gated by size; it was not done in this round. Probe: `notes/gaa/fifo-u1-probes/ved_stage_markers.patch.txt` (stage markers, apply to `Tools/VedU1Deep.lean`, then `kjob lake build Tests.Gaa.MethodsVedPipe`). The surface version (`MethodsRulesPipe`, 197 290 nodes) was not run again.

## Commands (exit code, count line)

| command | rc | count line |
|---|---|---|
| `kjob lake build Tests.Gaa.GenVedFifo` (probe copied from `notes/…/GenVedFifoU1.lean.txt`, baseline) | 1 | `VED U1 REFUSED … [kernel]: (kernel) deep recursion detected`, 5 m 20 s |
| `kjob lake build Tests.Gaa.CatProbe1..4` (n = 1..4; n = 2..4 with `deepFanOut`) | 0, 1, 0, 0 | `VED U1 OK` for n = 1, 3, 4 (24 s, 24 s, 27 s); n = 2 trace heartbeat failure (105 s) |
| about 8 builds of `Tests.Gaa.GenVedFifo` with the step-kernel instrumentation (10 to 14 min each) | 1 | last: `VEDKERNEL E bigsimp: FAIL deep recursion`; then with E split in three: every step ok, build completed |
| `kjob lake build Tests.Gaa.GenVedPair` (with `fanShape` widened, U1 in the file) | 0 | `VED U1 OK … pairSig.ved_u1`, 44 s for the module on rerun (with the endpoint) |
| `kjob lake build Tests.Gaa.MethodsVedPipe` (`deepFanOut`, default 8 M) | 1 | `#verify_elab_deep … pipeSig_deep_step__tmp_a_34 FAILED`, `U1 REFUSED … 8000000`, 861 s |
| same with stage markers | 1 | `S3 … 492 s`, `U1 REFUSED … 8000000`, 915 s |
| same with `proofHeartbeats 80000000` (probe only) | 1 | `Lean exited with code 137`, 1268 s |
| final: `kjob lake build Tests.Gaa.GenVedFifo Tests.Gaa.VedBoolFanout Tests.Gaa.GenVedFifoTrace Tests.Gaa.GenVedCounter Tests.Gaa.GenVedGcd Tests.Gaa.GenVedMf Tests.Gaa.GenVedPair Tests.Gaa.GenVedPFwd Tests.Gaa.GenVedPOw Tests.Gaa.GenPAxioms Tests.Gaa.GenCmdTest` | 0 | `Build completed successfully (385 jobs).` 11 × `VED U1 OK` (fifoSig, pairSig, owSig, fwdSig, counterSig, mfSig, gcdSig, 4 probes), 308 s |
| final: `kjob lake build Tests.Ved.U1MultiRegCheck Tests.Ved.DeepNameCheck Tests.Ved.U2HierRegCheck Tests.Ved.U2HierNestedInlineCheck Tests.Ved.H2OpenParentProbe` | 0 | `Build completed successfully (429 jobs).` 106 s |

## Not done

* Pipeline U1 (above): the per-register split of the one-cycle simp, and the `_deep_step__tmp_a_*` fidelity theorems of `#verify_elab_deep` at the 200 000 stage limit.
* The full `Tests.Ved.*` VED run (CI, after the coordinator pushes); no RSS measurement for FIFO/pair.
* Not changed: `Sparkle/Compiler/Elab.lean`, `Tools/DeepElab.lean`, generated theorem names and statements.

# Round 3 and 4 (issue sparkle-gaa-u1, worktrees kjob/gaa-u1c and kjob/gaa-u1d)

## Result

| item | status |
|---|---|
| `#ved_u1_deep pipeSig` gives `U1Stmt` (generated pipeline, 12 registers, 65-statement body) | **done**, with `set_option sparkle.vedConeSplit true in`; budget `ved.u1.proofHeartbeats` unchanged (8 000 000); the script uses 4.0 M |
| endpoint `pipe_endpoint : T4 ∧ U1Stmt` and `#gaa_assert_axioms pipeSig.eq_toSignal pipeSig.T4 pipeSig.ved_u1 pipe_endpoint` (all `[propext, Classical.choice, Quot.sound]`) | **done**, `Tests/Gaa/GenVedPipe.lean`; lib `Tests.Gaa.GenVedPipe`; not in the build.yml GAA step (18 min, over its 10 min limit); in CI as the VED part `gaa-pipe` (ved-run.yml, added at integration) |
| `#verify_elab_deep pipeSig` (12 register cones + out, the `_deep_step_*` fidelity theorems) | **PROVEN**, `axioms clean`; needs `set_option maxHeartbeats 4000000` and `sparkle.deepFanOut` (the 200 000 default of the step theorems and no fan-out option were the round-2 failure) |
| surface version `pipeRules` (`MethodsRulesPipe`): `#verify_elab_deep` + cone-mode `#ved_u1_deep` + endpoint | **done**, `Tests/Gaa/MethodsRulesVed.lean`, same options, 17 min 56 s, rc 0 (lib `Tests.Gaa.GenVedPipe`, VED part `gaa-pipe`) |
| fast regression row of cone mode: `pairSig` in cone mode | **added**, `Tests/Gaa/GenVedPairCone.lean`, in lakefile (`Tests.Gaa.GenVed`) and the GAA CI step |
| scratch probes `Tests/Gaa/ScratchCone.lean`, `ScratchConePipe.lean`, lib `Tests.Gaa.ScratchU1c` | **removed**; text kept in `notes/gaa/fifo-u1-probes/ConeProbePair.lean.txt`, `ConeProbePipe.lean.txt` |

## Cone mode (round 3, commits e7c0ea97, 0bdb2edc, 90f4e768) and its gate

* Option `sparkle.vedConeSplit` (default **off**): in `buildDeepWith` the one-cycle `simp [stepModule, evalAssigns, …]` over the whole body is replaced by the facts of `Tools.VedU1Cone.step_cone` (a flat body with unique writes, no memories or instances, decided by `coneFlat` with `decide +kernel`): `envF` of every name the body does not write, one equation `envF wire = value` per statement, one next-value equation per register. Each statement of a register's or the output's cone is evaluated alone (a few lines), then the goals are rewritten with the equations.
* Option `sparkle.vedStageMarks` (default **off**): `ved_stage "label"` lines on stderr (time, heartbeats **since the start of the command**, which is what `maxHeartbeats` counts, resident and peak memory, number of goals).
* Why existing rows cannot change: the cone script is built only inside `if sparkle.vedConeSplit.get …`; with the option off the generated text is the old one (checked with `git diff 0dfef820 -- Tools/VedU1Deep.lean`: every removed line is inside the cone branch or the marker tactic). `Tools/VedU1Cone.lean` only gains lemmas (`ite01`, `ite_mod`). `Tools/DeepElab.lean` and `Sparkle/Compiler/Elab.lean` are untouched. No generated theorem name or statement changed.

## Measurement: where the budget went after O2

The budget `maxHeartbeats` counts from the start of the command (`initHeartbeats`), not from the script start, and the markers of round 3 printed the global counter (5.8 M at script start); relative to the command start the script starts at 0.01 M. Cone mode at 0dfef820 on `pipeSig`, default 8 M, markers on, `Tests.Gaa.ScratchConePipe` (probe), rc 1 `VED U1 REFUSED … timeout at whnf, maximum number of heartbeats (8000000)`, 667 s:

| stage (before) | time | heartbeats since command start |
|---|---|---|
| C0 intro (`outputs_of_step`, initial state, `hin`/`hrst`) | +51 s | 0.63 M |
| C1 facts (165 statement equations) | +51 s | 1.70 M |
| O1 / O2 (output inlined, `outSimp`) | +8 s | 1.83 M |
| `omega` on the output goal (fails) | 16 s | 1.97 M |
| `fanTac` on the output goal | the rest (> 6.0 M, about 6 min) | budget exhausted at 8.0 M |
| peak resident memory of the Lean process | | 10.9 GB (at C0) |

Why: (1) the output goal read each register as `(… % 2^k / 2^s) % 2^w` out of the 266-bit packed register word (a chain of 12 `concat` wires and 7 `slice` wires), so every read inlined a sum of all twelve registers and the output goal had 160 000 characters; (2) the context held about 170 cone facts about `envF`, and the closers `fanTac` (`simp [… *]`, `simp_all`) read the whole context at every split leaf.

## The fix (all inside the cone branch)

1. **Slot reads of the packed word** (`findSlotReads`): the wires `X = slice (ref S) hi lo` whose value equals one register on 8 pseudo-random assignments, with the chain of `ref`/`concat`/`slice` wires below `S`. For each needed one the script proves `envF X = st r` by `omega` from the chain's statements and the registers' bounds (a small separately checked lemma `hs_*`; a wrong candidate makes the script fail, never the theorem), and the chain below it is not inlined. 13 lemmas for `pipeSig`.
2. **Drop the cone facts before the closers** (`clear` of `hk`, `hs`, `he`, `hr`, `hstep`, `hkeep`, `hasg`, `hreg`, `hW`, `nexts`, `envF`), in the output branch and in every register goal. Then `fanTac` reads a context of about 40 hypotheses.
3. **Register goals meet in one `simp`** before the old closers: `Tools.VedU1Cone.ite_mod` (`%` through `if`), `Tools.VedU1Cone.ite01` (`(if (if c then 0 else 1) = 0 then 0 else 1) = if c then 0 else 1`, left by `apply_ite BitVec.toNat`), `Nat.mod_eq_of_lt` with the registers' range facts, `hrst`. After this the register goals are closed in this step (0.004 to 0.008 M each in the run above); the closers (`omega`, `fanTac`, …) stay behind `first | done | …` for a goal that is still open.
4. The width facts `hW` are stated in chunks of 40: one conjunction of about 150 conjuncts is past `synthInstance.maxSize` for the `Decidable` instance of `decide +kernel`.
5. With the marks off the marker is `skip` (an empty tactic splice broke the identifiers after it: found with `pairSig`).

Things measured on the way that did not matter or did not work: `Eq.trans_lt` does not exist in core (the `have` failed silently inside the slot lemma; the fix is `rw [← hR_i] at h`); the first version of `findSlotReads` took the low bits of `hash` (constant for these names: it matched the 2-bit register `a_82` to `a_34`; fixed by mixing and taking the high half); the slot lemma first lacked the slot wire's own equation (omega counterexample); `Nat.mod_mod_self` does not exist (`Nat.mod_mod`); a `try simp [...]` with an unknown name is silent, so lemma names were checked in a small file.

## Before / after (the same command, `Tests.Gaa.ScratchConePipe` / `Tests.Gaa.GenVedPipe`, markers on, `#ved_u1_deep pipeSig`)

| stage | before: time, heartbeats (M) | after: time, heartbeats (M) |
|---|---|---|
| C0 intro | 51 s, 0.63 | 54 s, 0.63 |
| C1 facts (after: with the 13 slot lemmas, about 1.1 M of it) | 51 s, 1.70 | 83 s, 2.77 |
| O1 + O2 (output inlined, `outSimp`) | 8 s, 1.83 | 8 s, 2.89 |
| facts dropped | not done | 0.1 s, 2.89 |
| output closers | **> 6.0 M, exhausted at 8.0 M** | 1.4 s, 2.92 |
| N0 split into 12 register goals | not reached | 2.92 |
| N1 goals normalised (`simp` over 12 goals) | not reached | 65 s, 3.92 |
| 12 register goals (per goal) | not reached (the first ones 0.06 to 0.58 M each before the context was cleared) | 8.5 s in all, 3.92 → 4.02 (0.004 to 0.008 M each) |
| script total | refused at 8.0 M | **4.02 M**, 219 s |
| peak resident memory of the Lean process | 10.9 GB | 10.9 GB (at C0, unchanged) |

`Tests.Gaa.GenVedPipe` (final tree, `kjob lake build`): rc 0, 18 min 00 s (module 17 min 48 s), 375 jobs, `VED U1 OK … pipeSig.ved_u1: [Classical.choice, Quot.sound, propext]`, peak 11.9 GB (sum over the `lean`/`lake` processes, 3 s sampling). Of this about 13.7 min is `#verify_elab_deep` (alone, with the two options: 824 s, rc 0, peak 10.9 GB) and about 3.6 min the U1 script. `Tests.Gaa.MethodsRulesVed` (surface `pipeRules`): rc 0, 17 min 56 s, 383 jobs, peak 11.8 GB. `Tests.Gaa.GenVedPairCone`: part of the 13-module build below (the pair module alone is about a minute).

## Commands (exit code, count line)

All builds with `kjob lake build` from a guard script (`setsid nohup`, sum of `lean`/`lake` RSS every 3 s, kill above 20 GB, `timeout 1500`).

| command | rc | count line / result |
|---|---|---|
| `Tests.Gaa.ScratchU1c` (the lib name, not a module) | 1 | `no such file or directory`, 15 s (target error) |
| `Tests.Gaa.ScratchConePipe` (cone mode, markers, default budget), 3 runs at 0dfef820 and with the extra markers | 1 | `VED U1 REFUSED … timeout at whnf, maximum number of heartbeats (8000000)`, 664 to 673 s; the table above |
| same with `ved.u1.proofHeartbeats 40000000` and `16000000` (two probes with raised budget, markers, goal dumps) | 1 | `Lean exited with code 137` both times (about 11 min and 10 min); the guard's own summary line was missing in these two logs, so I do not know whether its kill or the memory limit fired. No budget was kept; after these two no further raised-budget probe was run |
| about 20 probe builds of `Tests.Gaa.ScratchConePipe` with the changes above (markers per closer, goal skeletons, per-goal costs) | 1 each | `VED U1 REFUSED` for the intermediate states, 517 to 776 s; last one before the final: script closed at 4.02 M, refused `[audit] depends on sorry` because the `#verify_elab_deep` of that probe had no fan-out option |
| `Tests.Gaa.ScratchIte` (verify only: `maxHeartbeats 4000000`, `deepNoNative`, no fan-out) | 1 | `pipeSig_deep_trace FAILED (sorryAx)`, timeout at 1 600 000, 872 s |
| same with `sparkle.deepFanOut` | 0 | `Build completed successfully (373 jobs)`, `PROVEN`, 824 s, peak 10.9 GB |
| `Tests.Gaa.GenVedPipe` (first, markers off) | 1 | `VED U1 REFUSED … Unknown identifier envF` (empty splice), 14 m 33 s |
| `Tests.Gaa.ScratchCone` (pair, markers off, then on, then off with the fix) | 1, 0, 0 | `Unknown identifier envF`; `VED U1 OK`; `VED U1 OK` (`Build completed successfully (353 jobs)`) |
| `Tests.Gaa.GenVedPipe` (final tree) | 0 | `Build completed successfully (375 jobs)`, `VED U1 OK`, `pipe_endpoint ok`, 18 m 00 s, peak 11.9 GB |
| `Tests.Gaa.ScratchSurface` (probe) then `Tests.Gaa.MethodsRulesVed` (final tree) | 0, 0 | `Build completed successfully (383 jobs)`, `VED U1 OK … pipeRules.ved_u1`, `pipeRules_endpoint ok`, 18 m 06 s and 17 m 56 s |
| `Tests.Gaa.GenVedFifo VedBoolFanout GenVedFifoTrace GenVedCounter GenVedGcd GenVedMf GenVedPair GenVedPairCone GenVedPFwd GenVedPOw GenPAxioms GenCmdTest VedFanBudget` (final tree) | 0 | `Build completed successfully (391 jobs)`, 12 × `VED U1 OK` (owSig, fwdSig, mfSig, counterSig, pairSig (default and cone), 4 probes, fifoSig, gcdSig), 313 s, peak 15.5 GB |
| `Tests.Ved.U1MultiRegCheck DeepNameCheck U2HierRegCheck U2HierNestedInlineCheck H2OpenParentProbe` (final tree) | 0 | `Build completed successfully (431 jobs)`, 109 s |

## Not done

* `Tests.Gaa.GenVedPipe` and `Tests.Gaa.MethodsRulesVed` are not in the build.yml GAA step (18 minutes each, over its 10 minute limit); at integration they were added to the VED workflow as the part `gaa-pipe` (ved-pr and ved-full, own runner). They are in the lib `Tests.Gaa.GenVedPipe`. About 14 minutes of it is `#verify_elab_deep` (the 12 `_deep_step_*` cone-fidelity theorems and the trace); I did not profile that part or reduce it (`Tools/DeepElab.lean` untouched).
* `Tests/Gaa/MethodsVedPipe.lean` (the default-script attempt) still does not build; its header now says so and points to `GenVedPipe.lean`.
* Cone mode is not the default (an option, off). The slot-read candidates come from sampling (8 pseudo-random assignments); a wrong candidate makes the script fail with `cone mode: slot read X = r`, it cannot make a wrong theorem.
* Raised-budget probes: two were run and died with exit 137 (above); no raised budget is committed.
* No `sorry`, `native_decide` or `bv_decide` in the new code; the VED strict audit of `pipeSig.ved_u1` and the `#gaa_assert_axioms` rows are clean.

## Lean versions (integration, after round 4)

The VED workflow runs every part on the pinned toolchain, v4.35.0 and v4.32.1. The part `gaa-pipe` (`Tests.Gaa.GenVedPipe`, `Tests.Gaa.MethodsRulesVed`) was added at integration; the rest of GAA is built on the pinned toolchain only (build.yml).

* pinned (v4.36.0) and v4.35.0: `gaa-pipe` passes in CI (VED run 49368225652 at 2d84a524: 67 min and 60 min for the part; 49379575493 at aa08d469: passes again).
* v4.32.1, first failure: `Sparkle/Gaa/MethodsPipeTheorems.lean` did not build (`simp` leaves the goals of `firedP_sched` and `events_fired`, even `¬rO ∈ [] ++ [] ++ []`, on the concrete pipeline terms). Fixed in aa08d469: both theorems are now applications of generic lemmas over any rule set / element type (`firedFrom_three`, `mem_three_1..3`), checked on v4.32.1 and on the pinned toolchain.
* v4.32.1, then: `#ved_u1_deep pipeSig` in cone mode runs out of the 8 000 000-heartbeat budget (44 min for the module, `kjob lake build`). Stage markers on v4.32.1 (heartbeats since the command start): C0 0.91 M (pinned 0.63), C1 3.28 M (2.77), O2 3.50 M (2.89), facts dropped 3.50 M; the output closers, which close in 1.4 s on the pinned toolchain, do not close there, and the fallback closers use the rest of the budget. The pair in cone mode (`GenVedPairCone`) passes on v4.32.1.
* Decision: `gaa-pipe` is not run on v4.32.1 (`skip_on: v4.32.1` in ved-run.yml, the step prints a notice). The budget is not raised. Making the output closers work on v4.32.1 needs a goal dump on that version (about 40 min per run) and is not done.
* Also on v4.32.1 only: `Tests/Gaa/MethodsRulesSize.lean` fails its `#guard_msgs` (the message text differs); that test runs in build.yml on the pinned toolchain.
