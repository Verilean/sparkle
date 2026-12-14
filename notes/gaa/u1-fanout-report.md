# VED U1 for a Bool input port shared by three or more registers (issue sparkle-gaa-u1)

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
