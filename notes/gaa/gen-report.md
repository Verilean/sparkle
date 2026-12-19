# GAA unit A report: circuit generated from the rules, one general T4 (round 2)

Branch `kjob/gaa-gen` (from `feat/gaa-core` f54aba95). No `sorry`, no new axioms. No compiler/Elab.lean edit.

## Probe and route

Probe: `Sys.toSignal sys` (a generic structurally recursive Signal builder, `Sparkle/Gaa/Gen.lean`) given directly to `#synthesizeVerilog` for the concrete counter system (`def counterG … := counterSys.toSignal …`).
Result: **refused**: `Cannot synthesise Sparkle.Gaa.Gen.Sys.toSignal: not inlinable and not a hardware module` (then `E.sig`, `projT`, `buildT`, `nextReg`, same message). The elaborator does not unfold recursive definitions, so route 1 does not work.

Second probe: emitting the loop by hand as `Signal.loop`/`bundle2` text synthesizes (counter, GCD, pair), but `#verify_elab_deep` refuses it ("could not locate the top-level runCircuitH"). The VED route needs `circuit do`.

**Route 2 chosen.** `gaa_circuit f (x y …) := sys` (`Sparkle/Gaa/GenCmd.lean`) reads the rule system with `whnf` (rules, guards, writes, `compatible`, initial values) and emits a `circuit do` definition `f`, plus two theorems:
- `f.eq_toSignal : f x y = sys.toSignal (InsT.get _ (x, (y, ())))` proved by `rfl` (kernel-checked: the emitted text is the unfolding of `toSignal`). Nothing is proved by hand per design.
- `f.T4 := Sys.T4_of_eq … f.eq_toSignal (Sys.T4_toSignal _ _)` (generated one-liner; round 1 used `▸`).

Recipe (design §5.2): `WILL_FIRE_r = guard_r ∧ ⋀{¬WILL_FIRE_q | q earlier, ¬compatible q r}`; register `i <~ mux WF_r1 v_r1 (mux WF_r2 v_r2 … i)`; guards kept as `Bool` signals (`E.sigB`) so comparisons use `(BitVec.ult · ·) <$> a <*> b`; 1-bit inputs are `Signal Bool` ports (a `BitVec 1` port made `ShapeStmt` of the VED contract false), 1-bit values inside expressions go through `Signal.mux b 1 0`.

Files: `Sparkle/Gaa/Gen.lean` (definitions), `GenT4.lean` (general proof), `GenCmd.lean` (command), `Examples.lean` (+ pair rules), `GenExamples.lean` (the three `gaa_circuit` lines). Removed: `Lower.lean`, `LowerGcd.lean`, `Tests/Gaa/T4Test.lean` (hand-written circuits, per-design loop bodies, closed forms of `fired`).

## General theorem (quoted, `Sparkle/Gaa/Gen.lean`, `GenT4.lean`)

```lean
def Sys.T4 {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (o : SigW w) : Prop :=
  sys.state x 0 = sys.init ∧
  (∀ t, sys.state x (t + 1) = cycle sys.sched (sys.state x t) (inAt x t)) ∧
  (∀ t, fired sys.sched (sys.state x t) (inAt x t) = [] → sys.state x (t + 1) = sys.state x t) ∧
  (∀ t, o.val t = sys.out.denote (sys.state x t) (inAt x t))

theorem Sys.T4_toSignal {w : Nat} (sys : Sys Γ Δ w)
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : sys.T4 x (sys.toSignal x)
```

`sys.state x t` is the register tuple of the loop inside `toSignal`; `inAt x t` the input valuation at `t`; `Sys` = initial state, schedule `List (Rule Γ Δ)`, output `E Γ Δ w`. For every rule system, every input streams, every `t`. Proof pieces: `E.sig_val`/`E.sigB_val` (denotation), `wfs_kept` (will-fire signals = `fired`), `nextReg_val` (mux chain = `cycle`), `Signal.loop` via `loop_iterate`. Per design: `counterSig.T4`, `gcdSig.T4`, `pairSig.T4`, generated.

## Status: reached / open

Reached (checked by the commands below):
- General T4: `Sys.T4_toSignal` for every rule system, inputs and `t`; per design the generated `f.T4`.
- Returned-IR U1 (`#verify_elab_deep` + `#ved_u1_deep` give `U1Stmt`, joined with T4 in `*_endpoint`) for counter, GCD and **mf**, the minimal design where two rules fire in the same cycle.
- JIT test: counter, GCD, pair, mf against the `cycle` iterate; mf has 11 and pair 19 cycles (of 64) with two rules firing.
- Axiom allowlist that fails the build (`#gaa_assert_axioms`), applied to every `eq_toSignal`, `T4`, `ved_u1`, `*_endpoint`; negative control.
- `gaa_circuit` panic found and fixed; malformed inputs refused with an explicit error.

Open:
- Pair (`incA`, `decB`, `clear`; 3 rules, 4 inputs, 16-bit output): the observed failure was the resource limit; U1 not proved. `pairSig.T4`, the deep trace and the JIT test are not a substitute for U1.
- Width-1 output; `rules do` syntax (B), port-1 registers (D), methods (E), per-rule invariants (C).
- The CI run itself (not executed here).

## Multi-fire U1 (mf)

`mfSys` (`Sparkle/Gaa/Examples.lean`): two 4-bit registers `a`, `b`; inputs `ea`, `eb` (1 bit); rules `incA : ea => a <~ a + 1`, `incB : eb => b <~ b + 1`; compatible (disjoint registers), so both fire when `ea` and `eb` hold; output `a ++ b`. `gaa_circuit mfSig (ea eb) := mfSys` (`GenExamples.lean`); test `Tests/Gaa/GenVedMf.lean`: `#verify_elab_deep mfSig` PROVEN, `#ved_u1_deep mfSig` "VED U1 OK", `mf_endpoint : (∀ ea eb, Sys.T4 mfSys … (mfSig ea eb)) ∧ U1Stmt mfSig.ved_contract mfSig.ved_mod mfSig := ⟨mfSig.T4, mfSig.ved_u1⟩`. The first attempt passed: no budget was raised and the emitted shape was not changed. Module time 15 s (whole `kjob lake build Tests.Gaa.GenVedMf` 40 s).

Pair, why it is a performance case: the same generator and the same default budgets pass mf (2 rules, 2 registers of 4 bit, 2 inputs, no compare) and counter, and GCD (3 rules, compares) passes in 7 min 47 s. Pair differs from mf by a third rule whose will-fire is a priority chain over both others (`ec ∧ ¬wf0 ∧ ¬wf1`), 8-bit adders/subtractors on a shared input `d` and four inputs; the U1 proof then did not finish within the budgets. I did not isolate which of these makes the proof large (each try is about an hour); the shape changes already in (Bool guards `E.sigB`) are what made GCD pass.

## Axiom allowlist

`Sparkle/Gaa/AxiomCheck.lean`: `#gaa_assert_axioms thm₁ thm₂ …` runs `Lean.collectAxioms` on each and throws an error if any axiom outside `{propext, Classical.choice, Quot.sound}` appears (so also `sorryAx`, `Lean.ofReduceBool`). Used in `Tests/Gaa/GenVed{Counter,Gcd,Mf,Pair}.lean` (pair: `eq_toSignal`, `T4`; others: `eq_toSignal`, `T4`, `ved_u1`, `*_endpoint`) and `Tests/Gaa/GenCmdTest.lean`. Output of the passing checks (build log):

```
gaa_assert_axioms: Sparkle.Gaa.GenExamples.mfSig.eq_toSignal ok, axioms: [propext, Classical.choice, Quot.sound]
gaa_assert_axioms: Sparkle.Gaa.GenExamples.mfSig.T4 ok, axioms: [propext, Classical.choice, Quot.sound]
gaa_assert_axioms: Sparkle.Gaa.GenExamples.mfSig.ved_u1 ok, axioms: [propext, Classical.choice, Quot.sound]
gaa_assert_axioms: Tests.Gaa.GenVedMf.mf_endpoint ok, axioms: [propext, Classical.choice, Quot.sound]
```
(same four lines for counter and GCD; two lines for pair.)

Negative control, `Tests/Gaa/AxiomCheckTest.lean` (built under `#guard_msgs`, so the build fails if the refusal does not happen or changes): `axiom testAxiom : 0 = 1`; `theorem usesAxiom := testAxiom` and `theorem indirect := usesAxiom.symm` (reached through another theorem) are both refused:

```
error: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.usesAxiom depends on axioms outside the allowlist: [Tests.Gaa.AxiomCheckTest.testAxiom]
error: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.indirect depends on axioms outside the allowlist: [Tests.Gaa.AxiomCheckTest.testAxiom]
```
and a clean theorem and one using `Classical.em` are accepted. (`sorry` and `native_decide` are not used, also not in the control; `sorryAx` and `Lean.ofReduceBool` are refused by the same list.)

## `index out of bounds` panic in `gaa_circuit`

Cause (located by `IO.eprintln` markers between the stages of `genSys`): `genB` (guard syntax, `GenCmd.lean`) defined `let bin : MetaM _ := do return (← genE ports a[3]!, ← genE ports a[4]!)` as a value. The partial application `genE ports a[3]!` has its argument evaluated when `bin` is built, i.e. for every constructor, also for `E.inp` (3 arguments) which is the usual guard (`inc`): `a[3]!` panicked, the default value was discarded, so the result was right and builds returned 0. One panic per rule (counter 2, GCD 3, pair 3, mf 2). The panic print came from the elaboration of the `gaa_circuit` line, which is why my first guess (the `▸` in `f.T4`) was wrong.
Fix: `bin` is a function of `Unit`, evaluated only in the arms that need it. Also: `eCtor` checks that a term is a fully applied `E` constructor (name, `numParams + numFields`) before any `getAppArgs` indexing; the command checks the type is `Sys Γ Δ w` (arity 3), the value is `Sys.mk` (arity 6), rules are `Rule.mk` (arity 4), `Option.some` arity, port index range, and the input-name count. `f.T4` now uses `Sys.T4_of_eq` (generic, `GenT4.lean`) instead of `▸`.
Controls (`Tests/Gaa/GenCmdTest.lean`): normal inputs (`mfSys`, `counterSys`) under `#guard_msgs in` with no message; malformed, each refused with the exact error:
- `(5 : Nat)`: `gaa_circuit: expected a term of type `Sys Γ Δ w`, got a term of type Nat`
- opaque `stuckSys`: `gaa_circuit: the rule system is not a `Sys.mk` literal after whnf: stuckSys`
- one name for two inputs: `gaa_circuit: the rule system has 2 inputs, 1 names given`
- return expression `stuckE` (opaque): `gaa_circuit: not an E constructor: stuckE`
After the fix `GenExamples` (4 `gaa_circuit` lines) and the test build contain no `index out of bounds` line (`grep` on the build log: none).

## Examples (all through `gaa_circuit`)

Wall times are one `kjob lake build Tests.Gaa.GenVed<X>` after the dependencies were built.

| design | synth | JIT vs `cycle` (64 cycles) | VED `#verify_elab_deep` + `#ved_u1_deep` |
|---|---|---|---|
| counter (`inc dec`, 1 reg) | ok | pass | both ok, whole module 34 s |
| GCD (`load ia ib`, 2 regs, 3 rules, all conflicting) | ok | pass | both ok, whole module 7 min 54 s |
| mf (`ea eb`, two 4-bit regs; `incA`, `incB` compatible) | ok | pass, 11 cycles with two rules firing | both ok, module 15 s |
| pair (`ea eb ec d`, 2 regs; `incA`, `decB` compatible, `clear` suppressed by priority) | ok | pass, 19 cycles with two rules firing | `#verify_elab_deep` ok (module 25 s); `#ved_u1_deep` **not proved**: observed failure was the resource limit |

Pair U1 (measured in round 1; not re-run): the observed failure was the resource limit; U1 not proved. Default budget, `simp` heartbeat limit after 10 min 17 s; `ved.u1.proofHeartbeats 64000000`, `maxRecDepth` reached after 62 min 27 s. `Tests/Gaa/GenVedPair.lean` keeps the deep trace and `pairSig.T4` as a performance case; neither they nor the JIT test replace U1. The U1 attempt of the first (unoptimised, all-`BitVec 1`) generator on GCD also timed out (heartbeats, 11 min 52 s); the `Bool`-guard form (`E.sigB`) is what made GCD pass.

JIT test (`Tests/Gaa/GenJitTest.lean`, exe `gaa-gen-jit-test`): `#sim` of each circuit, stimuli from a fixed LCG (counter: random `inc/dec`; GCD: loads at cycles 0, 20, 41 with random operands; pair: random enables and data), output at step `t` compared with `sys.out.denote (state t) (input t)` from the Lean `cycle` iterate; also asserts at least 4 two-fire cycles for pair. Output: `counter: 64 cycles compared`, `gcd: 64 cycles compared`, `pair: 64 cycles compared, 19 cycles with two rules firing`, `ALL PASS`.

## Commands (exit code, count line)

Run in this worktree with `kjob lake`; times are wall clock.

| command | exit | count line / result |
|---|---|---|
| `kjob lake build Tests.Gaa.GenVedMf` (first build of mf, with the whole dependency chain) | 0 | Build completed successfully (345 jobs). 39.6 s |
| `kjob lake build Tests.Gaa.GenCmdTest Tests.Gaa.AxiomCheckTest` (final) | 0 | Build completed successfully (235 jobs). |
| `kjob lake build Tests.Gaa.GenVedCounter Tests.Gaa.GenVedMf Tests.Gaa.GenVedPair Tests.Gaa.GenJitTest` | 0 | Build completed successfully (355 jobs). 44.7 s; modules: counter 14 s, mf 15 s, pair 25 s |
| `kjob lake build Tests.Gaa.GenVedGcd` | 0 | Build completed successfully (347 jobs). 8 min 11 s (module 467 s) |
| `kjob lake build Sparkle.Gaa.Core Sparkle.Gaa.Theorems Tests.Gaa.CoreTest Sparkle.Gaa.Gen Sparkle.Gaa.GenT4 Sparkle.Gaa.GenCmd Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples Sparkle.Gaa.AxiomCheck Tests.Gaa.AxiomCheckTest Tests.Gaa.GenCmdTest Tests.Gaa.GenVedCounter Tests.Gaa.GenVedMf Tests.Gaa.GenVedPair Tests.Gaa.GenJitTest` | 0 | Build completed successfully (363 jobs). |
| `kjob lake exe gaa-gen-jit-test` | 0 | `ALL PASS` (counter 64, gcd 64, pair 64 with 19 two-fire cycles, mf 64 with 11 two-fire cycles) |

CI (`.github/workflows/build.yml`): the GAA step builds `Sparkle.Gaa.Core Sparkle.Gaa.Theorems Tests.Gaa.CoreTest Sparkle.Gaa.Gen Sparkle.Gaa.GenT4 Sparkle.Gaa.GenCmd Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples Sparkle.Gaa.AxiomCheck Tests.Gaa.AxiomCheckTest Tests.Gaa.GenCmdTest Tests.Gaa.GenVedCounter Tests.Gaa.GenVedGcd Tests.Gaa.GenVedMf Tests.Gaa.GenVedPair` (the axiom assertions and the negative control run inside these modules, a refusal or a changed message fails the build); the next step runs `lake exe gaa-gen-jit-test` (kept). `lakefile.lean`: libs `Sparkle.Gaa.AxiomCheck`, `Tests.Gaa.AxiomCheckTest`, `Tests.Gaa.GenVed` (+ Mf, GenCmdTest), `Tests.Gaa.GenJitTest`, exe `gaa-gen-jit-test`. The CI run itself was not executed here.

## Not done / caveats

- Pair `#ved_u1_deep`: not proved (resource limit observed). Not attempted: shrinking the design or raising `maxRecDepth` again (each try costs about an hour).
- Width-1 output (`Sys … 1`) is not covered: a `BitVec 1` output port has the same contract mismatch as a `BitVec 1` input; examples use 8/16-bit outputs.
- Generated text is not proved correct by the generator; each `gaa_circuit` use checks it by the `rfl` theorem (a mismatch is a compile error).
- Not touched: `rules do` syntax (B), port-1 registers (D), methods (E), per-rule invariants (C).
- Deprecation / unused-simp-arg warnings remain in `GenT4.lean`.
