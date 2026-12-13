# GAA unit A report: circuit generated from the rules, one general T4

Branch `kjob/gaa-gen` (from `feat/gaa-core` f54aba95). No `sorry`, no new axioms. No compiler/Elab.lean edit.

## Probe and route

Probe: `Sys.toSignal sys` (a generic structurally recursive Signal builder, `Sparkle/Gaa/Gen.lean`) given directly to `#synthesizeVerilog` for the concrete counter system (`def counterG … := counterSys.toSignal …`).
Result: **refused**: `Cannot synthesise Sparkle.Gaa.Gen.Sys.toSignal: not inlinable and not a hardware module` (then `E.sig`, `projT`, `buildT`, `nextReg`, same message). The elaborator does not unfold recursive definitions, so route 1 does not work.

Second probe: emitting the loop by hand as `Signal.loop`/`bundle2` text synthesizes (counter, GCD, pair), but `#verify_elab_deep` refuses it ("could not locate the top-level runCircuitH"). The VED route needs `circuit do`.

**Route 2 chosen.** `gaa_circuit f (x y …) := sys` (`Sparkle/Gaa/GenCmd.lean`) reads the rule system with `whnf` (rules, guards, writes, `compatible`, initial values) and emits a `circuit do` definition `f`, plus two theorems:
- `f.eq_toSignal : f x y = sys.toSignal (InsT.get _ (x, (y, ())))` proved by `rfl` (kernel-checked: the emitted text is the unfolding of `toSignal`). Nothing is proved by hand per design.
- `f.T4 := f.eq_toSignal ▸ Sys.T4_toSignal _ _` (generated one-liner).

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

## Axioms

All of `counterSig.T4`, `gcdSig.T4`, `pairSig.T4`, `counterSig.ved_u1`, `gcdSig.ved_u1`, `counter_endpoint`, `gcd_endpoint`: `[propext, Classical.choice, Quot.sound]` (`#print axioms` in `Tests/Gaa/GenVed{Counter,Gcd,Pair}.lean`).

## Examples (all through `gaa_circuit`)

Wall times are one `kjob lake build Tests.Gaa.GenVed<X>` after the dependencies were built.

| design | synth | JIT vs `cycle` (64 cycles) | VED `#verify_elab_deep` + `#ved_u1_deep` |
|---|---|---|---|
| counter (`inc dec`, 1 reg) | ok | pass | both ok, whole module 34 s |
| GCD (`load ia ib`, 2 regs, 3 rules, all conflicting) | ok | pass | both ok, whole module 7 min 54 s |
| pair (`ea eb ec d`, 2 regs; `incA`, `decB` compatible, `clear` suppressed by priority) | ok | pass, 19 cycles with two rules firing | `#verify_elab_deep` ok (40 s); `#ved_u1_deep` **refused** |

Pair U1: refused twice by resource limit, not by a false statement: default budget, `simp` heartbeat limit after 10 min 17 s; `ved.u1.proofHeartbeats 64000000`, `maxRecDepth` reached after 62 min 27 s. `Tests/Gaa/GenVedPair.lean` therefore keeps the deep trace and `pairSig.T4`, and records this; the JIT test keeps the design checked. The U1 attempt of the first (unoptimised, all-`BitVec 1`) generator on GCD also timed out (heartbeats, 11 min 52 s); the `Bool`-guard form (`E.sigB`) is what made GCD pass.

JIT test (`Tests/Gaa/GenJitTest.lean`, exe `gaa-gen-jit-test`): `#sim` of each circuit, stimuli from a fixed LCG (counter: random `inc/dec`; GCD: loads at cycles 0, 20, 41 with random operands; pair: random enables and data), output at step `t` compared with `sys.out.denote (state t) (input t)` from the Lean `cycle` iterate; also asserts at least 4 two-fire cycles for pair. Output: `counter: 64 cycles compared`, `gcd: 64 cycles compared`, `pair: 64 cycles compared, 19 cycles with two rules firing`, `ALL PASS`.

## Commands (exit code, count line)

| command | exit | count line |
|---|---|---|
| `kjob lake build Sparkle.Gaa.Core Sparkle.Gaa.Theorems Tests.Gaa.CoreTest Sparkle.Gaa.Gen Sparkle.Gaa.GenT4 Sparkle.Gaa.GenCmd Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples Tests.Gaa.GenVedCounter Tests.Gaa.GenVedGcd Tests.Gaa.GenVedPair Tests.Gaa.GenJitTest` | 0 | Build completed successfully (357 jobs). |
| `kjob lake build Tests.Gaa.GenVedCounter` | 0 | Build completed successfully (345 jobs). (33.8 s) |
| `kjob lake build Tests.Gaa.GenVedGcd` | 0 | Build completed successfully (345 jobs). (7 min 54 s) |
| `kjob lake build Tests.Gaa.GenVedPair` | 0 | Build completed successfully (345 jobs). (40 s) |
| `kjob lake exe gaa-gen-jit-test` | 0 | `ALL PASS` |

CI (`.github/workflows/build.yml`): the GAA step now builds the module list above (without `Sparkle.Gaa.Lower*`, `Tests.Gaa.T4Test`) and a new step runs `lake exe gaa-gen-jit-test`. `lakefile.lean`: libs `Sparkle.Gaa.Gen` (roots Gen, GenT4, GenCmd, Examples, GenExamples), `Tests.Gaa.GenVed` (the three VED test modules), `Tests.Gaa.GenJitTest`, exe `gaa-gen-jit-test` (driver `Tests/Drivers/GaaGenJitTestMain.lean`). The CI run itself was not executed here.

## Not done / caveats

- Pair `#ved_u1_deep`: refused for resources (above). Not attempted: shrinking the design or raising `maxRecDepth` (each try costs about an hour).
- A `gaa_circuit` command prints `Error: index out of bounds` + a backtrace as an info message while it elaborates (the panic is raised after the syntax is generated and does not change the result: definition, `rfl` theorem and builds succeed). Source not located; it is logged noise in build output.
- Width-1 output (`Sys … 1`) is not covered: a `BitVec 1` output port has the same contract mismatch as a `BitVec 1` input; examples use 8/16-bit outputs.
- Generated text is not proved correct by the generator; each `gaa_circuit` use checks it by the `rfl` theorem (a mismatch is a compile error).
- Not touched: `rules do` syntax (B), port-1 registers (D), methods (E), per-rule invariants (C).
- Deprecation / unused-simp-arg warnings remain in `GenT4.lean`.
