# GAA stage (b) report: circuits from the stage (a) rules, T4, returned-IR check

Branch `feat/gaa-core` (worktree branch `kjob/kjob-claude-sparkle-gaa-core-5262`), base `cc659c28`. New files only; no compiler, backend or Tools file touched; stage (a) definitions unchanged. No `sorry`, no `native_decide`, no new axioms.

**Result: the approach goes through from the same definitions, for both designs, down to the IR the compiler returns.** For the counter and the GCD there is one theorem that holds the GAA `cycle` iterate of the stage (a) `Rule` values, the generated `Signal` function, and `U1Stmt` for the module returned by `synthesizeCombinational`, with the three standard axioms only. Two things cost effort and are recorded below: the deep proof of the VED route does not see through `Signal.ult`/`Signal.ule`, and its non-native closers need two local simp lemmas for comparisons.

## Files

- `Sparkle/Gaa/Examples.lean`: the two rule systems as stage (a) values (`counterUp`, `counterDown`, `counterSched`, `counterInit`; `gcdLoad`, `gcdSubA`, `gcdSubB`, `gcdSched`, `gcdInit`, `gcdOut`). Imports `Sparkle.Gaa.Core` only.
- `Sparkle/Gaa/Lower.lean`: the counter circuit `counterSig`, its explicit recurrence, the closed form of `cycle counterSched`, `CounterT4`/`counter_T4`, and two small general lemmas (`fired_nil_hold`, `bitOf`).
- `Sparkle/Gaa/LowerGcd.lean`: the GCD circuit `gcdSig`, recurrence, closed form of `cycle gcdSched`, `GcdT4`/`gcd_T4`.
- `Tests/Gaa/T4Test.lean`: the VED route (`#verify_elab_deep`, `#ved_u1_deep`) on both circuits, the endpoint theorems, `#check`/`#print axioms`.
- `lakefile.lean`: two appended libs, `Sparkle.Gaa.Lower` (roots Examples, Lower, LowerGcd) and `Tests.Gaa.T4Test`.
- `.github/workflows/build.yml`: the "Build GAA rule core..." step now lists modules by name (see Deviations 4).

## Generator choice (step 1)

Hand-written `circuit do` per design, following one fixed recipe (not a macro, not a Lean function that emits Signals). The recipe is design §5.2: per rule in schedule order `WILL_FIRE_r = guard_r ∧ ⋀ {¬WILL_FIRE_q | q earlier, ¬compatible q r}`, and per register `x <~ mux WILL_FIRE_r1 v_r1 (mux WILL_FIRE_r2 v_r2 … x)`. The link to the `Rule` values is therefore the T4 proof, not construction: a circuit that deviates from the rules does not prove. A generator and a general theorem is stage (c) work.

Counter (`regs [8]`, inputs `[inc, dec : 1 bit]`):

```lean
def counterSig (inc dec : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let cnt ← Signal.reg 0#8
    let wfUp := inc
    let wfDown := dec &&& ~~~wfUp
    cnt <~ Signal.mux wfUp (cnt + 1#8) (Signal.mux wfDown (cnt - 1#8) cnt)
    return cnt
```

GCD (`regs [8, 8]` = a, b; inputs `[load : 1 bit, ia, ib : 8 bit]`; rules `load: load => a<~ia; b<~ib`, `subA: b < a ∧ b ≠ 0 => a <~ a - b`, `subB: a ≤ b ∧ a ≠ 0 => b <~ b - a`; schedule `[load, subA, subB]`, all three pairwise conflict):

```lean
def gcdSig (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 16) :=
  circuit do
    let a ← Signal.reg 0#8
    let b ← Signal.reg 0#8
    let aS := (a : Signal defaultDomain (BitVec 8))
    let bS := (b : Signal defaultDomain (BitVec 8))
    let wfLoad := load
    let gSubA := ((BitVec.ult · ·) <$> bS <*> aS) &&& ~~~(bS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubA := gSubA &&& ~~~wfLoad
    let gSubB := ((BitVec.ule · ·) <$> aS <*> bS) &&& ~~~(aS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubB := gSubB &&& ~~~wfLoad &&& ~~~wfSubA
    a <~ Signal.mux wfLoad ia (Signal.mux wfSubA (aS - bS) aS)
    b <~ Signal.mux wfLoad ib (Signal.mux wfSubB (bS - aS) bS)
    return aS ++ bS
```

The GCD returns `a ++ b` because the `#ved_u1_deep` entry takes one output (a tuple output is refused: "multi-output port naming unconfirmed"). The output is `gcdOut = E.cat gA gB`, so the whole register tuple is observed at the IR.

## T4 statements (step 2)

`counterState inc dec t : St counterΓ` is the register tuple of the generated Signal at `t` (the counter: its output; the GCD: the two slices of `a ++ b`); `counterIn`/`gcdIn` give the per-cycle `In Δ` (Bool as `1#1`/`0#1`). Full types:

```lean
def CounterT4 (inc dec : Signal defaultDomain Bool) : Prop :=
    counterState inc dec 0 = counterInit ∧
    (∀ t, counterState inc dec (t + 1) =
      cycle counterSched (counterState inc dec t) (counterIn inc dec t)) ∧
    (∀ t, fired counterSched (counterState inc dec t) (counterIn inc dec t) = [] →
      counterState inc dec (t + 1) = counterState inc dec t) ∧
    (∀ t, (counterSig inc dec).val t =
      cntE.denote (counterState inc dec t) (counterIn inc dec t))
theorem counter_T4 (inc dec : Signal defaultDomain Bool) : CounterT4 inc dec

def GcdT4 (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) : Prop :=
    gcdState load ia ib 0 = gcdInit ∧
    (∀ t, gcdState load ia ib (t + 1) =
      cycle gcdSched (gcdState load ia ib t) (gcdIn load ia ib t)) ∧
    (∀ t, fired gcdSched (gcdState load ia ib t) (gcdIn load ia ib t) = [] →
      gcdState load ia ib (t + 1) = gcdState load ia ib t) ∧
    (∀ t, (gcdSig load ia ib).val t =
      gcdOut.denote (gcdState load ia ib t) (gcdIn load ia ib t))
theorem gcd_T4 (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    GcdT4 load ia ib
```

Clauses: initial state; step (including hold, since `cycle` keeps `s i` for an unwritten register); hold when `fired = []` (`fired_nil_hold`, general: `fired sched s x = [] → cycle sched s x = s`); output at cycle `t` is the return expression on the state and input of the same cycle `t` (combinational, no extra delay). All inputs are arbitrary Signals; no assumption on them.

Proof shape (same for both designs):
1. `circuit do` unfolds (`simp only [runCircuitH, packRegister]`) to `Signal.loop (bundle2 (Signal.register …) …)`. The loop body is named (`counterBody`, `gcdBody`, defeq to the unfolded term) and `Sparkle.Verification.LoopProps.loop_iterate` (`loop_unfold`) turns it into an explicit recurrence (`counterRec`, `gcdRec`); the `h0`/`hS` side goals close by `rfl`.
2. Closed form of the spec side from the stage (a) values: `counter_fired`/`gcd_fired` (the greedy `fired` with all pairs `compatible = false`, by `decide`, gives "first enabled rule"), then `counter_cycle`, `gcd_cycle_a`, `gcd_cycle_b`, by cases on the guards.
3. Join: `gcdNext_eq_spec` (the circuit's `BitVec.ult`/`BitVec.ule` and `==` equal the rules' `<`, `≤`, `=`), slice lemmas for `a ++ b`.

## `#print axioms` (from the T4Test build)

```
'Sparkle.Gaa.Lower.counter_T4' depends on axioms: [propext, Quot.sound]
'Sparkle.Gaa.Lower.gcd_T4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sparkle.Gaa.Lower.counterSig.ved_u1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sparkle.Gaa.Lower.gcdSig.ved_u1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tests.Gaa.T4Test.counter_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tests.Gaa.T4Test.gcd_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The returned IR (step 3)

Route: `#verify_elab_deep f` (the deep `Cdo` route of `Tools/DeepElab.lean`; it generates the per-design trace theorem `f_deep_trace` and the replay) followed by `#ved_u1_deep f` (`Tools/VedU1Deep.lean`, `vedU1DeepEntry`: one `synthesizeCombinational` call, the returned module `f.ved_mod`, contract `f.ved_contract`, strict audit `Tools.VedStrictAudit.strictAudit` that admits only `propext`, `Classical.choice`, `Quot.sound`). Existing example of the same route: `Tests/Ved/U1MultiRegCheck.lean`. Generated theorem types (printed by `#check`):

```lean
Sparkle.Gaa.Lower.counterSig.ved_u1 : U1Stmt counterSig.ved_contract counterSig.ved_mod counterSig
Sparkle.Gaa.Lower.gcdSig.ved_u1     : U1Stmt gcdSig.ved_contract gcdSig.ved_mod gcdSig
```

with (`Tools/VedU1Contract.lean`)

```lean
def U1Stmt (c : Contract) (m : Module) (f : c.table.Ty) : Prop :=
  CorrStmt c ∧ ShapeStmt c m ∧ WidthStmt c m ∧ OrderStmt m ∧ OutputsStmt c m f
-- OutputsStmt: for every arrangement b of m.body that assigns before reading, OutputsOn c m b f
-- OutputsOn: ∀ ins, InputsOk c m ins → ∀ K, ∃ envs,
--   runModule (declWidth m) b (seedFwd m K ins) K (st0 c m) (fun _ _ => 0) = some envs ∧
--   ∀ t < K, ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧ env o.name = srcOf c f ins o.name t
```

i.e. the IR module the compiler returned, run by the IR semantics from the registers' initial values, produces at every cycle `t < K` the declaration's own output on the same inputs (data inputs bounded by their width, reset held at 0, clock free). The test also checks by `==` that `ved_u1`'s stored type is exactly `U1Stmt contract mod decl` for both.

The endpoint theorems (`Tests/Gaa/T4Test.lean`), one statement each that joins the three links:

```lean
theorem counter_endpoint :
    (∀ inc dec, CounterT4 inc dec) ∧
      U1Stmt counterSig.ved_contract counterSig.ved_mod counterSig
theorem gcd_endpoint :
    (∀ load ia ib, GcdT4 load ia ib) ∧
      U1Stmt gcdSig.ved_contract gcdSig.ved_mod gcdSig
```

Chain: IR output at `t` = `counterSig.val t` (`U1Stmt`) = `cntE.denote (state t) (in t)` with `state (t+1) = cycle counterSched (state t) (in t)`, `state 0 = counterInit` (T4). Same for GCD with `gcdOut` (`a ++ b`). Because the output exposes every register, the IR output fixes the whole register tuple; T1-T3 of stage (a) apply to that state sequence.

What the route needed (all in the test file, no Tools edit):

1. **`Signal.ult` / `Signal.ule` are not seen by the deep proof.** Minimal repro (2 regs, `a <~ mux (Signal.ult b a) (a - b) a`): `#verify_elab_deep: closers exhausted on this goal` (the goal keeps `{val := fun t => (ved_pre.val t).snd.fst}.ult …`). Spelling the comparison as `(BitVec.ult · ·) <$> bS <*> aS` (the form `Sparkle/Compiler/Elab.lean:345` maps to `lt_u`) is accepted. `Signal.lt`, `(fun x y => decide (x < y)) <$> …`, `(fun x y => x < y) <$> …`, `if x < y then 1#1 else 0#1`, `BitVec.ofBool (BitVec.ult x y)`, `bif BitVec.ult x y then 1#1 else 0#1` and reading bit 8 of a 9-bit difference with `getLsbD` are all refused by synthesis ("runCircuitH: not inlinable"); a second slice spelling (`extractLsb'`) had a type error and was not retried.
2. **bv_decide.** With default closers the GCD deep trace goes through, but with `Tests.Gaa.T4Test.gcdSig_deep_trace._native.bv_decide.ax_2`, which the strict audit refuses (`ved_u1` not registered). With `set_option sparkle.deepNoNative true` the closers are exhausted on `ved_g1.ult ved_g0 = true` vs `ved_g1 < ved_g0` (the two sides of a comparison disagree). Adding `attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide` before the command makes the `simp_all` of the non-native closer join them; then the GCD passes with the standard axioms. The counter needs neither.
3. `#ved_u1_deep` takes one output (hence `a ++ b`).
4. Registers must be given as `(a : Signal defaultDomain (BitVec 8))` before use in expressions, and constants as `(0#8 : Signal defaultDomain (BitVec 8))` inside `===`.

## Builds (final tree `HEAD` of the branch before this report commit)

| command | exit | count line |
|---|---|---|
| `kjob lake build Sparkle.Gaa.Core Sparkle.Gaa.Theorems Tests.Gaa.CoreTest Sparkle.Gaa.Examples Sparkle.Gaa.Lower Sparkle.Gaa.LowerGcd Tests.Gaa.T4Test` | 0 | Build completed successfully (345 jobs). |
| `kjob lake build Tests.Gaa.T4Test` (cold run, 5m44s total, `Tests.Gaa.T4Test` itself 329 s) | 0 | Build completed successfully (343 jobs). |

The 329 s of `T4Test` is `#verify_elab_deep gcdSig` (about 5 minutes) plus the counter (about 7 s); under the 10 minute limit, not split. First build in a fresh checkout also builds the `Tools` chain (about 340 modules, a few minutes).

## Deviations from the brief and from design

1. **Hand-written circuits, not a generator** (the brief allows it). Consequence: the link spec to circuit is the per-design proof.
2. **GCD guards use unsigned `<`, `≤`, `≠` on 8 bits** (not 16), to keep VED elaboration short; the rules are exactly the stated ones plus `load`.
3. **GCD returns `a ++ b`** (one output for `#ved_u1_deep`); the output expression is `E.cat`.
4. **CI step**: the existing target spelling `lake build Sparkle.Gaa …` fails here with `no such file: Sparkle/Gaa.lean` (lake reads `Sparkle.Gaa` as a module of the `Sparkle` lib, not as the `Sparkle.Gaa` lib; seen in the final build, independent of the new libs). The step now names modules: `Sparkle.Gaa.Core Sparkle.Gaa.Theorems Tests.Gaa.CoreTest Sparkle.Gaa.Examples Sparkle.Gaa.Lower Sparkle.Gaa.LowerGcd Tests.Gaa.T4Test`. The CI run itself was not executed here.
5. The loop body is restated once per design (`counterBody`, `gcdBody`, `gcdNext`): the proof needs `loop_iterate` with an explicit `f`; defeq to the `circuit do` unfolding is checked by the kernel (`exact`/`rfl`), not by a general lemma.
6. Step 4 (general `toCdoW` theorem) not attempted: the per-design route took the time; see below.
7. Local-attribute and `set_option` use in the test file (item 2 above) is the only deviation from the stock `#ved_u1_deep` recipe.

## Assessment for the decision point

Does the approach go through from the same definitions? **Yes for both examples.** `cycle`, `fired`, `Rule` of stage (a) appear unchanged in `CounterT4`/`GcdT4`, and the same theorem `*_endpoint` ends in `U1Stmt` for the returned module, std3 axioms only. Option B (typed core to IR `Stmt` directly) is not needed for these designs.

Costs and risks seen:
- **The circuit is not derived from the rules.** Per-design proof is 150-200 lines each, mostly the closed form of `fired` (all-conflicting rules: a priority chain). A different conflict pattern (some `compatible` pairs, so several rules fire together) is untested; the closed form would have two firing rules, which `cycle` handles through `find?` on the write sets.
- **VED grammar edges:** comparisons must be spelled with `BitVec.ult/ule` under `<$>/<*>`; only unsigned shapes were tried; non-native closing needs two local simp lemmas; one output per `#ved_u1_deep`; compile time of `#verify_elab_deep` grows steeply with the mux/compare content (counter 7 s, GCD about 5 min).
- The `U1Stmt` link states outputs only, with bounded inputs and reset held low, and with a free clock.

What stage (c) needs:
1. An emitter (macro or Lean function) from `Rule` values to `circuit do` text that produces exactly the recipe above, including the spelling constraints (register ascription, `BitVec.ult/ule` applicative form, constants as Signals) and one output.
2. A general theorem replacing the per-design closed forms: `WILL_FIRE` chain (as a Bool list fold over `sched`) equals `fired`, and the mux chain of a register equals `cycle … i`; then `E → circuit` denotation lemma per constructor (the `E` constructors used so far: `reg inp const add sub and not eq lt le cat`), so that `loop_iterate` closes by one lemma instead of a restated body.
3. Either upstream the two comparison lemmas (and the `Signal.ult` unfolding) into the deep closers, or keep the local attribute in each generated check.
4. A budget for VED time on bigger rule systems (the 20-rule example of design §9 (c)); the GCD at 3 rules already takes 5 minutes, so a size sweep is the first thing to measure. If it grows past what CI tolerates, the fallback is the weaker, per-design T4 plus a sampled IR test for large designs.
