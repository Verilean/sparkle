# GAA stage (a) report: typed rule core, footprints, T1-T3

Branch `feat/gaa-core` (worktree branch `kjob/kjob-claude-sparkle-gaa-core-0468`), base `1b431a34`. New files only; no existing compiler or backend file touched.
T1 went through as designed (prefix invariant, no commutativity). No `sorry`, no `native_decide`, no new axioms.

## Files

- `Sparkle/Gaa/Core.lean`: definitions (imports nothing beyond core Lean).
- `Sparkle/Gaa/Theorems.lean`: footprint lemmas, `fired` properties, T1, T2, T3.
- `Tests/Gaa/CoreTest.lean`: controls, counter, `#print axioms`.
- `lakefile.lean`: two appended libs, `Sparkle.Gaa` (roots `Sparkle.Gaa.Core`, `Sparkle.Gaa.Theorems`) and `Tests.Gaa.CoreTest`. The `Sparkle` lib and `Sparkle.lean` umbrella are unchanged (the default `Sparkle` root only builds modules it imports).

## Definitions (namespace `Sparkle.Gaa`)

```lean
inductive E (Γ Δ : List Nat) : Nat → Type   -- const, reg, inp, add sub mul and or xor shl shr not neg mux eq lt le slt sle cat slice
abbrev St (Γ : List Nat) := ∀ i : Fin Γ.length, BitVec (Γ.get i)
abbrev In (Δ : List Nat) := ∀ j : Fin Δ.length, BitVec (Δ.get j)
def E.denote (s : St Γ) (x : In Δ) : {w : Nat} → E Γ Δ w → BitVec w
def E.usesReg (k : Fin Γ.length) : {w : Nat} → E Γ Δ w → Bool
structure Rule (Γ Δ : List Nat) where
  guard : E Γ Δ 1
  writes : ∀ i : Fin Γ.length, Option (E Γ Δ (Γ.get i))
def Rule.ofList (guard : E Γ Δ 1) (ws : List (Σ i : Fin Γ.length, E Γ Δ (Γ.get i))) : Rule Γ Δ
def Rule.inW (r : Rule Γ Δ) (i : Fin Γ.length) : Bool
def Rule.inR (r : Rule Γ Δ) (i : Fin Γ.length) : Bool
def Rule.guardV (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : Bool
def Rule.body (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : St Γ
def Rule.run (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : Option (St Γ)
def serial (x : In Δ) : List (Rule Γ Δ) → St Γ → St Γ
def compatible (a b : Rule Γ Δ) : Bool          -- a.W ∩ (b.R ∪ b.W) = ∅, asymmetric
def fired (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) : List (Rule Γ Δ)   -- greedy foldl
def cycle (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) : St Γ
def oneStep (rules : List (Rule Γ Δ)) (x : In Δ) (s s' : St Γ) : Prop
```

`inR r i` = guard uses `i`, or some write's right-hand side uses `i` (a conditional write is `mux p v (reg x)`, so the hold path puts `x` in `R`). `inW r i` = `(r.writes i).isSome`.

## Theorems (full types)

```lean
theorem E.denote_congr (s s' : St Γ) (x : In Δ) {w : Nat} (e : E Γ Δ w)
    (h : ∀ i, e.usesReg i = true → s i = s' i) : e.denote s x = e.denote s' x
theorem guard_reads (r : Rule Γ Δ) (s s' : St Γ) (x : In Δ)
    (h : ∀ i, r.inR i = true → s i = s' i) : r.guardV s x = r.guardV s' x
theorem body_reads (r : Rule Γ Δ) (s s' : St Γ) (x : In Δ)
    (h : ∀ i, r.inR i = true → s i = s' i) :
    ∀ i, r.inW i = true → r.body s x i = r.body s' x i
theorem body_frame (r : Rule Γ Δ) (s : St Γ) (x : In Δ) (i : Fin Γ.length)
    (h : r.inW i = false) : r.body s x i = s i
theorem fired_pairwise / fired_guard / fired_mem   -- F pairwise compatible; every member's guard true at s; members ∈ sched
theorem step_fresh, serial_eq_merge                 -- the prefix invariant (Fresh F s t)

theorem T1 (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    cycle sched s x = serial x (fired sched s x) s

inductive Steps (rules : List (Rule Γ Δ)) (x : In Δ) : St Γ → List (Rule Γ Δ) → St Γ → Prop
  | nil (s) : Steps rules x s [] s
  | cons : r ∈ rules → r.run s x = some s' → Steps rules x s' rs s'' → Steps rules x s (r :: rs) s''

theorem T2 (rules sched : List (Rule Γ Δ)) (hsub : ∀ r ∈ sched, r ∈ rules)
    (s : St Γ) (x : In Δ) : Steps rules x s (fired sched s x) (cycle sched s x)

theorem T3 (rules sched : List (Rule Γ Δ)) (hsub : ∀ r ∈ sched, r ∈ rules)
    (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true → Inv (r.body s x))
    (s : St Γ) (x : In Δ) : Inv s → Inv (cycle sched s x)
```

T1 proof: `serial_eq_merge` by induction on the fired list, with `Fresh F s t` (current state agrees with the start state on the footprint of every remaining rule). `step_fresh` gives: head's guard still holds (`guard_reads`), its writes equal those from the start state (`body_reads`), and the tail stays fresh (`compatible` + `body_frame`). `Steps` has exactly `F.length` steps, one per fired rule in order. T2 and T3 follow from the same lemma; T3 by induction over `Steps`.

Scope (also in the doc comments): `F = []` is a stutter; inputs are fixed within a cycle; observation at cycle boundaries; no fairness, liveness or starvation freedom; no claim about step counts of other schedules.

## `#print axioms` (from the test build)

```
'Sparkle.Gaa.T1' depends on axioms: [propext, Quot.sound]
'Sparkle.Gaa.T2' depends on axioms: [propext, Quot.sound]
'Sparkle.Gaa.T3' depends on axioms: [propext, Quot.sound]
```

## Builds (each from the final tree)

| command | exit | count line |
|---|---|---|
| `kjob lake build Sparkle.Gaa.Core` | 0 | Build completed successfully (3 jobs). |
| `kjob lake build Sparkle.Gaa.Theorems` | 0 | Build completed successfully (5 jobs). |
| `kjob lake build Tests.Gaa.CoreTest` | 0 | Build completed successfully (7 jobs). |

## Tests (`Tests/Gaa/CoreTest.lean`)

- Counter up/down (regs `[8]`, inputs `[inc, dec]`), start 5: both enabled gives 6 (`up` wins, one rule fired); only dec gives 4; only inc gives 6; none gives 5 (stutter, 0 fired); wraparound 255 to 0. `#eval` gives `(6, 4, 5)`. T1 instance.
- Conditional hold `if p then x <~ 1`: `inR p`, `inR x`, `inW x` true, `inW p` false.
- Wrong footprint: states agreeing on `{p}` only (x = 3 vs 4) give different written values, so `body_reads` needs `x ∈ R`.
- Never-fire a/b/c (all guards true): fired write sets are `a` and `c`; `x = 1`, `y = 2`.
- `a: y <~ x`, `b: x <~ 1` from 0: `compatible a b`, not `compatible b a`; cycle = serial `a;b` = (x,y) = (1,0); serial `b;a` = (1,1) (bodies do not commute, T1 does not need it).
- T3 instance: invariant `x ≤ 1` of the hold rule lifts to the cycle.
- Concrete computations use `decide +kernel` (kernel reduction only; it adds no axiom, unlike `native_decide`, which is not used).

## Deviations from the design, and why

1. **Own expression type `E` instead of `CExpr`.** Same constructor set and denotation as `CExpr`; separate register and input contexts (`E.reg`, `E.inp`) instead of one `Γr ++ Γi` context. Reason: no casts through `List.append`, no import of the heavy `Tools/DeepElab.lean` chain, and `usesReg` is simple. Cost for stage (b): a translation `E → CExpr` (or moving `CExpr`) is needed for `toCdoW`; it is structural, constructor for constructor. Constructor widths follow `CExpr` (`const` carries its width as the index; `slice` width `hi - lo + 1`).
2. **`writes` is a total function `∀ i, Option (E …)`, not a list plus `Nodup`.** At most one write per register holds by construction, and `body` needs no cast or `find?`. `Rule.ofList` converts a list of writes (first write per register wins). The footprint `W` is `isSome`, and `R` quantifies over `List.finRange`; both are computed from syntax, as designed.
3. **Footprints are `Bool` predicates, not `Finset`.** The repo has no Mathlib. Lemmas state agreement as `∀ i, inR r i = true → …`.
4. **`Steps` (list-indexed) is the T2 statement,** instead of an iterated `oneStep`; `oneStep` is defined and `Steps.cons` carries `r ∈ rules` and `r.run s x = some s'`, i.e. one `oneStep` per element. `Steps.oneStep_of` (name is loose) states that the stepped rules are in `rules`.
5. `fired` is the design's `foldl`; its invariant is proved by a generalised-accumulator lemma `fired_fold`.

## Left for stage (b)

- `E → CExpr` (or reuse) and `RuleSys.toCdoW` with the general theorem (init, step with hold, output timing = T4 general part).
- Emitter to `circuit do` for the counter and GCD; per-design T4 through the chain of design §5.4, with the VED route named, theorem types quoted and axioms listed.
- Decision point of design §9 (b): if T4 cannot be stated from these same `Rule` values, revisit option B.
- Not in stage (a): a schedule-is-a-permutation check, the `rules do` macro and refusal controls of §3.3 (alias, shadowing, hidden state, double write, stateful input), conflict table, never-fire lint.
