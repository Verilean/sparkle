# GAA unit C, part 1: per-rule invariants on the GCD rule system (issue sparkle-gaa-inv)

Files: `Sparkle/Gaa/Invariants.lean` (new), `Tests/Gaa/InvTest.lean` (new), two `lean_lib` entries in
`lakefile.lean` (needed so the new modules can be built by name). Core, Theorems, Lower*, Examples are untouched.
The generic lemmas below belong in `Theorems.lean`; they live in `Invariants.lean` for now (move them later).

## Generic lemmas (namespace `Sparkle.Gaa`)

```lean
def IsTrace (sched) (x : Nat → In Δ) (st : Nat → St Γ) : Prop := ∀ t, st (t+1) = cycle sched (st t) (x t)

theorem trace_inv (rules sched) (hsub : ∀ r ∈ sched, r ∈ rules) (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ s x, Inv s → r.guardV s x = true → Inv (r.body s x))
    (x) (st) (hst : IsTrace sched x st) (h0 : Inv (st 0)) : ∀ t, Inv (st t)

theorem fired_subset (sched sub) (s) (x) (h : ∀ r ∈ sched, r ∉ sub → r.guardV s x = false) :
    ∀ r ∈ fired sched s x, r ∈ sub                       -- from fired_guard / fired_mem

theorem T2_fired (rules sched) (s) (x) (hfire : ∀ r ∈ fired sched s x, r ∈ rules) :
    Steps rules x s (fired sched s x) (cycle sched s x)

theorem T3_sub (sub sched) (Inv) (hinv : ∀ r ∈ sub, ∀ s x, Inv s → r.guardV s x = true → Inv (r.body s x))
    (s) (x) (hfire : ∀ r ∈ fired sched s x, r ∈ sub) : Inv s → Inv (cycle sched s x)

theorem trace_inv_interval (sched sub) (Inv) (hinv : … as T3_sub …) (x) (st) (hst : IsTrace sched x st) (t0) :
    ∀ n, (∀ u, t0 ≤ u → u < t0 + n → ∀ r ∈ fired sched (st u) (x u), r ∈ sub) →
      Inv (st t0) → Inv (st (t0 + n))

theorem cycle_single (sched) (s) (x) (r) (h : fired sched s x = [r]) : cycle sched s x = r.body s x
```

## GCD statements (namespace `Sparkle.Gaa.Examples`; `regA s = (s a).toNat`, `inLoad x`, `inA x`, `inB x`)

(a) per rule, with `GcdInv g s := Nat.gcd (regA s) (regB s) = g`:
```lean
theorem subA_preserves (g) (s) (x) (h : GcdInv g s) (hg : gcdSubA.guardV s x = true) : GcdInv g (gcdSubA.body s x)
theorem subB_preserves (g) (s) (x) (h : GcdInv g s) (hg : gcdSubB.guardV s x = true) : GcdInv g (gcdSubB.body s x)
```
BitVec subtraction does not wrap under the guard: `bv8_sub_toNat (a b : BitVec 8) (h : b.toNat ≤ a.toNat)`.

(b)
```lean
theorem gcd_kept (x) (st) (hst : IsTrace gcdSched x st) (t0) (hload : inLoad (x t0) = 1#1) (t) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → inLoad (x u) ≠ 1#1) :
    Nat.gcd (regA (st t)) (regB (st t)) = Nat.gcd (inA (x t0)) (inB (x t0))
```
Reading of the brief: `st (t0+1)` is the first state holding the loaded values, and `st t` depends only on the
loads at cycles `< t`, so `load` is required low on the open interval `(t0, t)`; this is weaker than `(t0, t]`.

(c)
```lean
theorem gcd_result_of_idle (s) (x) (hA : gcdSubA.guardV s x = false) (hB : gcdSubB.guardV s x = false) :
    (regA s = 0 ∨ regB s = 0) ∧ regA s + regB s = Nat.gcd (regA s) (regB s)
theorem gcd_correct … (hA : gcdSubA.guardV (st t) (x t) = false) (hB : gcdSubB.guardV (st t) (x t) = false) :
    (regA (st t) = 0 ∨ regB (st t) = 0) ∧ regA (st t) + regB (st t) = Nat.gcd (inA (x t0)) (inB (x t0))
```
(d)
```lean
theorem gcd_step_decreases (s) (x) (h : inLoad x ≠ 1#1)
    (he : gcdSubA.guardV s x = true ∨ gcdSubB.guardV s x = true) :
    regA (cycle gcdSched s x) + regB (cycle gcdSched s x) < regA s + regB s
theorem gcd_latency (x) (st) (hst) (t0) (hload : inLoad (x t0) = 1#1)
    (hlow : ∀ u, t0 < u → u < t0 + 1 + (inA (x t0) + inB (x t0)) → inLoad (x u) ≠ 1#1) :
    ∃ t, t0 < t ∧ t ≤ t0 + 1 + (inA (x t0) + inB (x t0)) ∧
      gcdSubA.guardV (st t) (x t) = false ∧ gcdSubB.guardV (st t) (x t) = false ∧
      (regA (st t) = 0 ∨ regB (st t) = 0) ∧ regA (st t) + regB (st t) = Nat.gcd (inA (x t0)) (inB (x t0))
```

## Axioms (`#gaa_assert_axioms` in `Tests/Gaa/InvTest.lean`; allowlist propext, Classical.choice, Quot.sound, a failure stops the build)
- `trace_inv`, `trace_inv_interval`, `T3_sub`: `propext, Quot.sound`.
- `gcd_kept`, `gcd_correct`, `gcd_step_decreases`, `gcd_latency`, and the sample theorems: `propext, Classical.choice, Quot.sound`.
No `sorry`; no `native_decide`.

## Obligations per rule
- (a)/(b): subA 1, subB 1 (`sub_rules_preserve`, via `trace_inv_interval`). The load rule is not in the subset;
  its cycle is the single fact `fired_load` + `cycle_single` + `load_body` (the base of (b)).
- (c): none per rule (a fact about guards at one state).
- (d): subA 1, subB 1 (`subA_decreases`, `subB_decreases`).
Only the rule syntax is unfolded (guard/body/footprint lemmas `*_guard`, `*_body`, `comp_*`, `fired_*`); the merged
next-state function `cycle` is never unfolded in a GCD theorem.

## Test
Sanity: input stream loading 48, 18 at cycle 0 and `load` low after; `#guard` on the run
`(a,b) = (0,0),(48,18),(30,18),(12,18),(12,6),(6,6),(6,0),…` (gcd 6), and `sample_kept`, `sample_correct`
instantiate `gcd_kept` / `gcd_correct` on it. Note for test authors: a state function built by iterating `cycle`
re-evaluates its history on every register read (exponential); `runV` forces each cycle once.

## Builds
- `kjob lake build Sparkle.Gaa.Invariants Tests.Gaa.InvTest` → exit 0, `Build completed successfully (11 jobs).`
- `kjob lake build Tests.Gaa.InvTest` (earlier run) → exit 0, `Build completed successfully (11 jobs).`

## Signal transfer (done later, in the FIFO hardware unit)
This section originally listed the transfer as left over. It was done after the general T4/T4P:
- GCD: `Sparkle/Gaa/GcdSignal.lean` restates `gcd_kept`, `gcd_correct`, `gcd_latency` on the registers of the
  generated Signal loop (`gcdSys.state` of the Signal inputs `load`, `ia`, `ib`), one application of `isTrace` each.
- FIFO: `Sparkle/Gaa/FifoSignal.lean` restates the FIFO theorems (events = firings, queue step, first = head,
  conservation, `length_le` (count at most 4)) on the generated `fifoSig`.
- Both are checked by `#gaa_assert_axioms` in `Tests/Gaa/SignalTransferTest.lean`; details in
  `notes/gaa/fifo-hw-report.md` §2.
- The generic lemmas stay in `Invariants.lean`; they were not moved into `Theorems.lean`.
