/-
  Guarded atomic actions: per-rule invariants lifted over input streams, and
  the GCD rule system proved with T3 (`Sparkle/Gaa/Theorems.lean`).

  Spec level: the state sequence is the `cycle gcdSched` iterate over an
  input stream.  Generic lemmas first (they belong in `Theorems.lean`; they
  live here while that file is frozen), then the GCD statements.  Every GCD
  statement is reduced to one obligation per rule; the merged next-state
  function is never unfolded.
-/
import Sparkle.Gaa.Theorems
import Sparkle.Gaa.Examples

namespace Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Generic lemmas -/

/-- The state sequence of `sched` over the input stream `x`. -/
def IsTrace (sched : List (Rule Γ Δ)) (x : Nat → In Δ) (st : Nat → St Γ) : Prop :=
  ∀ t, st (t + 1) = cycle sched (st t) (x t)

/-- Invariant over a whole trace, from T3: preserved by every rule of `rules`
(under its guard), holds initially, hence holds at every cycle. -/
theorem trace_inv (rules sched : List (Rule Γ Δ)) (hsub : ∀ r ∈ sched, r ∈ rules)
    (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true →
      Inv (r.body s x))
    (x : Nat → In Δ) (st : Nat → St Γ) (hst : IsTrace sched x st)
    (h0 : Inv (st 0)) : ∀ t, Inv (st t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ n ih => rw [hst n]; exact T3 rules sched hsub Inv hinv _ _ ih

/-- Only the rules of `sub` can be enabled at `(s, x)`: then only they fire. -/
theorem fired_subset (sched sub : List (Rule Γ Δ)) (s : St Γ) (x : In Δ)
    (h : ∀ r ∈ sched, r ∉ sub → r.guardV s x = false) :
    ∀ r ∈ fired sched s x, r ∈ sub := by
  intro r hr
  refine Classical.byContradiction fun hn => ?_
  have h1 := fired_guard sched s x r hr
  have h2 := h r (fired_mem sched s x r hr) hn
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- T2 for a cycle whose fired rules all lie in `rules` (the schedule itself
need not). -/
theorem T2_fired (rules sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ)
    (hfire : ∀ r ∈ fired sched s x, r ∈ rules) :
    Steps rules x s (fired sched s x) (cycle sched s x) := by
  rw [T1]
  exact serial_steps rules x s _ s (fired_pairwise sched s x) (fired_guard sched s x)
    hfire (fun _ _ _ _ => rfl)

/-- T3 for a cycle in which only the rules of `sub` fire: the invariant only
has to be preserved by `sub`. -/
theorem T3_sub (sub sched : List (Rule Γ Δ)) (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ sub, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true →
      Inv (r.body s x))
    (s : St Γ) (x : In Δ) (hfire : ∀ r ∈ fired sched s x, r ∈ sub) :
    Inv s → Inv (cycle sched s x) :=
  Steps.inv Inv (fun r hr s hs hg => hinv r hr s x hs hg) (T2_fired sub sched s x hfire)

/-- Invariant over an interval `[t0, t0 + n]` of a trace in which, at every
cycle `u ∈ [t0, t0 + n)`, only the rules of `sub` fire. -/
theorem trace_inv_interval (sched sub : List (Rule Γ Δ)) (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ sub, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true →
      Inv (r.body s x))
    (x : Nat → In Δ) (st : Nat → St Γ) (hst : IsTrace sched x st) (t0 : Nat) :
    ∀ n, (∀ u, t0 ≤ u → u < t0 + n → ∀ r ∈ fired sched (st u) (x u), r ∈ sub) →
      Inv (st t0) → Inv (st (t0 + n)) := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro hw h0
    have := ih (fun u h1 h2 => hw u h1 (by omega)) h0
    rw [← Nat.add_assoc, hst (t0 + n)]
    exact T3_sub sub sched Inv hinv _ _ (hw (t0 + n) (by omega) (by omega)) this

/-- A cycle in which exactly one rule fires is that rule's body. -/
theorem cycle_single (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) (r : Rule Γ Δ)
    (h : fired sched s x = [r]) : cycle sched s x = r.body s x := by
  funext i
  unfold cycle
  rw [h]
  by_cases hw : r.inW i = true
  · simp [hw]
  · have : r.inW i = false := by simpa using hw
    simp [this, body_frame r s x i this]


end Sparkle.Gaa

/-! ### GCD -/

namespace Sparkle.Gaa.Examples

open Sparkle.Gaa

/-- Register `a`, `b` of a GCD state, and the inputs of one cycle, as naturals. -/
def regA (s : St gcdΓ) : Nat := (s ⟨0, by decide⟩).toNat
def regB (s : St gcdΓ) : Nat := (s ⟨1, by decide⟩).toNat
def inLoad (x : In gcdΔ) : BitVec 1 := x ⟨0, by decide⟩
def inA (x : In gcdΔ) : Nat := (x ⟨1, by decide⟩).toNat
def inB (x : In gcdΔ) : Nat := (x ⟨2, by decide⟩).toNat

/-! #### Rule facts: guards, bodies, conflicts (the only places the syntax is unfolded) -/

theorem subA_guard (s : St gcdΓ) (x : In gcdΔ) :
    gcdSubA.guardV s x = true ↔ regB s < regA s ∧ regB s ≠ 0 := by
  simp only [Rule.guardV, gcdSubA, Rule.ofList, E.denote, gA, gB, regA, regB]
  by_cases h1 : s ⟨1, by decide⟩ < s ⟨0, by decide⟩ <;>
  by_cases h2 : s ⟨1, by decide⟩ = BitVec.ofNat 8 0 <;>
  simp_all [BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_ofNat] <;> (split <;> simp_all)

theorem subB_guard (s : St gcdΓ) (x : In gcdΔ) :
    gcdSubB.guardV s x = true ↔ regA s ≤ regB s ∧ regA s ≠ 0 := by
  simp only [Rule.guardV, gcdSubB, Rule.ofList, E.denote, gA, gB, regA, regB]
  by_cases h1 : s ⟨0, by decide⟩ ≤ s ⟨1, by decide⟩ <;>
  by_cases h2 : s ⟨0, by decide⟩ = BitVec.ofNat 8 0 <;>
  simp_all [BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ofNat] <;> (split <;> simp_all)

theorem load_guard (s : St gcdΓ) (x : In gcdΔ) :
    gcdLoad.guardV s x = true ↔ inLoad x = 1#1 := by
  simp [Rule.guardV, gcdLoad, Rule.ofList, E.denote, gLoad, inLoad]

theorem bv8_sub_toNat (a b : BitVec 8) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  omega

theorem subA_body (s : St gcdΓ) (x : In gcdΔ) (h : regB s < regA s) :
    regA (gcdSubA.body s x) = regA s - regB s ∧ regB (gcdSubA.body s x) = regB s :=
  ⟨bv8_sub_toNat _ _ (Nat.le_of_lt h), rfl⟩

theorem subB_body (s : St gcdΓ) (x : In gcdΔ) (h : regA s ≤ regB s) :
    regA (gcdSubB.body s x) = regA s ∧ regB (gcdSubB.body s x) = regB s - regA s :=
  ⟨rfl, bv8_sub_toNat _ _ h⟩

theorem load_body (s : St gcdΓ) (x : In gcdΔ) :
    regA (gcdLoad.body s x) = inA x ∧ regB (gcdLoad.body s x) = inB x := by
  simp [regA, regB, inA, inB, Rule.body, gcdLoad, Rule.ofList, E.denote, gIa, gIb]

theorem comp_load_subA : compatible gcdLoad gcdSubA = false := by decide
theorem comp_load_subB : compatible gcdLoad gcdSubB = false := by decide
theorem comp_subA_subB : compatible gcdSubA gcdSubB = false := by decide

/-- Cycle with `load` high: the load rule alone fires. -/
theorem fired_load (s : St gcdΓ) (x : In gcdΔ) (h : inLoad x = 1#1) :
    fired gcdSched s x = [gcdLoad] := by
  have hl := (load_guard s x).2 h
  simp [fired, gcdSched, hl, comp_load_subA, comp_load_subB]

/-- `load` low, `subA` enabled: `subA` alone fires. -/
theorem fired_subA (s : St gcdΓ) (x : In gcdΔ) (h : inLoad x ≠ 1#1)
    (hA : gcdSubA.guardV s x = true) : fired gcdSched s x = [gcdSubA] := by
  have hl : gcdLoad.guardV s x = false := by
    cases hh : gcdLoad.guardV s x
    · rfl
    · exact absurd ((load_guard s x).1 hh) h
  simp [fired, gcdSched, hl, hA, comp_subA_subB]

/-- `load` low, `subA` disabled, `subB` enabled: `subB` alone fires. -/
theorem fired_subB (s : St gcdΓ) (x : In gcdΔ) (h : inLoad x ≠ 1#1)
    (hA : gcdSubA.guardV s x = false) (hB : gcdSubB.guardV s x = true) :
    fired gcdSched s x = [gcdSubB] := by
  have hl : gcdLoad.guardV s x = false := by
    cases hh : gcdLoad.guardV s x
    · rfl
    · exact absurd ((load_guard s x).1 hh) h
  simp [fired, gcdSched, hl, hA, hB]

/-- Only the sub rules can fire while `load` is low. -/
theorem fired_low (s : St gcdΓ) (x : In gcdΔ) (h : inLoad x ≠ 1#1) :
    ∀ r ∈ fired gcdSched s x, r ∈ [gcdSubA, gcdSubB] := by
  apply fired_subset
  intro r hr hn
  have hl : gcdLoad.guardV s x = false := by
    cases hh : gcdLoad.guardV s x
    · rfl
    · exact absurd ((load_guard s x).1 hh) h
  simp only [gcdSched, List.mem_cons, List.not_mem_nil, or_false] at hr hn
  rcases hr with rfl | rfl | rfl
  · exact hl
  · exact absurd (Or.inl rfl) hn
  · exact absurd (Or.inr rfl) hn

/-! #### (a) Per rule: `Nat.gcd a b` is preserved under the guard -/

/-- The invariant: `gcd a b = g`. -/
def GcdInv (g : Nat) (s : St gcdΓ) : Prop := Nat.gcd (regA s) (regB s) = g

/-- Obligation for `subA` (1). -/
theorem subA_preserves (g : Nat) (s : St gcdΓ) (x : In gcdΔ) (h : GcdInv g s)
    (hg : gcdSubA.guardV s x = true) : GcdInv g (gcdSubA.body s x) := by
  obtain ⟨h1, _⟩ := (subA_guard s x).1 hg
  obtain ⟨e1, e2⟩ := subA_body s x h1
  unfold GcdInv at *
  rw [e1, e2, ← h]
  exact Nat.gcd_sub_self_left (Nat.le_of_lt h1)

/-- Obligation for `subB` (1). -/
theorem subB_preserves (g : Nat) (s : St gcdΓ) (x : In gcdΔ) (h : GcdInv g s)
    (hg : gcdSubB.guardV s x = true) : GcdInv g (gcdSubB.body s x) := by
  obtain ⟨h1, _⟩ := (subB_guard s x).1 hg
  obtain ⟨e1, e2⟩ := subB_body s x h1
  unfold GcdInv at *
  rw [e1, e2, ← h]
  exact Nat.gcd_sub_self_right h1

theorem sub_rules_preserve (g : Nat) :
    ∀ r ∈ [gcdSubA, gcdSubB], ∀ (s : St gcdΓ) (x : In gcdΔ), GcdInv g s →
      r.guardV s x = true → GcdInv g (r.body s x) := by
  intro r hr s x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact subA_preserves g s x
  · exact subB_preserves g s x

/-! #### (b) The gcd of the loaded values is kept until the next load -/

/-- `load` high at `t0`, low at every cycle strictly between `t0` and `t`:
`gcd a b` at `t` is the gcd of the loaded inputs.  (State `t0 + 1` is the
first one holding the loaded values.) -/
theorem gcd_kept (x : Nat → In gcdΔ) (st : Nat → St gcdΓ) (hst : IsTrace gcdSched x st)
    (t0 : Nat) (hload : inLoad (x t0) = 1#1) (t : Nat) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → inLoad (x u) ≠ 1#1) :
    Nat.gcd (regA (st t)) (regB (st t)) = Nat.gcd (inA (x t0)) (inB (x t0)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = t0 + 1 + n := ⟨t - (t0 + 1), by omega⟩
  have hbase : GcdInv (Nat.gcd (inA (x t0)) (inB (x t0))) (st (t0 + 1)) := by
    rw [hst t0, cycle_single _ _ _ _ (fired_load _ _ hload)]
    obtain ⟨e1, e2⟩ := load_body (st t0) (x t0)
    unfold GcdInv; rw [e1, e2]
  exact trace_inv_interval gcdSched [gcdSubA, gcdSubB] (GcdInv _)
    (sub_rules_preserve _) x st hst (t0 + 1) n
    (fun u h1 h2 => fired_low _ _ (hlow u (by omega) (by omega))) hbase

/-! #### (c) Result correctness -/

/-- With neither sub rule enabled, one register is `0` and the other is the gcd. -/
theorem gcd_result_of_idle (s : St gcdΓ) (x : In gcdΔ)
    (hA : gcdSubA.guardV s x = false) (hB : gcdSubB.guardV s x = false) :
    (regA s = 0 ∨ regB s = 0) ∧ regA s + regB s = Nat.gcd (regA s) (regB s) := by
  have hA' : ¬ (regB s < regA s ∧ regB s ≠ 0) := fun h => by
    have := (subA_guard s x).2 h; simp_all
  have hB' : ¬ (regA s ≤ regB s ∧ regA s ≠ 0) := fun h => by
    have := (subB_guard s x).2 h; simp_all
  have h0 : regA s = 0 ∨ regB s = 0 := by omega
  refine ⟨h0, ?_⟩
  rcases h0 with h | h <;> simp [h]

/-- Full correctness: loaded at `t0`, quiet loads on `(t0, t)`, and no sub rule
enabled at `t`: the sum of the registers (the nonzero one, or `0`) is the gcd
of the loaded inputs. -/
theorem gcd_correct (x : Nat → In gcdΔ) (st : Nat → St gcdΓ) (hst : IsTrace gcdSched x st)
    (t0 : Nat) (hload : inLoad (x t0) = 1#1) (t : Nat) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → inLoad (x u) ≠ 1#1)
    (hA : gcdSubA.guardV (st t) (x t) = false) (hB : gcdSubB.guardV (st t) (x t) = false) :
    (regA (st t) = 0 ∨ regB (st t) = 0) ∧
      regA (st t) + regB (st t) = Nat.gcd (inA (x t0)) (inB (x t0)) := by
  obtain ⟨h0, h1⟩ := gcd_result_of_idle _ _ hA hB
  exact ⟨h0, by rw [h1]; exact gcd_kept x st hst t0 hload t ht hlow⟩

/-! #### (d) Progress -/

/-- Obligation for `subA` (1): the sum of the registers decreases. -/
theorem subA_decreases (s : St gcdΓ) (x : In gcdΔ) (hg : gcdSubA.guardV s x = true) :
    regA (gcdSubA.body s x) + regB (gcdSubA.body s x) < regA s + regB s := by
  obtain ⟨h1, h2⟩ := (subA_guard s x).1 hg
  obtain ⟨e1, e2⟩ := subA_body s x h1
  omega

/-- Obligation for `subB` (1). -/
theorem subB_decreases (s : St gcdΓ) (x : In gcdΔ) (hg : gcdSubB.guardV s x = true) :
    regA (gcdSubB.body s x) + regB (gcdSubB.body s x) < regA s + regB s := by
  obtain ⟨h1, h2⟩ := (subB_guard s x).1 hg
  obtain ⟨e1, e2⟩ := subB_body s x h1
  omega

/-- While `load` is low and a sub rule is enabled, `a + b` strictly decreases. -/
theorem gcd_step_decreases (s : St gcdΓ) (x : In gcdΔ) (h : inLoad x ≠ 1#1)
    (he : gcdSubA.guardV s x = true ∨ gcdSubB.guardV s x = true) :
    regA (cycle gcdSched s x) + regB (cycle gcdSched s x) < regA s + regB s := by
  cases hA : gcdSubA.guardV s x
  · have hB : gcdSubB.guardV s x = true := by simp_all
    rw [cycle_single _ _ _ _ (fired_subB s x h hA hB)]
    exact subB_decreases s x hB
  · rw [cycle_single _ _ _ _ (fired_subA s x h hA)]
    exact subA_decreases s x hA

/-- Latency: `load` high at `t0` and low on the next `ia + ib` cycles; then,
within `ia + ib + 1` cycles after `t0`, some cycle `t` has no sub rule enabled,
and at it the register sum is the gcd of the loaded inputs. -/
theorem gcd_latency (x : Nat → In gcdΔ) (st : Nat → St gcdΓ) (hst : IsTrace gcdSched x st)
    (t0 : Nat) (hload : inLoad (x t0) = 1#1)
    (hlow : ∀ u, t0 < u → u < t0 + 1 + (inA (x t0) + inB (x t0)) → inLoad (x u) ≠ 1#1) :
    ∃ t, t0 < t ∧ t ≤ t0 + 1 + (inA (x t0) + inB (x t0)) ∧
      gcdSubA.guardV (st t) (x t) = false ∧ gcdSubB.guardV (st t) (x t) = false ∧
      (regA (st t) = 0 ∨ regB (st t) = 0) ∧
      regA (st t) + regB (st t) = Nat.gcd (inA (x t0)) (inB (x t0)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = inA (x t0) + inB (x t0) := ⟨_, rfl⟩
  rw [← hN] at hlow ⊢
  have hs1 : regA (st (t0 + 1)) + regB (st (t0 + 1)) = N := by
    rw [hst t0, cycle_single _ _ _ _ (fired_load _ _ hload)]
    obtain ⟨e1, e2⟩ := load_body (st t0) (x t0)
    omega
  refine Classical.byContradiction fun hno => ?_
  have hen : ∀ k, k ≤ N → gcdSubA.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) = true ∨
      gcdSubB.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) = true := by
    intro k hk
    refine Classical.byContradiction fun hk' => ?_
    apply hno
    have hA : gcdSubA.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) = false := by
      cases h : gcdSubA.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) <;> simp_all
    have hB : gcdSubB.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) = false := by
      cases h : gcdSubB.guardV (st (t0 + 1 + k)) (x (t0 + 1 + k)) <;> simp_all
    obtain ⟨h0, h1⟩ := gcd_result_of_idle _ _ hA hB
    refine ⟨t0 + 1 + k, by omega, by omega, hA, hB, h0, ?_⟩
    rw [h1]
    exact gcd_kept x st hst t0 hload _ (by omega) (fun u h1 h2 => hlow u h1 (by omega))
  -- the sum is at most `N - k` after `k` quiet cycles
  have hsum : ∀ k, k ≤ N →
      regA (st (t0 + 1 + k)) + regB (st (t0 + 1 + k)) + k ≤ N := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.add_zero]; omega
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hd := gcd_step_decreases (st (t0 + 1 + k)) (x (t0 + 1 + k))
        (hlow _ (by omega) (by omega)) (hen k (by omega))
      rw [← hst (t0 + 1 + k)] at hd
      have : t0 + 1 + (k + 1) = t0 + 1 + k + 1 := by omega
      rw [this]
      omega
  have hN0 := hsum N (Nat.le_refl N)
  have hpos : 0 < regA (st (t0 + 1 + N)) + regB (st (t0 + 1 + N)) := by
    rcases hen N (Nat.le_refl N) with h | h
    · have := ((subA_guard _ _).1 h); omega
    · have := ((subB_guard _ _).1 h); omega
  omega

end Sparkle.Gaa.Examples
