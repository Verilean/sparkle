/-
  IP.PQC.Proof.Stutter — inserting wait cycles does not change a machine's trace (notes/pqc/shared-sponge.md,
  section 15). Pure statements about a state machine `Φ : σ → ι → σ`; no hardware here.

  `stutter`: let `r1` be the run on inputs `i1` and `r2` the run on inputs `i2`, from the same initial state. If
  `i2` is `i1` with extra cycles inserted (`i2 (τ t) = i1 t`, `τ` strictly increasing, `τ 0 = 0`), and at every
  inserted cycle the machine "waits" (`W (r1 (t + 1)) (i2 u)`, and `W s i → Φ s i = s`), then `r2 (τ t) = r1 t`,
  and at the inserted cycles after `τ t` the state is `r1 (t + 1)`.
  `stutter_acc`: then every list of observations (`acc p v`, the values `v` at the cycles where `p` holds) that is
  empty on the inserted cycles is the same over `0 .. τ T - 1` of `r2` as over `0 .. T - 1` of `r1`.
  No axiom beyond those of `omega`/`simp`; no `sorry`.
-/
import IP.PQC.Proof.SpArbiter

namespace Sparkle.IP.PQC.Proof.Stutter

open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)

variable {σ ι α : Type}

/-- The run of `Φ` from `s0` on the inputs `i`. -/
def run (Φ : σ → ι → σ) (s0 : σ) (i : Nat → ι) : Nat → σ
  | 0 => s0
  | t + 1 => Φ (run Φ s0 i t) (i t)

theorem acc_append (p : Nat → Bool) (v : Nat → α) (a n m : Nat) :
    acc p v a (n + m) = acc p v a n ++ acc p v (a + n) m := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [← Nat.add_assoc, acc_succ, ih, acc_succ, List.append_assoc, Nat.add_assoc]

/-- Inserted cycles do not change the run (see the header). -/
theorem stutter (Φ : σ → ι → σ) (W : σ → ι → Prop) (hold : ∀ s i, W s i → Φ s i = s)
    (s0 : σ) (i1 i2 : Nat → ι) (τ : Nat → Nat) (hτ0 : τ 0 = 0) (hτ : ∀ t, τ t < τ (t + 1))
    (hin : ∀ t, i2 (τ t) = i1 t)
    (hwait : ∀ t u, τ t < u → u < τ (t + 1) → W (run Φ s0 i1 (t + 1)) (i2 u)) :
    (∀ t, run Φ s0 i2 (τ t) = run Φ s0 i1 t) ∧
    (∀ t u, τ t < u → u ≤ τ (t + 1) → run Φ s0 i2 u = run Φ s0 i1 (t + 1)) := by
  have key : ∀ t, run Φ s0 i2 (τ t) = run Φ s0 i1 t ∧
      (∀ u, τ t < u → u ≤ τ (t + 1) → run Φ s0 i2 u = run Φ s0 i1 (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have h0 : run Φ s0 i2 (τ 0) = run Φ s0 i1 0 := by rw [hτ0]; rfl
      refine ⟨h0, ?_⟩
      intro u hu1 hu2
      induction u with
      | zero => omega
      | succ u ih =>
        show Φ (run Φ s0 i2 u) (i2 u) = Φ (run Φ s0 i1 0) (i1 0)
        by_cases hu : u = τ 0
        · subst hu; rw [h0, hin]
        · have hlt : τ 0 < u := by omega
          rw [ih hlt (by omega)]
          exact hold _ _ (hwait 0 u hlt (by omega))
    | succ t ih =>
      have h0 : run Φ s0 i2 (τ (t + 1)) = run Φ s0 i1 (t + 1) := ih.2 _ (hτ t) (Nat.le_refl _)
      refine ⟨h0, ?_⟩
      intro u hu1 hu2
      induction u with
      | zero => omega
      | succ u ih' =>
        show Φ (run Φ s0 i2 u) (i2 u) = Φ (run Φ s0 i1 (t + 1)) (i1 (t + 1))
        by_cases hu : u = τ (t + 1)
        · subst hu; rw [h0, hin]
        · have hlt : τ (t + 1) < u := by omega
          rw [ih' hlt (by omega)]
          exact hold _ _ (hwait (t + 1) u hlt (by omega))
  exact ⟨fun t => (key t).1, fun t => (key t).2⟩

/-- The observation lists agree (see the header): `p2`/`v2` read the second run, `p1`/`v1` the first; at the
    cycles `τ t` they agree, and at the inserted cycles `p2` is false. -/
theorem stutter_acc (τ : Nat → Nat) (hτ0 : τ 0 = 0) (hτ : ∀ t, τ t < τ (t + 1))
    (p1 p2 : Nat → Bool) (v1 v2 : Nat → α)
    (hp : ∀ t, p2 (τ t) = p1 t) (hv : ∀ t, p1 t = true → v2 (τ t) = v1 t)
    (hgap : ∀ t u, τ t < u → u < τ (t + 1) → p2 u = false) :
    ∀ T, acc p2 v2 0 (τ T) = acc p1 v1 0 T := by
  intro T
  induction T with
  | zero => rw [hτ0]; rfl
  | succ T ih =>
    have hsplit : τ (T + 1) = τ T + 1 + (τ (T + 1) - (τ T + 1)) := by have := hτ T; omega
    rw [hsplit, acc_append, acc_succ, ih, acc_succ, Nat.zero_add, Nat.zero_add,
      acc_nil p2 v2 _ _ (fun k hk => hgap T (τ T + 1 + k) (by omega) (by omega)), List.append_nil, hp T]
    rw [Nat.zero_add]
    by_cases h : p1 T = true
    · simp only [h, ite_true, hv T h]
    · simp only [h]; rfl

end Sparkle.IP.PQC.Proof.Stutter

#print axioms Sparkle.IP.PQC.Proof.Stutter.stutter
#print axioms Sparkle.IP.PQC.Proof.Stutter.stutter_acc
