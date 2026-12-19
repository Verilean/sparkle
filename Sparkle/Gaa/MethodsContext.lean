/-
  GAA unit E: method calls in any calling context (`notes/gaa/methods-design.md` §6.3).

  For a rule with calls `rc` that fires after the prefix log `L` (guard and port check hold), and one
  of its calls `a`: the guard of the callee holds in the view of the rule, the registers the callee
  reads have, in that view, the values of the committed prefix state `T = L.commit s`, and the
  registers it writes get the values of its right-hand sides.  Nothing is assumed about the other
  rules, nor about the callee beyond its syntax.
-/
import Sparkle.Gaa.MethodsTheorems

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

variable {Γ Δ : List Nat}

/-- The registers of an instance, read from a design state. -/
def Ren.iview {ΓT : List Nat} (ρ : Ren ΓT Γ) (T : St Γ) : St ΓT :=
  fun k => bvCast (ρ.hw k) (T (ρ.f k))

theorem Ren.view_const {ΓT : List Nat} (ρ : Ren ΓT Γ) (T : St Γ) (p : Port) :
    ρ.view (fun _ => T) p = ρ.iview T := rfl

/-! ### Views agreeing on the registers an expression uses -/

theorem EP.denote_congr {w : Nat} (e : EP Γ Δ w) (v v' : Port → St Γ) (x : In Δ)
    (h : ∀ p i, e.uses p i = true → v p i = v' p i) : e.denote v x = e.denote v' x := by
  induction e with
  | const n => rfl
  | regAt p i => exact h p i (by simp [EP.uses])
  | inp j => rfl
  | _ => simp_all [EP.denote, EP.uses, or_imp, forall_and]

/-- The substituted body reads the renamed registers the body reads. -/
theorem EP.inst_uses_reg {ΓT Pr : List Nat} (ρ : Ren ΓT Γ)
    (σ : ∀ j : Fin Pr.length, EP Γ Δ (Pr.get j)) {w : Nat} (e : EP ΓT Pr w) (p : Port)
    (k : Fin ΓT.length) (h : e.uses p k = true) : (e.inst ρ σ).uses p (ρ.f k) = true := by
  induction e with
  | const n => simp [EP.uses] at h
  | regAt q k' =>
    simp only [EP.uses, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, hk⟩ := h
    subst hq; subst hk
    show (EP.cast (ρ.hw k') (EP.regAt q (ρ.f k'))).uses q (ρ.f k') = true
    rw [EP.uses_cast]; simp [EP.uses]
  | inp j => simp [EP.uses] at h
  | _ =>
    simp only [EP.inst, EP.uses, Bool.or_eq_true] at h ⊢
    first
      | exact Or.imp ‹_› ‹_› h
      | exact Or.imp (Or.imp ‹_› ‹_›) ‹_› h
      | solve_by_elim

/-! ### The footprint of the rule covers the footprint of its callees -/

section
variable {D : Design Γ}

theorem mem_gds_of_call {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls) :
    a.ce.m.guard.inst a.ce.ρ (fun j => (a.args j).val) ∈ rc.gds := by
  unfold RuleC.gds
  refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩))
  unfold ACall.gds
  exact List.mem_cons_self ..

theorem rd_of_call_guard {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls) (p : Port)
    (k : Fin a.ce.ΓT.length) (h : a.ce.m.guard.uses p k = true) : rc.rd p (a.ce.ρ.f k) = true := by
  unfold RuleC.rd
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨_, mem_gds_of_call ha, EP.inst_uses_reg _ _ _ p k h⟩

theorem mem_wl_of_call {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls)
    (e : Σ k : Fin a.ce.ΓT.length, Port × EP a.ce.ΓT a.ce.m.params (a.ce.ΓT.get k))
    (he : e ∈ a.ce.m.writes) :
    (e.2.1, EP.cast (a.ce.ρ.wEq e.1 (a.ce.ρ.f e.1) rfl)
        (e.2.2.inst a.ce.ρ (fun j => (a.args j).val))) ∈ rc.wl (a.ce.ρ.f e.1) := by
  unfold RuleC.wl
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
  unfold ACall.wl
  exact List.mem_filterMap.2 ⟨e, he, by simp⟩

theorem rd_of_call_write {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls)
    (e : Σ k : Fin a.ce.ΓT.length, Port × EP a.ce.ΓT a.ce.m.params (a.ce.ΓT.get k))
    (he : e ∈ a.ce.m.writes) (p : Port) (k : Fin a.ce.ΓT.length) (h : e.2.2.uses p k = true) :
    rc.rd p (a.ce.ρ.f k) = true := by
  unfold RuleC.rd
  simp only [Bool.or_eq_true, List.any_eq_true]
  refine Or.inr ⟨a.ce.ρ.f e.1, List.mem_finRange _, _, mem_wl_of_call ha e he, ?_⟩
  rw [EP.uses_cast]
  exact EP.inst_uses_reg _ _ _ p k h

/-! ### What a firing rule gives its calls -/

variable {rc : RuleC D Δ} {L : Log Γ} {s : St Γ} {x : In Δ}

theorem call_ok (hf : rc.fires L s x = true) {a : ACall Γ Δ} (ha : a ∈ rc.calls) :
    a.ok (L.view s) x = true := by
  simp only [RuleC.fires, RuleC.guardV, RuleC.callsOk, Bool.and_eq_true, List.all_eq_true] at hf
  exact hf.1.2.2 a ha

/-- The guard of every callee holds in the view of the rule (arguments evaluated in that view). -/
theorem call_guard (hf : rc.fires L s x = true) {a : ACall Γ Δ} (ha : a ∈ rc.calls) :
    a.ce.m.guard.denote (a.ce.ρ.view (L.view s)) (a.argv (L.view s) x) = 1#1 := by
  have := call_ok hf ha
  simp only [ACall.ok, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem fires_check (hf : rc.fires L s x = true) : rc.check L = true := by
  simp only [RuleC.fires, Bool.and_eq_true] at hf
  exact hf.2

/-- A register the rule reads is, in the view at the port it reads it, the committed prefix state. -/
theorem view_eq_commit (hr : rc.refusal = none) (hf : rc.fires L s x = true) (p : Port)
    (i : Fin Γ.length) (hrd : rc.rd p i = true) : L.view s p i = L.commit s i := by
  have hc : rc.toP.check L = true := by rw [rc.toP_check hr]; exact fires_check hf
  exact RuleP.view_agree (r := rc.toP) hc (fun _ => rfl) p i (by rw [rc.toP_rd hr]; exact hrd)

/-- The callee reads its registers, in the view of the rule, as the instance state of the prefix. -/
theorem call_view_agree (hr : rc.refusal = none) (hf : rc.fires L s x = true) {a : ACall Γ Δ}
    (p : Port) (k : Fin a.ce.ΓT.length) (hrd : rc.rd p (a.ce.ρ.f k) = true) :
    a.ce.ρ.view (L.view s) p k = a.ce.ρ.iview (L.commit s) k := by
  unfold Ren.view Ren.iview
  rw [view_eq_commit hr hf p _ hrd]

/-- A register nobody writes keeps the prefix value. -/
theorem commit_upd_none (i : Fin Γ.length) (h : rc.wl i = []) :
    (rc.upd L s x).commit s i = L.commit s i := by
  have hw : rc.wv (L.view s) x i = [] := by rw [RuleC.wv_wl, h]; rfl
  simp [Log.commit, RuleC.upd, hw]

/-- A register with one writer gets the value of its right-hand side, in the view of the rule. -/
theorem commit_upd_single (hr : rc.refusal = none) (hf : rc.fires L s x = true)
    (i : Fin Γ.length) (p : Port) (e : EP Γ Δ (Γ.get i)) (h : rc.wl i = [(p, e)]) :
    (rc.upd L s x).commit s i = e.denote (L.view s) x := by
  have hw : rc.wv (L.view s) x i = [(p, e.denote (L.view s) x)] := by
    rw [RuleC.wv_wl, h]; rfl
  have hc : rc.toP.check L = true := by rw [rc.toP_check hr]; exact fires_check hf
  have hw0 : rc.toP.w0 i = true → L.w1 i = none := fun h0 =>
    (RuleP.check_spec hc i).2.2.1 h0 |>.2.2
  cases p
  · have : rc.toP.w0 i = true := by
      rw [RuleP.w0, rc.toP_wr hr]; simp [RuleC.wr, h]
    have h1 := hw0 this
    simp [Log.commit, RuleC.upd, hw, h1]
  · simp [Log.commit, RuleC.upd, hw]

/-- The registers a callee writes, with their right-hand sides in the view of the rule. -/
theorem call_write_value (hr : rc.refusal = none) (hf : rc.fires L s x = true) {a : ACall Γ Δ}
    (ha : a ∈ rc.calls)
    (e : Σ k : Fin a.ce.ΓT.length, Port × EP a.ce.ΓT a.ce.m.params (a.ce.ΓT.get k))
    (he : e ∈ a.ce.m.writes) :
    (rc.upd L s x).commit s (a.ce.ρ.f e.1) =
      bvCast (a.ce.ρ.wEq e.1 (a.ce.ρ.f e.1) rfl)
        (e.2.2.denote (a.ce.ρ.view (L.view s)) (a.argv (L.view s) x)) := by
  have hm := mem_wl_of_call ha e he
  have hl := rc.wl_length_le hr (a.ce.ρ.f e.1)
  have hsing : rc.wl (a.ce.ρ.f e.1) = [(e.2.1, EP.cast (a.ce.ρ.wEq e.1 (a.ce.ρ.f e.1) rfl)
      (e.2.2.inst a.ce.ρ (fun j => (a.args j).val)))] := by
    match h : rc.wl (a.ce.ρ.f e.1) with
    | [] => rw [h] at hm; simp at hm
    | [q] => rw [h] at hm; simp at hm; rw [hm]
    | _ :: _ :: _ => rw [h] at hl; simp at hl
  rw [commit_upd_single hr hf _ _ _ hsing, EP.denote_cast, EP.inst_denote]
  have : (fun j => EP.denote (L.view s) x (a.args j).val) = a.argv (L.view s) x :=
    funext fun j => EC.val_denote _ _ (a.args j)
  rw [this]

theorem bvCast_trans {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : BitVec a) :
    bvCast h2 (bvCast h1 x) = bvCast (h1.trans h2) x := by subst h1; subst h2; rfl

theorem bvCast_self {a : Nat} (h : a = a) (x : BitVec a) : bvCast h x = x := rfl

/-- The callee's guard holds on the instance state of the prefix (arguments evaluated in the view). -/
theorem call_guard_iview (hr : rc.refusal = none) (hf : rc.fires L s x = true) {a : ACall Γ Δ}
    (ha : a ∈ rc.calls) :
    a.ce.m.guard.denote (fun _ => a.ce.ρ.iview (L.commit s)) (a.argv (L.view s) x) = 1#1 := by
  rw [← call_guard hf ha]
  symm
  apply EP.denote_congr
  intro p k hk
  exact call_view_agree hr hf p k (rd_of_call_guard ha p k hk)

/-- A register the callee writes gets, in the instance state of the new prefix, the value of its
right-hand side on the instance state of the old prefix. -/
theorem call_write_iview (hr : rc.refusal = none) (hf : rc.fires L s x = true) {a : ACall Γ Δ}
    (ha : a ∈ rc.calls)
    (e : Σ k : Fin a.ce.ΓT.length, Port × EP a.ce.ΓT a.ce.m.params (a.ce.ΓT.get k))
    (he : e ∈ a.ce.m.writes) :
    a.ce.ρ.iview ((rc.upd L s x).commit s) e.1 =
      e.2.2.denote (fun _ => a.ce.ρ.iview (L.commit s)) (a.argv (L.view s) x) := by
  unfold Ren.iview
  rw [call_write_value hr hf ha e he, bvCast_trans, bvCast_self]
  apply EP.denote_congr
  intro p k hk
  exact call_view_agree hr hf p k (rd_of_call_write ha e he p k hk)

/-- A register of the instance that nobody writes keeps its prefix value. -/
theorem call_unwritten_iview (hr : rc.refusal = none) {a : ACall Γ Δ} (k : Fin a.ce.ΓT.length)
    (h : rc.wl (a.ce.ρ.f k) = []) :
    a.ce.ρ.iview ((rc.upd L s x).commit s) k = a.ce.ρ.iview (L.commit s) k := by
  unfold Ren.iview
  rw [commit_upd_none _ h]

end

end Sparkle.Gaa.Methods
