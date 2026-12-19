/-
  GAA unit E (core): theorems for `Sparkle/Gaa/Methods.lean` (`notes/gaa/methods-design.md` §3).

  * substitution: `EP.inst_denote`, `EC.val_denote`, `EC.gds_cg`;
  * FL1 (i)-(iv) per step: `RuleC.toP` against the directly defined semantics of `RuleC`;
  * the visit-level corollary: `cycleP` of the flattened schedule = `cycleC`, the fired lists are
    related by `map flattenOk`;
  * FL2: atomicity.
-/
import Sparkle.Gaa.Methods
import Sparkle.Gaa.PortsTheorems

set_option linter.unusedVariables false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Casts -/

theorem EP.denote_cast {w w' : Nat} (h : w = w') (e : EP Γ Δ w) (v : Port → St Γ) (x : In Δ) :
    (EP.cast h e).denote v x = bvCast h (e.denote v x) := by
  subst h; rfl

theorem EP.uses_cast {w w' : Nat} (h : w = w') (e : EP Γ Δ w) (p : Port) (i : Fin Γ.length) :
    (EP.cast h e).uses p i = e.uses p i := by
  subst h; rfl

theorem EP.usesInp_cast {w w' : Nat} (h : w = w') (e : EP Γ Δ w) (j : Fin Δ.length) :
    (EP.cast h e).usesInp j = e.usesInp j := by
  subst h; rfl

theorem bvCast_rfl {w : Nat} (x : BitVec w) : bvCast rfl x = x := rfl

/-! ### Substitution -/

/-- Substitution: evaluating the substituted, renamed body = evaluating the body on the values of
the arguments, in the view of the callee registers. -/
theorem EP.inst_denote {ΓT Pr : List Nat} (ρ : Ren ΓT Γ)
    (σ : ∀ j : Fin Pr.length, EP Γ Δ (Pr.get j)) (v : Port → St Γ) (x : In Δ)
    {w : Nat} (e : EP ΓT Pr w) :
    (e.inst ρ σ).denote v x = e.denote (ρ.view v) (fun j => (σ j).denote v x) := by
  induction e with
  | const n => rfl
  | regAt p i => exact EP.denote_cast (ρ.hw i) (EP.regAt p (ρ.f i)) v x
  | inp j => rfl
  | _ => simp_all [EP.inst, EP.denote]

/-! ### The expansion of a term against call-by-value -/

section
variable {D : Design Γ}

/-- The substituted term evaluates to the call-by-value result. -/
theorem EC.val_denote (v : Port → St Γ) (x : In Δ) {w : Nat} (e : EC Γ Δ w) :
    e.val.denote v x = e.denote v x := by
  induction e with
  | const n => rfl
  | regAt p i => rfl
  | inp j => rfl
  | vcall ce args ih =>
    simp only [EC.val, EC.denote, EP.inst_denote, ih]
  | vvalid ce args ih =>
    simp only [EC.val, EC.denote, EP.inst_denote, ih]
  | _ => simp_all [EC.val, EC.denote, EP.denote]

theorem and_one_iff (a b : BitVec 1) : (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  revert a b; decide

/-- A flat-mapped list over a finite range, filtered by a predicate, holds iff each used element does. -/
theorem forall_flatMap_used {n : Nat} {α : Type} (P : α → Prop) (used : Fin n → Bool)
    (L : Fin n → List α) :
    (∀ g ∈ (List.finRange n).flatMap (fun j => if used j then L j else []), P g) ↔
      ∀ j, used j = true → ∀ g ∈ L j, P g := by
  constructor
  · intro h j hu g hg
    exact h g (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [hu, hg]⟩)
  · intro h g hg
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hg
    by_cases hu : used j = true
    · simp only [hu, ite_true] at hj
      exact h j hu g hj
    · simp only [hu] at hj
      simp at hj

theorem all_used_iff {n : Nat} (used : Fin n → Bool) (Q : Fin n → Bool) :
    ((List.finRange n).all fun j => !used j || Q j) = true ↔ ∀ j, used j = true → Q j = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h j hu
    rcases h j with h | h
    · simp_all
    · exact h
  · intro h j
    by_cases hu : used j = true
    · exact Or.inr (h j hu)
    · exact Or.inl (by simpa using hu)

/-- The collected call guards hold iff the directly evaluated call guards hold. -/
theorem EC.gds_cg (v : Port → St Γ) (x : In Δ) {w : Nat} (e : EC Γ Δ w) :
    (∀ g ∈ e.gds, g.denote v x = 1#1) ↔ e.cg v x = true := by
  induction e with
  | const n => simp [EC.gds, EC.cg]
  | regAt p i => simp [EC.gds, EC.cg]
  | inp j => simp [EC.gds, EC.cg]
  | vcall ce args ih =>
    simp only [EC.gds, EC.cg, List.forall_mem_cons, Bool.and_eq_true, decide_eq_true_eq,
      EP.inst_denote, EC.val_denote]
    rw [forall_flatMap_used (fun g => g.denote v x = 1#1)
      (fun j => ce.m.guard.usesInp j || ce.m.body.usesInp j) (fun j => (args j).gds),
      all_used_iff]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_)
    exact ih j
  | vvalid ce args ih =>
    simp only [EC.gds, EC.cg]
    rw [forall_flatMap_used (fun g => g.denote v x = 1#1)
      (fun j => ce.m.guard.usesInp j) (fun j => (args j).gds), all_used_iff]
    exact forall_congr' fun j => imp_congr Iff.rfl (ih j)
  | _ => simp_all [EC.gds, EC.cg, or_imp, forall_and, and_assoc]

/-! ### Action calls -/

theorem filterMap_congr' {α β : Type} (f g : α → Option β) (l : List α)
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem ACall.gds_ok (a : ACall Γ Δ) (v : Port → St Γ) (x : In Δ) :
    (∀ g ∈ a.gds, g.denote v x = 1#1) ↔ a.ok v x = true := by
  simp only [ACall.gds, ACall.ok, List.forall_mem_cons, Bool.and_eq_true, decide_eq_true_eq,
    EP.inst_denote, EC.val_denote]
  rw [forall_flatMap_used (fun g => g.denote v x = 1#1) (fun j => a.ce.used j)
    (fun j => (a.args j).gds), all_used_iff]
  refine and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_)
  exact EC.gds_cg v x (a.args j)

theorem ACall.wv_wl (a : ACall Γ Δ) (v : Port → St Γ) (x : In Δ) (i : Fin Γ.length) :
    a.wv v x i = (a.wl i).map fun pe => (pe.1, pe.2.denote v x) := by
  unfold ACall.wv ACall.wl
  rw [List.map_filterMap]
  apply filterMap_congr'
  intro kpe _
  by_cases h : a.ce.ρ.f kpe.1 = i
  · simp only [h, dite_true, Option.map_some, EP.denote_cast, EP.inst_denote, EC.val_denote]
    rfl
  · simp only [h, dite_false, Option.map_none]

theorem RuleC.wv_wl (rc : RuleC D Δ) (v : Port → St Γ) (x : In Δ) (i : Fin Γ.length) :
    rc.wv v x i = (rc.wl i).map fun pe => (pe.1, pe.2.denote v x) := by
  unfold RuleC.wv RuleC.wl
  rw [List.map_append, List.map_flatMap]
  congr 1
  · cases rc.writes i with
    | none => rfl
    | some pe => simp [EC.val_denote]
  · congr 1
    funext a
    exact ACall.wv_wl a v x i

/-! ### Conjunction of guards -/

theorem andAll_denote (v : Port → St Γ) (x : In Δ) (l : List (EP Γ Δ 1)) :
    (andAll l).denote v x = 1#1 ↔ ∀ g ∈ l, g.denote v x = 1#1 := by
  induction l with
  | nil => simp [andAll, EP.denote]
  | cons g gs ih =>
    cases gs with
    | nil => simp [andAll]
    | cons g' gs' =>
      simp only [andAll, EP.denote, and_one_iff, ih, List.forall_mem_cons]

theorem andAll_uses (p : Port) (i : Fin Γ.length) (l : List (EP Γ Δ 1)) :
    (andAll l).uses p i = l.any fun g => g.uses p i := by
  induction l with
  | nil => simp [andAll, EP.uses]
  | cons g gs ih =>
    cases gs with
    | nil => simp [andAll]
    | cons g' gs' =>
      simp only [andAll, EP.uses] at ih ⊢
      rw [ih]; simp

/-- The guards of the rule hold iff its own guard and all call guards do. -/
theorem RuleC.gds_iff (rc : RuleC D Δ) (v : Port → St Γ) (x : In Δ) :
    (∀ g ∈ rc.gds, g.denote v x = 1#1) ↔ (rc.ownOk v x && rc.callsOk v x) = true := by
  simp only [RuleC.gds, RuleC.ownOk, RuleC.callsOk, List.forall_mem_cons, List.mem_append,
    or_imp, forall_and, Bool.and_eq_true, decide_eq_true_eq, EC.val_denote, EC.gds_cg,
    List.all_eq_true, List.mem_finRange, true_implies, List.mem_flatMap]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    refine ⟨h1, ⟨h2, ?_⟩, ?_⟩
    · intro i
      cases hw : rc.writes i with
      | none => rfl
      | some pe =>
        exact (EC.gds_cg v x pe.2).1 (fun g hg => h3 g ⟨i, by simp [hw, hg]⟩)
    · intro a ha
      exact (ACall.gds_ok a v x).1 (fun g hg => h4 g ⟨a, ha, hg⟩)
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    refine ⟨h1, ⟨h2, ?_⟩, ?_⟩
    · intro g ⟨i, hg⟩
      cases hw : rc.writes i with
      | none => simp [hw] at hg
      | some pe =>
        have h3i := h3 i
        simp only [hw] at hg h3i
        exact (EC.gds_cg v x pe.2).2 h3i g hg.2
    · intro g ⟨a, ha, hg⟩
      exact (ACall.gds_ok a v x).2 (h4 a ha) g hg

/-! ### What a successful flatten guarantees -/

theorem RuleC.flatten_eq_ok {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) :
    rc.refusal = none ∧ r = rc.toP := by
  unfold RuleC.flatten at h
  split at h
  · cases h
  · next hr => cases h; exact ⟨hr, rfl⟩

theorem RuleC.flatten_ok_iff (rc : RuleC D Δ) :
    rc.flatten = .ok rc.toP ↔ rc.refusal = none := by
  unfold RuleC.flatten
  constructor
  · intro h; split at h
    · cases h
    · assumption
  · intro h; simp [h]

/-- Without a refusal, every register has at most one writer (the caller or one call). -/
theorem RuleC.wl_length_le (rc : RuleC D Δ) (hr : rc.refusal = none) (i : Fin Γ.length) :
    (rc.wl i).length ≤ 1 := by
  unfold RuleC.refusal at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  next _ h2 =>
  split at hr
  · cases hr
  next _ h3 =>
  have h2' := List.find?_eq_none.1 h2 i (List.mem_finRange i)
  have h3' := List.find?_eq_none.1 h3 i (List.mem_finRange i)
  simp only [RuleC.wl, List.length_append]
  simp only [decide_eq_true_eq, Bool.and_eq_true, not_and] at h2' h3'
  cases hw : rc.writes i with
  | none => simp only [hw, List.length_nil] at *; omega
  | some pe =>
    simp only [hw, Option.isSome_some, true_implies] at h3'
    simp only [List.length_cons, List.length_nil]
    omega

theorem RuleC.wl_cases (rc : RuleC D Δ) (hr : rc.refusal = none) (i : Fin Γ.length) :
    rc.wl i = [] ∨ ∃ pe, rc.wl i = [pe] := by
  have := rc.wl_length_le hr i
  match h : rc.wl i with
  | [] => exact Or.inl rfl
  | [pe] => exact Or.inr ⟨pe, rfl⟩
  | _ :: _ :: _ => simp [h] at this

/-! ### FL1: flattening is exact, per step -/

theorem RuleC.toP_writes {rc : RuleC D Δ} (i : Fin Γ.length) (p : Port) (e : EP Γ Δ (Γ.get i))
    (h : rc.wl i = [(p, e)]) : rc.toP.writes i = some (p, e) := by
  simp [RuleC.toP, h]

theorem RuleC.toP_writes_nil {rc : RuleC D Δ} (i : Fin Γ.length) (h : rc.wl i = []) :
    rc.toP.writes i = none := by
  simp [RuleC.toP, h]

theorem RuleC.toP_rd (rc : RuleC D Δ) (hr : rc.refusal = none) (p : Port) (i : Fin Γ.length) :
    rc.toP.rd p i = rc.rd p i := by
  unfold RuleP.rd RuleC.rd
  have hg : rc.toP.guard = andAll rc.gds := rfl
  rw [hg, andAll_uses]
  congr 1
  apply congrArg
  funext j
  rcases rc.wl_cases hr j with h | ⟨⟨q, e⟩, h⟩
  · simp [rc.toP_writes_nil j h, h]
  · simp [rc.toP_writes j q e h, h]

theorem RuleC.toP_wr (rc : RuleC D Δ) (hr : rc.refusal = none) (p : Port) (i : Fin Γ.length) :
    rc.toP.wr p i = rc.wr p i := by
  unfold RuleP.wr RuleC.wr
  rcases rc.wl_cases hr i with h | ⟨⟨q, e⟩, h⟩
  · simp [rc.toP_writes_nil i h, h]
  · simp [rc.toP_writes i q e h, h]

theorem RuleC.toP_check (rc : RuleC D Δ) (hr : rc.refusal = none) (L : Log Γ) :
    rc.toP.check L = rc.check L := by
  simp only [RuleP.check, RuleC.check, RuleP.r0, RuleP.r1, RuleP.w0, RuleP.w1,
    rc.toP_rd hr, rc.toP_wr hr]

theorem RuleC.toP_guardV (rc : RuleC D Δ) (L : Log Γ) (s : St Γ) (x : In Δ) :
    rc.toP.guardV L s x = rc.guardV L s x := by
  unfold RuleP.guardV RuleC.guardV
  have hg : rc.toP.guard = andAll rc.gds := rfl
  rw [hg]
  have key := (andAll_denote (L.view s) x rc.gds).trans (RuleC.gds_iff rc (L.view s) x)
  by_cases h : (rc.ownOk (L.view s) x && rc.callsOk (L.view s) x) = true
  · have h1 := key.2 h
    simp [h1, h]
  · have h1 : ¬ (andAll rc.gds).denote (L.view s) x = 1#1 := fun hh => h (key.1 hh)
    simp [h1, h]

theorem RuleC.toP_fires (rc : RuleC D Δ) (hr : rc.refusal = none) (L : Log Γ) (s : St Γ)
    (x : In Δ) : rc.toP.fires L s x = rc.fires L s x := by
  simp only [RuleP.fires, RuleC.fires, rc.toP_guardV, rc.toP_check hr]

theorem RuleC.toP_upd (rc : RuleC D Δ) (hr : rc.refusal = none) (L : Log Γ) (s : St Γ)
    (x : In Δ) : rc.toP.upd L s x = rc.upd L s x := by
  have hR1 : ∀ i, rc.toP.r1 i = rc.rd .p1 i := fun i => rc.toP_rd hr .p1 i
  unfold RuleP.upd RuleC.upd
  congr 1
  · funext i; simp only [hR1]
  · funext i
    rw [RuleC.wv_wl]
    rcases rc.wl_cases hr i with h | ⟨⟨q, e⟩, h⟩
    · simp [rc.toP_writes_nil i h, h]
    · rw [rc.toP_writes i q e h]; cases q <;> simp [h]
  · funext i
    rw [RuleC.wv_wl]
    rcases rc.wl_cases hr i with h | ⟨⟨q, e⟩, h⟩
    · simp [rc.toP_writes_nil i h, h]
    · rw [rc.toP_writes i q e h]; cases q <;> simp [h]

/-- FL1: if `flatten rc = .ok r`, then for every log `L`, `s`, `x`: (i) the port footprints are
equal; (ii) the check is equal; (iii) firing is equal; (iv) the log after the step is equal. -/
theorem FL1 {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ) (s : St Γ)
    (x : In Δ) :
    (∀ p i, r.rd p i = rc.rd p i ∧ r.wr p i = rc.wr p i) ∧
    r.check L = rc.check L ∧ r.fires L s x = rc.fires L s x ∧
    r.upd L s x = rc.upd L s x := by
  obtain ⟨hr, rfl⟩ := RuleC.flatten_eq_ok h
  exact ⟨fun p i => ⟨rc.toP_rd hr p i, rc.toP_wr hr p i⟩, rc.toP_check hr L,
    rc.toP_fires hr L s x, rc.toP_upd hr L s x⟩

/-! ### The visit-level corollary -/

theorem flattenOk_eq {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) :
    flattenOk rc = r := (RuleC.flatten_eq_ok h).2.symm

/-- A schedule flattens iff no rule is refused; then the flattened list is `map flattenOk`. -/
theorem flattenAll_ok {sched : List (RuleC D Δ)} {rs : List (RuleP Γ Δ)}
    (h : flattenAll sched = .ok rs) :
    rs = sched.map flattenOk ∧ ∀ rc ∈ sched, rc.refusal = none := by
  induction sched generalizing rs with
  | nil =>
    simp only [flattenAll] at h
    cases h; simp
  | cons rc rcs ih =>
    simp only [flattenAll] at h
    split at h
    · cases h
    next r hr =>
    split at h
    · cases h
    next rs' hrs =>
    cases h
    obtain ⟨h1, h2⟩ := ih hrs
    obtain ⟨hn, hp⟩ := RuleC.flatten_eq_ok hr
    refine ⟨?_, ?_⟩
    · simp [List.map_cons, flattenOk, ← hp, h1]
    · intro rc' hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hn
      · exact h2 rc' hm

theorem runLog_flatten (s : St Γ) (x : In Δ) :
    ∀ (sched : List (RuleC D Δ)) (L : Log Γ), (∀ rc ∈ sched, rc.refusal = none) →
      runLog s x L (sched.map flattenOk) = runLogC s x L sched := by
  intro sched
  induction sched with
  | nil => intro L _; rfl
  | cons rc rcs ih =>
    intro L hr
    have h0 := hr rc (List.mem_cons_self ..)
    simp only [List.map_cons, runLog, runLogC, flattenOk, rc.toP_fires h0, rc.toP_upd h0]
    exact ih _ (fun r hm => hr r (List.mem_cons_of_mem _ hm))

theorem firedFrom_flatten (s : St Γ) (x : In Δ) :
    ∀ (sched : List (RuleC D Δ)) (L : Log Γ), (∀ rc ∈ sched, rc.refusal = none) →
      firedFrom s x L (sched.map flattenOk) = (firedFromC s x L sched).map flattenOk := by
  intro sched
  induction sched with
  | nil => intro L _; rfl
  | cons rc rcs ih =>
    intro L hr
    have h0 := hr rc (List.mem_cons_self ..)
    have ih' := ih (if rc.fires L s x then rc.upd L s x else L)
    simp only [List.map_cons, firedFrom, firedFromC, flattenOk, rc.toP_fires h0, rc.toP_upd h0]
    split
    · simp only [List.map_cons, flattenOk]
      rw [ih _ (fun r hm => hr r (List.mem_cons_of_mem _ hm))]
    · exact ih _ (fun r hm => hr r (List.mem_cons_of_mem _ hm))

/-- Visit-level corollary of FL1: `cycleP` of the flattened schedule is the end state of the
`RuleC` visit, and the fired lists correspond through `flattenOk`. -/
theorem flatten_visit {sched : List (RuleC D Δ)} {rs : List (RuleP Γ Δ)}
    (h : flattenAll sched = .ok rs) (s : St Γ) (x : In Δ) :
    cycleP rs s x = cycleC sched s x ∧ firedP rs s x = (firedC sched s x).map flattenOk := by
  obtain ⟨rfl, hr⟩ := flattenAll_ok h
  exact ⟨by simp only [cycleP, cycleC, runLog_flatten s x sched Log.empty hr],
    firedFrom_flatten s x sched Log.empty hr⟩

/-- The log at the end of the visit, for every start log (the induction hypothesis of the above). -/
theorem flatten_runLog {sched : List (RuleC D Δ)} {rs : List (RuleP Γ Δ)}
    (h : flattenAll sched = .ok rs) (s : St Γ) (x : In Δ) (L : Log Γ) :
    runLog s x L rs = runLogC s x L sched := by
  obtain ⟨rfl, hr⟩ := flattenAll_ok h
  exact runLog_flatten s x sched L hr

/-! ### FL2: atomicity -/

/-- If some call guard is false in the view, the flattened rule does not fire and nothing of the
caller or of the callees is written. -/
theorem FL2_abort {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ) (s : St Γ)
    (x : In Δ) (hc : rc.callsOk (L.view s) x = false) :
    r.fires L s x = false ∧ runLog s x L [r] = L ∧ firedFrom s x L [r] = [] ∧
      (runLog s x L [r]).commit s = L.commit s := by
  have hf : r.fires L s x = false := by
    rw [(FL1 h L s x).2.2.1]
    simp [RuleC.fires, RuleC.guardV, hc]
  refine ⟨hf, ?_, ?_, ?_⟩ <;> simp [runLog, firedFrom, hf]

/-- A call guard is false if it is one of the action calls' or the value calls'. -/
theorem callsOk_false_of_call {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls)
    (v : Port → St Γ) (x : In Δ) (hg : a.ok v x = false) : rc.callsOk v x = false := by
  unfold RuleC.callsOk
  simp only [Bool.and_eq_false_iff, List.all_eq_false]
  right
  exact ⟨a, ha, by simp [hg]⟩

/-- FL2, for a false guard of one action call. -/
theorem FL2_abort_call {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ)
    (s : St Γ) (x : In Δ) {a : ACall Γ Δ} (ha : a ∈ rc.calls) (hg : a.ok (L.view s) x = false) :
    r.fires L s x = false ∧ runLog s x L [r] = L ∧ firedFrom s x L [r] = [] ∧
      (runLog s x L [r]).commit s = L.commit s :=
  FL2_abort h L s x (callsOk_false_of_call ha _ _ hg)

/-- FL2, for a false guard of a value call in the rule's own guard. -/
theorem FL2_abort_guard {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ)
    (s : St Γ) (x : In Δ) (hg : rc.guard.cg (L.view s) x = false) :
    r.fires L s x = false ∧ runLog s x L [r] = L ∧ firedFrom s x L [r] = [] ∧
      (runLog s x L [r]).commit s = L.commit s :=
  FL2_abort h L s x (by simp [RuleC.callsOk, hg])

/-- If it fires, all writes of the caller and of every call are committed together. -/
theorem FL2_commit {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ)
    (s : St Γ) (x : In Δ) (hf : r.fires L s x = true) :
    runLog s x L [r] = rc.upd L s x ∧
      ∀ i p (b : BitVec (Γ.get i)), (p, b) ∈ rc.wv (L.view s) x i →
        (p = .p0 → (rc.upd L s x).w0 i = some b) ∧ (p = .p1 → (rc.upd L s x).w1 i = some b) := by
  obtain ⟨hr, rfl⟩ := RuleC.flatten_eq_ok h
  refine ⟨by simp [runLog, hf, rc.toP_upd hr], ?_⟩
  intro i p b hb
  rw [RuleC.wv_wl] at hb
  rcases rc.wl_cases hr i with hw | ⟨⟨q, e⟩, hw⟩
  · simp [hw] at hb
  · simp only [hw, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases p <;> simp [RuleC.upd, RuleC.wv_wl, hw]

/-- The writes of one action call are among those that commit. -/
theorem ACall.wv_sub_wv {rc : RuleC D Δ} {a : ACall Γ Δ} (ha : a ∈ rc.calls) (v : Port → St Γ)
    (x : In Δ) (i : Fin Γ.length) {pb : Port × BitVec (Γ.get i)} (hb : pb ∈ a.wv v x i) :
    pb ∈ rc.wv v x i := by
  unfold RuleC.wv
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hb⟩)

/-! ### The returned value -/

/-- A returned value method flattens to a stage (a) expression that has the call-by-value value. -/
theorem flattenOut_denote {w : Nat} {o : EC Γ Δ w} {e : E Γ Δ w} (h : flattenOut D o = .ok e)
    (s : St Γ) (x : In Δ) : e.denote s x = o.denote (fun _ => s) x := by
  unfold flattenOut at h
  split at h
  · cases h
  split at h
  · cases h
  next _ h2 =>
  cases h
  have hu := List.find?_eq_none.1 h2
  rw [← EC.val_denote (fun _ => s) x o]
  apply EP.erase_denote
  intro p i hi
  cases p
  · rfl
  · exact absurd hi (by simpa using hu i (List.mem_finRange i))

end

end Sparkle.Gaa.Methods
