/-
  Guarded atomic actions, unit D: T1P, T2P, T3P and Compat for the port
  semantics of `Ports.lean` (`notes/gaa/ports-design.md` §5).

  Scope as for T2/T3: inputs fixed within a cycle, observation at cycle
  boundaries, no fairness or liveness.
-/
import Sparkle.Gaa.Theorems
import Sparkle.Gaa.Ports

namespace Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Expressions -/

/-- Erasing agrees with the ported denotation when the state agrees with the
view on every register read, at the port it is read. -/
theorem EP.erase_denote (v : Port → St Γ) (t : St Γ) (x : In Δ) {w : Nat} (e : EP Γ Δ w)
    (h : ∀ p i, e.uses p i = true → v p i = t i) : e.erase.denote t x = e.denote v x := by
  induction e with
  | const n => rfl
  | regAt p i => exact (h p i (by simp [EP.uses])).symm
  | inp j => rfl
  | _ => simp_all [EP.erase, E.denote, EP.denote, EP.uses, or_imp, forall_and]

theorem E.erase_lift0 {w : Nat} (e : E Γ Δ w) : e.lift0.erase = e := by
  induction e <;> simp_all [E.lift0, EP.erase]

theorem E.lift0_denote (v : Port → St Γ) (x : In Δ) {w : Nat} (e : E Γ Δ w) :
    e.lift0.denote v x = e.denote (v .p0) x := by
  induction e <;> simp_all [E.lift0, EP.denote, E.denote]

theorem E.lift0_uses_p0 (k : Fin Γ.length) {w : Nat} (e : E Γ Δ w) :
    e.lift0.uses .p0 k = e.usesReg k := by
  induction e <;> simp_all [E.lift0, EP.uses, E.usesReg]

theorem E.lift0_uses_p1 (k : Fin Γ.length) {w : Nat} (e : E Γ Δ w) :
    e.lift0.uses .p1 k = false := by
  induction e <;> simp_all [E.lift0, EP.uses]

/-- `erase (lift0 r) = r`. -/
theorem erase_lift0 (r : Rule Γ Δ) : r.lift0.erase = r := by
  cases r with
  | mk g ws =>
    simp only [RuleP.erase, Rule.lift0, E.erase_lift0]
    congr 1
    funext i
    cases ws i <;> simp [E.erase_lift0]

/-! ### Footprint lemmas -/

theorem RuleP.rd_guard {r : RuleP Γ Δ} {p i} (h : r.guard.uses p i = true) :
    r.rd p i = true := by simp [RuleP.rd, h]

theorem RuleP.rd_write {r : RuleP Γ Δ} {p j i} {q} {e : EP Γ Δ (Γ.get j)}
    (hw : r.writes j = some (q, e)) (h : e.uses p i = true) : r.rd p i = true := by
  simp only [RuleP.rd, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  exact Or.inr ⟨j, by simp [hw, h]⟩

/-- What the port check guarantees about the log. -/
theorem RuleP.check_spec {r : RuleP Γ Δ} {L : Log Γ} (h : r.check L = true) (i : Fin Γ.length) :
    (r.r0 i = true → L.w0 i = none ∧ L.w1 i = none) ∧
    (r.r1 i = true → L.w1 i = none) ∧
    (r.w0 i = true → L.R1 i = false ∧ L.w0 i = none ∧ L.w1 i = none) ∧
    (r.w1 i = true → L.w1 i = none) := by
  simp only [RuleP.check, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h i
  cases a0 : r.r0 i <;> cases a1 : r.r1 i <;> cases b0 : r.w0 i <;> cases b1 : r.w1 i <;>
    cases c0 : L.w0 i <;> cases c1 : L.w1 i <;> cases c2 : L.R1 i <;>
    simp_all [RuleP.r0, RuleP.r1, RuleP.w0, RuleP.w1]

/-- The check, as a statement about the footprints. -/
theorem RuleP.check_iff {r : RuleP Γ Δ} {L : Log Γ} :
    r.check L = true ↔ ∀ i : Fin Γ.length,
      (r.r0 i = true → L.w0 i = none ∧ L.w1 i = none) ∧
      (r.r1 i = true → L.w1 i = none) ∧
      (r.w0 i = true → L.R1 i = false ∧ L.w0 i = none ∧ L.w1 i = none) ∧
      (r.w1 i = true → L.w1 i = none) := by
  refine ⟨fun h i => RuleP.check_spec h i, fun h => ?_⟩
  simp only [RuleP.check, List.all_eq_true, List.mem_finRange, true_implies]
  intro i
  have := h i
  cases a0 : r.r0 i <;> cases a1 : r.r1 i <;> cases b0 : r.w0 i <;> cases b1 : r.w1 i <;>
    cases c0 : L.w0 i <;> cases c1 : L.w1 i <;> cases c2 : L.R1 i <;>
    simp_all [RuleP.r0, RuleP.r1, RuleP.w0, RuleP.w1]

/-! ### The prefix invariant -/

/-- The view agrees with a state `t` that equals the committed log, on every
register the rule reads, provided the rule passes the port check. -/
theorem RuleP.view_agree {r : RuleP Γ Δ} {L : Log Γ} {s t : St Γ}
    (hc : r.check L = true) (ht : ∀ i, t i = L.commit s i) :
    ∀ p i, r.rd p i = true → L.view s p i = t i := by
  intro p i hr
  have hs := RuleP.check_spec hc i
  rw [ht i]
  cases p
  · obtain ⟨h0, h1⟩ := hs.1 hr
    simp [Log.view, Log.commit, h0, h1]
  · have h1 := hs.2.1 hr
    simp [Log.view, Log.view1, Log.commit, h1]

theorem RuleP.guardV_erase {r : RuleP Γ Δ} {L : Log Γ} {s t : St Γ} {x : In Δ}
    (hc : r.check L = true) (ht : ∀ i, t i = L.commit s i) :
    r.erase.guardV t x = r.guardV L s x := by
  have := RuleP.view_agree hc ht
  simp only [Rule.guardV, RuleP.guardV, RuleP.erase]
  have e := EP.erase_denote (L.view s) t x r.guard (fun p i hi => this p i (RuleP.rd_guard hi))
  show decide (r.guard.erase.denote t x = 1#1) = decide (r.guard.denote (L.view s) x = 1#1)
  simp only [e]

theorem RuleP.body_erase {r : RuleP Γ Δ} {L : Log Γ} {s t : St Γ} {x : In Δ}
    (hc : r.check L = true) (ht : ∀ i, t i = L.commit s i) :
    ∀ i, r.erase.body t x i = (r.upd L s x).commit s i := by
  intro i
  have hv := RuleP.view_agree hc ht
  have hs := RuleP.check_spec hc i
  cases hw : r.writes i with
  | none =>
    simp [Rule.body, RuleP.erase, RuleP.upd, Log.commit, hw, ht i]
  | some pe =>
    obtain ⟨q, e⟩ := pe
    have hval : e.erase.denote t x = e.denote (L.view s) x :=
      EP.erase_denote _ t x e (fun p k hk => hv p k (RuleP.rd_write hw hk))
    cases q
    · have hw0 : r.w0 i = true := by simp [RuleP.w0, RuleP.wr, hw]
      obtain ⟨_, _, h1⟩ := hs.2.2.1 hw0
      simp [Rule.body, RuleP.erase, RuleP.upd, Log.commit, hw, hval, h1]
    · simp [Rule.body, RuleP.erase, RuleP.upd, Log.commit, hw, hval]

/-- The main induction: visiting `l` from log `L`, with `t` the state of the
serial run so far. -/
theorem visit_steps (rules : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    ∀ (l : List (RuleP Γ Δ)) (L : Log Γ) (t : St Γ),
      (∀ r ∈ l, r.erase ∈ rules) → (∀ i, t i = L.commit s i) →
      serial x ((firedFrom s x L l).map RuleP.erase) t = (runLog s x L l).commit s ∧
      Steps rules x t ((firedFrom s x L l).map RuleP.erase) ((runLog s x L l).commit s) := by
  intro l
  induction l with
  | nil =>
    intro L t _ ht
    refine ⟨?_, ?_⟩
    · funext i; simpa [firedFrom, runLog, serial] using ht i
    · have : t = L.commit s := funext ht
      simpa [firedFrom, runLog, this] using Steps.nil (rules := rules) (x := x) (L.commit s)
  | cons r rs ih =>
    intro L t hm ht
    by_cases hf : r.fires L s x = true
    · have hc : r.check L = true := by simp_all [RuleP.fires]
      have hg : r.guardV L s x = true := by simp_all [RuleP.fires]
      have hgt : r.erase.guardV t x = true := by rw [RuleP.guardV_erase hc ht]; exact hg
      have hrun : r.erase.run t x = some (r.erase.body t x) := by
        simp [Rule.run, hgt]
      have ht' : ∀ i, r.erase.body t x i = (r.upd L s x).commit s i :=
        RuleP.body_erase hc ht
      obtain ⟨h1, h2⟩ := ih (r.upd L s x) (r.erase.body t x)
        (fun r' hr' => hm r' (List.mem_cons_of_mem _ hr')) ht'
      simp only [firedFrom, runLog, hf, ite_true, List.map_cons, serial, hrun,
        Option.getD_some]
      exact ⟨h1, Steps.cons (hm r List.mem_cons_self) hrun h2⟩
    · have hf' : r.fires L s x = false := by simpa using hf
      have := ih L t (fun r' hr' => hm r' (List.mem_cons_of_mem _ hr')) ht
      simpa [firedFrom, runLog, hf'] using this

/-- **T1P** (the cycle is a serial run of the fired rules, erased). -/
theorem T1P (sched : List (RuleP Γ Δ)) (s : St Γ) (x : In Δ) :
    cycleP sched s x = serial x ((firedP sched s x).map RuleP.erase) s :=
  ((visit_steps (sched.map RuleP.erase) s x sched Log.empty s
    (fun _ hr => List.mem_map_of_mem hr) (fun _ => rfl)).1).symm

/-- **T2P** (refinement on the stage (a) `Steps`).  Each step is the stage (a)
`run` of an erased rule whose guard holds at its own prefix state. -/
theorem T2P (rules : List (Rule Γ Δ)) (sched : List (RuleP Γ Δ))
    (hsub : ∀ r ∈ sched, r.erase ∈ rules) (s : St Γ) (x : In Δ) :
    Steps rules x s ((firedP sched s x).map RuleP.erase) (cycleP sched s x) :=
  (visit_steps rules s x sched Log.empty s hsub (fun _ => rfl)).2

/-- **T3P** (invariant lifting), with the hypothesis shape of T3. -/
theorem T3P (rules : List (Rule Γ Δ)) (sched : List (RuleP Γ Δ))
    (hsub : ∀ r ∈ sched, r.erase ∈ rules)
    (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true →
      Inv (r.body s x))
    (s : St Γ) (x : In Δ) : Inv s → Inv (cycleP sched s x) :=
  Steps.inv Inv (fun r hr s hs hg => hinv r hr s x hs hg) (T2P rules sched hsub s x)

/-! ### Compat with the stage (a) core -/

/-- The log of a stage (a) accumulator: no `R1`, no port-1 writes, and the
port-0 write of the first fired rule that writes the register. -/
def CompatRel (s : St Γ) (x : In Δ) (L : Log Γ) (acc : List (Rule Γ Δ)) : Prop :=
  (∀ i, L.R1 i = false) ∧ (∀ i, L.w1 i = none) ∧
  ∀ i, L.w0 i = (acc.find? (fun r => r.inW i)).map (fun r => r.body s x i)

theorem CompatRel.empty (s : St Γ) (x : In Δ) : CompatRel s x Log.empty ([] : List (Rule Γ Δ)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem lift0_rd_p1 (r : Rule Γ Δ) (i : Fin Γ.length) : r.lift0.rd .p1 i = false := by
  simp only [RuleP.rd, Rule.lift0, E.lift0_uses_p1, Bool.false_or, List.any_eq_false,
    List.mem_finRange, true_implies]
  intro j
  cases r.writes j <;> simp [E.lift0_uses_p1]

theorem lift0_rd_p0 (r : Rule Γ Δ) (i : Fin Γ.length) : r.lift0.rd .p0 i = r.inR i := by
  simp only [RuleP.rd, Rule.lift0, Rule.inR, E.lift0_uses_p0]
  congr 2
  funext j
  cases r.writes j <;> simp [E.lift0_uses_p0]

theorem lift0_wr_p0 (r : Rule Γ Δ) (i : Fin Γ.length) : r.lift0.wr .p0 i = r.inW i := by
  simp only [RuleP.wr, Rule.lift0, Rule.inW]
  cases r.writes i <;> simp

theorem lift0_wr_p1 (r : Rule Γ Δ) (i : Fin Γ.length) : r.lift0.wr .p1 i = false := by
  simp only [RuleP.wr, Rule.lift0]
  cases r.writes i <;> simp

theorem compatible_iff (a b : Rule Γ Δ) :
    compatible a b = true ↔ ∀ i, a.inW i = true → b.inR i = false ∧ b.inW i = false := by
  constructor
  · intro h i hi; exact compatible_spec h i hi
  · intro h
    simp only [compatible, List.all_eq_true, List.mem_finRange, true_implies]
    intro i
    by_cases hi : a.inW i = true
    · have := h i hi; simp [this]
    · simp at hi; simp [hi]

theorem lift0_fires {s : St Γ} {x : In Δ} {L : Log Γ} {acc : List (Rule Γ Δ)}
    (h : CompatRel s x L acc) (r : Rule Γ Δ) :
    r.lift0.fires L s x = (r.guardV s x && acc.all (fun a => compatible a r)) := by
  obtain ⟨hR, h1, h0⟩ := h
  have hg : r.lift0.guardV L s x = r.guardV s x := by
    simp [RuleP.guardV, Rule.guardV, Rule.lift0, E.lift0_denote, Log.view]
  have hc : r.lift0.check L = acc.all (fun a => compatible a r) := by
    apply Bool.eq_iff_iff.2
    rw [RuleP.check_iff]
    simp only [List.all_eq_true]
    constructor
    · intro h a ha
      rw [compatible_iff]
      intro i hw
      have hs : (acc.find? (fun r => r.inW i)).isSome = true := by
        rw [List.find?_isSome]; exact ⟨a, ha, hw⟩
      have hl : (L.w0 i).isSome = true := by rw [h0 i]; simpa using hs
      obtain ⟨hr0, _, hw0, _⟩ := h i
      refine ⟨?_, ?_⟩
      · cases hr : r.inR i
        · rfl
        · have := (hr0 (by simp [lift0_rd_p0, hr])).1
          simp_all
      · cases hr : r.inW i
        · rfl
        · have := (hw0 (by simp [lift0_wr_p0, hr])).2.1
          simp_all
    · intro h i
      by_cases hs : L.w0 i = none
      · exact ⟨fun _ => ⟨hs, h1 i⟩, fun _ => h1 i, fun _ => ⟨hR i, hs, h1 i⟩, fun _ => h1 i⟩
      · have hsome : (acc.find? (fun r => r.inW i)).isSome = true := by
          have : (L.w0 i).isSome = true := Option.isSome_iff_ne_none.2 hs
          rw [h0 i] at this; simpa using this
        obtain ⟨a, ha, hw⟩ := List.find?_isSome.1 hsome
        obtain ⟨hr, hw'⟩ := (compatible_iff a r).1 (h a ha) i hw
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · simp [lift0_rd_p0, hr] at h
        · simp [lift0_rd_p1] at h
        · simp [lift0_wr_p0, hw'] at h
        · simp [lift0_wr_p1] at h
  simp only [RuleP.fires, hg, hc]

/-- The step of the stage (a) greedy fold of `fired`. -/
def firedStep (s : St Γ) (x : In Δ) (acc : List (Rule Γ Δ)) (r : Rule Γ Δ) : List (Rule Γ Δ) :=
  if r.guardV s x && acc.all (fun a => compatible a r) then acc ++ [r] else acc

theorem CompatRel.upd {s : St Γ} {x : In Δ} {L : Log Γ} {acc : List (Rule Γ Δ)}
    (h : CompatRel s x L acc) (r : Rule Γ Δ) (hf : r.lift0.fires L s x = true) :
    CompatRel s x (r.lift0.upd L s x) (acc ++ [r]) := by
  have hc : r.lift0.check L = true := by simp_all [RuleP.fires]
  obtain ⟨hR, h1, h0⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [RuleP.upd, hR i, lift0_rd_p1]
  · intro i
    simp only [RuleP.upd]
    cases hw : r.writes i <;> simpa [Rule.lift0, hw] using h1 i
  · intro i
    simp only [RuleP.upd, List.find?_append]
    cases hw : r.writes i with
    | none =>
      have : r.lift0.writes i = none := by simp [Rule.lift0, hw]
      have hin : r.inW i = false := by simp [Rule.inW, hw]
      simp [this, hin, h0 i]
    | some e =>
      have : r.lift0.writes i = some (.p0, e.lift0) := by simp [Rule.lift0, hw]
      have hin : r.inW i = true := by simp [Rule.inW, hw]
      have hw0 : r.lift0.w0 i = true := by simp [lift0_wr_p0, hin]
      have hnone := (RuleP.check_spec hc i).2.2.1 hw0
      have hf0 : acc.find? (fun r => r.inW i) = none := by
        have := h0 i
        rw [hnone.2.1] at this
        exact (Option.map_eq_none_iff.1 this.symm)
      simp [this, hin, hf0, E.lift0_denote, Rule.body, hw, Log.view]

/-- The ported visit of lifted rules runs the stage (a) greedy fold. -/
theorem compat_visit (s : St Γ) (x : In Δ) :
    ∀ (l : List (Rule Γ Δ)) (L : Log Γ) (acc : List (Rule Γ Δ)), CompatRel s x L acc →
      ∃ G : List (Rule Γ Δ), l.foldl (firedStep s x) acc = acc ++ G ∧
        firedFrom s x L (l.map Rule.lift0) = G.map Rule.lift0 ∧
        CompatRel s x (runLog s x L (l.map Rule.lift0)) (acc ++ G) := by
  intro l
  induction l with
  | nil =>
    intro L acc h
    exact ⟨[], by simp, by simp [firedFrom], by simpa [runLog] using h⟩
  | cons r rs ih =>
    intro L acc h
    have hfi := lift0_fires h r
    by_cases hf : r.lift0.fires L s x = true
    · have hcond : (r.guardV s x && acc.all (fun a => compatible a r)) = true := by
        rw [← hfi]; exact hf
      obtain ⟨G, h1, h2, h3⟩ := ih _ (acc ++ [r]) (h.upd r hf)
      refine ⟨r :: G, ?_, ?_, ?_⟩
      · simp only [List.foldl_cons, firedStep, hcond, ite_true] at h1 ⊢
        simpa using h1
      · simp [firedFrom, hf, h2]
      · simpa [runLog, hf] using h3
    · have hf' : r.lift0.fires L s x = false := by simpa using hf
      have hcond : (r.guardV s x && acc.all (fun a => compatible a r)) = false := by
        rw [← hfi]; exact hf'
      obtain ⟨G, h1, h2, h3⟩ := ih L acc h
      refine ⟨G, ?_, ?_, ?_⟩
      · simpa [List.foldl_cons, firedStep, hcond] using h1
      · simp [firedFrom, hf', h2]
      · simpa [runLog, hf'] using h3

/-- **Compat**, fired list. -/
theorem compat_fired (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    firedP (sched.map Rule.lift0) s x = (fired sched s x).map Rule.lift0 := by
  obtain ⟨G, h1, h2, _⟩ := compat_visit s x sched Log.empty [] (CompatRel.empty s x)
  have : fired sched s x = G := by
    show sched.foldl (firedStep s x) [] = G
    simpa using h1
  rw [this]; exact h2

/-- **Compat**, end state. -/
theorem compat_cycle (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    cycleP (sched.map Rule.lift0) s x = cycle sched s x := by
  obtain ⟨G, h1, _, hR, h1', h0⟩ := compat_visit s x sched Log.empty [] (CompatRel.empty s x)
  have hF : fired sched s x = G := by
    show sched.foldl (firedStep s x) [] = G
    simpa using h1
  funext i
  simp only [cycleP, Log.commit, cycle, hF, h1' i, h0 i]
  simp only [List.nil_append]
  cases hfd : G.find? (fun r => r.inW i) <;> simp

/-- **Compat** (old core unchanged): with every rule lifted to port 0 the ported
cycle fires the same rules and ends in the same state as stage (a). -/
theorem Compat (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    firedP (sched.map Rule.lift0) s x = (fired sched s x).map Rule.lift0 ∧
    cycleP (sched.map Rule.lift0) s x = cycle sched s x :=
  ⟨compat_fired sched s x, compat_cycle sched s x⟩

end Sparkle.Gaa
