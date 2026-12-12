/-
  Guarded atomic actions, stage (a): footprint lemmas and T1-T3.

  Scope of T2/T3: a cycle is explained by `|fired|` one-rule-at-a-time steps
  (a cycle with nothing fired is a stutter, 0 steps); inputs are fixed within
  a cycle; observation is at cycle boundaries only.  No fairness, liveness or
  starvation-freedom claim, and no claim about step counts of other schedules.
-/
import Sparkle.Gaa.Core

namespace Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Footprint lemmas (general, once for every core rule) -/

/-- An expression's value depends only on the registers it uses. -/
theorem E.denote_congr (s s' : St Γ) (x : In Δ) {w : Nat} (e : E Γ Δ w)
    (h : ∀ i, e.usesReg i = true → s i = s' i) : e.denote s x = e.denote s' x := by
  induction e with
  | const v => rfl
  | reg i => exact h i (by simp [E.usesReg])
  | inp j => rfl
  | _ => simp_all [E.denote, E.usesReg, or_imp, forall_and]

theorem Rule.inR_guard {r : Rule Γ Δ} {i} (h : r.guard.usesReg i = true) : r.inR i = true := by
  simp [Rule.inR, h]

theorem Rule.inR_write {r : Rule Γ Δ} {j i} {e : E Γ Δ (Γ.get j)}
    (hw : r.writes j = some e) (h : e.usesReg i = true) : r.inR i = true := by
  simp only [Rule.inR, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  exact Or.inr ⟨j, by simp [hw, h]⟩

theorem Rule.inW_of_writes {r : Rule Γ Δ} {j} {e : E Γ Δ (Γ.get j)}
    (hw : r.writes j = some e) : r.inW j = true := by simp [Rule.inW, hw]

/-- The guard reads only `R`. -/
theorem guard_reads (r : Rule Γ Δ) (s s' : St Γ) (x : In Δ)
    (h : ∀ i, r.inR i = true → s i = s' i) : r.guardV s x = r.guardV s' x := by
  unfold Rule.guardV
  rw [E.denote_congr s s' x r.guard (fun i hi => h i (Rule.inR_guard hi))]

/-- The written values read only `R`. -/
theorem body_reads (r : Rule Γ Δ) (s s' : St Γ) (x : In Δ)
    (h : ∀ i, r.inR i = true → s i = s' i) :
    ∀ i, r.inW i = true → r.body s x i = r.body s' x i := by
  intro i hi
  unfold Rule.body
  cases hw : r.writes i with
  | none => simp [Rule.inW, hw] at hi
  | some e =>
    simp only
    exact E.denote_congr s s' x e (fun k hk => h k (Rule.inR_write hw hk))

/-- Registers outside `W` are unchanged. -/
theorem body_frame (r : Rule Γ Δ) (s : St Γ) (x : In Δ) (i : Fin Γ.length)
    (h : r.inW i = false) : r.body s x i = s i := by
  unfold Rule.body
  cases hw : r.writes i with
  | none => rfl
  | some e => simp [Rule.inW, hw] at h

/-! ### Properties of `fired` -/

/-- Invariant of the greedy fold, generalised over the accumulator. -/
theorem fired_fold (s : St Γ) (x : In Δ) :
    ∀ (l acc : List (Rule Γ Δ)),
      acc.Pairwise (fun a b => compatible a b = true) →
      (∀ a ∈ acc, a.guardV s x = true) →
      (l.foldl (fun acc r => if r.guardV s x && acc.all (fun a => compatible a r)
          then acc ++ [r] else acc) acc).Pairwise (fun a b => compatible a b = true) ∧
      (∀ a ∈ l.foldl (fun acc r => if r.guardV s x && acc.all (fun a => compatible a r)
          then acc ++ [r] else acc) acc, a.guardV s x = true) ∧
      (∀ a ∈ l.foldl (fun acc r => if r.guardV s x && acc.all (fun a => compatible a r)
          then acc ++ [r] else acc) acc, a ∈ acc ∨ a ∈ l) := by
  intro l
  induction l with
  | nil => intro acc hp hg; exact ⟨hp, hg, fun a ha => Or.inl ha⟩
  | cons r l ih =>
    intro acc hp hg
    simp only [List.foldl_cons]
    by_cases hc : (r.guardV s x && acc.all (fun a => compatible a r)) = true
    · simp only [hc]
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hp' : (acc ++ [r]).Pairwise (fun a b => compatible a b = true) := by
        rw [List.pairwise_append]
        exact ⟨hp, by simp, by simpa using hc.2⟩
      have hg' : ∀ a ∈ acc ++ [r], a.guardV s x = true := by
        intro a ha
        rcases List.mem_append.1 ha with h | h
        · exact hg a h
        · simp at h; subst h; exact hc.1
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [r]) hp' hg'
      refine ⟨h1, h2, fun a ha => ?_⟩
      rcases h3 a ha with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by simp [h])
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp only [hc]
      obtain ⟨h1, h2, h3⟩ := ih acc hp hg
      exact ⟨h1, h2, fun a ha => by
        rcases h3 a ha with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)⟩

theorem fired_pairwise (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    (fired sched s x).Pairwise (fun a b => compatible a b = true) :=
  (fired_fold s x sched [] List.Pairwise.nil (by simp)).1

theorem fired_guard (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    ∀ a ∈ fired sched s x, a.guardV s x = true :=
  (fired_fold s x sched [] List.Pairwise.nil (by simp)).2.1

theorem fired_mem (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    ∀ a ∈ fired sched s x, a ∈ sched := fun a ha => by
  rcases (fired_fold s x sched [] List.Pairwise.nil (by simp)).2.2 a ha with h | h
  · simp at h
  · exact h

/-- `compatible a b` spelled out. -/
theorem compatible_spec {a b : Rule Γ Δ} (h : compatible a b = true) (i : Fin Γ.length)
    (ha : a.inW i = true) : b.inR i = false ∧ b.inW i = false := by
  simp only [compatible, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h i
  simp [ha] at this
  exact this

/-! ### The prefix invariant -/

/-- State `t` agrees with the cycle-start state `s` on the footprint of every
rule of `F`. -/
def Fresh (F : List (Rule Γ Δ)) (s t : St Γ) : Prop :=
  ∀ b ∈ F, ∀ i, (b.inR i = true ∨ b.inW i = true) → t i = s i

/-- Running the head rule from a fresh state: the guard still holds, the
written values equal those computed from the start state, and the resulting
state is fresh for the tail. -/
theorem step_fresh {a : Rule Γ Δ} {F : List (Rule Γ Δ)} {s t : St Γ} {x : In Δ}
    (hpw : (a :: F).Pairwise (fun a b => compatible a b = true))
    (hg : a.guardV s x = true) (hf : Fresh (a :: F) s t) :
    a.run t x = some (a.body t x) ∧
    (∀ i, a.inW i = true → a.body t x i = a.body s x i) ∧
    Fresh F s (a.body t x) := by
  have hra : ∀ i, a.inR i = true → t i = s i := fun i hi =>
    hf a (List.mem_cons_self) i (Or.inl hi)
  refine ⟨?_, ?_, ?_⟩
  · unfold Rule.run
    rw [guard_reads a t s x hra, hg]; rfl
  · exact body_reads a t s x hra
  · intro b hb i hi
    have hcomp : compatible a b = true := (List.pairwise_cons.1 hpw).1 b hb
    have htb : t i = s i := hf b (List.mem_cons_of_mem _ hb) i hi
    by_cases hw : a.inW i = true
    · exfalso
      obtain ⟨h1, h2⟩ := compatible_spec hcomp i hw
      rcases hi with hi | hi <;> simp_all
    · rw [body_frame a t x i (by simpa using hw)]
      exact htb

/-! ### T1 -/

/-- Serial run of a pairwise-compatible list from a fresh state equals the
merge of the updates computed from the start state. -/
theorem serial_eq_merge (x : In Δ) (s : St Γ) :
    ∀ (F : List (Rule Γ Δ)) (t : St Γ),
      F.Pairwise (fun a b => compatible a b = true) →
      (∀ a ∈ F, a.guardV s x = true) → Fresh F s t →
      ∀ i, serial x F t i =
        match F.find? (fun r => r.inW i) with
        | some r => r.body s x i
        | none => t i := by
  intro F
  induction F with
  | nil => intro t _ _ _ i; rfl
  | cons a F ih =>
    intro t hpw hg hf i
    obtain ⟨hrun, hbody, hfresh⟩ := step_fresh hpw (hg a List.mem_cons_self) hf
    have hpw' := (List.pairwise_cons.1 hpw).2
    have hg' : ∀ b ∈ F, b.guardV s x = true := fun b hb => hg b (List.mem_cons_of_mem _ hb)
    simp only [serial, hrun, Option.getD_some]
    rw [ih _ hpw' hg' hfresh i]
    by_cases hw : a.inW i = true
    · have hnone : F.find? (fun r => r.inW i) = none := by
        rw [List.find?_eq_none]
        intro b hb
        have hcomp : compatible a b = true := (List.pairwise_cons.1 hpw).1 b hb
        have := (compatible_spec hcomp i hw).2
        simp [this]
      rw [hnone, List.find?_cons_of_pos (by simpa using hw)]
      exact hbody i hw
    · have hw' : a.inW i = false := by simpa using hw
      rw [List.find?_cons_of_neg (by simpa using hw)]
      cases hf' : F.find? (fun r => r.inW i) with
      | some r => rfl
      | none => exact body_frame a t x i hw'

/-- **T1** (cycle = serial over the fired list).  The hardware cycle, in which
every fired rule reads the cycle-start state, equals running the fired rules
one after another.  Commutativity of rule bodies is not used. -/
theorem T1 (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    cycle sched s x = serial x (fired sched s x) s := by
  funext i
  rw [serial_eq_merge x s _ s (fired_pairwise sched s x) (fired_guard sched s x)
    (fun _ _ _ _ => rfl) i]
  rfl

/-! ### T2 -/

/-- `Steps rules x s F s'`: from `s`, running the rules of the list `F` in
order, each an enabled `oneStep` of `rules` with input `x`, reaches `s'`.
The number of steps is `F.length`. -/
inductive Steps (rules : List (Rule Γ Δ)) (x : In Δ) : St Γ → List (Rule Γ Δ) → St Γ → Prop
  | nil (s : St Γ) : Steps rules x s [] s
  | cons {r : Rule Γ Δ} {s s' s'' : St Γ} {rs : List (Rule Γ Δ)} :
      r ∈ rules → r.run s x = some s' → Steps rules x s' rs s'' →
      Steps rules x s (r :: rs) s''

/-- A `Steps` run is a chain of `oneStep`s. -/
theorem Steps.oneStep_of {rules : List (Rule Γ Δ)} {x : In Δ} {F : List (Rule Γ Δ)}
    {s s' : St Γ} (h : Steps rules x s F s') :
    ∀ r ∈ F, r ∈ rules := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hr _ _ ih =>
    intro r' hr'
    rcases List.mem_cons.1 hr' with h | h
    · subst h; exact hr
    · exact ih r' h

theorem serial_steps (rules : List (Rule Γ Δ)) (x : In Δ) (s : St Γ) :
    ∀ (F : List (Rule Γ Δ)) (t : St Γ),
      F.Pairwise (fun a b => compatible a b = true) →
      (∀ a ∈ F, a.guardV s x = true) → (∀ a ∈ F, a ∈ rules) → Fresh F s t →
      Steps rules x t F (serial x F t) := by
  intro F
  induction F with
  | nil => intro t _ _ _ _; exact Steps.nil t
  | cons a F ih =>
    intro t hpw hg hm hf
    obtain ⟨hrun, _, hfresh⟩ := step_fresh hpw (hg a List.mem_cons_self) hf
    simp only [serial, hrun, Option.getD_some]
    exact Steps.cons (hm a List.mem_cons_self) hrun
      (ih _ (List.pairwise_cons.1 hpw).2
        (fun b hb => hg b (List.mem_cons_of_mem _ hb))
        (fun b hb => hm b (List.mem_cons_of_mem _ hb)) hfresh)

/-- **T2** (refinement into one-rule-at-a-time).  With `F = fired sched s x`
and every scheduled rule a member of `rules`, the state `cycle sched s x` is
reached from `s` by exactly `F.length` enabled `oneStep`s of `rules`, with the
cycle's input `x`, taking the rules of `F` in order.  `F = []` is a stutter.
Scope: inputs fixed in the cycle; cycle-boundary observation; no fairness or
liveness. -/
theorem T2 (rules sched : List (Rule Γ Δ)) (hsub : ∀ r ∈ sched, r ∈ rules)
    (s : St Γ) (x : In Δ) :
    Steps rules x s (fired sched s x) (cycle sched s x) := by
  rw [T1]
  exact serial_steps rules x s _ s (fired_pairwise sched s x) (fired_guard sched s x)
    (fun a ha => hsub a (fired_mem sched s x a ha)) (fun _ _ _ _ => rfl)

/-! ### T3 -/

theorem Steps.inv {rules : List (Rule Γ Δ)} {x : In Δ} {F : List (Rule Γ Δ)}
    {s s' : St Γ} (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ s, Inv s → r.guardV s x = true → Inv (r.body s x))
    (h : Steps rules x s F s') : Inv s → Inv s' := by
  induction h with
  | nil => exact id
  | cons hr hrun _ ih =>
    intro hs
    apply ih
    unfold Rule.run at hrun
    split at hrun
    · rename_i hg
      cases hrun
      exact hinv _ hr _ hs hg
    · cases hrun

/-- **T3** (invariant lifting).  An invariant preserved by every rule (under
its guard, from any state satisfying it) is preserved by every cycle of any
schedule whose rules are in `rules`.  Same scope as T2. -/
theorem T3 (rules sched : List (Rule Γ Δ)) (hsub : ∀ r ∈ sched, r ∈ rules)
    (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true →
      Inv (r.body s x))
    (s : St Γ) (x : In Δ) : Inv s → Inv (cycle sched s x) :=
  Steps.inv Inv (fun r hr s hs hg => hinv r hr s x hs hg) (T2 rules sched hsub s x)

end Sparkle.Gaa
