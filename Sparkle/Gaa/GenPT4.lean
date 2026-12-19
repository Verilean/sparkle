import Sparkle.Gaa.GenP
import Sparkle.Gaa.GenT4
import Sparkle.Gaa.PortsTheorems

/-!
  GAA unit D (part 2): the general T4P theorem, proved once for `SysP.toSignal`.

  For every port-annotated rule system, every input streams `x` and every `t`:
  `state 0 = init`; `state (t+1) = cycleP sched (state t) (input t)`; the output at `t` is
  `out.denote (state t) (input t)`; `state` is the register tuple of the loop inside `toSignal`.

  Proof shape: the signal entries `Ent` visited so far (`P`) and the log `L` of `runLog` are related
  by `Rel t P L` at cycle `t`; the relation is preserved by the visit of each rule
  (`Rel.step`), starts empty, and the final chains are `Log.commit`.
-/

namespace Sparkle.Gaa.Gen

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Expressions -/

theorem EP.sig_val (v : Port → ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    ∀ {w : Nat} (e : EP Γ Δ w),
      (e.sig v x).val t = e.denote (fun p i => (v p i).val t) (fun j => (x j).val t) := by
  intro w e
  induction e with
  | const v => rfl
  | regAt p i => rfl
  | inp j => rfl
  | add a b iha ihb => exact congr2 (· + ·) iha ihb
  | sub a b iha ihb => exact congr2 (· - ·) iha ihb
  | mul a b iha ihb => exact congr2 (· * ·) iha ihb
  | and a b iha ihb => exact congr2 (· &&& ·) iha ihb
  | or a b iha ihb => exact congr2 (· ||| ·) iha ihb
  | xor a b iha ihb => exact congr2 (· ^^^ ·) iha ihb
  | shl a b iha ihb => exact congr2 (fun u v => u <<< v.toNat) iha ihb
  | shr a b iha ihb => exact congr2 (fun u v => u >>> v.toNat) iha ihb
  | not a iha => exact congrArg (fun u => ~~~u) iha
  | neg a iha => exact congrArg (fun u => -u) iha
  | mux c a b ihc iha ihb =>
    show (if ((c.sig v x).val t == (1#1)) = true then (a.sig v x).val t else (b.sig v x).val t) = _
    rw [ihc, iha, ihb]; simp [EP.denote]
  | eq a b iha ihb =>
    show (if ((a.sig v x).val t == (b.sig v x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [EP.denote]
  | lt a b iha ihb =>
    show (if BitVec.ult ((a.sig v x).val t) ((b.sig v x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [EP.denote, BitVec.ult_eq_decide, BitVec.lt_def]
  | le a b iha ihb =>
    show (if BitVec.ule ((a.sig v x).val t) ((b.sig v x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [EP.denote, BitVec.ule_eq_decide, BitVec.le_def]
  | slt a b iha ihb =>
    show (if BitVec.slt ((a.sig v x).val t) ((b.sig v x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [EP.denote, BitVec.slt_eq_decide]
  | sle a b iha ihb =>
    show (if BitVec.sle ((a.sig v x).val t) ((b.sig v x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [EP.denote, BitVec.sle_eq_decide]
  | cat a b iha ihb => exact congr2 (· ++ ·) iha ihb
  | slice a hi lo iha => exact congrArg (fun u => u.extractLsb' lo (hi - lo + 1)) iha

theorem EP.sigB_val (v : Port → ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    ∀ {w : Nat} (g : EP Γ Δ w), w = 1 → (g.sigB v x).val t =
      decide (g.denote (fun p i => (v p i).val t) (fun j => (x j).val t) = BitVec.ofNat w 1) := by
  intro w g
  induction g with
  | and a b iha ihb =>
    intro hw; subst hw
    show ((a.sigB v x).val t && (b.sigB v x).val t) = _
    rw [iha rfl, ihb rfl]; simp [EP.denote, bv1_and]
  | or a b iha ihb =>
    intro hw; subst hw
    show ((a.sigB v x).val t || (b.sigB v x).val t) = _
    rw [iha rfl, ihb rfl]; simp [EP.denote, bv1_or]
  | not a iha =>
    intro hw; subst hw
    show (!(a.sigB v x).val t) = _
    rw [iha rfl]; simp [EP.denote, bv1_not]
  | eq a b iha ihb =>
    intro _
    show ((a.sig v x).val t == (b.sig v x).val t) = _
    rw [EP.sig_val, EP.sig_val]; simp only [EP.denote]; split <;> simp_all
  | lt a b iha ihb =>
    intro _
    show BitVec.ult ((a.sig v x).val t) ((b.sig v x).val t) = _
    rw [EP.sig_val, EP.sig_val]; simp [EP.denote, BitVec.ult_eq_decide, BitVec.lt_def]
  | le a b iha ihb =>
    intro _
    show BitVec.ule ((a.sig v x).val t) ((b.sig v x).val t) = _
    rw [EP.sig_val, EP.sig_val]; simp [EP.denote, BitVec.ule_eq_decide, BitVec.le_def]
  | slt a b iha ihb =>
    intro _
    show BitVec.slt ((a.sig v x).val t) ((b.sig v x).val t) = _
    rw [EP.sig_val, EP.sig_val]; simp [EP.denote, BitVec.slt_eq_decide]
  | sle a b iha ihb =>
    intro _
    show BitVec.sle ((a.sig v x).val t) ((b.sig v x).val t) = _
    rw [EP.sig_val, EP.sig_val]; simp [EP.denote, BitVec.sle_eq_decide]
  | _ =>
    intro _
    first
    | (show ((EP.sig v x _).val t == BitVec.ofNat _ 1) = _
       rw [EP.sig_val]; exact bv_beq_decide _ _)
/-! ### The visit: signals vs. the log -/

/-- The port-`p` write of the log. -/
def _root_.Sparkle.Gaa.Log.wp (L : Log Γ) : Port → ∀ i : Fin Γ.length, Option (BitVec (Γ.get i))
  | .p0 => L.w0
  | .p1 => L.w1

/-- At cycle `t` the entries `P` realise the log `L`. -/
structure Rel (t : Nat) (P : List (Ent Γ Δ)) (L : Log Γ) : Prop where
  chain : ∀ p i (base : SigW (Γ.get i)), (chainP p P i base).val t = (L.wp p i).getD (base.val t)
  r1 : ∀ i, L.R1 i = P.any fun e => e.fire.val t && e.rule.r1 i
  wf : ∀ p i, (L.wp p i).isSome = P.any fun e => e.fire.val t && e.rule.wr p i

theorem Rel.empty (t : Nat) : Rel t ([] : List (Ent Γ Δ)) Log.empty :=
  ⟨fun p i base => by cases p <;> rfl, fun i => rfl, fun p i => by cases p <;> rfl⟩

theorem mux_val {α : Type} (c : Signal defaultDomain Bool) (a b : Signal defaultDomain α)
    (t : Nat) : (Signal.mux c a b).val t = if c.val t = true then a.val t else b.val t := rfl

theorem fireFold_val (t : Nat) (r : RuleP Γ Δ) :
    ∀ (P : List (Ent Γ Δ)) (w : Signal defaultDomain Bool),
      (P.foldl (fun w e => if conflictP e.rule r then w &&& ~~~e.fire else w) w).val t =
        (w.val t && P.all fun e => !conflictP e.rule r || !e.fire.val t) := by
  intro P
  induction P with
  | nil => intro w; simp
  | cons q P ih =>
    intro w
    simp only [List.foldl_cons, List.all_cons]
    by_cases hc : conflictP q.rule r = true
    · have : (if conflictP q.rule r = true then w &&& ~~~q.fire else w) = w &&& ~~~q.fire := if_pos hc
      rw [show (if conflictP q.rule r = true then w &&& ~~~q.fire else w) = w &&& ~~~q.fire from this, ih]
      show ((w.val t && !q.fire.val t) && _) = _
      simp [hc, Bool.and_assoc]
    · have hc' : conflictP q.rule r = false := by simpa using hc
      simp [hc', ih]

theorem check_eq {t : Nat} {P : List (Ent Γ Δ)} {L : Log Γ} (h : Rel t P L) (r : RuleP Γ Δ) :
    r.check L = P.all fun e => !conflictP e.rule r || !e.fire.val t := by
  have hw0 : ∀ i, (L.w0 i).isSome = P.any fun e => e.fire.val t && e.rule.wr .p0 i :=
    fun i => h.wf .p0 i
  have hw1 : ∀ i, (L.w1 i).isSome = P.any fun e => e.fire.val t && e.rule.wr .p1 i :=
    fun i => h.wf .p1 i
  rw [Bool.eq_iff_iff]
  simp only [RuleP.check, conflictP, List.all_eq_true, List.any_eq_true, hw0, hw1, h.r1,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', RuleP.r0, RuleP.r1, RuleP.w0,
    RuleP.w1, List.mem_finRange, true_and]
  constructor
  · grind
  · grind

theorem upd_wp (r : RuleP Γ Δ) (L : Log Γ) (s : St Γ) (x : In Δ) (p : Port) (i : Fin Γ.length) :
    (r.upd L s x).wp p i =
      match r.writes i with
      | some (q, e) => if q = p then some (e.denote (L.view s) x) else L.wp p i
      | none => L.wp p i := by
  rcases hw : r.writes i with _ | ⟨q, e⟩
  · cases p <;> simp [Log.wp, RuleP.upd, hw]
  · cases q <;> cases p <;> simp [Log.wp, RuleP.upd, hw]

theorem wr_eq (r : RuleP Γ Δ) (p : Port) (i : Fin Γ.length) :
    r.wr p i = match r.writes i with
      | some (q, _) => decide (q = p)
      | none => false := rfl

theorem chainP_append (p : Port) (P : List (Ent Γ Δ)) (e : Ent Γ Δ) (i : Fin Γ.length)
    (base : SigW (Γ.get i)) :
    chainP p (P ++ [e]) i base =
      match e.rule.writes i with
      | some (q, _) => if q = p then Signal.mux e.fire (e.val i) (chainP p P i base)
          else chainP p P i base
      | none => chainP p P i base := by
  unfold chainP
  rw [List.foldl_append]
  rfl

/-- The view signals at cycle `t` are the view of the log. -/
theorem view_val {t : Nat} {P : List (Ent Γ Δ)} {L : Log Γ} (h : Rel t P L)
    (S : ∀ i : Fin Γ.length, SigW (Γ.get i)) :
    (fun p i => (viewS S P p i).val t) = L.view (fun i => (S i).val t) := by
  funext p i
  cases p
  · rfl
  · exact h.chain .p0 i (S i)

theorem Rel.step {t : Nat} {P : List (Ent Γ Δ)} {L : Log Γ} (h : Rel t P L)
    (S : ∀ i : Fin Γ.length, SigW (Γ.get i)) (xs : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (r : RuleP Γ Δ) :
    Rel t (P ++ [mkEnt S xs P r])
      (if r.fires L (fun i => (S i).val t) (inAt xs t) then
        r.upd L (fun i => (S i).val t) (inAt xs t) else L) := by
  have hv := view_val h S
  have hfire : (mkEnt S xs P r).fire.val t = r.fires L (fun i => (S i).val t) (inAt xs t) := by
    show (List.foldl (fun w e => if conflictP e.rule r then w &&& ~~~e.fire else w)
      (r.guard.sigB (viewS S P) xs) P).val t = _
    rw [fireFold_val, EP.sigB_val _ _ _ _ rfl, hv, ← check_eq h r]
    rfl
  have hval : ∀ i q e, r.writes i = some (q, e) →
      (mkEnt S xs P r).val i = e.sig (viewS S P) xs := by
    intro i q e hw
    show (match r.writes i with | some (_, e) => e.sig (viewS S P) xs | none => S i) = _
    rw [hw]
  have hval' : ∀ i q e (hw : r.writes i = some (q, e)),
      ((mkEnt S xs P r).val i).val t = e.denote (L.view (fun i => (S i).val t)) (inAt xs t) := by
    intro i q e hw
    rw [hval i q e hw, EP.sig_val, hv]; rfl
  have hrule : (mkEnt S xs P r).rule = r := rfl
  by_cases hf : r.fires L (fun i => (S i).val t) (inAt xs t) = true
  · rw [if_pos hf]
    have hf' : (mkEnt S xs P r).fire.val t = true := by rw [hfire]; exact hf
    refine ⟨?_, ?_, ?_⟩
    · intro p i base
      rw [chainP_append, upd_wp]
      rcases hw : r.writes i with _ | ⟨q, e⟩
      · simp only [hrule, hw]; exact h.chain p i base
      · simp only [hrule, hw]
        by_cases hq : q = p
        · subst hq
          simp only [if_true]
          rw [mux_val, hf']
          simp only [if_true, Option.getD_some]
          exact hval' i q e hw
        · simp only [hq, if_false]; exact h.chain p i base
    · intro i
      simp only [List.any_append, List.any_cons, List.any_nil, hf', Bool.true_and, Bool.or_false,
        RuleP.upd, h.r1 i, hrule]
    · intro p i
      rw [upd_wp]
      simp only [List.any_append, List.any_cons, List.any_nil, hf', Bool.true_and, Bool.or_false,
        hrule]
      rw [← h.wf p i]
      rcases hw : r.writes i with _ | ⟨q, e⟩
      · simp [wr_eq, hw]
      · by_cases hq : q = p <;> simp [wr_eq, hw, hq]
  · have hf0 : r.fires L (fun i => (S i).val t) (inAt xs t) = false := by simpa using hf
    rw [if_neg hf]
    have hf' : (mkEnt S xs P r).fire.val t = false := by rw [hfire]; exact hf0
    refine ⟨?_, ?_, ?_⟩
    · intro p i base
      rw [chainP_append]
      rcases hw : r.writes i with _ | ⟨q, e⟩
      · simp only [hrule, hw]; exact h.chain p i base
      · simp only [hrule, hw]
        by_cases hq : q = p
        · simp only [hq, if_true]
          rw [mux_val, hf']
          simp only [Bool.false_eq_true, if_false]
          exact h.chain p i base
        · simp only [hq, if_false]; exact h.chain p i base
    · intro i
      simp [hf', h.r1 i]
    · intro p i
      simp [hf', h.wf p i]

theorem entsP_rel (S : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (xs : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    ∀ (rs : List (RuleP Γ Δ)) (P : List (Ent Γ Δ)) (L : Log Γ), Rel t P L →
      Rel t (entsP S xs rs P) (runLog (fun i => (S i).val t) (inAt xs t) L rs) := by
  intro rs
  induction rs with
  | nil => intro P L h; exact h
  | cons r rs ih => intro P L h; exact ih _ _ (h.step S xs r)

theorem nextP_val (S : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (xs : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) (sched : List (RuleP Γ Δ))
    (i : Fin Γ.length) :
    (nextP S (entsP S xs sched []) i).val t =
      cycleP sched (fun i => (S i).val t) (inAt xs t) i := by
  have h := entsP_rel S xs t sched [] Log.empty (Rel.empty t)
  unfold nextP cycleP Log.commit
  rw [h.chain .p1 i, h.chain .p0 i]
  rfl

/-! ### T4P -/

/-- **General T4P.**  For every port-annotated rule system and every input streams: the registers
of the circuit (the loop inside `toSignal`) start at `init` and step by `cycleP sched`; the output
is the return expression on the cycle-start state and input of the same cycle. -/
theorem SysP.T4_toSignal {w : Nat} (sys : SysP Γ Δ w)
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : sys.T4 x (sys.toSignal x) := by
  let next : Nat → TupT Γ → TupT Γ := fun t τ =>
    toT Γ (cycleP sys.sched (ofT Γ τ) (inAt x t))
  let st : Nat → TupT Γ := fun t => Nat.rec (toT Γ sys.init) next t
  have key : ∀ t, (Signal.loop (sys.body x)).val t = st t := by
    refine Sparkle.Verification.LoopProps.loop_iterate (sys.body x) (toT Γ sys.init) next st
      (fun s => buildT_val_zero Γ sys.init _) ?_ rfl (fun t => rfl)
    intro s t
    show (buildT Γ sys.init _).val (t + 1) = _
    rw [buildT_val_succ]
    congr 1
    funext i
    rw [nextP_val]
    show cycleP sys.sched (fun i => (projT Γ i s).val t) (inAt x t) i =
      cycleP sys.sched (ofT Γ (s.val t)) (inAt x t) i
    have : (fun i => (projT Γ i s).val t) = ofT Γ (s.val t) := by
      funext i; exact projT_val Γ i s t
    rw [this]
  have hstate : ∀ t, sys.state x t = ofT Γ (st t) := by
    intro t
    funext i
    show (projT Γ i _).val t = _
    rw [projT_val, key]
  have step : ∀ t, sys.state x (t + 1) = cycleP sys.sched (sys.state x t) (inAt x t) := by
    intro t
    rw [hstate, hstate]
    show ofT Γ (toT Γ _) = _
    rw [ofT_toT]
  refine ⟨?_, step, ?_⟩
  · rw [hstate]; exact ofT_toT Γ sys.init
  · intro t
    show (sys.out.sig _ x).val t = _
    rw [E.sig_val]
    rfl

/-- `T4P` transfers along an equation of the output signal (used by the generated `f.T4`). -/
theorem SysP.T4_of_eq {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    {o : SigW w} (h : o = sys.toSignal x) : sys.T4 x o := by
  subst h
  exact SysP.T4_toSignal sys x

/-! ### The old `Sys` through `lift0` (Compat) -/

/-- The T4 of a stage (a) system follows from the T4P of its lift, through `Compat`: the
lifted circuit's registers satisfy the stage (a) clauses (`cycle`, hold, output) unchanged. -/
theorem Sys.T4_via_lift0 {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (o : SigW w) (h : sys.lift0.T4 x o) :
    sys.lift0.state x 0 = sys.init ∧
    (∀ t, sys.lift0.state x (t + 1) = cycle sys.sched (sys.lift0.state x t) (inAt x t)) ∧
    (∀ t, fired sys.sched (sys.lift0.state x t) (inAt x t) = [] →
      sys.lift0.state x (t + 1) = sys.lift0.state x t) ∧
    (∀ t, o.val t = sys.out.denote (sys.lift0.state x t) (inAt x t)) := by
  obtain ⟨h0, h1, h2⟩ := h
  have step : ∀ t, sys.lift0.state x (t + 1) =
      cycle sys.sched (sys.lift0.state x t) (inAt x t) := by
    intro t
    rw [h1 t]
    exact (Compat sys.sched _ _).2
  refine ⟨h0, step, ?_, h2⟩
  intro t hf
  rw [step, fired_nil_hold _ _ _ hf]

/-- The two circuits of a stage (a) system (`toSignal` and the lift's) have the same register
trace. -/
theorem Sys.state_lift0 {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) :
    sys.lift0.state x = sys.state x := by
  have hP := SysP.T4_toSignal sys.lift0 x
  have hO := Sys.T4_toSignal sys x
  have a := (Sys.T4_via_lift0 sys x _ hP)
  funext t
  induction t with
  | zero => rw [a.1, hO.1]
  | succ t ih => rw [a.2.1, hO.2.1, ih]

end Sparkle.Gaa.Gen
