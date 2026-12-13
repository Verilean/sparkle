import Sparkle.Gaa.Gen
import Sparkle.Verification.LoopProps

/-!
  GAA unit A: the general T4 theorem, proved once for `Sys.toSignal`.

  For every rule system `sys`, every input streams `x` and every `t`:
  state 0 = init; state (t+1) = `cycle sys.sched (state t) (input t)` (the hold case
  included); the output at `t` is `sys.out.denote (state t) (input t)`.
-/

namespace Sparkle.Gaa.Gen

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa

variable {Γ Δ : List Nat}

/-! ### Expressions -/

theorem bv1_val (b : Signal defaultDomain Bool) (t : Nat) :
    (bv1 b).val t = if b.val t = true then 1#1 else 0#1 := rfl

theorem congr2 {α β γ : Type _} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a')
    (h2 : b = b') : f a b = f a' b' := by subst h1 h2; rfl

theorem ult_val (a b : BitVec n) : (if BitVec.ult a b = true then 1#1 else 0#1) =
    (if a < b then 1#1 else 0#1) := by
  simp [BitVec.ult_eq_decide, BitVec.lt_def]

theorem E.sig_val (s : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    ∀ {w : Nat} (e : E Γ Δ w),
      (e.sig s x).val t = e.denote (fun i => (s i).val t) (fun j => (x j).val t) := by
  intro w e
  induction e with
  | const v => rfl
  | reg i => rfl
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
    show (if ((c.sig s x).val t == (1#1)) = true then (a.sig s x).val t else (b.sig s x).val t) = _
    rw [ihc, iha, ihb]; simp [E.denote]
  | eq a b iha ihb =>
    show (if ((a.sig s x).val t == (b.sig s x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [E.denote]
  | lt a b iha ihb =>
    show (if BitVec.ult ((a.sig s x).val t) ((b.sig s x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [E.denote, BitVec.ult_eq_decide, BitVec.lt_def]
  | le a b iha ihb =>
    show (if BitVec.ule ((a.sig s x).val t) ((b.sig s x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [E.denote, BitVec.ule_eq_decide, BitVec.le_def]
  | slt a b iha ihb =>
    show (if BitVec.slt ((a.sig s x).val t) ((b.sig s x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [E.denote, BitVec.slt_eq_decide]
  | sle a b iha ihb =>
    show (if BitVec.sle ((a.sig s x).val t) ((b.sig s x).val t) = true then 1#1 else 0#1) = _
    rw [iha, ihb]; simp [E.denote, BitVec.sle_eq_decide]
  | cat a b iha ihb => exact congr2 (· ++ ·) iha ihb
  | slice a hi lo iha => exact congrArg (fun u => u.extractLsb' lo (hi - lo + 1)) iha

theorem bv_beq_decide {n : Nat} (a b : BitVec n) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem bv1_and (a b : BitVec 1) : (a &&& b = 1#1) ↔ (a = 1#1 ∧ b = 1#1) := by
  revert a b; decide

theorem bv1_or (a b : BitVec 1) : (a ||| b = 1#1) ↔ (a = 1#1 ∨ b = 1#1) := by
  revert a b; decide

theorem bv1_not (a : BitVec 1) : (~~~a = 1#1) ↔ ¬ a = 1#1 := by
  revert a; decide

theorem E.sigB_val (s : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    ∀ {w : Nat} (g : E Γ Δ w), w = 1 → (g.sigB s x).val t =
      decide (g.denote (fun i => (s i).val t) (fun j => (x j).val t) = BitVec.ofNat w 1) := by
  intro w g
  induction g with
  | and a b iha ihb =>
    intro hw; subst hw
    show ((a.sigB s x).val t && (b.sigB s x).val t) = _
    rw [iha rfl, ihb rfl]; simp [E.denote, bv1_and]
  | or a b iha ihb =>
    intro hw; subst hw
    show ((a.sigB s x).val t || (b.sigB s x).val t) = _
    rw [iha rfl, ihb rfl]; simp [E.denote, bv1_or]
  | not a iha =>
    intro hw; subst hw
    show (!(a.sigB s x).val t) = _
    rw [iha rfl]; simp [E.denote, bv1_not]
  | eq a b iha ihb =>
    intro _
    show ((a.sig s x).val t == (b.sig s x).val t) = _
    rw [E.sig_val, E.sig_val]; simp only [E.denote]; split <;> simp_all
  | lt a b iha ihb =>
    intro _
    show BitVec.ult ((a.sig s x).val t) ((b.sig s x).val t) = _
    rw [E.sig_val, E.sig_val]; simp [E.denote, BitVec.ult_eq_decide, BitVec.lt_def]
  | le a b iha ihb =>
    intro _
    show BitVec.ule ((a.sig s x).val t) ((b.sig s x).val t) = _
    rw [E.sig_val, E.sig_val]; simp [E.denote, BitVec.ule_eq_decide, BitVec.le_def]
  | slt a b iha ihb =>
    intro _
    show BitVec.slt ((a.sig s x).val t) ((b.sig s x).val t) = _
    rw [E.sig_val, E.sig_val]; simp [E.denote, BitVec.slt_eq_decide]
  | sle a b iha ihb =>
    intro _
    show BitVec.sle ((a.sig s x).val t) ((b.sig s x).val t) = _
    rw [E.sig_val, E.sig_val]; simp [E.denote, BitVec.sle_eq_decide]
  | _ =>
    intro _
    first
    | (show ((E.sig s x _).val t == BitVec.ofNat _ 1) = _
       rw [E.sig_val]; exact bv_beq_decide _ _)

/-! ### Will-fire signals = `fired` -/

/-- The rules whose will-fire signal is high at cycle `t`. -/
def kept (P : List (Rule Γ Δ × Signal defaultDomain Bool)) (t : Nat) : List (Rule Γ Δ) :=
  (P.filter fun qw => qw.2.val t).map (·.1)

theorem wf_fold_val (t : Nat) (r : Rule Γ Δ) :
    ∀ (P : List (Rule Γ Δ × Signal defaultDomain Bool)) (w : Signal defaultDomain Bool),
      (P.foldl (fun w qw => if compatible qw.1 r then w else w &&& ~~~qw.2) w).val t =
        (w.val t && P.all fun qw => compatible qw.1 r || !qw.2.val t) := by
  intro P
  induction P with
  | nil => intro w; simp
  | cons q P ih =>
    intro w
    simp only [List.foldl_cons, List.all_cons]
    by_cases hc : compatible q.1 r = true
    · simp [hc, ih]
    · have hc' : compatible q.1 r = false := by simpa using hc
      rw [if_neg hc, ih]
      simp only [hc', Bool.false_or]
      show ((w.val t && !q.2.val t) && _) = _
      simp [Bool.and_assoc]

theorem kept_all (t : Nat) (r : Rule Γ Δ) (P : List (Rule Γ Δ × Signal defaultDomain Bool)) :
    (kept P t).all (fun a => compatible a r) =
      P.all fun qw => compatible qw.1 r || !qw.2.val t := by
  induction P with
  | nil => simp [kept]
  | cons q P ih =>
    simp only [kept, List.filter_cons, List.all_cons] at ih ⊢
    by_cases h : q.2.val t = true
    · simp [h, ih]
    · have h' : q.2.val t = false := by simpa using h
      simp [h', ih]

theorem wfs_kept (G : Rule Γ Δ → Signal defaultDomain Bool) (s : St Γ) (x : In Δ) (t : Nat)
    (hG : ∀ r, (G r).val t = r.guardV s x) :
    ∀ (rs : List (Rule Γ Δ)) (P : List (Rule Γ Δ × Signal defaultDomain Bool)) (acc : List (Rule Γ Δ)),
      kept P t = acc →
      kept (wfs G rs P) t =
        rs.foldl (fun acc r => if r.guardV s x && acc.all (fun a => compatible a r) then acc ++ [r]
          else acc) acc := by
  intro rs
  induction rs with
  | nil => intro P acc h; simpa [wfs] using h
  | cons r rs ih =>
    intro P acc h
    simp only [wfs, List.foldl_cons]
    apply ih
    have hw : (P.foldl (fun w qw => if compatible qw.1 r then w else w &&& ~~~qw.2) (G r)).val t
        = (r.guardV s x && acc.all (fun a => compatible a r)) := by
      rw [wf_fold_val, hG, ← h, kept_all]
    simp only [kept, List.filter_append, List.map_append, List.filter_cons,
      List.filter_nil] at h ⊢
    simp only [hw]
    cases hb : (r.guardV s x && acc.all (fun a => compatible a r)) <;>
      simp [hb] <;> exact h

/-! ### Register next-state = `cycle` -/

theorem nextReg_val (s : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) (i : Fin Γ.length) :
    ∀ P : List (Rule Γ Δ × Signal defaultDomain Bool),
      (nextReg s x P i).val t =
        match (kept P t).find? (fun r => r.inW i) with
        | some r => r.body (fun i => (s i).val t) (fun j => (x j).val t) i
        | none => (s i).val t := by
  intro P
  induction P with
  | nil => rfl
  | cons q P ih =>
    obtain ⟨r, w⟩ := q
    simp only [nextReg, List.foldr_cons] at ih ⊢
    cases hw : r.writes i with
    | none =>
      have : r.inW i = false := by simp [Rule.inW, hw]
      simp only [hw]
      rw [ih]
      cases hv : w.val t <;> simp [kept, List.filter_cons, hv, this]
    | some e =>
      have : r.inW i = true := by simp [Rule.inW, hw]
      simp only [hw]
      show (if w.val t = true then (e.sig s x).val t else _) = _
      cases hv : w.val t
      · simp only [Bool.false_eq_true, if_false]
        rw [ih]
        simp [kept, List.filter_cons, hv]
      · simp only [if_true]
        rw [E.sig_val]
        simp [kept, List.filter_cons, hv, this, Rule.body, hw]

/-! ### The register tuple -/

/-- Pack a register state into the tuple. -/
def toT : (Γ : List Nat) → (∀ i : Fin Γ.length, BitVec (Γ.get i)) → TupT Γ
  | [], _ => ()
  | _ :: r, f => (f ⟨0, Nat.succ_pos _⟩, toT r (fun i => f i.succ))

/-- Unpack the tuple into a register state. -/
def ofT : (Γ : List Nat) → TupT Γ → St Γ
  | _ :: _, (a, _), ⟨0, _⟩ => a
  | _ :: r, (_, b), ⟨k + 1, h⟩ => ofT r b ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem ofT_toT : ∀ (Γ : List Nat) (f : St Γ), ofT Γ (toT Γ f) = f
  | [], f => by funext i; exact i.elim0
  | w :: r, f => by
    funext i
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => rfl
    | succ k => exact congrFun (ofT_toT r (fun i => f i.succ)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem projT_val : ∀ (Γ : List Nat) (i : Fin Γ.length) (s : Signal defaultDomain (TupT Γ))
    (t : Nat), (projT Γ i s).val t = ofT Γ (s.val t) i
  | _ :: r, ⟨0, _⟩, s, t => rfl
  | _ :: r, ⟨k + 1, h⟩, s, t =>
    projT_val r ⟨k, Nat.lt_of_succ_lt_succ h⟩ (Signal.map Prod.snd s) t

theorem buildT_val_zero : ∀ (Γ : List Nat) (init : St Γ) (nxt : ∀ i : Fin Γ.length, SigW (Γ.get i)),
    (buildT Γ init nxt).val 0 = toT Γ init
  | [], _, _ => rfl
  | w :: r, init, nxt => by
    show (init ⟨0, _⟩, (buildT r (fun i => init i.succ) (fun i => nxt i.succ)).val 0) = _
    rw [buildT_val_zero r]; rfl

theorem buildT_val_succ : ∀ (Γ : List Nat) (init : St Γ)
    (nxt : ∀ i : Fin Γ.length, SigW (Γ.get i)) (t : Nat),
    (buildT Γ init nxt).val (t + 1) = toT Γ (fun i => (nxt i).val t)
  | [], _, _, _ => rfl
  | w :: r, init, nxt, t => by
    show ((nxt ⟨0, _⟩).val t, (buildT r (fun i => init i.succ) (fun i => nxt i.succ)).val (t + 1)) = _
    rw [buildT_val_succ r]; rfl

/-! ### T4 -/

theorem fired_nil_hold (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ)
    (h : fired sched s x = []) : cycle sched s x = s := by
  funext i
  simp [cycle, h]

/-- **General T4.**  For every rule system and every input streams: the registers of the
circuit start at `init`, step by `cycle sched` (so they hold when no rule fires), and the
output is the return expression on the state and input of the same cycle. -/
theorem Sys.T4_toSignal {w : Nat} (sys : Sys Γ Δ w)
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : sys.T4 x (sys.toSignal x) := by
  -- the loop trace is the iterate of the `cycle` step on tuples
  let next : Nat → TupT Γ → TupT Γ := fun t τ =>
    toT Γ (cycle sys.sched (ofT Γ τ) (inAt x t))
  let st : Nat → TupT Γ := fun t => Nat.rec (toT Γ sys.init) next t
  have key : ∀ t, (Signal.loop (sys.body x)).val t = st t := by
    refine Sparkle.Verification.LoopProps.loop_iterate (sys.body x) (toT Γ sys.init) next st
      (fun s => buildT_val_zero Γ sys.init _) ?_ rfl (fun t => rfl)
    intro s t
    show (buildT Γ sys.init _).val (t + 1) = _
    rw [buildT_val_succ]
    congr 1
    funext i
    rw [nextReg_val]
    have hG : ∀ r : Rule Γ Δ,
        (E.sigB (fun i => projT Γ i s) x r.guard).val t =
          r.guardV (ofT Γ (s.val t)) (inAt x t) := by
      intro r
      show (E.sigB _ x r.guard).val t = _
      rw [E.sigB_val _ _ _ _ rfl]
      simp only [Rule.guardV, projT_val]; rfl
    have hk := wfs_kept (fun r => E.sigB (fun i => projT Γ i s) x r.guard)
      (ofT Γ (s.val t)) (inAt x t) t hG sys.sched [] [] rfl
    show _ = cycle sys.sched (ofT Γ (s.val t)) (inAt x t) i
    rw [cycle]
    show _ = match (fired sys.sched (ofT Γ (s.val t)) (inAt x t)).find? (fun r => r.inW i) with | _ => _
    rw [show fired sys.sched (ofT Γ (s.val t)) (inAt x t) = _ from hk.symm]
    simp only [projT_val]
    rfl
  have hstate : ∀ t, sys.state x t = ofT Γ (st t) := by
    intro t
    funext i
    show (projT Γ i _).val t = _
    rw [projT_val, key]
  have step : ∀ t, sys.state x (t + 1) = cycle sys.sched (sys.state x t) (inAt x t) := by
    intro t
    rw [hstate, hstate]
    show ofT Γ (toT Γ _) = _
    rw [ofT_toT]
  refine ⟨?_, step, ?_, ?_⟩
  · rw [hstate]; exact ofT_toT Γ sys.init
  · intro t h
    rw [step, fired_nil_hold _ _ _ h]
  · intro t
    show (sys.out.sig _ x).val t = _
    rw [E.sig_val]
    rfl

/-- `T4` transfers along an equation of the output signal (used by the generated `f.T4`;
stated here once so the generated theorem needs no `▸` elaboration). -/
theorem Sys.T4_of_eq {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    {o : SigW w} (h : o = sys.toSignal x) : sys.T4 x o := by
  subst h
  exact Sys.T4_toSignal sys x

end Sparkle.Gaa.Gen
