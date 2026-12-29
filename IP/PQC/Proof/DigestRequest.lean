/-
  IP.PQC.Proof.DigestRequest — one request of the digest, under the common client contract `ClientOK`
  (notes/pqc/shared-sponge.md, section 15.5). This replaces the event-correspondence hypothesis H1 of
  `digest_stutter`: the request's transaction and its effect on the digest are functions of the digest's state at the
  start of the request and of `F` only, whatever the port's timing.

  `d_request`: in any run from reset, for a window `w .. d` that satisfies `ClientOK` and starts in a waiting state,
  the pairs accepted are `canonIns s a` (the pairs the digest offers along the canonical accept steps from
  `s = state w`, `a` determined by `s`), the bytes received are `l ++ [b]`, and the state after `done` is
  `dPhi (outIter l (absIter s a)) (outDoneX b)`.
  `d_request2`: two such runs (e.g. against a dedicated sponge and against the arbiter slice) that are in the same state
  at the start of their windows accept the same pairs, receive the same bytes (`F ds len ins`), and are in the same
  state after their `done`.
-/
import IP.PQC.Proof.DigestEvents
import IP.PQC.Proof.ClientContract

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract

/-- The digest's port in the run on inputs `x` from reset. -/
def dPort (x : Nat → DInV) : Port :=
  { inV := fun t => dInV (run dPhi dS0 x t), inB := fun t => (dOffer (run dPhi dS0 x t)).1,
    inL := fun t => (dOffer (run dPhi dS0 x t)).2, rdy := fun t => (x t).rdy, ov := fun t => (x t).ov,
    ob := fun t => (x t).ob, dn := fun t => (x t).dn }

/-- The canonical accept steps from `s`. -/
def absIter (s : DSt) : Nat → DSt
  | 0 => s
  | a + 1 => dPhi (absIter s a) accX

/-- The canonical output steps (bytes `l`, no `done`). -/
def outIter (l : List (BitVec 8)) (s : DSt) : DSt := l.foldl (fun s b => dPhi s (outX b)) s

/-- The pairs offered along the canonical accept steps. -/
def canonIns (s : DSt) : Nat → List (BitVec 8 × Bool)
  | 0 => []
  | a + 1 => canonIns s a ++ [dOffer (absIter s a)]

theorem outIter_append (l : List (BitVec 8)) (b : BitVec 8) (s : DSt) :
    outIter (l ++ [b]) s = dPhi (outIter l s) (outX b) := by
  simp [outIter, List.foldl_append]

theorem outIter_props (l : List (BitVec 8)) : ∀ s : DSt, dWaitR s.L →
    dWaitR (outIter l s).L ∧ dEnd (outIter l s) = dEnd s := by
  induction l with
  | nil => intro s h; exact ⟨h, rfl⟩
  | cons b l ih =>
    intro s h
    have h1 := d_wait_step s (outX b) h rfl
    have h2 := d_end_step s (outX b) h rfl
    obtain ⟨ih1, ih2⟩ := ih (dPhi s (outX b)) h1
    refine ⟨ih1, ?_⟩
    show dEnd (outIter l (dPhi s (outX b))) = dEnd s
    rw [ih2, h2]
    simp [outX]

theorem absIter_wait (s : DSt) (h : dWaitR s.L) : ∀ a, dWaitR (absIter s a).L
  | 0 => h
  | a + 1 => d_wait_step _ accX (absIter_wait s h a) rfl

private theorem sub_succ (t w : Nat) (h : w ≤ t) : t + 1 - w = (t - w) + 1 := by omega
private theorem add_sub' (t w : Nat) (h : w ≤ t) : w + (t - w) = t := by omega

theorem ins_succ (P : Port) (w t : Nat) (h : w ≤ t) :
    P.ins w (t + 1 - w) = P.ins w (t - w) ++ (if (P.inV t && P.rdy t) then [(P.inB t, P.inL t)] else []) := by
  unfold Port.ins
  rw [sub_succ t w h, acc_succ, add_sub' t w h]

theorem outs_succ (P : Port) (w t : Nat) (h : w ≤ t) :
    P.outs w (t + 1 - w) = P.outs w (t - w) ++ (if P.ov t then [P.ob t] else []) := by
  unfold Port.outs
  rw [sub_succ t w h, acc_succ, add_sub' t w h]

/-- The window invariant (see `d_request`). -/
def WInv (x : Nat → DInV) (w t : Nat) : Prop :=
  ∃ a l, run dPhi dS0 x t = outIter l (absIter (run dPhi dS0 x w) a) ∧
    (dPort x).ins w (t - w) = canonIns (run dPhi dS0 x w) a ∧ (dPort x).outs w (t - w) = l ∧
    (∀ j, j < a → dInV (absIter (run dPhi dS0 x w) j) = true) ∧
    dWaitR (absIter (run dPhi dS0 x w) a).L ∧ dWaitR (run dPhi dS0 x t).L ∧
    ((∃ v, w ≤ v ∧ v < t ∧ (dPort x).accLast v = true) → dEnd (run dPhi dS0 x t) = true) ∧
    (l ≠ [] → dEnd (run dPhi dS0 x t) = true)

set_option maxHeartbeats 4000000 in
theorem winv_step (x : Nat → DInV) (w t : Nat) (hwt : w ≤ t) (hdn : (x t).dn = false)
    (hord : (x t).ov = true → ∃ v, w ≤ v ∧ v < t ∧ (dPort x).accLast v = true)
    (hI : WInv x w t) : WInv x w (t + 1) := by
  obtain ⟨a, l, hr, hins, houts, hval, hwa, hwt', hlastE, hlE⟩ := hI
  have hrun : run dPhi dS0 x (t + 1) = dPhi (run dPhi dS0 x t) (x t) := rfl
  -- `endR` after this cycle
  have hE := d_end_step (run dPhi dS0 x t) (x t) hwt' hdn
  have hlast' : (∃ v, w ≤ v ∧ v < t + 1 ∧ (dPort x).accLast v = true) → dEnd (run dPhi dS0 x (t + 1)) = true := by
    rintro ⟨v, h1, h2, h3⟩
    rw [hrun, hE]
    by_cases hv : v < t
    · rw [hlastE ⟨v, h1, hv, h3⟩]; rfl
    · have : v = t := by omega
      subst this
      simp only [Port.accLast, dPort] at h3
      simp [h3]
  have hwt1 := d_wait_step _ (x t) hwt' hdn
  have hins1 := ins_succ (dPort x) w t hwt
  have houts1 := outs_succ (dPort x) w t hwt
  by_cases hacc : (dInV (run dPhi dS0 x t) && (x t).rdy) = true
  · -- an accepted pair
    have hv : dInV (run dPhi dS0 x t) = true := ((Bool.and_eq_true _ _).mp hacc).1
    have hr1 : (x t).rdy = true := ((Bool.and_eq_true _ _).mp hacc).2
    have hend0 : dEnd (run dPhi dS0 x t) = false := by
      have hv2 := hv
      simp only [dInV, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv2; exact hv2.2
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons b l => exact absurd (hlE (List.cons_ne_nil b l)) (by rw [hend0]; simp)
    subst hl
    have hov : (x t).ov = false := by
      cases h : (x t).ov
      · rfl
      · obtain ⟨v, h1, h2, h3⟩ := hord h
        exact absurd (hlastE ⟨v, h1, h2, h3⟩) (by rw [hend0]; simp)
    have hrt : run dPhi dS0 x t = absIter (run dPhi dS0 x w) a := hr
    refine ⟨a + 1, [], ?_, ?_, ?_, ?_, ?_, hwt1, hlast', fun h => absurd rfl h⟩
    · rw [hrun, d_acc_det _ _ hwt' hv hr1 hov hdn, hrt]; rfl
    · rw [hins1, hins]
      show _ ++ (if (dInV (run dPhi dS0 x t) && (x t).rdy) = true then [((dOffer (run dPhi dS0 x t)).1, (dOffer (run dPhi dS0 x t)).2)] else []) = _
      rw [hv, hr1, hrt]
      rfl
    · rw [houts1, houts]; simp [dPort, hov]
    · intro j hj
      by_cases hja : j < a
      · exact hval j hja
      · have : j = a := by omega
        subst this; rw [← hrt]; exact hv
    · exact d_wait_step _ accX hwa rfl
  · by_cases hov : (x t).ov = true
    · -- an output byte
      obtain ⟨v, h1, h2, h3⟩ := hord hov
      have hend1 : dEnd (run dPhi dS0 x t) = true := hlastE ⟨v, h1, h2, h3⟩
      have hv : dInV (run dPhi dS0 x t) = false := by simp [dInV, hend1]
      refine ⟨a, l ++ [(x t).ob], ?_, ?_, ?_, hval, hwa, hwt1, hlast', fun _ => hlast' ⟨v, h1, by omega, h3⟩⟩
      · rw [hrun, d_out_det _ _ hwt' hv hov hdn, hr, outIter_append]
      · rw [hins1, hins]; simp [dPort, hv]
      · rw [houts1, houts]; simp [dPort, hov]
    · -- nothing: the digest holds
      have hov' : (x t).ov = false := by simpa using hov
      have hlatch := d_latch x t hwt'
      have hacc' : (dInV (run dPhi dS0 x t) && (x t).rdy) = false := by simpa using hacc
      have hhold : run dPhi dS0 x (t + 1) = run dPhi dS0 x t := by
        rw [hrun]
        exact d_hold _ _ ⟨hwt', hlatch, hacc', hov', hdn⟩
      refine ⟨a, l, ?_, ?_, ?_, hval, hwa, hwt1, hlast', fun h => by rw [hhold]; exact hlE h⟩
      · rw [hhold]; exact hr
      · rw [hins1, hins]; simp [dPort, hacc']
      · rw [houts1, houts]; simp [dPort, hov']

/-- ONE REQUEST of the digest under the common contract (see the header). -/
theorem d_request (x : Nat → DInV) (w d : Nat) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ds : BitVec 8) (len : BitVec 16) (hok : ClientOK (dPort x) F ds len w d)
    (hw : dWaitR (run dPhi dS0 x w).L) :
    ∃ a l, (∀ j, j < a → dInV (absIter (run dPhi dS0 x w) j) = true) ∧
      dEnd (absIter (run dPhi dS0 x w) a) = true ∧
      (dPort x).ins w (d + 1 - w) = canonIns (run dPhi dS0 x w) a ∧
      (dPort x).outs w (d + 1 - w) = l ++ [(x d).ob] ∧
      run dPhi dS0 x (d + 1) = dPhi (outIter l (absIter (run dPhi dS0 x w) a)) (outDoneX (x d).ob) := by
  have hI : ∀ k, w + k ≤ d → WInv x w (w + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, [], ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero j), hw, hw, ?_, fun h => absurd rfl h⟩
      · rfl
      · simp [Port.ins, acc, canonIns]
      · simp [Port.outs, acc]
      · rintro ⟨v, h1, h2, _⟩; omega
    | succ k ih =>
      intro hk
      have := winv_step x w (w + k) (by omega) (hok.first (w + k) (by omega) (by omega))
        (fun hov => hok.ordered (w + k) (by omega) (by omega) hov) (ih (by omega))
      rwa [Nat.add_succ]
  obtain ⟨a, l, hr, hins, houts, hval, hwa, hwd, hlastE, hlE⟩ := (show WInv x w d by
    have := hI (d - w) (by have := hok.le; omega); rwa [show w + (d - w) = d by have := hok.le; omega] at this)
  obtain ⟨v, h1, h2, h3⟩ := hok.ordered d hok.le (Nat.le_refl d) hok.doneByte
  have hendd : dEnd (run dPhi dS0 x d) = true := hlastE ⟨v, h1, h2, h3⟩
  have hvd : dInV (run dPhi dS0 x d) = false := by simp [dInV, hendd]
  refine ⟨a, l, hval, ?_, ?_, ?_, ?_⟩
  · rw [← (outIter_props l _ hwa).2, ← hr]; exact hendd
  · rw [ins_succ _ w d hok.le, hins]; simp [dPort, hvd]
  · have hob : (x d).ov = true := hok.doneByte
    rw [outs_succ _ w d hok.le, houts]; simp [dPort, hob]
  · show dPhi (run dPhi dS0 x d) (x d) = _
    rw [d_outdone_det _ _ hwd hvd hok.doneByte hok.done, hr]

/-- The pairs offered along the canonical accept steps are well formed (the last flag is set on the final pair only). -/
theorem canon_wf (s : DSt) (hw : dWaitR s.L) (hfresh : dEnd s = false) (a : Nat)
    (hval : ∀ j, j < a → dInV (absIter s j) = true) (hend : dEnd (absIter s a) = true) :
    Svc.WF (canonIns s a) := by
  -- the last flag of the offered pair at step j decides `endR` at step j + 1
  have hstep : ∀ j, j < a → dEnd (absIter s (j + 1)) = (dOffer (absIter s j)).2 := by
    intro j hj
    have := d_end_step (absIter s j) accX (absIter_wait s hw j) rfl
    rw [show absIter s (j + 1) = dPhi (absIter s j) accX from rfl, this]
    have hv := hval j hj
    have he : dEnd (absIter s j) = false := by
      simp only [dInV, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv; exact hv.2
    simp [he, hv, accX]
  cases a with
  | zero => rw [show absIter s 0 = s from rfl, hfresh] at hend; exact absurd hend (by simp)
  | succ n =>
    have hlastT : (dOffer (absIter s n)).2 = true := by rw [← hstep n (by omega)]; exact hend
    have hrest : ∀ k, k ≤ n → ∀ p ∈ canonIns s k, p.2 = false := by
      intro k
      induction k with
      | zero => intro _ p hp; simp [canonIns] at hp
      | succ k ih =>
        intro hk p hp
        simp only [canonIns, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ih (by omega) p hp
        · rw [← hstep k (by omega)]
          have hv := hval (k + 1) (by omega)
          simp only [dInV, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv; exact hv.2
    have hmap : ∀ (l : List (BitVec 8 × Bool)), (∀ p ∈ l, p.2 = false) → l = (l.map Prod.fst).map (fun x => (x, false)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p l ih =>
        intro h
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, ih (fun q hq => h q (List.mem_cons_of_mem p hq))⟩
        have hp := h p (List.mem_cons_self ..)
        obtain ⟨a, b⟩ := p
        simp only at hp
        subst hp
        rfl
    refine ⟨(canonIns s n).map Prod.fst, (dOffer (absIter s n)).1, ?_⟩
    show canonIns s n ++ [dOffer (absIter s n)] = _
    rw [← hmap _ (hrest n (Nat.le_refl n))]
    congr 2
    generalize dOffer (absIter s n) = p at hlastT ⊢
    obtain ⟨a, b⟩ := p
    simp only at hlastT
    subst hlastT
    rfl

/-- TWO ENVIRONMENTS, ONE REQUEST: two runs of the digest whose windows `w1 .. d1` and `w2 .. d2` satisfy the common
    contract `ClientOK` (same `F`, `ds`, `len`) and start in the same waiting state with `endR` clear accept the same
    pairs, receive the same bytes (namely `F ds len ins`), and are in the same state after their `done`. -/
theorem d_request2 (x1 x2 : Nat → DInV) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (dPort x1) F ds len w1 d1) (ok2 : ClientOK (dPort x2) F ds len w2 d2)
    (hw : dWaitR (run dPhi dS0 x1 w1).L) (hfresh : dEnd (run dPhi dS0 x1 w1) = false)
    (heq : run dPhi dS0 x1 w1 = run dPhi dS0 x2 w2) :
    (dPort x1).ins w1 (d1 + 1 - w1) = (dPort x2).ins w2 (d2 + 1 - w2) ∧
    (dPort x1).outs w1 (d1 + 1 - w1) = (dPort x2).outs w2 (d2 + 1 - w2) ∧
    (dPort x1).outs w1 (d1 + 1 - w1) = F ds len ((dPort x1).ins w1 (d1 + 1 - w1)) ∧
    run dPhi dS0 x1 (d1 + 1) = run dPhi dS0 x2 (d2 + 1) := by
  obtain ⟨a1, l1, hv1, he1, hi1, ho1, hr1⟩ := d_request x1 w1 d1 F ds len ok1 hw
  obtain ⟨a2, l2, hv2, he2, hi2, ho2, hr2⟩ := d_request x2 w2 d2 F ds len ok2 (heq ▸ hw)
  rw [← heq] at hv2 he2 hi2 hr2
  have ha : a1 = a2 := by
    have hnv : ∀ a, dEnd (absIter (run dPhi dS0 x1 w1) a) = true → dInV (absIter (run dPhi dS0 x1 w1) a) = false :=
      fun a h => by simp [dInV, h]
    rcases Nat.lt_trichotomy a1 a2 with h | h | h
    · exact absurd (hv2 a1 h) (by rw [hnv a1 he1]; simp)
    · exact h
    · exact absurd (hv1 a2 h) (by rw [hnv a2 he2]; simp)
  subst ha
  have hins : (dPort x1).ins w1 (d1 + 1 - w1) = (dPort x2).ins w2 (d2 + 1 - w2) := by rw [hi1, hi2]
  have hwf := canon_wf _ hw hfresh a1 hv1 he1
  have hF1 := ok1.func (hi1 ▸ hwf)
  have hF2 := ok2.func (hi2 ▸ hwf)
  have houts : (dPort x1).outs w1 (d1 + 1 - w1) = (dPort x2).outs w2 (d2 + 1 - w2) := by rw [hF1, hF2, hins]
  refine ⟨hins, houts, hF1, ?_⟩
  rw [ho1, ho2] at houts
  have hlen : l1.length = l2.length := by
    have := congrArg List.length houts; simp at this; omega
  obtain ⟨hl, hb⟩ := List.append_inj houts hlen
  simp only [List.cons.injEq, and_true] at hb
  rw [hr1, hr2, hl, hb]

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_request
#print axioms Sparkle.IP.PQC.Proof.DigestModel.canon_wf
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_request2
