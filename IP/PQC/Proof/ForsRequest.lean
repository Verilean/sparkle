/-
  IP.PQC.Proof.ForsRequest — one hash request of FORS under the common client contract `ClientOK`
  (notes/pqc/shared-sponge.md, section 15.8), the analogue of IP/PQC/Proof/DigestRequest.lean.

  The canonical steps start from `settle` (the accept bubble and the lazy secBuf commit): `absIter s a` (a accepts),
  `outIter l c` (output bytes `l`), `canonIns s a` (the pairs offered along the accepts, read with the latches as
  `Lat` says they are when consumed). `f_request`: in any run from reset whose port is quiet while no request runs, a
  `ClientOK` window `w .. d` starting in a waiting state with no pending secBuf write accepts `canonIns s (a' + 1)`
  where `a'` is the first canonical step whose pair is flagged last, receives `l ++ [b]`, and ends (up to `nrm`) in the
  canonical state. `f_request2`: two such windows from states equal up to `nrm` accept the same pairs, receive the same
  bytes (`F ds len ins`) and end equal up to `nrm`. FORS keeps `inValid` high after its last byte; `afterLast` (no
  accept after the pair flagged last) is what keeps the accepted list the same.
-/
import IP.PQC.Proof.ForsEvents
import IP.PQC.Proof.DigestRequest

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestModel (ins_succ outs_succ)

/-- The FORS run from reset on the inputs `x`. -/
abbrev R (x : Nat → FInV) (t : Nat) : FSt := run fP fS0 x t

/-- FORS's port in the run on `x`. -/
def fPort (x : Nat → FInV) : Port :=
  { inV := fun t => fl_inValidS (R x t), inB := fun t => fl_theByte (R x t), inL := fun t => fl_inLastS (R x t),
    rdy := fun t => (x t).rdy, ov := fun t => (x t).ov, ob := fun t => (x t).ob, dn := fun t => (x t).dn }

/-- In a run whose port gives no `done` while no request runs, every state satisfies `InvF` and `Lat`. -/
theorem run_invF (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) : ∀ t, InvF (R x t)
  | 0 => invF_init
  | t + 1 => invF_step _ _ (run_invF x hq t) (hq t)

theorem run_lat (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) : ∀ t, Lat (R x t)
  | 0 => lat_init
  | t + 1 => lat_step _ _ (run_invF x hq t)

/-! ## Canonical steps -/

def absIter (s : FSt) : Nat → FSt
  | 0 => s
  | a + 1 => fP (settle (absIter s a)) accX

def outIter (l : List (BitVec 8)) (c : FSt) : FSt := l.foldl (fun c b => fP (settle c) (outX b)) c

def canonIns (s : FSt) : Nat → List (BitVec 8 × Bool)
  | 0 => []
  | a + 1 => canonIns s a ++ [fOffer (settle (absIter s a))]

theorem outIter_append (l : List (BitVec 8)) (b : BitVec 8) (c : FSt) :
    outIter (l ++ [b]) c = fP (settle (outIter l c)) (outX b) := by
  simp [outIter, List.foldl_append]

theorem wait_noidle {s : FSt} (h : fWait s) : fr_stR s ≠ 0#6 := by
  obtain ⟨hW, -⟩ := h
  unfold fIsW at hW
  rcases hW with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem wait_nocopy {s : FSt} (h : fWait s) (y : FInV) : fl_copyCur s y = false := by
  have hk : fl_kCOPY s = false := by have := h.2.2.2.1; simp [fl_isHash] at this; exact this.1
  simp [fl_copyCur, hk]

/-- In a waiting state the congruence `f_congr` applies without side conditions. -/
theorem congr_w {s s' : FSt} (hw : fWait s) (h : nrm s = nrm s') (y : FInV) : nrm (fP s y) = nrm (fP s' y) :=
  f_congr s s' y h (fun h0 => absurd h0 (wait_noidle hw)) (fun hc => by rw [wait_nocopy hw y] at hc; exact absurd hc (by decide))

theorem absIter_wait (s : FSt) (h : fWait s) : ∀ a, fWait (absIter s a)
  | 0 => h
  | a + 1 => wait_step _ accX ((wait_settle _).mpr (absIter_wait s h a)) rfl

theorem outIter_wait (l : List (BitVec 8)) : ∀ c : FSt, fWait c → fWait (outIter l c) := by
  induction l with
  | nil => intro c h; exact h
  | cons b l ih =>
    intro c h
    exact ih _ (wait_step _ (outX b) ((wait_settle _).mpr h) rfl)

/-- The canonical states of two states equal up to `nrm` are equal up to `nrm`. -/
theorem absIter_congr {s s' : FSt} (hw : fWait s) (h : nrm s = nrm s') : ∀ a, nrm (absIter s a) = nrm (absIter s' a)
  | 0 => h
  | a + 1 => congr_w ((wait_settle _).mpr (absIter_wait s hw a)) (settle_congr (absIter_congr hw h a)) accX

theorem outIter_congr (l : List (BitVec 8)) : ∀ c c' : FSt, fWait c → nrm c = nrm c' →
    nrm (outIter l c) = nrm (outIter l c') := by
  induction l with
  | nil => intro c c' _ h; exact h
  | cons b l ih =>
    intro c c' hw h
    exact ih _ _ (wait_step _ (outX b) ((wait_settle _).mpr hw) rfl)
      (congr_w ((wait_settle _).mpr hw) (settle_congr h) (outX b))

theorem canonIns_congr {s s' : FSt} (hw : fWait s) (h : nrm s = nrm s') : ∀ a, canonIns s a = canonIns s' a
  | 0 => rfl
  | a + 1 => by
    simp only [canonIns, canonIns_congr hw h a]
    rw [fOffer_nrm, settle_congr (absIter_congr hw h a), ← fOffer_nrm]

theorem sWen_noov (s : FSt) (x : FInV) (h : x.ov = false) : fn_sWenR s x = false := by
  simp [fn_sWenR, fl_capSec, h]

/-! ## The window -/

/-- The window invariant (see `f_request`). -/
def WInv (x : Nat → FInV) (w t : Nat) : Prop :=
  ∃ a l, nrm (settle (R x t)) = nrm (settle (outIter l (absIter (R x w) a))) ∧
    (fPort x).ins w (t - w) = canonIns (R x w) a ∧ (fPort x).outs w (t - w) = l ∧
    (∀ j, j + 1 < a → (fOffer (settle (absIter (R x w) j))).2 = false) ∧
    fWait (R x t) ∧
    ((∃ v, w ≤ v ∧ v < t ∧ (fPort x).accLast v = true) ↔
      (∃ a', a = a' + 1 ∧ (fOffer (settle (absIter (R x w) a'))).2 = true)) ∧
    (l ≠ [] → ∃ v, w ≤ v ∧ v < t ∧ (fPort x).accLast v = true) ∧
    (l = [] → fr_sWenR (R x t) = false)

set_option maxHeartbeats 4000000 in
theorem winv_step (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) (w t : Nat) (hwt : w ≤ t)
    (hdn : (x t).dn = false)
    (hord : (x t).ov = true → ∃ v, w ≤ v ∧ v < t ∧ (fPort x).accLast v = true)
    (haft : ∀ v, w ≤ v → v < t → (fPort x).accLast v = true → ((fPort x).inV t && (fPort x).rdy t) = false)
    (hI : WInv x w t) : WInv x w (t + 1) := by
  obtain ⟨a, l, hr, hins, houts, hfl, hwt', hlast, hlE, hsw⟩ := hI
  have hrun : R x (t + 1) = fP (R x t) (x t) := rfl
  have hwt1 := wait_step _ (x t) hwt' hdn
  have hins1 := ins_succ (fPort x) w t hwt
  have houts1 := outs_succ (fPort x) w t hwt
  have hsettle_w := (wait_settle (R x t)).mpr hwt'
  by_cases hacc : (fl_inValidS (R x t) && (x t).rdy) = true
  · -- an accepted pair
    have hv : fl_inValidS (R x t) = true := ((Bool.and_eq_true _ _).mp hacc).1
    have hr1 : (x t).rdy = true := ((Bool.and_eq_true _ _).mp hacc).2
    -- no pair flagged last was accepted before (afterLast)
    have hnone : ¬ ∃ v, w ≤ v ∧ v < t ∧ (fPort x).accLast v = true := by
      rintro ⟨v, h1, h2, h3⟩
      have := haft v h1 h2 h3
      simp only [fPort] at this
      rw [hacc] at this; exact absurd this (by decide)
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons b l => exact absurd (hlE (List.cons_ne_nil b l)) hnone
    subst hl
    have hov : (x t).ov = false := by
      cases h : (x t).ov
      · rfl
      · exact absurd (hord h) hnone
    have hsw0 := hsw rfl
    -- the offered pair is the canonical one
    have hoff : ((fPort x).inB t, (fPort x).inL t) = fOffer (settle (absIter (R x w) a)) := by
      have hlat := run_lat x hq t
      have hinv := run_invF x hq t
      show (fl_theByte (R x t), fl_inLastS (R x t)) = _
      rw [theByte_fresh _ hinv hlat hv]
      have e1 : (fl_theByte (fresh (R x t)), fl_inLastS (R x t)) = fOffer (settle (R x t)) := by
        simp only [fOffer, settle, hsw0]
        rfl
      rw [e1, fOffer_nrm, hr, ← fOffer_nrm]
      rfl
    refine ⟨a + 1, [], ?_, ?_, ?_, ?_, hwt1, ?_, fun h => absurd rfl h, fun _ => ?_⟩
    · rw [hrun, settle_congr (f_acc _ _ hwt' hv hr1 hov hdn)]
      exact settle_congr (congr_w hsettle_w hr accX)
    · rw [hins1, hins]
      show _ ++ (if (fl_inValidS (R x t) && (x t).rdy) = true then [((fPort x).inB t, (fPort x).inL t)] else []) = _
      rw [hacc, if_pos rfl, hoff]; rfl
    · rw [houts1, houts]; simp [fPort, hov]
    · intro j hj
      by_cases hja : j + 1 < a
      · exact hfl j hja
      · have : j + 1 = a := by omega
        cases a with
        | zero => omega
        | succ a'' =>
          have hj' : j = a'' := by omega
          subst hj'
          cases h : (fOffer (settle (absIter (R x w) j))).2
          · rfl
          · exact absurd (hlast.mpr ⟨j, rfl, h⟩) hnone
    · constructor
      · rintro ⟨v, h1, h2, h3⟩
        by_cases hvt : v < t
        · exact absurd ⟨v, h1, hvt, h3⟩ hnone
        · have : v = t := by omega
          subst this
          refine ⟨a, rfl, ?_⟩
          have := congrArg Prod.snd hoff
          simp only at this
          rw [← this]
          simp only [Port.accLast, Bool.and_eq_true] at h3
          exact h3.2
      · rintro ⟨a', ha, hl⟩
        have ha' : a' = a := by omega
        subst ha'
        refine ⟨t, hwt, by omega, ?_⟩
        have := congrArg Prod.snd hoff
        simp only at this
        simp only [Port.accLast, fPort] at this ⊢
        rw [hacc, this, hl]; rfl
    · show fn_sWenR (R x t) (x t) = false
      exact sWen_noov _ _ hov
  · have hacc' : (fl_inValidS (R x t) && (x t).rdy) = false := by simpa using hacc
    by_cases hov : (x t).ov = true
    · -- an output byte
      obtain ⟨v, h1, h2, h3⟩ := hord hov
      obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
      refine ⟨a, l ++ [(x t).ob], ?_, ?_, ?_, hfl, hwt1, ?_, fun _ => ⟨v, h1, by omega, h3⟩, fun h => ?_⟩
      · rw [hrun, settle_congr (f_out _ _ hwt' hacc' hov hdn), outIter_append]
        exact settle_congr (congr_w hsettle_w hr (outX (x t).ob))
      · rw [hins1, hins]; simp [fPort, hacc']
      · rw [houts1, houts]; simp [fPort, hov]
      · constructor
        · intro _; exact ⟨a', ha, hla⟩
        · intro _; exact ⟨v, h1, by omega, h3⟩
      · simp at h
    · -- nothing: `settle`
      have hov' : (x t).ov = false := by simpa using hov
      refine ⟨a, l, ?_, ?_, ?_, hfl, hwt1, ?_, fun h => ?_, fun h => ?_⟩
      · rw [hrun, settle_congr (f_noev _ _ hwt' hacc' hov' hdn), settle_idem]; exact hr
      · rw [hins1, hins]; simp [fPort, hacc']
      · rw [houts1, houts]; simp [fPort, hov']
      · constructor
        · rintro ⟨u, h1, h2, h3⟩
          by_cases hut : u < t
          · exact hlast.mp ⟨u, h1, hut, h3⟩
          · have : u = t := by omega
            subst this
            simp only [Port.accLast, fPort, Bool.and_eq_true] at h3
            rw [h3.1.1, h3.1.2] at hacc'; exact absurd hacc' (by decide)
        · intro h; obtain ⟨u, h1, h2, h3⟩ := hlast.mpr h; exact ⟨u, h1, by omega, h3⟩
      · obtain ⟨u, h1, h2, h3⟩ := hlE h; exact ⟨u, h1, by omega, h3⟩
      · show fn_sWenR (R x t) (x t) = false
        exact sWen_noov _ _ hov'

/-- ONE HASH REQUEST of FORS under the common contract (see the header). -/
theorem f_request (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) (w d : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (hok : ClientOK (fPort x) F ds len w d) (hw : fWait (R x w)) (hsw : fr_sWenR (R x w) = false) :
    ∃ a' l, (fOffer (settle (absIter (R x w) a'))).2 = true ∧
      (∀ j, j < a' → (fOffer (settle (absIter (R x w) j))).2 = false) ∧
      (fPort x).ins w (d + 1 - w) = canonIns (R x w) (a' + 1) ∧
      (fPort x).outs w (d + 1 - w) = l ++ [(x d).ob] ∧
      nrm (R x (d + 1)) = nrm (fP (settle (outIter l (absIter (R x w) (a' + 1)))) (outDoneX (x d).ob)) := by
  have hI : ∀ k, w + k ≤ d → WInv x w (w + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, [], ?_, ?_, ?_, fun j hj => absurd hj (by omega), hw, ?_, fun h => absurd rfl h, fun _ => hsw⟩
      · rfl
      · simp [Port.ins, acc, canonIns]
      · simp [Port.outs, acc]
      · constructor
        · rintro ⟨v, h1, h2, _⟩; omega
        · rintro ⟨a', ha, _⟩; omega
    | succ k ih =>
      intro hk
      have := winv_step x hq w (w + k) (by omega) (hok.first (w + k) (by omega) (by omega))
        (fun hov => hok.ordered (w + k) (by omega) (by omega) hov)
        (fun v h1 h2 h3 => hok.afterLast v (w + k) h1 h2 (by omega) h3) (ih (by omega))
      rwa [Nat.add_succ]
  obtain ⟨a, l, hr, hins, houts, hfl, hwd, hlast, hlE, hsw'⟩ := (show WInv x w d by
    have := hI (d - w) (by have := hok.le; omega); rwa [show w + (d - w) = d by have := hok.le; omega] at this)
  obtain ⟨v, h1, h2, h3⟩ := hok.ordered d hok.le (Nat.le_refl d) hok.doneByte
  obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
  subst ha
  have hacc : ((fPort x).inV d && (fPort x).rdy d) = false := hok.afterLast v d h1 h2 (Nat.le_refl d) h3
  refine ⟨a', l, hla, fun j hj => hfl j (by omega), ?_, ?_, ?_⟩
  · rw [ins_succ _ w d hok.le, hins]; simp [hacc]
  · have hob : (x d).ov = true := hok.doneByte
    rw [outs_succ _ w d hok.le, houts]; simp [fPort, hob]
  · show nrm (fP (R x d) (x d)) = _
    rw [f_outdone _ _ hwd hacc hok.doneByte hok.done]
    exact congr_w ((wait_settle _).mpr hwd) hr _

/-- The pairs offered along the canonical accepts up to the first one flagged last are well formed. -/
theorem canon_wf (s : FSt) (a' : Nat) (hla : (fOffer (settle (absIter s a'))).2 = true)
    (hfl : ∀ j, j < a' → (fOffer (settle (absIter s j))).2 = false) : Svc.WF (canonIns s (a' + 1)) := by
  have hrest : ∀ k, k ≤ a' → ∀ p ∈ canonIns s k, p.2 = false := by
    intro k
    induction k with
    | zero => intro _ p hp; simp [canonIns] at hp
    | succ k ih =>
      intro hk p hp
      simp only [canonIns, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih (by omega) p hp
      · exact hfl k (by omega)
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
  refine ⟨(canonIns s a').map Prod.fst, (fOffer (settle (absIter s a'))).1, ?_⟩
  show canonIns s a' ++ [fOffer (settle (absIter s a'))] = _
  rw [← hmap _ (hrest a' (Nat.le_refl a'))]
  congr 2
  generalize fOffer (settle (absIter s a')) = p at hla ⊢
  obtain ⟨a, b⟩ := p
  simp only at hla
  subst hla
  rfl

/-- TWO ENVIRONMENTS, ONE HASH REQUEST: two FORS runs whose windows satisfy `ClientOK` (same `F`, `ds`, `len`) and
    start in waiting states with no pending secBuf write that are equal up to `nrm` accept the same pairs, receive the
    same bytes (`F ds len ins`), and are equal up to `nrm` after their `done`. -/
theorem f_request2 (x1 x2 : Nat → FInV) (hq1 : ∀ t, fReq (R x1 t) = false → (x1 t).dn = false)
    (hq2 : ∀ t, fReq (R x2 t) = false → (x2 t).dn = false) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (fPort x1) F ds len w1 d1) (ok2 : ClientOK (fPort x2) F ds len w2 d2)
    (hw1 : fWait (R x1 w1)) (hw2 : fWait (R x2 w2)) (hs1 : fr_sWenR (R x1 w1) = false)
    (hs2 : fr_sWenR (R x2 w2) = false) (heq : nrm (R x1 w1) = nrm (R x2 w2)) :
    (fPort x1).ins w1 (d1 + 1 - w1) = (fPort x2).ins w2 (d2 + 1 - w2) ∧
    (fPort x1).outs w1 (d1 + 1 - w1) = (fPort x2).outs w2 (d2 + 1 - w2) ∧
    (fPort x1).outs w1 (d1 + 1 - w1) = F ds len ((fPort x1).ins w1 (d1 + 1 - w1)) ∧
    nrm (R x1 (d1 + 1)) = nrm (R x2 (d2 + 1)) := by
  obtain ⟨a1, l1, hla1, hfl1, hi1, ho1, hr1⟩ := f_request x1 hq1 w1 d1 F ds len ok1 hw1 hs1
  obtain ⟨a2, l2, hla2, hfl2, hi2, ho2, hr2⟩ := f_request x2 hq2 w2 d2 F ds len ok2 hw2 hs2
  -- the offered pairs along the canonical accepts are the same
  have hoff : ∀ j, fOffer (settle (absIter (R x1 w1) j)) = fOffer (settle (absIter (R x2 w2) j)) := fun j => by
    rw [fOffer_nrm, settle_congr (absIter_congr hw1 heq j), ← fOffer_nrm]
  have ha : a1 = a2 := by
    rcases Nat.lt_trichotomy a1 a2 with h | h | h
    · have := hfl2 a1 h; rw [← hoff] at this; rw [hla1] at this; exact absurd this (by decide)
    · exact h
    · have := hfl1 a2 h; rw [hoff] at this; rw [hla2] at this; exact absurd this (by decide)
  subst ha
  have hins : (fPort x1).ins w1 (d1 + 1 - w1) = (fPort x2).ins w2 (d2 + 1 - w2) := by
    rw [hi1, hi2, canonIns_congr hw1 heq]
  have hwf := canon_wf _ a1 hla1 hfl1
  have hF1 := ok1.func (hi1 ▸ hwf)
  have hF2 := ok2.func (hi2 ▸ (canonIns_congr hw1 heq (a1 + 1) ▸ hwf))
  have houts : (fPort x1).outs w1 (d1 + 1 - w1) = (fPort x2).outs w2 (d2 + 1 - w2) := by rw [hF1, hF2, hins]
  refine ⟨hins, houts, hF1, ?_⟩
  rw [ho1, ho2] at houts
  have hlen : l1.length = l2.length := by
    have := congrArg List.length houts; simp at this; omega
  obtain ⟨hl, hb⟩ := List.append_inj houts hlen
  simp only [List.cons.injEq, and_true] at hb
  rw [hr1, hr2, hl, hb]
  have hc := outIter_congr l2 _ _ (absIter_wait _ hw1 (a1 + 1)) (absIter_congr hw1 heq (a1 + 1))
  exact congr_w ((wait_settle _).mpr (outIter_wait l2 _ (absIter_wait _ hw1 (a1 + 1)))) (settle_congr hc) _

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_request
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.canon_wf
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_request2
