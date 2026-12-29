/-
  IP.PQC.Proof.KeygenRequest — one hash request of keygen under the common client contract `ClientOK`
  (notes/pqc/shared-sponge.md, section 15.9), the analogue of IP/PQC/Proof/ForsRequest.lean.

  The canonical steps start from `settle` (the accept bubble and the lazy scratch / kept commits): `absIter s a`
  (a accepts), `outIter l c` (output bytes `l`), `canonIns s a` (the pairs offered along the accepts, read with the
  memory words the latches hold when consumed: `Lat`, `LatK`). `k_request`: in any run from reset whose port is quiet
  while no request runs, a `ClientOK` window `w .. d` starting in a waiting state with no pending write and `LatK`
  accepts `canonIns s (a' + 1)` where `a'` is the first canonical step whose pair is flagged last, receives `l ++ [b]`,
  and ends (up to `nrm`) in the canonical state. `k_request2`: two such windows from states equal up to `nrm` accept the
  same pairs, receive the same bytes (`F ds len ins`) and end equal up to `nrm`. Keygen keeps `inValid` high after its
  last byte; `afterLast` (no accept after the pair flagged last) is what keeps the accepted list the same.
  The kept read latches: a kept write lands one cycle after an output byte and may hit the kept read address; the
  window invariant carries `LatK` while no output byte has come (`ordered`: none comes before the last pair is
  accepted), which covers every accept.
-/
import IP.PQC.Proof.KeygenEvents
import IP.PQC.Proof.DigestRequest

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestModel (ins_succ outs_succ)

/-- The keygen run from reset on the inputs `x`. -/
abbrev R (x : Nat → KInV) (t : Nat) : KSt := run kP kS0 x t

/-- Keygen's port in the run on `x`. -/
def kPort (x : Nat → KInV) : Port :=
  { inV := fun t => kl_inValidS (R x t), inB := fun t => kl_theByte (R x t), inL := fun t => kl_inLastS (R x t),
    rdy := fun t => (x t).rdy, ov := fun t => (x t).ov, ob := fun t => (x t).ob, dn := fun t => (x t).dn }

/-- In a run whose port gives no `done` while no request runs, every state satisfies `InvK` and `Lat`. -/
theorem run_invK (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) : ∀ t, InvK (R x t)
  | 0 => invK_init
  | t + 1 => invK_step _ _ (run_invK x hq t) (hq t)

theorem run_lat (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) : ∀ t, Lat (R x t)
  | 0 => lat_init
  | t + 1 => lat_step _ _ (run_invK x hq t)

/-! ## Canonical steps -/

def absIter (s : KSt) : Nat → KSt
  | 0 => s
  | a + 1 => kP (settle (absIter s a)) accX

def outIter (l : List (BitVec 8)) (c : KSt) : KSt := l.foldl (fun c b => kP (settle c) (outX b)) c

def canonIns (s : KSt) : Nat → List (BitVec 8 × Bool)
  | 0 => []
  | a + 1 => canonIns s a ++ [kOffer (settle (absIter s a))]

theorem outIter_append (l : List (BitVec 8)) (b : BitVec 8) (c : KSt) :
    outIter (l ++ [b]) c = kP (settle (outIter l c)) (outX b) := by
  simp [outIter, List.foldl_append]

theorem wait_noidle {s : KSt} (h : kWait s) : kr_stR s ≠ 0#6 := w_noidle h.1

theorem wait_nocopy {s : KSt} (h : kWait s) (y : KInV) : kl_copyCur s y = false := by
  have hk : kl_kCOPY s = false := by have := h.2.2.2.1; simp [kl_isHash] at this; exact this.1
  simp [kl_copyCur, hk]

/-- In a waiting state the congruence `k_congr` applies without side conditions. -/
theorem congr_w {s s' : KSt} (hw : kWait s) (h : nrm s = nrm s') (y : KInV) : nrm (kP s y) = nrm (kP s' y) :=
  k_congr s s' y h (fun h0 => absurd h0 (wait_noidle hw)) (fun hc => by rw [wait_nocopy hw y] at hc; exact absurd hc (by decide))

theorem absIter_wait (s : KSt) (h : kWait s) : ∀ a, kWait (absIter s a)
  | 0 => h
  | a + 1 => wait_step _ accX ((wait_settle _).mpr (absIter_wait s h a)) rfl

theorem outIter_wait (l : List (BitVec 8)) : ∀ c : KSt, kWait c → kWait (outIter l c) := by
  induction l with
  | nil => intro c h; exact h
  | cons b l ih =>
    intro c h
    exact ih _ (wait_step _ (outX b) ((wait_settle _).mpr h) rfl)

/-- The canonical states of two states equal up to `nrm` are equal up to `nrm`. -/
theorem absIter_congr {s s' : KSt} (hw : kWait s) (h : nrm s = nrm s') : ∀ a, nrm (absIter s a) = nrm (absIter s' a)
  | 0 => h
  | a + 1 => congr_w ((wait_settle _).mpr (absIter_wait s hw a)) (settle_congr (absIter_congr hw h a)) accX

theorem outIter_congr (l : List (BitVec 8)) : ∀ c c' : KSt, kWait c → nrm c = nrm c' →
    nrm (outIter l c) = nrm (outIter l c') := by
  induction l with
  | nil => intro c c' _ h; exact h
  | cons b l ih =>
    intro c c' hw h
    exact ih _ _ (wait_step _ (outX b) ((wait_settle _).mpr hw) rfl)
      (congr_w ((wait_settle _).mpr hw) (settle_congr h) (outX b))

theorem canonIns_congr {s s' : KSt} (hw : kWait s) (h : nrm s = nrm s') : ∀ a, canonIns s a = canonIns s' a
  | 0 => rfl
  | a + 1 => by
    simp only [canonIns, canonIns_congr hw h a]
    have hc : clrA (settle (absIter s a)) = false := wait_clrA ((wait_settle _).mpr (absIter_wait s hw a))
    have hc' : clrA (settle (absIter s' a)) = false := by
      rw [← clrA_nrm, ← settle_congr (absIter_congr hw h a), clrA_nrm]; exact hc
    rw [kOffer_nrm _ hc, settle_congr (absIter_congr hw h a), ← kOffer_nrm _ hc']

theorem sWen_noov (s : KSt) (x : KInV) (h : x.ov = false) : kn_sWenR s x = false := by
  simp [kn_sWenR, kl_capM1, kl_outV, h]

theorem sWen2_noov (s : KSt) (x : KInV) (h : x.ov = false) : kn_sWen2R s x = false := by
  simp [kn_sWen2R, kl_capM2, kl_outV, h]

/-! ## The window -/

/-- The window invariant (see `k_request`). -/
def WInv (x : Nat → KInV) (w t : Nat) : Prop :=
  ∃ a l, nrm (settle (R x t)) = nrm (settle (outIter l (absIter (R x w) a))) ∧
    (kPort x).ins w (t - w) = canonIns (R x w) a ∧ (kPort x).outs w (t - w) = l ∧
    (∀ j, j + 1 < a → (kOffer (settle (absIter (R x w) j))).2 = false) ∧
    kWait (R x t) ∧
    ((∃ v, w ≤ v ∧ v < t ∧ (kPort x).accLast v = true) ↔
      (∃ a', a = a' + 1 ∧ (kOffer (settle (absIter (R x w) a'))).2 = true)) ∧
    (l ≠ [] → ∃ v, w ≤ v ∧ v < t ∧ (kPort x).accLast v = true) ∧
    (l = [] → kr_sWenR (R x t) = false) ∧
    (l = [] → kr_sWen2R (R x t) = false ∧ LatK (R x t))

set_option maxHeartbeats 4000000 in
theorem winv_step (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (w t : Nat) (hwt : w ≤ t)
    (hdn : (x t).dn = false)
    (hord : (x t).ov = true → ∃ v, w ≤ v ∧ v < t ∧ (kPort x).accLast v = true)
    (haft : ∀ v, w ≤ v → v < t → (kPort x).accLast v = true → ((kPort x).inV t && (kPort x).rdy t) = false)
    (hI : WInv x w t) : WInv x w (t + 1) := by
  obtain ⟨a, l, hr, hins, houts, hfl, hwt', hlast, hlE, hsw, hsk⟩ := hI
  have hrun : R x (t + 1) = kP (R x t) (x t) := rfl
  have hwt1 := wait_step _ (x t) hwt' hdn
  have hins1 := ins_succ (kPort x) w t hwt
  have houts1 := outs_succ (kPort x) w t hwt
  have hsettle_w := (wait_settle (R x t)).mpr hwt'
  by_cases hacc : (kl_inValidS (R x t) && (x t).rdy) = true
  · -- an accepted pair
    have hv : kl_inValidS (R x t) = true := ((Bool.and_eq_true _ _).mp hacc).1
    have hr1 : (x t).rdy = true := ((Bool.and_eq_true _ _).mp hacc).2
    -- no pair flagged last was accepted before (afterLast)
    have hnone : ¬ ∃ v, w ≤ v ∧ v < t ∧ (kPort x).accLast v = true := by
      rintro ⟨v, h1, h2, h3⟩
      have := haft v h1 h2 h3
      simp only [kPort] at this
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
    obtain ⟨hsw2, hK⟩ := hsk rfl
    -- the offered pair is the canonical one
    have hoff : ((kPort x).inB t, (kPort x).inL t) = kOffer (settle (absIter (R x w) a)) := by
      have hlat := run_lat x hq t
      have hinv := run_invK x hq t
      show (kl_theByte (R x t), kl_inLastS (R x t)) = _
      rw [theByte_fresh _ hinv hlat hK hv]
      have e1 : (theByteF (R x t), kl_inLastS (R x t)) = kOffer (settle (R x t)) := by
        simp only [kOffer, settle, hsw0, hsw2]
        rfl
      have hc := wait_clrA hsettle_w
      have hc' : clrA (settle (outIter [] (absIter (R x w) a))) = false := by
        rw [← clrA_nrm, ← hr, clrA_nrm]; exact hc
      rw [e1, kOffer_nrm _ hc, hr, ← kOffer_nrm _ hc']
      rfl
    refine ⟨a + 1, [], ?_, ?_, ?_, ?_, hwt1, ?_, fun h => absurd rfl h, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [hrun, settle_congr (k_acc _ _ hwt' hv hr1 hov hdn)]
      exact settle_congr (congr_w hsettle_w hr accX)
    · rw [hins1, hins]
      show _ ++ (if (kl_inValidS (R x t) && (x t).rdy) = true then [((kPort x).inB t, (kPort x).inL t)] else []) = _
      rw [hacc, if_pos rfl, hoff]; rfl
    · rw [houts1, houts]; simp [kPort, hov]
    · intro j hj
      by_cases hja : j + 1 < a
      · exact hfl j hja
      · have : j + 1 = a := by omega
        cases a with
        | zero => omega
        | succ a'' =>
          have hj' : j = a'' := by omega
          subst hj'
          cases h : (kOffer (settle (absIter (R x w) j))).2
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
        simp only [Port.accLast, kPort] at this ⊢
        rw [hacc, this, hl]; rfl
    · show kn_sWenR (R x t) (x t) = false
      exact sWen_noov _ _ hov
    · show kn_sWen2R (R x t) (x t) = false
      exact sWen2_noov _ _ hov
    · exact latK_step _ _ (run_invK x hq t) hsw2
  · have hacc' : (kl_inValidS (R x t) && (x t).rdy) = false := by simpa using hacc
    by_cases hov : (x t).ov = true
    · -- an output byte
      obtain ⟨v, h1, h2, h3⟩ := hord hov
      obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
      refine ⟨a, l ++ [(x t).ob], ?_, ?_, ?_, hfl, hwt1, ?_, fun _ => ⟨v, h1, by omega, h3⟩, fun h => ?_,
        fun h => ?_⟩
      · rw [hrun, settle_congr (k_out _ _ hwt' hacc' hov hdn), outIter_append]
        exact settle_congr (congr_w hsettle_w hr (outX (x t).ob))
      · rw [hins1, hins]; simp [kPort, hacc']
      · rw [houts1, houts]; simp [kPort, hov]
      · constructor
        · intro _; exact ⟨a', ha, hla⟩
        · intro _; exact ⟨v, h1, by omega, h3⟩
      · simp at h
      · simp at h
    · -- nothing: `settle`
      have hov' : (x t).ov = false := by simpa using hov
      refine ⟨a, l, ?_, ?_, ?_, hfl, hwt1, ?_, fun h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · rw [hrun, settle_congr (k_noev _ _ hwt' hacc' hov' hdn), settle_idem]; exact hr
      · rw [hins1, hins]; simp [kPort, hacc']
      · rw [houts1, houts]; simp [kPort, hov']
      · constructor
        · rintro ⟨u, h1, h2, h3⟩
          by_cases hut : u < t
          · exact hlast.mp ⟨u, h1, hut, h3⟩
          · have : u = t := by omega
            subst this
            simp only [Port.accLast, kPort, Bool.and_eq_true] at h3
            rw [h3.1.1, h3.1.2] at hacc'; exact absurd hacc' (by decide)
        · intro h; obtain ⟨u, h1, h2, h3⟩ := hlast.mpr h; exact ⟨u, h1, by omega, h3⟩
      · obtain ⟨u, h1, h2, h3⟩ := hlE h; exact ⟨u, h1, by omega, h3⟩
      · show kn_sWenR (R x t) (x t) = false
        exact sWen_noov _ _ hov'
      · show kn_sWen2R (R x t) (x t) = false
        exact sWen2_noov _ _ hov'
      · exact latK_step _ _ (run_invK x hq t) (hsk h).1

/-- ONE HASH REQUEST of keygen under the common contract (see the header). -/
theorem k_request (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (w d : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (hok : ClientOK (kPort x) F ds len w d) (hw : kWait (R x w)) (hsw : kr_sWenR (R x w) = false)
    (hsw2 : kr_sWen2R (R x w) = false) (hK : LatK (R x w)) :
    ∃ a' l, (kOffer (settle (absIter (R x w) a'))).2 = true ∧
      (∀ j, j < a' → (kOffer (settle (absIter (R x w) j))).2 = false) ∧
      (kPort x).ins w (d + 1 - w) = canonIns (R x w) (a' + 1) ∧
      (kPort x).outs w (d + 1 - w) = l ++ [(x d).ob] ∧
      nrm (R x (d + 1)) = nrm (kP (settle (outIter l (absIter (R x w) (a' + 1)))) (outDoneX (x d).ob)) := by
  have hI : ∀ k, w + k ≤ d → WInv x w (w + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, [], ?_, ?_, ?_, fun j hj => absurd hj (by omega), hw, ?_, fun h => absurd rfl h, fun _ => hsw,
        fun _ => ⟨hsw2, hK⟩⟩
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
  obtain ⟨a, l, hr, hins, houts, hfl, hwd, hlast, hlE, hsw', -⟩ := (show WInv x w d by
    have := hI (d - w) (by have := hok.le; omega); rwa [show w + (d - w) = d by have := hok.le; omega] at this)
  obtain ⟨v, h1, h2, h3⟩ := hok.ordered d hok.le (Nat.le_refl d) hok.doneByte
  obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
  subst ha
  have hacc : ((kPort x).inV d && (kPort x).rdy d) = false := hok.afterLast v d h1 h2 (Nat.le_refl d) h3
  refine ⟨a', l, hla, fun j hj => hfl j (by omega), ?_, ?_, ?_⟩
  · rw [ins_succ _ w d hok.le, hins]; simp [hacc]
  · have hob : (x d).ov = true := hok.doneByte
    rw [outs_succ _ w d hok.le, houts]; simp [kPort, hob]
  · show nrm (kP (R x d) (x d)) = _
    rw [k_outdone _ _ hwd hacc hok.doneByte hok.done]
    exact congr_w ((wait_settle _).mpr hwd) hr _

/-- The pairs offered along the canonical accepts up to the first one flagged last are well formed. -/
theorem canon_wf (s : KSt) (a' : Nat) (hla : (kOffer (settle (absIter s a'))).2 = true)
    (hfl : ∀ j, j < a' → (kOffer (settle (absIter s j))).2 = false) : Svc.WF (canonIns s (a' + 1)) := by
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
  refine ⟨(canonIns s a').map Prod.fst, (kOffer (settle (absIter s a'))).1, ?_⟩
  show canonIns s a' ++ [kOffer (settle (absIter s a'))] = _
  rw [← hmap _ (hrest a' (Nat.le_refl a'))]
  congr 2
  generalize kOffer (settle (absIter s a')) = p at hla ⊢
  obtain ⟨a, b⟩ := p
  simp only at hla
  subst hla
  rfl

/-- TWO ENVIRONMENTS, ONE HASH REQUEST: two keygen runs whose windows satisfy `ClientOK` (same `F`, `ds`, `len`) and
    start in waiting states with no pending write and `LatK` that are equal up to `nrm` accept the same pairs, receive
    the same bytes (`F ds len ins`), and are equal up to `nrm` after their `done`. -/
theorem k_request2 (x1 x2 : Nat → KInV) (hq1 : ∀ t, kReq (R x1 t) = false → (x1 t).dn = false)
    (hq2 : ∀ t, kReq (R x2 t) = false → (x2 t).dn = false) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (kPort x1) F ds len w1 d1) (ok2 : ClientOK (kPort x2) F ds len w2 d2)
    (hw1 : kWait (R x1 w1)) (hw2 : kWait (R x2 w2)) (hs1 : kr_sWenR (R x1 w1) = false)
    (hs2 : kr_sWenR (R x2 w2) = false) (hs1' : kr_sWen2R (R x1 w1) = false) (hs2' : kr_sWen2R (R x2 w2) = false)
    (hK1 : LatK (R x1 w1)) (hK2 : LatK (R x2 w2)) (heq : nrm (R x1 w1) = nrm (R x2 w2)) :
    (kPort x1).ins w1 (d1 + 1 - w1) = (kPort x2).ins w2 (d2 + 1 - w2) ∧
    (kPort x1).outs w1 (d1 + 1 - w1) = (kPort x2).outs w2 (d2 + 1 - w2) ∧
    (kPort x1).outs w1 (d1 + 1 - w1) = F ds len ((kPort x1).ins w1 (d1 + 1 - w1)) ∧
    nrm (R x1 (d1 + 1)) = nrm (R x2 (d2 + 1)) := by
  obtain ⟨a1, l1, hla1, hfl1, hi1, ho1, hr1⟩ := k_request x1 hq1 w1 d1 F ds len ok1 hw1 hs1 hs1' hK1
  obtain ⟨a2, l2, hla2, hfl2, hi2, ho2, hr2⟩ := k_request x2 hq2 w2 d2 F ds len ok2 hw2 hs2 hs2' hK2
  -- the offered pairs along the canonical accepts are the same
  have hoff : ∀ j, kOffer (settle (absIter (R x1 w1) j)) = kOffer (settle (absIter (R x2 w2) j)) := fun j => by
    have := canonIns_congr hw1 heq (j + 1)
    simp only [canonIns, canonIns_congr hw1 heq j] at this
    exact List.singleton_inj.mp (List.append_cancel_left this)
  have ha : a1 = a2 := by
    rcases Nat.lt_trichotomy a1 a2 with h | h | h
    · have := hfl2 a1 h; rw [← hoff] at this; rw [hla1] at this; exact absurd this (by decide)
    · exact h
    · have := hfl1 a2 h; rw [hoff] at this; rw [hla2] at this; exact absurd this (by decide)
  subst ha
  have hins : (kPort x1).ins w1 (d1 + 1 - w1) = (kPort x2).ins w2 (d2 + 1 - w2) := by
    rw [hi1, hi2, canonIns_congr hw1 heq]
  have hwf := canon_wf _ a1 hla1 hfl1
  have hF1 := ok1.func (hi1 ▸ hwf)
  have hF2 := ok2.func (hi2 ▸ (canonIns_congr hw1 heq (a1 + 1) ▸ hwf))
  have houts : (kPort x1).outs w1 (d1 + 1 - w1) = (kPort x2).outs w2 (d2 + 1 - w2) := by rw [hF1, hF2, hins]
  refine ⟨hins, houts, hF1, ?_⟩
  rw [ho1, ho2] at houts
  have hlen : l1.length = l2.length := by
    have := congrArg List.length houts; simp at this; omega
  obtain ⟨hl, hb⟩ := List.append_inj houts hlen
  simp only [List.cons.injEq, and_true] at hb
  rw [hr1, hr2, hl, hb]
  have hc := outIter_congr l2 _ _ (absIter_wait _ hw1 (a1 + 1)) (absIter_congr hw1 heq (a1 + 1))
  exact congr_w ((wait_settle _).mpr (outIter_wait l2 _ (absIter_wait _ hw1 (a1 + 1)))) (settle_congr hc) _

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_request
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.canon_wf
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_request2
