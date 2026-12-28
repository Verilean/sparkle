/-
  IP.PQC.Proof.ReqWindow — ONE REQUEST WINDOW of a sponge client, for any engine, as an abstract theorem
  (notes/pqc/shared-sponge.md, section 15.10).

  The request lemmas of FORS (ForsRequest.lean) and keygen (KeygenRequest.lean) are the same argument over different
  state machines. Here the argument is written once, over an abstract engine (`Engine`: a step `P`, a normal form
  `nrm` (what the relation keeps), a `settle` map (pending lazy writes committed, the accept bubble set; the identity
  for an engine without them), a waiting predicate `Wait`, the port's `inValid` and offered pair, a canonical offered
  pair `cOffer` and canonical port inputs), with the event lemmas of the engine as hypotheses (`EngineOK`). The
  window runs along ANY trace `S` of the engine (`S (t + 1) = P (S t) (X t)`), not only a run from reset: the HT
  layer's sub-units are driven by the layer, and their traces are pieces of the layer's run.

  `Inv` is an invariant the caller provides at every cycle of the window (e.g. the unit's control invariant); `Aux` is
  carried only while no output byte has come (for keygen-like units: no pending write and the read latches restored;
  `True` for register-only units). `w_request`: a `ClientOK` window `w .. d` starting in a waiting state with `Aux`
  accepts `canonIns (S w) (a' + 1)` (`a'` the first canonical accept whose pair is flagged last), receives `l ++ [b]`
  and ends (up to `nrm`) in the canonical state. `w_request2`: two such windows (same `F`, `ds`, `len`) from states
  equal up to `nrm` accept the same pairs, receive the same bytes (`F ds len ins`) and end equal up to `nrm`.
-/
import IP.PQC.Proof.DigestRequest

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ReqWindow

open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestModel (ins_succ outs_succ)

/-- An engine: a client state machine seen from its sponge port. -/
structure Engine (σ ι : Type) where
  P : σ → ι → σ
  nrm : σ → σ
  settle : σ → σ
  Wait : σ → Prop
  Inv : σ → Prop
  Aux : σ → Prop
  inV : σ → Bool
  offer : σ → BitVec 8 × Bool
  cOffer : σ → BitVec 8 × Bool
  rdy : ι → Bool
  ov : ι → Bool
  ob : ι → BitVec 8
  dn : ι → Bool
  accX : ι
  outX : BitVec 8 → ι
  outDoneX : BitVec 8 → ι

variable {σ ι : Type}

/-- The engine facts the window argument uses (each engine proves them from its transcription). -/
structure EngineOK (E : Engine σ ι) : Prop where
  wait_step : ∀ s x, E.Wait s → E.dn x = false → E.Wait (E.P s x)
  wait_settle : ∀ s, E.Wait s → E.Wait (E.settle s)
  settle_congr : ∀ s s', E.nrm s = E.nrm s' → E.nrm (E.settle s) = E.nrm (E.settle s')
  settle_idem : ∀ s, E.nrm (E.settle (E.settle s)) = E.nrm (E.settle s)
  congr : ∀ s s' y, E.Wait s → E.nrm s = E.nrm s' → E.nrm (E.P s y) = E.nrm (E.P s' y)
  noev : ∀ s x, E.Wait s → (E.inV s && E.rdy x) = false → E.ov x = false → E.dn x = false →
    E.nrm (E.P s x) = E.nrm (E.settle s)
  acc : ∀ s x, E.Wait s → E.inV s = true → E.rdy x = true → E.ov x = false → E.dn x = false →
    E.nrm (E.P s x) = E.nrm (E.P (E.settle s) E.accX)
  out : ∀ s x, E.Wait s → (E.inV s && E.rdy x) = false → E.ov x = true → E.dn x = false →
    E.nrm (E.P s x) = E.nrm (E.P (E.settle s) (E.outX (E.ob x)))
  outdone : ∀ s x, E.Wait s → (E.inV s && E.rdy x) = false → E.ov x = true → E.dn x = true →
    E.nrm (E.P s x) = E.nrm (E.P (E.settle s) (E.outDoneX (E.ob x)))
  accX_dn : E.dn E.accX = false
  outX_dn : ∀ b, E.dn (E.outX b) = false
  /-- At an accept the offered pair is the canonical one of the settled state. -/
  off_port : ∀ s, E.Inv s → E.Wait s → E.Aux s → E.inV s = true → E.offer s = E.cOffer (E.settle s)
  /-- The canonical pair of a waiting state reads only what `nrm` keeps. -/
  cOffer_nrm : ∀ s s', E.Wait s → E.nrm s = E.nrm s' → E.cOffer s = E.cOffer s'
  /-- `Aux` is kept by every cycle of the window without an output byte. -/
  aux_step : ∀ s x, E.Inv s → E.Wait s → E.Aux s → E.ov x = false → E.dn x = false → E.Aux (E.P s x)

/-- The port of a trace `S` driven by inputs `X`. -/
def Engine.port (E : Engine σ ι) (S : Nat → σ) (X : Nat → ι) : Port :=
  { inV := fun t => E.inV (S t), inB := fun t => (E.offer (S t)).1, inL := fun t => (E.offer (S t)).2,
    rdy := fun t => E.rdy (X t), ov := fun t => E.ov (X t), ob := fun t => E.ob (X t), dn := fun t => E.dn (X t) }

def Engine.absIter (E : Engine σ ι) (s : σ) : Nat → σ
  | 0 => s
  | a + 1 => E.P (E.settle (E.absIter s a)) E.accX

def Engine.outIter (E : Engine σ ι) (l : List (BitVec 8)) (c : σ) : σ :=
  l.foldl (fun c b => E.P (E.settle c) (E.outX b)) c

def Engine.canonIns (E : Engine σ ι) (s : σ) : Nat → List (BitVec 8 × Bool)
  | 0 => []
  | a + 1 => E.canonIns s a ++ [E.cOffer (E.settle (E.absIter s a))]

section
variable (E : Engine σ ι) (hE : EngineOK E)
include hE

theorem outIter_append (l : List (BitVec 8)) (b : BitVec 8) (c : σ) :
    E.outIter (l ++ [b]) c = E.P (E.settle (E.outIter l c)) (E.outX b) := by
  simp [Engine.outIter, List.foldl_append]

theorem absIter_wait (s : σ) (h : E.Wait s) : ∀ a, E.Wait (E.absIter s a)
  | 0 => h
  | a + 1 => hE.wait_step _ E.accX (hE.wait_settle _ (absIter_wait s h a)) hE.accX_dn

theorem outIter_wait (l : List (BitVec 8)) : ∀ c : σ, E.Wait c → E.Wait (E.outIter l c) := by
  induction l with
  | nil => intro c h; exact h
  | cons b l ih =>
    intro c h
    exact ih _ (hE.wait_step _ (E.outX b) (hE.wait_settle _ h) (hE.outX_dn b))

theorem absIter_congr {s s' : σ} (hw : E.Wait s) (h : E.nrm s = E.nrm s') :
    ∀ a, E.nrm (E.absIter s a) = E.nrm (E.absIter s' a)
  | 0 => h
  | a + 1 => hE.congr _ _ _ (hE.wait_settle _ (absIter_wait E hE s hw a))
      (hE.settle_congr _ _ (absIter_congr hw h a))

theorem outIter_congr (l : List (BitVec 8)) : ∀ c c' : σ, E.Wait c → E.nrm c = E.nrm c' →
    E.nrm (E.outIter l c) = E.nrm (E.outIter l c') := by
  induction l with
  | nil => intro c c' _ h; exact h
  | cons b l ih =>
    intro c c' hw h
    exact ih _ _ (hE.wait_step _ (E.outX b) (hE.wait_settle _ hw) (hE.outX_dn b))
      (hE.congr _ _ _ (hE.wait_settle _ hw) (hE.settle_congr _ _ h))

theorem canonIns_congr {s s' : σ} (hw : E.Wait s) (h : E.nrm s = E.nrm s') :
    ∀ a, E.canonIns s a = E.canonIns s' a
  | 0 => rfl
  | a + 1 => by
    simp only [Engine.canonIns, canonIns_congr hw h a]
    rw [hE.cOffer_nrm _ _ (hE.wait_settle _ (absIter_wait E hE s hw a))
      (hE.settle_congr _ _ (absIter_congr E hE hw h a))]

/-- The window invariant (see `w_request`). -/
def WInv (S : Nat → σ) (X : Nat → ι) (w t : Nat) : Prop :=
  ∃ a l, E.nrm (E.settle (S t)) = E.nrm (E.settle (E.outIter l (E.absIter (S w) a))) ∧
    (E.port S X).ins w (t - w) = E.canonIns (S w) a ∧ (E.port S X).outs w (t - w) = l ∧
    (∀ j, j + 1 < a → (E.cOffer (E.settle (E.absIter (S w) j))).2 = false) ∧
    E.Wait (S t) ∧
    ((∃ v, w ≤ v ∧ v < t ∧ (E.port S X).accLast v = true) ↔
      (∃ a', a = a' + 1 ∧ (E.cOffer (E.settle (E.absIter (S w) a'))).2 = true)) ∧
    (l ≠ [] → ∃ v, w ≤ v ∧ v < t ∧ (E.port S X).accLast v = true) ∧
    (l = [] → E.Aux (S t))

theorem winv_step (S : Nat → σ) (X : Nat → ι) (hS : ∀ t, S (t + 1) = E.P (S t) (X t)) (w t : Nat)
    (hwt : w ≤ t) (hinv : E.Inv (S t)) (hdn : E.dn (X t) = false)
    (hord : E.ov (X t) = true → ∃ v, w ≤ v ∧ v < t ∧ (E.port S X).accLast v = true)
    (haft : ∀ v, w ≤ v → v < t → (E.port S X).accLast v = true →
      ((E.port S X).inV t && (E.port S X).rdy t) = false)
    (hI : WInv E S X w t) : WInv E S X w (t + 1) := by
  obtain ⟨a, l, hr, hins, houts, hfl, hwt', hlast, hlE, haux⟩ := hI
  have hrun := hS t
  have hwt1 : E.Wait (S (t + 1)) := by rw [hrun]; exact hE.wait_step _ (X t) hwt' hdn
  have hins1 := ins_succ (E.port S X) w t hwt
  have houts1 := outs_succ (E.port S X) w t hwt
  have hsw := hE.wait_settle _ hwt'
  by_cases hacc : (E.inV (S t) && E.rdy (X t)) = true
  · have hv : E.inV (S t) = true := ((Bool.and_eq_true _ _).mp hacc).1
    have hr1 : E.rdy (X t) = true := ((Bool.and_eq_true _ _).mp hacc).2
    have hnone : ¬ ∃ v, w ≤ v ∧ v < t ∧ (E.port S X).accLast v = true := by
      rintro ⟨v, h1, h2, h3⟩
      have := haft v h1 h2 h3
      simp only [Engine.port] at this
      rw [hacc] at this; exact absurd this (by decide)
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons b l => exact absurd (hlE (List.cons_ne_nil b l)) hnone
    subst hl
    have hov : E.ov (X t) = false := by
      cases h : E.ov (X t)
      · rfl
      · exact absurd (hord h) hnone
    have hA := haux rfl
    have hoff : ((E.port S X).inB t, (E.port S X).inL t) = E.cOffer (E.settle (E.absIter (S w) a)) := by
      show ((E.offer (S t)).1, (E.offer (S t)).2) = _
      rw [hE.off_port _ hinv hwt' hA hv]
      exact hE.cOffer_nrm _ _ hsw hr
    refine ⟨a + 1, [], ?_, ?_, ?_, ?_, hwt1, ?_, fun h => absurd rfl h, fun _ => ?_⟩
    · rw [hrun, hE.settle_congr _ _ (hE.acc _ _ hwt' hv hr1 hov hdn)]
      exact hE.settle_congr _ _ (hE.congr _ _ E.accX hsw hr)
    · rw [hins1, hins]
      show _ ++ (if (E.inV (S t) && E.rdy (X t)) = true then [((E.port S X).inB t, (E.port S X).inL t)] else []) = _
      rw [hacc, if_pos rfl, hoff]; rfl
    · rw [houts1, houts]; simp [Engine.port, hov]
    · intro j hj
      by_cases hja : j + 1 < a
      · exact hfl j hja
      · have : j + 1 = a := by omega
        cases a with
        | zero => omega
        | succ a'' =>
          have hj' : j = a'' := by omega
          subst hj'
          cases h : (E.cOffer (E.settle (E.absIter (S w) j))).2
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
        simp only [Port.accLast, Engine.port] at this ⊢
        rw [hacc, this, hl]; rfl
    · rw [hrun]; exact hE.aux_step _ _ hinv hwt' hA hov hdn
  · have hacc' : (E.inV (S t) && E.rdy (X t)) = false := by simpa using hacc
    by_cases hov : E.ov (X t) = true
    · obtain ⟨v, h1, h2, h3⟩ := hord hov
      obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
      refine ⟨a, l ++ [E.ob (X t)], ?_, ?_, ?_, hfl, hwt1, ?_, fun _ => ⟨v, h1, by omega, h3⟩, fun h => ?_⟩
      · rw [hrun, hE.settle_congr _ _ (hE.out _ _ hwt' hacc' hov hdn), outIter_append E hE]
        exact hE.settle_congr _ _ (hE.congr _ _ (E.outX (E.ob (X t))) hsw hr)
      · rw [hins1, hins]; simp [Engine.port, hacc']
      · rw [houts1, houts]; simp [Engine.port, hov]
      · constructor
        · intro _; exact ⟨a', ha, hla⟩
        · intro _; exact ⟨v, h1, by omega, h3⟩
      · simp at h
    · have hov' : E.ov (X t) = false := by simpa using hov
      refine ⟨a, l, ?_, ?_, ?_, hfl, hwt1, ?_, fun h => ?_, fun h => ?_⟩
      · rw [hrun, hE.settle_congr _ _ (hE.noev _ _ hwt' hacc' hov' hdn), hE.settle_idem]; exact hr
      · rw [hins1, hins]; simp [Engine.port, hacc']
      · rw [houts1, houts]; simp [Engine.port, hov']
      · constructor
        · rintro ⟨u, h1, h2, h3⟩
          by_cases hut : u < t
          · exact hlast.mp ⟨u, h1, hut, h3⟩
          · have : u = t := by omega
            subst this
            simp only [Port.accLast, Engine.port, Bool.and_eq_true] at h3
            rw [h3.1.1, h3.1.2] at hacc'; exact absurd hacc' (by decide)
        · intro h; obtain ⟨u, h1, h2, h3⟩ := hlast.mpr h; exact ⟨u, h1, by omega, h3⟩
      · obtain ⟨u, h1, h2, h3⟩ := hlE h; exact ⟨u, h1, by omega, h3⟩
      · rw [hrun]; exact hE.aux_step _ _ hinv hwt' (haux h) hov' hdn

/-- ONE REQUEST of the engine under the common contract, along any trace (see the header). -/
theorem w_request (S : Nat → σ) (X : Nat → ι) (hS : ∀ t, S (t + 1) = E.P (S t) (X t)) (w d : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (hok : ClientOK (E.port S X) F ds len w d) (hinv : ∀ t, w ≤ t → t ≤ d → E.Inv (S t))
    (hw : E.Wait (S w)) (hA : E.Aux (S w)) :
    ∃ a' l, (E.cOffer (E.settle (E.absIter (S w) a'))).2 = true ∧
      (∀ j, j < a' → (E.cOffer (E.settle (E.absIter (S w) j))).2 = false) ∧
      (E.port S X).ins w (d + 1 - w) = E.canonIns (S w) (a' + 1) ∧
      (E.port S X).outs w (d + 1 - w) = l ++ [E.ob (X d)] ∧
      E.nrm (S (d + 1)) = E.nrm (E.P (E.settle (E.outIter l (E.absIter (S w) (a' + 1))))
        (E.outDoneX (E.ob (X d)))) := by
  have hI : ∀ k, w + k ≤ d → WInv E S X w (w + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, [], ?_, ?_, ?_, fun j hj => absurd hj (by omega), hw, ?_, fun h => absurd rfl h, fun _ => hA⟩
      · rfl
      · simp [Port.ins, acc, Engine.canonIns]
      · simp [Port.outs, acc]
      · constructor
        · rintro ⟨v, h1, h2, _⟩; omega
        · rintro ⟨a', ha, _⟩; omega
    | succ k ih =>
      intro hk
      have := winv_step E hE S X hS w (w + k) (by omega) (hinv (w + k) (by omega) (by omega))
        (hok.first (w + k) (by omega) (by omega))
        (fun hov => hok.ordered (w + k) (by omega) (by omega) hov)
        (fun v h1 h2 h3 => hok.afterLast v (w + k) h1 h2 (by omega) h3) (ih (by omega))
      rwa [Nat.add_succ]
  obtain ⟨a, l, hr, hins, houts, hfl, hwd, hlast, hlE, -⟩ := (show WInv E S X w d by
    have := hI (d - w) (by have := hok.le; omega); rwa [show w + (d - w) = d by have := hok.le; omega] at this)
  obtain ⟨v, h1, h2, h3⟩ := hok.ordered d hok.le (Nat.le_refl d) hok.doneByte
  obtain ⟨a', ha, hla⟩ := hlast.mp ⟨v, h1, h2, h3⟩
  subst ha
  have hacc : ((E.port S X).inV d && (E.port S X).rdy d) = false := hok.afterLast v d h1 h2 (Nat.le_refl d) h3
  refine ⟨a', l, hla, fun j hj => hfl j (by omega), ?_, ?_, ?_⟩
  · rw [ins_succ _ w d hok.le, hins]; simp [hacc]
  · have hob : E.ov (X d) = true := hok.doneByte
    rw [outs_succ _ w d hok.le, houts]; simp [Engine.port, hob]
  · rw [hS d, hE.outdone _ _ hwd hacc hok.doneByte hok.done]
    exact hE.congr _ _ _ (hE.wait_settle _ hwd) hr

omit hE in
/-- The pairs offered along the canonical accepts up to the first one flagged last are well formed. -/
theorem canon_wf (s : σ) (a' : Nat) (hla : (E.cOffer (E.settle (E.absIter s a'))).2 = true)
    (hfl : ∀ j, j < a' → (E.cOffer (E.settle (E.absIter s j))).2 = false) : Svc.WF (E.canonIns s (a' + 1)) := by
  have hrest : ∀ k, k ≤ a' → ∀ p ∈ E.canonIns s k, p.2 = false := by
    intro k
    induction k with
    | zero => intro _ p hp; simp [Engine.canonIns] at hp
    | succ k ih =>
      intro hk p hp
      simp only [Engine.canonIns, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih (by omega) p hp
      · exact hfl k (by omega)
  have hmap : ∀ (l : List (BitVec 8 × Bool)), (∀ p ∈ l, p.2 = false) →
      l = (l.map Prod.fst).map (fun x => (x, false)) := by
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
  refine ⟨(E.canonIns s a').map Prod.fst, (E.cOffer (E.settle (E.absIter s a'))).1, ?_⟩
  show E.canonIns s a' ++ [E.cOffer (E.settle (E.absIter s a'))] = _
  rw [← hmap _ (hrest a' (Nat.le_refl a'))]
  congr 2
  generalize E.cOffer (E.settle (E.absIter s a')) = p at hla ⊢
  obtain ⟨a, b⟩ := p
  simp only at hla
  subst hla
  rfl

/-- TWO ENVIRONMENTS, ONE REQUEST: two traces of the engine whose windows satisfy `ClientOK` (same `F`, `ds`, `len`)
    and start in waiting states with `Aux`, equal up to `nrm`, accept the same pairs, receive the same bytes
    (`F ds len ins`), and are equal up to `nrm` after their `done`. -/
theorem w_request2 (S1 S2 : Nat → σ) (X1 X2 : Nat → ι) (hS1 : ∀ t, S1 (t + 1) = E.P (S1 t) (X1 t))
    (hS2 : ∀ t, S2 (t + 1) = E.P (S2 t) (X2 t)) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (E.port S1 X1) F ds len w1 d1) (ok2 : ClientOK (E.port S2 X2) F ds len w2 d2)
    (hi1 : ∀ t, w1 ≤ t → t ≤ d1 → E.Inv (S1 t)) (hi2 : ∀ t, w2 ≤ t → t ≤ d2 → E.Inv (S2 t))
    (hw1 : E.Wait (S1 w1)) (hw2 : E.Wait (S2 w2)) (hA1 : E.Aux (S1 w1)) (hA2 : E.Aux (S2 w2))
    (heq : E.nrm (S1 w1) = E.nrm (S2 w2)) :
    (E.port S1 X1).ins w1 (d1 + 1 - w1) = (E.port S2 X2).ins w2 (d2 + 1 - w2) ∧
    (E.port S1 X1).outs w1 (d1 + 1 - w1) = (E.port S2 X2).outs w2 (d2 + 1 - w2) ∧
    (E.port S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((E.port S1 X1).ins w1 (d1 + 1 - w1)) ∧
    E.nrm (S1 (d1 + 1)) = E.nrm (S2 (d2 + 1)) := by
  obtain ⟨a1, l1, hla1, hfl1, hi1', ho1, hr1⟩ := w_request E hE S1 X1 hS1 w1 d1 F ds len ok1 hi1 hw1 hA1
  obtain ⟨a2, l2, hla2, hfl2, hi2', ho2, hr2⟩ := w_request E hE S2 X2 hS2 w2 d2 F ds len ok2 hi2 hw2 hA2
  have hoff : ∀ j, E.cOffer (E.settle (E.absIter (S1 w1) j)) = E.cOffer (E.settle (E.absIter (S2 w2) j)) :=
    fun j => by
      have := canonIns_congr E hE hw1 heq (j + 1)
      simp only [Engine.canonIns, canonIns_congr E hE hw1 heq j] at this
      exact List.singleton_inj.mp (List.append_cancel_left this)
  have ha : a1 = a2 := by
    rcases Nat.lt_trichotomy a1 a2 with h | h | h
    · have := hfl2 a1 h; rw [← hoff] at this; rw [hla1] at this; exact absurd this (by decide)
    · exact h
    · have := hfl1 a2 h; rw [hoff] at this; rw [hla2] at this; exact absurd this (by decide)
  subst ha
  have hins : (E.port S1 X1).ins w1 (d1 + 1 - w1) = (E.port S2 X2).ins w2 (d2 + 1 - w2) := by
    rw [hi1', hi2', canonIns_congr E hE hw1 heq]
  have hwf := canon_wf E _ a1 hla1 hfl1
  have hF1 := ok1.func (hi1' ▸ hwf)
  have hF2 := ok2.func (hi2' ▸ (canonIns_congr E hE hw1 heq (a1 + 1) ▸ hwf))
  have houts : (E.port S1 X1).outs w1 (d1 + 1 - w1) = (E.port S2 X2).outs w2 (d2 + 1 - w2) := by
    rw [hF1, hF2, hins]
  refine ⟨hins, houts, hF1, ?_⟩
  rw [ho1, ho2] at houts
  have hlen : l1.length = l2.length := by
    have := congrArg List.length houts; simp at this; omega
  obtain ⟨hl, hb⟩ := List.append_inj houts hlen
  simp only [List.cons.injEq, and_true] at hb
  rw [hr1, hr2, hl, hb]
  have hc := outIter_congr E hE l2 _ _ (absIter_wait E hE _ hw1 (a1 + 1)) (absIter_congr E hE hw1 heq (a1 + 1))
  exact hE.congr _ _ _ (hE.wait_settle _ (outIter_wait E hE l2 _ (absIter_wait E hE _ hw1 (a1 + 1))))
    (hE.settle_congr _ _ hc)

end

end Sparkle.IP.PQC.Proof.ReqWindow

#print axioms Sparkle.IP.PQC.Proof.ReqWindow.w_request
#print axioms Sparkle.IP.PQC.Proof.ReqWindow.canon_wf
#print axioms Sparkle.IP.PQC.Proof.ReqWindow.w_request2
