/-
  IP.PQC.Proof.WencWin — the request window of the WOTS+C encoding unit (client 3 of the top, inside the HT layer),
  digest-like (notes section 15.10, plan item 1).

  The encoding unit has registers only (no memory, no lazy write, no accept bubble), so its relation is EQUALITY of
  the whole state (`nrm = id`, `settle = id`): it ignores nothing. While a hash waits (`eWait`: state W, the operation
  running, no launch pulse, no done pulse) the step reads its inputs only through the port events: an accepted pair
  (`rdy` with `inValid`), an output byte (`ov`, `ob`), `done`; `start`, `loadEn`, `loadData`, `layerIn`, `treeIn`,
  `leafIn`, `attemptCap` are read only while idle. `we_noev`: a cycle without event keeps the state exactly; `we_acc`,
  `we_out`, `we_outdone`: an event step is the canonical one. `weEngine` / `weEngine_ok` instantiate the abstract
  window (ReqWindow.lean); `we_request2`: two traces of the unit (any inputs, e.g. driven by the layer in the top and
  by the layer wired to a dedicated sponge) whose windows satisfy `ClientOK` (same `F`, `ds`, `len`) and start in the
  same waiting state accept the same pairs, receive the same bytes (`F ds len ins`) and are in the same state after
  their `done`.
-/
import IP.PQC.Proof.ReqWindow
import IP.PQC.Proof.LayerInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.WencWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)
open Sparkle.IP.PQC.Proof.ReqWindow
open Sparkle.IP.PQC.Proof.ClientContract

/-- A hash of the encoding unit waits on the sponge. -/
def eWait (s : WESt) : Prop :=
  wer_stR s = 2#3 ∧ wer_opRunR s = true ∧ wer_launchR s = false ∧ wer_doneR s = false

/-- Canonical port inputs (every other input 0 / false). -/
def eAccX : WEInV := ⟨false, false, 0#8, 0#8, 0#64, 0#32, 0#33, true, false, 0#8, false⟩
def eOutX (b : BitVec 8) : WEInV := ⟨false, false, 0#8, 0#8, 0#64, 0#32, 0#33, false, true, b, false⟩
def eOutDoneX (b : BitVec 8) : WEInV := ⟨false, false, 0#8, 0#8, 0#64, 0#32, 0#33, false, true, b, true⟩

/-- The offered pair. -/
def eOffer (s : WESt) : BitVec 8 × Bool := (wel_theByte s, wel_inLastS s)

theorem clNext_quiet (c : Sparkle.Core.HList Sparkle.IP.PQC.Proof.SpArbiterBridge.CS) (ds : BitVec 8) (l : BitVec 16) :
    clNext c false ds l false = c := by
  obtain ⟨a, b, d, ⟨⟩⟩ := c; rfl

theorem we_wait_step (s : WESt) (x : WEInV) (hw : eWait s) (hdn : x.dn = false) : eWait (weP s x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · show _ = _
    simp [weP, weStepS, wen_stR, wen_launchR, wen_opRunR, wen_doneR, wel_isIDLE, wel_isL, wel_isW, wel_isD,
      wel_isFE, wel_isFAIL, wel_opDone, vmux, h1, h2, h3, hdn]

set_option maxHeartbeats 4000000 in
/-- No event: the state is kept. -/
theorem we_noev (s : WESt) (x : WEInV) (hw : eWait s) (hacc : (wel_inValidS s && x.rdy) = false)
    (hov : x.ov = false) (hdn : x.dn = false) : weP s x = s := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hA : wel_accept s x = false := hacc
  obtain ⟨L, C⟩ := s
  simp only [weP]
  congr 1
  · simp only [wer_stR, wer_opRunR, wer_launchR, wer_doneR] at h1 h2 h3 h4
    simp only [wel_accept] at hA
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, ⟨⟩⟩ := L
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    simp [weStepS, wen_stR, wen_launchR, wen_opRunR, wen_idxR, wen_phR, wen_endR, wen_pR, wen_mR, wen_adrsSh,
      wen_layerR, wen_treeR, wen_leafR, wen_cntR, wen_capR, wen_sumR, wen_digR, wen_foundR, wen_failR, wen_doneR,
      wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, wel_accept, wel_opDone, wel_capO, vmux, wer_stR,
      wer_launchR, wer_opRunR, wer_idxR, wer_phR, wer_endR, wer_pR, wer_mR, wer_adrsSh, wer_layerR, wer_treeR,
      wer_leafR, wer_cntR, wer_capR, wer_sumR, wer_digR, wer_foundR, wer_failR, wer_doneR, hA, hov, hdn]
  · show clNext C (wer_launchR ⟨L, C⟩) 1#8 20#16 x.dn = C
    rw [h3, hdn]; exact clNext_quiet C _ _

/-- In a waiting state the step reads the inputs only through `rdy` (under `inValid`), `ov`, `ob` (under `ov`), `dn`. -/
theorem we_in (s : WESt) (x y : WEInV) (hw : eWait s) (hr : (wel_inValidS s && x.rdy) = (wel_inValidS s && y.rdy))
    (hov : x.ov = y.ov) (hob : x.ov = true → x.ob = y.ob) (hdn : x.dn = y.dn) : weP s x = weP s y := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hA : wel_accept s x = wel_accept s y := hr
  obtain ⟨L, C⟩ := s
  simp only [weP]
  congr 1
  · simp only [wer_stR, wer_opRunR, wer_launchR, wer_doneR] at h1 h2 h3 h4
    have hc : wel_capO ⟨L, C⟩ x = wel_capO ⟨L, C⟩ y := by simp [wel_capO, hov]
    have hd : wel_opDone ⟨L, C⟩ x = wel_opDone ⟨L, C⟩ y := by simp [wel_opDone, hdn]
    have hi : wel_isIDLE ⟨L, C⟩ = false := by simp [wel_isIDLE, wer_stR, h1]
    have hh : wel_capO ⟨L, C⟩ x = true → wel_hiN ⟨L, C⟩ x = wel_hiN ⟨L, C⟩ y ∧ wel_loN ⟨L, C⟩ x = wel_loN ⟨L, C⟩ y ∧
        x.ob = y.ob := by
      intro h; simp only [wel_capO, band_def, Bool.and_eq_true] at h
      have := hob h.1; simp [wel_hiN, wel_loN, this]
    simp only [weStepS, wen_stR, wen_launchR, wen_opRunR, wen_idxR, wen_phR, wen_endR, wen_pR, wen_mR, wen_adrsSh,
      wen_layerR, wen_treeR, wen_leafR, wen_cntR, wen_capR, wen_sumR, wen_digR, wen_foundR, wen_failR, wen_doneR,
      hA, hd, hi, Bool.false_and, band_def]
    by_cases hcx : wel_capO ⟨L, C⟩ x = true
    · obtain ⟨e1, e2, e3⟩ := hh hcx
      have hcy : wel_capO ⟨L, C⟩ y = true := by rw [← hc]; exact hcx
      simp only [vmux, hcx, hcy, e1, e2, e3, Bool.false_eq_true, ↓reduceIte]
    · have hcy : wel_capO ⟨L, C⟩ y = false := by rw [← hc]; simpa using hcx
      have hcx' : wel_capO ⟨L, C⟩ x = false := by simpa using hcx
      simp only [vmux, hcx', hcy, Bool.false_eq_true, ↓reduceIte]
  · show clNext C _ 1#8 20#16 x.dn = clNext C _ 1#8 20#16 y.dn
    rw [hdn]

theorem we_acc (s : WESt) (x : WEInV) (hw : eWait s) (hv : wel_inValidS s = true) (hr : x.rdy = true)
    (hov : x.ov = false) (hdn : x.dn = false) : weP s x = weP s eAccX :=
  we_in s x eAccX hw (by simp [eAccX, hv, hr]) (by simp [eAccX, hov]) (by simp [hov]) (by simp [eAccX, hdn])

theorem we_out (s : WESt) (x : WEInV) (hw : eWait s) (hacc : (wel_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = false) : weP s x = weP s (eOutX x.ob) :=
  we_in s x _ hw (by simp [eOutX, hacc]) (by simp [eOutX, hov]) (by simp [eOutX]) (by simp [eOutX, hdn])

theorem we_outdone (s : WESt) (x : WEInV) (hw : eWait s) (hacc : (wel_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = true) : weP s x = weP s (eOutDoneX x.ob) :=
  we_in s x _ hw (by simp [eOutDoneX, hacc]) (by simp [eOutDoneX, hov]) (by simp [eOutDoneX]) (by simp [eOutDoneX, hdn])

/-- The encoding unit as an abstract engine: relation = equality, no settle, no auxiliary invariant. -/
def weEngine : Engine WESt WEInV where
  P := weP
  nrm := id
  settle := id
  Wait := eWait
  Inv := fun _ => True
  Aux := fun _ => True
  inV := wel_inValidS
  offer := eOffer
  cOffer := eOffer
  rdy := WEInV.rdy
  ov := WEInV.ov
  ob := WEInV.ob
  dn := WEInV.dn
  accX := eAccX
  outX := eOutX
  outDoneX := eOutDoneX

theorem weEngine_ok : EngineOK weEngine where
  wait_step := fun s x hw hd => we_wait_step s x hw hd
  wait_settle := fun s h => h
  settle_congr := fun s s' h => h
  settle_idem := fun s => rfl
  congr := fun s s' y _ h => by simp only [weEngine, id] at h ⊢; rw [h]
  noev := fun s x hw ha ho hd => we_noev s x hw ha ho hd
  acc := fun s x hw hv hr ho hd => we_acc s x hw hv hr ho hd
  out := fun s x hw ha ho hd => we_out s x hw ha ho hd
  outdone := fun s x hw ha ho hd => we_outdone s x hw ha ho hd
  accX_dn := rfl
  outX_dn := fun _ => rfl
  off_port := fun s _ _ _ _ => rfl
  cOffer_nrm := fun s s' _ h => by simp only [weEngine, id] at h; rw [h]
  aux_step := fun _ _ _ _ _ _ _ => trivial

/-- TWO ENVIRONMENTS, ONE ENCODING HASH: two traces of the encoding unit (any inputs) whose windows `w .. d` satisfy
    `ClientOK` (same `F`, `ds`, `len`) and start in the same waiting state accept the same pairs, receive the same bytes
    (`F ds len ins`) and are in the same state after their `done`. -/
theorem we_request2 (S1 S2 : Nat → WESt) (X1 X2 : Nat → WEInV) (hS1 : ∀ t, S1 (t + 1) = weP (S1 t) (X1 t))
    (hS2 : ∀ t, S2 (t + 1) = weP (S2 t) (X2 t)) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (weEngine.port S1 X1) F ds len w1 d1) (ok2 : ClientOK (weEngine.port S2 X2) F ds len w2 d2)
    (hw1 : eWait (S1 w1)) (heq : S1 w1 = S2 w2) :
    (weEngine.port S1 X1).ins w1 (d1 + 1 - w1) = (weEngine.port S2 X2).ins w2 (d2 + 1 - w2) ∧
    (weEngine.port S1 X1).outs w1 (d1 + 1 - w1) = (weEngine.port S2 X2).outs w2 (d2 + 1 - w2) ∧
    (weEngine.port S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((weEngine.port S1 X1).ins w1 (d1 + 1 - w1)) ∧
    S1 (d1 + 1) = S2 (d2 + 1) :=
  w_request2 weEngine weEngine_ok S1 S2 X1 X2 hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hw1 (heq ▸ hw1) trivial trivial heq

end Sparkle.IP.PQC.Proof.WencWin

#print axioms Sparkle.IP.PQC.Proof.WencWin.we_wait_step
#print axioms Sparkle.IP.PQC.Proof.WencWin.we_noev
#print axioms Sparkle.IP.PQC.Proof.WencWin.we_in
#print axioms Sparkle.IP.PQC.Proof.WencWin.weEngine_ok
#print axioms Sparkle.IP.PQC.Proof.WencWin.we_request2
