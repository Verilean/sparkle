/-
  IP.PQC.Proof.LayerNodeWin — the request window of the HT layer's OWN node hash (client 6 of the top: th(P, adrs,
  left || right), 82 bytes in, 20 out), digest-like (notes section 15.10, plan item 1).

  The engine's state is the whole layer state `LSt`, but its relation `ndNrm` keeps only the layer's part: the 34
  registers, the adapter and the signature memory. It drops
  * the signature read latch `Dsig` (read only by `POP` and by `rdData`; not in `ND_W`), and
  * the three sub-units' whole states (`E`, `G`, `K`).
  Dropping the sub-units is sound for this window because in `ND_W` the layer's step reads none of their outputs (every
  read of `eFound`, `eFail`, `gRdOk`, `gRdData`, `kDone`, the pk words, ... is guarded by another layer state) and the
  sub-units are idle without commands there (`l_wait_cmds`); their own hold along the window is a separate argument
  (plan item 2, `LSim`). While the node hash waits (`ndWait`: `ND_W`, the operation running, no launch pulse, no copy
  write pending `vR`, no done pulse) the layer's part of the step reads its inputs only through the node port's events
  (`lInReady` under `inValid`, `lOutValid`, `lOutByte` under `lOutValid`, `lDone`): `nd_in`. A cycle without event
  keeps the layer's part (`nd_noev`), and the signature memory is not written (`l_sig_nowrite`).
  `ndEngine_ok` instantiates the abstract window (ReqWindow.lean); `nd_request2`: two traces of the layer (any inputs)
  whose node-hash windows satisfy `ClientOK` (same `F`, `ds`, `len`) and start in waiting states with the same layer
  part accept the same pairs, receive the same bytes (`F ds len ins`) and have the same layer part after `done`.
-/
import IP.PQC.Proof.ReqWindow
import IP.PQC.Proof.LayerInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerNodeWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)
open Sparkle.IP.PQC.Proof.ReqWindow
open Sparkle.IP.PQC.Proof.ClientContract

/-- The layer's part of its state: the sub-units and the signature latch dropped. -/
def ndNrm (s : LSt) : LSt := ⟨s.L, s.C, s.Msig, 0#8, weS0, wsS0, wpS0⟩

/-- The node hash waits on the sponge. -/
def ndWait (s : LSt) : Prop :=
  lr_stR s = 15#5 ∧ lr_opRunR s = true ∧ lr_launchR s = false ∧ lr_vR s = false ∧ lr_doneR s = false

/-- Canonical node-port inputs (every other input 0 / false). -/
def ndX (r ov : Bool) (b : BitVec 8) (dn : Bool) : LInV :=
  ⟨false, false, 0#8, false, 0#8, 0#64, 0#32, 0#5, 0#33, 0#11, 0#8, false, false, 0#8, false, false, false, 0#8,
   false, false, false, 0#8, false, r, ov, b, dn⟩
def ndAccX : LInV := ndX true false 0#8 false
def ndOutX (b : BitVec 8) : LInV := ndX false true b false
def ndOutDoneX (b : BitVec 8) : LInV := ndX false true b true

/-- The offered pair. -/
def ndOffer (s : LSt) : BitVec 8 × Bool := (ll_theByte s, ll_inLastS s)

theorem clNext_quiet (c : HList Sparkle.IP.PQC.Proof.SpArbiterBridge.CS) (ds : BitVec 8) (l : BitVec 16) :
    clNext c false ds l false = c := by
  obtain ⟨a, b, d, ⟨⟩⟩ := c; rfl

macro "ndflags" : tactic => `(tactic| simp only [ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST,
  ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX,
  ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_idle] at *)

/-- In `ND_W` the signature memory is not written. -/
theorem nd_nowrite (s : LSt) (x : LInV) (h : ndWait s) : lp_sigByte_we s x = false := by
  obtain ⟨h1, -, -, hv, -⟩ := h
  show ll_wEn s = false
  simp [ll_wEn, ll_isCP_C, ll_isPW, ll_isPUSH, ll_isT_RD, h1, hv]

set_option maxHeartbeats 16000000 in
/-- THE LAYER'S PART OF AN `ND_W` STEP reads the state only through the layer's part (registers) and the inputs only
    through the node port's events. -/
theorem nd_in (s s' : LSt) (x y : LInV) (h15 : lr_stR s = 15#5) (hL : s.L = s'.L)
    (hr : (ll_inValidS s && x.lInReady) = (ll_inValidS s && y.lInReady)) (hov : x.lOutValid = y.lOutValid)
    (hob : x.lOutValid = true → x.lOutByte = y.lOutByte) (hdn : x.lDone = y.lDone) :
    lStepS s x = lStepS s' y := by
  have hA : ll_accept s x = ll_accept s y := hr
  have hA' : ll_accept s' y = ll_accept s y := by simp only [ll_accept, ll_inValidS, lr_opRunR, lr_endR, hL]
  have hd : ll_opDone s x = ll_opDone s y := hdn
  have hd' : ll_opDone s' y = ll_opDone s y := rfl
  have hcO : ∀ z, ll_capO s' z = ll_capO s z := fun z => by simp only [ll_capO, lr_opRunR, hL]
  have hc : ll_capO s x = ll_capO s y := by simp [ll_capO, hov]
  have hob' : ll_capO s x = true → x.lOutByte = y.lOutByte := by
    intro h; simp only [ll_capO, band_def, Bool.and_eq_true] at h; exact hob h.1
  have e : ∀ {α : Type} (f : HList Sparkle.IP.PQC.Proof.LayerStep.lS → α), f s'.L = f s.L := fun f => by rw [hL]
  have h15' : lr_stR s' = 15#5 := by rw [← h15]; exact congrArg (fun L => L.1) hL.symm
  by_cases hcx : ll_capO s x = true
  · have hcy : ll_capO s y = true := by rw [← hc]; exact hcx
    have hb := hob' hcx
    obtain ⟨L, C, M, D, E, G, K⟩ := s
    obtain ⟨L', C', M', D', E', G', K'⟩ := s'
    simp only at hL; subst hL
    simp only [lStepS, ln_stR, ln_launchR, ln_opRunR, ln_idxR, ln_phR, ln_endR, ln_pR, ln_mR, ln_leftR, ln_valR,
      ln_rootR, ln_adrsSh, ln_layerR, ln_treeR, ln_leafR, ln_hR, ln_capR, ln_jR, ln_zR, ln_iR, ln_sjR, ln_surR,
      ln_cntR, ln_lcR, ln_aR, ln_vR, ln_wAR, ln_kphR, ln_kLvR, ln_kIxR, ln_kBR, ln_failR, ln_okR, ln_doneR,
      hA, hA', hd, hd', hcO, hc, hcy, hb] at *
    ndflags
    simp [h15, vmux, hb]
    and_intros <;> rfl
  · have hcx' : ll_capO s x = false := by simpa using hcx
    have hcy : ll_capO s y = false := by rw [← hc]; exact hcx'
    obtain ⟨L, C, M, D, E, G, K⟩ := s
    obtain ⟨L', C', M', D', E', G', K'⟩ := s'
    simp only at hL; subst hL
    simp only [lStepS, ln_stR, ln_launchR, ln_opRunR, ln_idxR, ln_phR, ln_endR, ln_pR, ln_mR, ln_leftR, ln_valR,
      ln_rootR, ln_adrsSh, ln_layerR, ln_treeR, ln_leafR, ln_hR, ln_capR, ln_jR, ln_zR, ln_iR, ln_sjR, ln_surR,
      ln_cntR, ln_lcR, ln_aR, ln_vR, ln_wAR, ln_kphR, ln_kLvR, ln_kIxR, ln_kBR, ln_failR, ln_okR, ln_doneR,
      hA, hA', hd, hd', hcO, hcx', hcy] at *
    ndflags
    simp [h15, vmux]
    and_intros <;> rfl

theorem nd_wait_step (s : LSt) (x : LInV) (hw : ndWait s) (hdn : x.lDone = false) : ndWait (lP s x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ln_stR s x = _
    simp only [ln_stR, ll_opDone, hdn]
    ndflags
    simp [h1, vmux]
  · show ln_opRunR s x = _
    simp [ln_opRunR, ll_opDone, vmux, h2, h3, hdn]
  · show ln_launchR s x = _
    simp [ln_launchR, ll_isND_L, h1]
  · show ln_vR s x = _
    simp [ln_vR, ll_isCP_M, h1]
  · show ln_doneR s x = _
    simp [ln_doneR, ll_isFE, h1]

set_option maxHeartbeats 16000000 in
/-- No event in `ND_W`: the layer's registers are kept. -/
theorem nd_noev_L (s : LSt) (x : LInV) (hw : ndWait s) (hacc : (ll_inValidS s && x.lInReady) = false)
    (hov : x.lOutValid = false) (hdn : x.lDone = false) : lStepS s x = s.L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  have hA : ll_accept s x = false := hacc
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hov]
  obtain ⟨L, C, M, D, E, G, K⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, ⟨⟩⟩ := L
  simp only [lr_stR, lr_launchR, lr_opRunR, lr_idxR, lr_phR, lr_endR, lr_pR, lr_mR, lr_leftR, lr_valR, lr_rootR, lr_adrsSh, lr_layerR, lr_treeR, lr_leafR, lr_hR, lr_capR, lr_jR, lr_zR, lr_iR, lr_sjR, lr_surR, lr_cntR, lr_lcR, lr_aR, lr_vR, lr_wAR, lr_kphR, lr_kLvR, lr_kIxR, lr_kBR, lr_failR, lr_okR, lr_doneR] at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  simp only [lStepS, ln_stR, ln_launchR, ln_opRunR, ln_idxR, ln_phR, ln_endR, ln_pR, ln_mR, ln_leftR, ln_valR, ln_rootR, ln_adrsSh, ln_layerR, ln_treeR, ln_leafR, ln_hR, ln_capR, ln_jR, ln_zR, ln_iR, ln_sjR, ln_surR, ln_cntR, ln_lcR, ln_aR, ln_vR, ln_wAR, ln_kphR, ln_kLvR, ln_kIxR, ln_kBR, ln_failR, ln_okR, ln_doneR, hA, hd, hc] at *
  ndflags
  simp [vmux, ll_wEn, ll_isCP_C, ll_isPW, ll_isPUSH, ll_isT_RD, lr_stR, lr_launchR, lr_opRunR, lr_idxR, lr_phR, lr_endR, lr_pR, lr_mR, lr_leftR, lr_valR, lr_rootR, lr_adrsSh, lr_layerR, lr_treeR, lr_leafR, lr_hR, lr_capR, lr_jR, lr_zR, lr_iR, lr_sjR, lr_surR, lr_cntR, lr_lcR, lr_aR, lr_vR, lr_wAR, lr_kphR, lr_kLvR, lr_kIxR, lr_kBR, lr_failR, lr_okR, lr_doneR]

/-- The layer's part after an `ND_W` step. -/
theorem nd_nrm_step (s : LSt) (x : LInV) (hw : ndWait s) :
    ndNrm (lP s x) = ⟨lStepS s x, clNext s.C false 1#8 20#16 x.lDone, s.Msig, 0#8, weS0, wsS0, wpS0⟩ := by
  have hla : lr_launchR s = false := hw.2.2.1
  have hwe := nd_nowrite s x hw
  show (⟨lStepS s x, clNext s.C (lr_launchR s) 1#8 20#16 x.lDone,
    fun a => if lp_sigByte_we s x && a == lp_sigByte_wa s x then lp_sigByte_wd s x else s.Msig a, 0#8, weS0, wsS0,
    wpS0⟩ : LSt) = _
  rw [hla, hwe]
  rfl

theorem nd_L {s s' : LSt} (h : ndNrm s = ndNrm s') : s.L = s'.L := by
  have := congrArg LSt.L h; exact this
theorem nd_C {s s' : LSt} (h : ndNrm s = ndNrm s') : s.C = s'.C := by
  have := congrArg LSt.C h; exact this
theorem nd_M {s s' : LSt} (h : ndNrm s = ndNrm s') : s.Msig = s'.Msig := by
  have := congrArg LSt.Msig h; exact this

theorem nd_wait_L {s s' : LSt} (hL : s.L = s'.L) (h : ndWait s) : ndWait s' := by
  unfold ndWait at *
  simp only [lr_stR, lr_opRunR, lr_launchR, lr_vR, lr_doneR, ← hL]; exact h

/-- Event-equivalent inputs give the same layer part. -/
theorem nd_ev (s s' : LSt) (x y : LInV) (hw : ndWait s) (h : ndNrm s = ndNrm s')
    (hr : (ll_inValidS s && x.lInReady) = (ll_inValidS s && y.lInReady)) (hov : x.lOutValid = y.lOutValid)
    (hob : x.lOutValid = true → x.lOutByte = y.lOutByte) (hdn : x.lDone = y.lDone) :
    ndNrm (lP s x) = ndNrm (lP s' y) := by
  rw [nd_nrm_step s x hw, nd_nrm_step s' y (nd_wait_L (nd_L h) hw), nd_in s s' x y hw.1 (nd_L h) hr hov hob hdn,
    nd_C h, nd_M h, hdn]

/-- The layer's own node hash as an abstract engine (relation: the layer's part, `ndNrm`). -/
def ndEngine : Engine LSt LInV where
  P := lP
  nrm := ndNrm
  settle := id
  Wait := ndWait
  Inv := fun _ => True
  Aux := fun _ => True
  inV := ll_inValidS
  offer := ndOffer
  cOffer := ndOffer
  rdy := LInV.lInReady
  ov := LInV.lOutValid
  ob := LInV.lOutByte
  dn := LInV.lDone
  accX := ndAccX
  outX := ndOutX
  outDoneX := ndOutDoneX

theorem ndEngine_ok : EngineOK ndEngine where
  wait_step := fun s x hw hd => nd_wait_step s x hw hd
  wait_settle := fun s h => h
  settle_congr := fun s s' h => h
  settle_idem := fun s => rfl
  congr := fun s s' y hw h => nd_ev s s' y y hw h rfl rfl (fun _ => rfl) rfl
  noev := fun s x hw ha ho hd => by
    simp only [ndEngine] at hw ha ho hd ⊢
    rw [nd_nrm_step s x hw, nd_noev_L s x hw ha ho hd, hd, clNext_quiet]; rfl
  acc := fun s x hw hv hr ho hd => by
    simp only [ndEngine] at hw hv hr ho hd ⊢
    exact nd_ev s s x ndAccX hw rfl (by simp [ndAccX, ndX, hv, hr])
      (by simp [ndAccX, ndX, ho]) (by simp [ho]) (by simp [ndAccX, ndX, hd])
  out := fun s x hw ha ho hd => by
    simp only [ndEngine] at hw ha ho hd ⊢
    exact nd_ev s s x _ hw rfl (by simp [ndOutX, ndX, ha]) (by simp [ndOutX, ndX, ho])
      (by simp [ndOutX, ndX]) (by simp [ndOutX, ndX, hd])
  outdone := fun s x hw ha ho hd => by
    simp only [ndEngine] at hw ha ho hd ⊢
    exact nd_ev s s x _ hw rfl (by simp [ndOutDoneX, ndX, ha])
      (by simp [ndOutDoneX, ndX, ho]) (by simp [ndOutDoneX, ndX]) (by simp [ndOutDoneX, ndX, hd])
  accX_dn := rfl
  outX_dn := fun _ => rfl
  off_port := fun s _ _ _ _ => rfl
  cOffer_nrm := fun s s' _ h => by
    have h' : ndNrm s = ndNrm s' := h
    show ndOffer (ndNrm s) = ndOffer (ndNrm s')
    rw [h']
  aux_step := fun _ _ _ _ _ _ _ => trivial

/-- TWO ENVIRONMENTS, ONE NODE HASH: two traces of the layer (any inputs) whose node-hash windows `w .. d` satisfy
    `ClientOK` (same `F`, `ds`, `len`) and start in waiting states with the same layer part (`ndNrm`: registers,
    adapter, signature memory) accept the same pairs, receive the same bytes (`F ds len ins`) and have the same layer
    part after their `done`. The sub-units are not part of this statement (see the header). -/
theorem nd_request2 (S1 S2 : Nat → LSt) (X1 X2 : Nat → LInV) (hS1 : ∀ t, S1 (t + 1) = lP (S1 t) (X1 t))
    (hS2 : ∀ t, S2 (t + 1) = lP (S2 t) (X2 t)) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (ndEngine.port S1 X1) F ds len w1 d1) (ok2 : ClientOK (ndEngine.port S2 X2) F ds len w2 d2)
    (hw1 : ndWait (S1 w1)) (heq : ndNrm (S1 w1) = ndNrm (S2 w2)) :
    (ndEngine.port S1 X1).ins w1 (d1 + 1 - w1) = (ndEngine.port S2 X2).ins w2 (d2 + 1 - w2) ∧
    (ndEngine.port S1 X1).outs w1 (d1 + 1 - w1) = (ndEngine.port S2 X2).outs w2 (d2 + 1 - w2) ∧
    (ndEngine.port S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((ndEngine.port S1 X1).ins w1 (d1 + 1 - w1)) ∧
    ndNrm (S1 (d1 + 1)) = ndNrm (S2 (d2 + 1)) :=
  w_request2 ndEngine ndEngine_ok S1 S2 X1 X2 hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hw1 (nd_wait_L (nd_L heq) hw1) trivial trivial heq

end Sparkle.IP.PQC.Proof.LayerNodeWin

#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_in
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_wait_step
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_noev_L
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_nrm_step
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_ev
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.ndEngine_ok
#print axioms Sparkle.IP.PQC.Proof.LayerNodeWin.nd_request2
