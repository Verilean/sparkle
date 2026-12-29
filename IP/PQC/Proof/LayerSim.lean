/-
  IP.PQC.Proof.LayerSim — the HT layer relation `LSim` and its one-step congruence (notes section 15.10.2 item 2).

  `LSim s s'` KEEPS: the layer's 34 registers, its adapter (node port), the signature memory, the encoding unit's whole
  state, the sign unit up to `gI` and the public-key unit up to `pI` (IP/PQC/Proof/LayerSimSub.lean). It IGNORES exactly:
  * the signature read latch `Dsig` except in `POP` (`D`): it is read only by `leftR` in `POP` (and by the `rdData`
    output, which the result theorem treats separately); `POP` is never entered from `IDLE`, so the latch is reloaded
    from the kept memory at the kept address `wAR` on the step into `POP` (no latch invariant is needed: `l_pop_nidle`);
  * the sign unit's chain latch `DmemByte` except while its copy runs (`gCopyRun`) or the layer copies it (`vR`, the
    `CP_M` write of `rdData`) (`GD`); after every lockstep step it is the kept chain memory at the kept read address
    (`aR` while idle, `addrR` otherwise), so it agrees again (`ws_D`);
  * the public-key unit's chain latch except while its copy runs (`KD`);
  * from the sub-units, what `gI` / `pI` ignore: `sDataR` without a pending write, the P || S latch `DpsMem`,
    `freshR` while idle.
  `LInv2`: the sub-units' done pulses come only while the layer waits on them and an idle sign / public-key unit has
  no pending write (`lInv2_step`, `l_inv2_run`).
  `lxn s x`: the layer's inputs as the layer reads them in state `s` (commands only while idle, `kRdData` only at a
  capture cycle, each port's `rdy` only under its `inValid`, the output byte only under `ov` / `capO`). `l_xn`: the
  layer's register step reads `x` only through `lxn s x`; `l_st`: it reads the state only through `LSim`'s parts.
  `lsim_step` (THE LOCKSTEP CONGRUENCE): `LSim`-related reachable states with the same `lxn` step to `LSim`-related
  states. The windows (a port requesting) are not lockstep steps; they are handled in IP/PQC/Proof/LayerHold.lean.
-/
import IP.PQC.Proof.LayerSimSub

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerSim

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.WsgnWin (gNrm gNrmL)
open Sparkle.IP.PQC.Proof.WpkWin (pNrm pNrmL)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)

macro "lflags" : tactic => `(tactic| simp only [ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST,
  ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX,
  ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_idle] at *)

/-- The layer's inputs as its step reads them in state `s` (see the header). -/
def lxn (s : LSt) (x : LInV) : LInV :=
  ⟨ll_isIDLE s && x.start, ll_isIDLE s && x.loadEn, vmux (ll_isIDLE s) x.loadData 0#8,
   ll_isIDLE s && x.mLoadEn, vmux (ll_isIDLE s) x.layerIn 0#8, vmux (ll_isIDLE s) x.treeIn 0#64,
   vmux (ll_isIDLE s) x.leafIn 0#32, vmux (ll_isIDLE s) x.hIn 0#5, vmux (ll_isIDLE s) x.attemptCap 0#33, 0#11,
   vmux ((ll_isT_RD s || ll_isR_RD s) && ll_kCap s) x.kRdData 0#8,
   wel_inValidS s.E && x.eInReady, x.eOutValid, vmux x.eOutValid x.eOutByte 0#8, x.eDone,
   wsl_inValidS s.G && x.sInReady, x.sOutValid, vmux x.sOutValid x.sOutByte 0#8, x.sDone,
   wpl_inValidS s.K && x.pInReady, x.pOutValid, vmux x.pOutValid x.pOutByte 0#8, x.pDone,
   ll_inValidS s && x.lInReady, x.lOutValid, vmux (ll_capO s x) x.lOutByte 0#8, x.lDone⟩

theorem lacc_xn (s : LSt) (x : LInV) : ll_accept s (lxn s x) = ll_accept s x := by
  show (ll_inValidS s && (ll_inValidS s && x.lInReady)) = (ll_inValidS s && x.lInReady)
  cases ll_inValidS s <;> rfl
theorem lcap_xn (s : LSt) (x : LInV) : ll_capO s (lxn s x) = ll_capO s x := rfl
theorem ldone_xn (s : LSt) (x : LInV) : ll_opDone s (lxn s x) = ll_opDone s x := rfl

set_option hygiene false in
/-- Input normalization, one register at a time. -/
macro "lxn_tac" : tactic => `(tactic| (
  try simp only [lacc_xn, lcap_xn, ldone_xn]
  all_goals (by_cases hi : ll_isIDLE s = true
             · simp only [lxn, hi, vmux, band_def, Bool.true_and, ite_true, Bool.true_or]
             · have hi' : ll_isIDLE s = false := by simpa using hi
               simp only [lxn, hi', vmux, band_def, Bool.false_and, Bool.false_eq_true, ite_false])))

theorem xn_stR (s : LSt) (x : LInV) : ln_stR s x = ln_stR s (lxn s x) := by
  simp only [ln_stR] <;> first | rfl | lxn_tac
theorem xn_launchR (s : LSt) (x : LInV) : ln_launchR s x = ln_launchR s (lxn s x) := by
  simp only [ln_launchR] <;> first | rfl | lxn_tac
theorem xn_opRunR (s : LSt) (x : LInV) : ln_opRunR s x = ln_opRunR s (lxn s x) := by
  simp only [ln_opRunR] <;> first | rfl | lxn_tac
theorem xn_idxR (s : LSt) (x : LInV) : ln_idxR s x = ln_idxR s (lxn s x) := by
  simp only [ln_idxR] <;> first | rfl | lxn_tac
theorem xn_phR (s : LSt) (x : LInV) : ln_phR s x = ln_phR s (lxn s x) := by
  simp only [ln_phR] <;> first | rfl | lxn_tac
theorem xn_endR (s : LSt) (x : LInV) : ln_endR s x = ln_endR s (lxn s x) := by
  simp only [ln_endR] <;> first | rfl | lxn_tac
theorem xn_pR (s : LSt) (x : LInV) : ln_pR s x = ln_pR s (lxn s x) := by
  simp only [ln_pR] <;> first | rfl | lxn_tac
theorem xn_mR (s : LSt) (x : LInV) : ln_mR s x = ln_mR s (lxn s x) := by
  simp only [ln_mR] <;> first | rfl | lxn_tac
theorem xn_leftR (s : LSt) (x : LInV) : ln_leftR s x = ln_leftR s (lxn s x) := by
  simp only [ln_leftR] <;> first | rfl | lxn_tac
theorem xn_valR (s : LSt) (x : LInV) : ln_valR s x = ln_valR s (lxn s x) := by
  simp only [ln_valR, lacc_xn, lcap_xn]
  by_cases hc : ll_capO s x = true
  · simp only [lxn, hc, vmux, ite_true]
  · simp only [lxn, hc, vmux, Bool.false_eq_true, ite_false]
theorem xn_rootR (s : LSt) (x : LInV) : ln_rootR s x = ln_rootR s (lxn s x) := by
  simp only [ln_rootR]
  by_cases hk : (ll_isR_RD s && ll_kCap s) = true
  · have hk' : ((ll_isT_RD s || ll_isR_RD s) && ll_kCap s) = true := by
      simp only [Bool.and_eq_true] at hk ⊢; simp [hk.1, hk.2]
    simp only [lxn, band_def, hk, hk', vmux, ite_true]
  · have hk2 : (ll_isR_RD s && ll_kCap s) = false := by simpa using hk
    simp only [band_def, hk2, vmux, Bool.false_eq_true, ite_false]
theorem xn_adrsSh (s : LSt) (x : LInV) : ln_adrsSh s x = ln_adrsSh s (lxn s x) := by
  simp only [ln_adrsSh] <;> first | rfl | lxn_tac
theorem xn_layerR (s : LSt) (x : LInV) : ln_layerR s x = ln_layerR s (lxn s x) := by
  simp only [ln_layerR] <;> first | rfl | lxn_tac
theorem xn_treeR (s : LSt) (x : LInV) : ln_treeR s x = ln_treeR s (lxn s x) := by
  simp only [ln_treeR] <;> first | rfl | lxn_tac
theorem xn_leafR (s : LSt) (x : LInV) : ln_leafR s x = ln_leafR s (lxn s x) := by
  simp only [ln_leafR] <;> first | rfl | lxn_tac
theorem xn_hR (s : LSt) (x : LInV) : ln_hR s x = ln_hR s (lxn s x) := by
  simp only [ln_hR] <;> first | rfl | lxn_tac
theorem xn_capR (s : LSt) (x : LInV) : ln_capR s x = ln_capR s (lxn s x) := by
  simp only [ln_capR] <;> first | rfl | lxn_tac
theorem xn_jR (s : LSt) (x : LInV) : ln_jR s x = ln_jR s (lxn s x) := by
  simp only [ln_jR] <;> first | rfl | lxn_tac
theorem xn_zR (s : LSt) (x : LInV) : ln_zR s x = ln_zR s (lxn s x) := by
  simp only [ln_zR] <;> first | rfl | lxn_tac
theorem xn_iR (s : LSt) (x : LInV) : ln_iR s x = ln_iR s (lxn s x) := by
  simp only [ln_iR] <;> first | rfl | lxn_tac
theorem xn_sjR (s : LSt) (x : LInV) : ln_sjR s x = ln_sjR s (lxn s x) := by
  simp only [ln_sjR] <;> first | rfl | lxn_tac
theorem xn_surR (s : LSt) (x : LInV) : ln_surR s x = ln_surR s (lxn s x) := by
  simp only [ln_surR] <;> first | rfl | lxn_tac
theorem xn_cntR (s : LSt) (x : LInV) : ln_cntR s x = ln_cntR s (lxn s x) := by
  simp only [ln_cntR] <;> first | rfl | lxn_tac
theorem xn_lcR (s : LSt) (x : LInV) : ln_lcR s x = ln_lcR s (lxn s x) := by
  simp only [ln_lcR] <;> first | rfl | lxn_tac
theorem xn_aR (s : LSt) (x : LInV) : ln_aR s x = ln_aR s (lxn s x) := by
  simp only [ln_aR] <;> first | rfl | lxn_tac
theorem xn_vR (s : LSt) (x : LInV) : ln_vR s x = ln_vR s (lxn s x) := by
  simp only [ln_vR] <;> first | rfl | lxn_tac
theorem xn_wAR (s : LSt) (x : LInV) : ln_wAR s x = ln_wAR s (lxn s x) := by
  simp only [ln_wAR] <;> first | rfl | lxn_tac
theorem xn_kphR (s : LSt) (x : LInV) : ln_kphR s x = ln_kphR s (lxn s x) := by
  simp only [ln_kphR] <;> first | rfl | lxn_tac
theorem xn_kLvR (s : LSt) (x : LInV) : ln_kLvR s x = ln_kLvR s (lxn s x) := by
  simp only [ln_kLvR] <;> first | rfl | lxn_tac
theorem xn_kIxR (s : LSt) (x : LInV) : ln_kIxR s x = ln_kIxR s (lxn s x) := by
  simp only [ln_kIxR] <;> first | rfl | lxn_tac
theorem xn_kBR (s : LSt) (x : LInV) : ln_kBR s x = ln_kBR s (lxn s x) := by
  simp only [ln_kBR] <;> first | rfl | lxn_tac
theorem xn_failR (s : LSt) (x : LInV) : ln_failR s x = ln_failR s (lxn s x) := by
  simp only [ln_failR] <;> first | rfl | lxn_tac
theorem xn_okR (s : LSt) (x : LInV) : ln_okR s x = ln_okR s (lxn s x) := by
  simp only [ln_okR] <;> first | rfl | lxn_tac
theorem xn_doneR (s : LSt) (x : LInV) : ln_doneR s x = ln_doneR s (lxn s x) := by
  simp only [ln_doneR] <;> first | rfl | lxn_tac


/-- The layer's register step reads its inputs only through `lxn`. -/
theorem l_xn (s : LSt) (x : LInV) : lStepS s x = lStepS s (lxn s x) := by
  simp only [lStepS, ← xn_stR, ← xn_launchR, ← xn_opRunR, ← xn_idxR, ← xn_phR, ← xn_endR, ← xn_pR, ← xn_mR, ← xn_leftR, ← xn_valR, ← xn_rootR, ← xn_adrsSh, ← xn_layerR, ← xn_treeR, ← xn_leafR, ← xn_hR, ← xn_capR, ← xn_jR, ← xn_zR, ← xn_iR, ← xn_sjR, ← xn_surR, ← xn_cntR, ← xn_lcR, ← xn_aR, ← xn_vR, ← xn_wAR, ← xn_kphR, ← xn_kLvR, ← xn_kIxR, ← xn_kBR, ← xn_failR, ← xn_okR, ← xn_doneR]

set_option maxHeartbeats 4000000 in
/-- The layer's register step reads the state only through its registers, the encoding unit's outputs, the sign
    unit's counter and `rdOk`, the public-key unit's outputs and (in `POP` only) the signature latch. -/
theorem l_st (s s' : LSt) (z : LInV) (hL : s.L = s'.L) (hE : weOutsS s.E = weOutsS s'.E)
    (hG1 : (wsOutsS s.G).1 = (wsOutsS s'.G).1) (hG2 : (wsOutsS s.G).2.1 = (wsOutsS s'.G).2.1)
    (hK : wpOutsS s.K = wpOutsS s'.K) (hD : lr_stR s = 23#5 → s.Dsig = s'.Dsig) :
    lStepS s z = lStepS s' z := by
  obtain ⟨L, C, M, D, E, G, K⟩ := s
  obtain ⟨L', C', M', D', E', G', K'⟩ := s'
  simp only at hL hE hG1 hG2 hK hD
  subst hL
  have e1 : ∀ z, ln_leftR ⟨L, C, M, D, E, G, K⟩ z = ln_leftR ⟨L, C', M', D', E', G', K'⟩ z := by
    intro z
    by_cases hp : lr_stR (⟨L, C, M, D, E, G, K⟩ : LSt) = 23#5
    · simp only [ln_leftR, hD hp]; rfl
    · have hp' : ll_isPOP (⟨L, C, M, D, E, G, K⟩ : LSt) = false := by simpa [ll_isPOP] using hp
      have hp2 : ll_isPOP (⟨L, C', M', D', E', G', K'⟩ : LSt) = false := hp'
      simp only [ln_leftR, hp', hp2, band_def, Bool.false_and, vmux, Bool.false_eq_true, ite_false]; rfl
  simp only [lStepS, ln_stR, ln_valR, ln_zR, ln_iR, ll_encFound, LSt.eFound, LSt.eFail, LSt.gRdOk, LSt.kDone,
    LSt.kPkHi, LSt.kPkMid, LSt.kPkLo, hE, hG2, hK, e1]
  rfl

/-! ## The relation -/

/-- The layer relation with the registers kept exactly (`LSim` below also ignores the done pulse while idle). -/
structure LSimX (s s' : LSt) : Prop where
  L : s.L = s'.L
  C : s.C = s'.C
  M : s.Msig = s'.Msig
  D : lr_stR s = 23#5 → s.Dsig = s'.Dsig
  E : s.E = s'.E
  G : gI s.G = gI s'.G
  GD : (gCopyRun s.G || lr_vR s) = true → s.G.DmemByte = s'.G.DmemByte
  K : pI s.K = pI s'.K
  KD : pCopyRun s.K = true → s.K.DmemByte = s'.K.DmemByte

theorem lsimx_refl (s : LSt) : LSimX s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-! Parts of `gI` / `pI`. -/

theorem gi_reg {α : Type} (f : WSSt → α) (hf : ∀ u, f (gNrm (gFr u)) = f u) {a b : WSSt} (h : gI a = gI b) :
    f a = f b := by
  rw [← hf a, ← hf b]; exact congrArg f h
theorem pi_reg {α : Type} (f : WPSt → α) (hf : ∀ u, f (pNrm (pFr u)) = f u) {a b : WPSt} (h : pI a = pI b) :
    f a = f b := by
  rw [← hf a, ← hf b]; exact congrArg f h

theorem gfr_eq {α : Type} (f : WSSt → α) (hf : ∀ u, f (gSetF u) = f u) (u : WSSt) : f (gFr u) = f u := by
  unfold gFr; split
  · exact hf u
  · rfl
theorem pfr_eq {α : Type} (f : WPSt → α) (hf : ∀ u, f (pSetF u) = f u) (u : WPSt) : f (pFr u) = f u := by
  unfold pFr; split
  · exact hf u
  · rfl

theorem gi_st {a b : WSSt} (h : gI a = gI b) : wsr_stR a = wsr_stR b :=
  gi_reg wsr_stR (fun u => gfr_eq wsr_stR (fun _ => rfl) u) h
theorem gi_addr {a b : WSSt} (h : gI a = gI b) : wsr_addrR a = wsr_addrR b :=
  gi_reg wsr_addrR (fun u => gfr_eq wsr_addrR (fun _ => rfl) u) h
theorem gi_cnt {a b : WSSt} (h : gI a = gI b) : wsr_cntR a = wsr_cntR b :=
  gi_reg wsr_cntR (fun u => gfr_eq wsr_cntR (fun _ => rfl) u) h
theorem gi_ok {a b : WSSt} (h : gI a = gI b) : wsr_okR a = wsr_okR b :=
  gi_reg wsr_okR (fun u => gfr_eq wsr_okR (fun _ => rfl) u) h
theorem gi_M {a b : WSSt} (h : gI a = gI b) : a.MmemByte = b.MmemByte :=
  gi_reg WSSt.MmemByte (fun u => gfr_eq WSSt.MmemByte (fun _ => rfl) u) h
theorem gi_copy {a b : WSSt} (h : gI a = gI b) : gCopyRun a = gCopyRun b :=
  gi_reg gCopyRun (fun u => gfr_eq gCopyRun (fun _ => rfl) u) h
theorem pi_st {a b : WPSt} (h : pI a = pI b) : wpr_stR a = wpr_stR b :=
  pi_reg wpr_stR (fun u => pfr_eq wpr_stR (fun _ => rfl) u) h
theorem pi_addr {a b : WPSt} (h : pI a = pI b) : wpr_addrR a = wpr_addrR b :=
  pi_reg wpr_addrR (fun u => pfr_eq wpr_addrR (fun _ => rfl) u) h
theorem pi_M {a b : WPSt} (h : pI a = pI b) : a.MmemByte = b.MmemByte :=
  pi_reg WPSt.MmemByte (fun u => pfr_eq WPSt.MmemByte (fun _ => rfl) u) h
theorem pi_outs {a b : WPSt} (h : pI a = pI b) : wpOutsS a = wpOutsS b :=
  pi_reg wpOutsS (fun u => pfr_eq wpOutsS (fun _ => rfl) u) h
theorem pi_copy {a b : WPSt} (h : pI a = pI b) : pCopyRun a = pCopyRun b :=
  pi_reg pCopyRun (fun u => pfr_eq pCopyRun (fun _ => rfl) u) h

/-- The sign unit's `inValid` is read only from what `gI` keeps (reachable states: idle -> no operation). -/
theorem gi_inV {a b : WSSt} (hI : InvG a) (hI' : InvG b) (h : gI a = gI b) : wsl_inValidS a = wsl_inValidS b := by
  by_cases hi : wsl_isIDLE a = true
  · have hi' : wsl_isIDLE b = true := by simp only [wsl_isIDLE] at hi ⊢; rw [← gi_st h]; exact hi
    have ho : ∀ c : WSSt, InvG c → wsl_isIDLE c = true → wsr_opRunR c = false := by
      intro c hc hic
      cases hx : wsr_opRunR c
      · rfl
      · exact absurd (by simpa [wsl_isIDLE] using hic) (g_w_noidle (hc.op hx).1)
    simp [wsl_inValidS, ho a hI hi, ho b hI' hi']
  · have hi1 : wsl_isIDLE a = false := by simpa using hi
    have hi' : wsl_isIDLE b = false := by simp only [wsl_isIDLE] at hi1 ⊢; rw [← gi_st h]; exact hi1
    have h2 : gNrm a = gNrm b := by unfold gI at h; rwa [gFr_nidle a hi1, gFr_nidle b hi'] at h
    have e1 : wsr_opRunR a = wsr_opRunR b := by have := congrArg wsr_opRunR h2; exact this
    have e3 : wsr_freshR a = wsr_freshR b := by have := congrArg wsr_freshR h2; exact this
    have e4 : wsr_kindR a = wsr_kindR b := by have := congrArg wsr_kindR h2; exact this
    have e5 : wsr_srcR a = wsr_srcR b := by have := congrArg wsr_srcR h2; exact this
    simp only [wsl_inValidS, wsl_isHash, wsl_kCOPY, wsl_kWR, wsl_freshEff, wsl_srcMem, e1, e3, e4, e5]

theorem pi_inV {a b : WPSt} (hI : InvK a) (hI' : InvK b) (h : pI a = pI b) : wpl_inValidS a = wpl_inValidS b := by
  by_cases hi : wpl_isIDLE a = true
  · have hi' : wpl_isIDLE b = true := by simp only [wpl_isIDLE] at hi ⊢; rw [← pi_st h]; exact hi
    have ho : ∀ c : WPSt, InvK c → wpl_isIDLE c = true → wpr_opRunR c = false := by
      intro c hc hic
      cases hx : wpr_opRunR c
      · rfl
      · exact absurd (by simpa [wpl_isIDLE] using hic) (k_w_noidle (hc.op hx).1)
    simp [wpl_inValidS, ho a hI hi, ho b hI' hi']
  · have hi1 : wpl_isIDLE a = false := by simpa using hi
    have hi' : wpl_isIDLE b = false := by simp only [wpl_isIDLE] at hi1 ⊢; rw [← pi_st h]; exact hi1
    have h2 : pNrm a = pNrm b := by unfold pI at h; rwa [pFr_nidle a hi1, pFr_nidle b hi'] at h
    have e1 : wpr_opRunR a = wpr_opRunR b := by have := congrArg wpr_opRunR h2; exact this
    have e3 : wpr_freshR a = wpr_freshR b := by have := congrArg wpr_freshR h2; exact this
    have e4 : wpr_kindR a = wpr_kindR b := by have := congrArg wpr_kindR h2; exact this
    have e5 : wpr_srcR a = wpr_srcR b := by have := congrArg wpr_srcR h2; exact this
    simp only [wpl_inValidS, wpl_isHash, wpl_kCOPY, wpl_kWR, wpl_freshEff, wpl_srcMem, e1, e3, e4, e5]

theorem g_idle_op (c : WSSt) (hc : InvG c) (hic : wsl_isIDLE c = true) : wsr_opRunR c = false := by
  cases hx : wsr_opRunR c
  · rfl
  · exact absurd (by simpa [wsl_isIDLE] using hic) (g_w_noidle (hc.op hx).1)
theorem k_idle_op (c : WPSt) (hc : InvK c) (hic : wpl_isIDLE c = true) : wpr_opRunR c = false := by
  cases hx : wpr_opRunR c
  · rfl
  · exact absurd (by simpa [wpl_isIDLE] using hic) (k_w_noidle (hc.op hx).1)

/-- `POP` is never entered from `IDLE`. -/
theorem l_pop_nidle (s : LSt) (x : LInV) (h : ln_stR s x = 23#5) : ll_isIDLE s = false := by
  cases hi : ll_isIDLE s
  · rfl
  · exfalso
    simp only [ln_stR, hi, vmux, band_def, Bool.true_and] at h
    by_cases hs : x.start = true
    · simp [hs] at h
    · have hst : lr_stR s = 0#5 := by simpa [ll_isIDLE] using hi
      simp [hs, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST,
        ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
        ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, hst] at h


theorem vm_ob {α : Type} {a b : Bool} {u v w : α} (hab : a = b) (h : vmux a u w = vmux b v w) (ha : a = true) :
    u = v := by
  subst hab; simpa [vmux, ha] using h

set_option maxHeartbeats 16000000 in
/-- THE LOCKSTEP CONGRUENCE: `LSim`-related reachable states that read the same inputs (`lxn`) step to `LSim`-related
    states. -/
theorem lsimx_step (s s' : LSt) (x y : LInV) (hI : LInv s) (hI' : LInv s') (h : LSimX s s')
    (hx : lxn s x = lxn s' y) : LSimX (lP s x) (lP s' y) := by
  have fx : ∀ {α : Type} (f : LInV → α), f (lxn s x) = f (lxn s' y) := fun f => congrArg f hx
  obtain ⟨L, C, M, D, E, G, K⟩ := s
  obtain ⟨L', C', M', D', E', G', K'⟩ := s'
  obtain ⟨hL, hC, hM, hD, hE, hG, hGD, hK, hKD⟩ := h
  simp only at hL hC hM hD hE hG hGD hK hKD
  subst hL hC hM hE
  have hIG := hI.G; have hIG' := hI'.G; have hIK := hI.K; have hIK' := hI'.K
  simp only at hIG hIG' hIK hIK'
  have hG1 : (wsOutsS G).1 = (wsOutsS G').1 := gi_cnt hG
  have hG2 : (wsOutsS G).2.1 = (wsOutsS G').2.1 := gi_ok hG
  have hKo : wpOutsS K = wpOutsS K' := pi_outs hK
  have hdn : x.lDone = y.lDone := fx LInV.lDone
  have hidl : (ll_isIDLE (⟨L, C, M, D, E, G, K⟩ : LSt) && x.loadEn) = (ll_isIDLE (⟨L, C, M, D, E, G, K⟩ : LSt) && y.loadEn) :=
    fx LInV.loadEn
  have hld : ll_isIDLE (⟨L, C, M, D, E, G, K⟩ : LSt) = true → x.loadData = y.loadData := fun hi =>
    vm_ob rfl (fx LInV.loadData) hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := l_xn (⟨L, C, M, D, E, G, K⟩ : LSt) x
    have e2 := l_st (⟨L, C, M, D, E, G, K⟩ : LSt) ⟨L, C, M, D', E, G', K'⟩ (lxn ⟨L, C, M, D', E, G', K'⟩ y) rfl rfl
      hG1 hG2 hKo hD
    have e3 := l_xn (⟨L, C, M, D', E, G', K'⟩ : LSt) y
    rw [hx] at e1
    exact e1.trans (e2.trans e3.symm)
  · show clNext C _ 1#8 20#16 x.lDone = clNext C _ 1#8 20#16 y.lDone
    rw [hdn]
  · funext a
    show (if lp_sigByte_we _ x && a == lp_sigByte_wa _ x then lp_sigByte_wd _ x else M a) =
      (if lp_sigByte_we _ y && a == lp_sigByte_wa _ y then lp_sigByte_wd _ y else M a)
    have hwe : lp_sigByte_we (⟨L, C, M, D', E, G', K'⟩ : LSt) y = lp_sigByte_we (⟨L, C, M, D, E, G, K⟩ : LSt) x := rfl
    have hwa : lp_sigByte_wa (⟨L, C, M, D', E, G', K'⟩ : LSt) y = lp_sigByte_wa (⟨L, C, M, D, E, G, K⟩ : LSt) x := rfl
    rw [hwe, hwa]
    by_cases hw : lp_sigByte_we (⟨L, C, M, D, E, G, K⟩ : LSt) x = true
    · have hwd : lp_sigByte_wd (⟨L, C, M, D, E, G, K⟩ : LSt) x = lp_sigByte_wd (⟨L, C, M, D', E, G', K'⟩ : LSt) y := by
        simp only [lp_sigByte_wd, ll_wData, LSt.gCounter, LSt.gRdData, hG1]
        by_cases hcp : ll_isCP_C (⟨L, C, M, D, E, G, K⟩ : LSt) = true
        · have hcp' : ll_isCP_C (⟨L, C, M, D', E, G', K'⟩ : LSt) = true := hcp
          simp only [vmux, hcp, hcp', ite_true]
        · have hcp1 : ll_isCP_C (⟨L, C, M, D, E, G, K⟩ : LSt) = false := by simpa using hcp
          have hcp' : ll_isCP_C (⟨L, C, M, D', E, G', K'⟩ : LSt) = false := hcp1
          simp only [vmux, hcp1, hcp', Bool.false_eq_true, ite_false]
          by_cases hv : lr_vR (⟨L, C, M, D, E, G, K⟩ : LSt) = true
          · have hv' : lr_vR (⟨L, C, M, D', E, G', K'⟩ : LSt) = true := hv
            have hdm := hGD (by simp [hv])
            show (if lr_vR (⟨L, C, M, D, E, G, K⟩ : LSt) = true then vmux (wsg_okR G.L) G.DmemByte 0#8 else _) =
              (if lr_vR (⟨L, C, M, D', E, G', K'⟩ : LSt) = true then vmux (wsg_okR G'.L) G'.DmemByte 0#8 else _)
            simp only [hv, hv', ite_true, hdm]
            have := hG2; simp only [wsOutsS] at this; rw [this]
          · have hv1 : lr_vR (⟨L, C, M, D, E, G, K⟩ : LSt) = false := by simpa using hv
            have hv' : lr_vR (⟨L, C, M, D', E, G', K'⟩ : LSt) = false := hv1
            simp only [hv1, hv', Bool.false_eq_true, ite_false]
            by_cases hpp : (ll_isPW (⟨L, C, M, D, E, G, K⟩ : LSt) ||| ll_isPUSH (⟨L, C, M, D, E, G, K⟩ : LSt)) = true
            · have hpp' : (ll_isPW (⟨L, C, M, D', E, G', K'⟩ : LSt) ||| ll_isPUSH (⟨L, C, M, D', E, G', K'⟩ : LSt)) = true := hpp
              simp only [hpp, hpp', ite_true]
            · have hpp1 : (ll_isPW (⟨L, C, M, D, E, G, K⟩ : LSt) ||| ll_isPUSH (⟨L, C, M, D, E, G, K⟩ : LSt)) = false := by
                simpa using hpp
              have hpp' : (ll_isPW (⟨L, C, M, D', E, G', K'⟩ : LSt) ||| ll_isPUSH (⟨L, C, M, D', E, G', K'⟩ : LSt)) = false := hpp1
              simp only [hpp1, hpp', Bool.false_eq_true, ite_false]
              have hk : ((ll_isT_RD (⟨L, C, M, D, E, G, K⟩ : LSt) || ll_isR_RD (⟨L, C, M, D, E, G, K⟩ : LSt)) &&
                  ll_kCap (⟨L, C, M, D, E, G, K⟩ : LSt)) = true := by
                have hw' := hw
                simp only [lp_sigByte_we, ll_wEn, hcp1, hv1, bor_def, band_def, Bool.false_or] at hw'
                simp only [bor_def] at hpp1
                rw [hpp1, Bool.false_or, Bool.and_eq_true] at hw'
                simp [hw'.1, hw'.2]
              exact vm_ob rfl (fx LInV.kRdData) hk
      rw [hwd]
    · have hw1 : lp_sigByte_we (⟨L, C, M, D, E, G, K⟩ : LSt) x = false := by simpa using hw
      simp [hw1]
  · intro hp
    show M (lp_sigByte_ra _ x) = M (lp_sigByte_ra _ y)
    have hi := l_pop_nidle _ x hp
    have hi' : ll_isIDLE (⟨L, C, M, D', E, G', K'⟩ : LSt) = false := hi
    simp only [lp_sigByte_ra, hi, hi', vmux, Bool.false_eq_true, ite_false]
  · show weP E (lEncU _ x) = weP E (lEncU _ y)
    apply we_V_all
    refine ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fx LInV.eInReady, fx LInV.eOutValid, ?_, fx LInV.eDone⟩
    exact fun ho => vm_ob (fx LInV.eOutValid) (fx LInV.eOutByte) ho
  · show gI (wsP G (lSgnU _ x)) = gI (wsP G' (lSgnU _ y))
    apply gi_of_nrm
    apply ws_congr G G' _ _ (g_idle_op G hIG) (g_idle_op G' hIG') hG (fun hc => hGD (by simp [hc]))
    refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, ?_, fx LInV.sOutValid, ?_, fx LInV.sDone⟩
    · show (x.loadEn && ll_idle _) = (y.loadEn && ll_idle _)
      simp only [ll_idle]; rw [Bool.and_comm, hidl, Bool.and_comm]; rfl
    · intro hc
      show ll_sgnData _ x = ll_sgnData _ y
      by_cases hd : ll_isD_LD (⟨L, C, M, D, E, G, K⟩ : LSt) = true
      · have hd' : ll_isD_LD (⟨L, C, M, D', E, G', K'⟩ : LSt) = true := hd
        simp only [ll_sgnData, vmux, hd, hd', ite_true]; rfl
      · have hd1 : ll_isD_LD (⟨L, C, M, D, E, G, K⟩ : LSt) = false := by simpa using hd
        have hd' : ll_isD_LD (⟨L, C, M, D', E, G', K'⟩ : LSt) = false := hd1
        simp only [ll_sgnData, vmux, hd1, hd', Bool.false_eq_true, ite_false]
        have hl : (x.loadEn && ll_idle (⟨L, C, M, D, E, G, K⟩ : LSt)) = true := by
          have hc' : ((x.loadEn && ll_idle (⟨L, C, M, D, E, G, K⟩ : LSt)) || ll_isD_LD (⟨L, C, M, D, E, G, K⟩ : LSt)) = true := hc
          rw [hd1, Bool.or_false] at hc'; exact hc'
        simp only [ll_idle, Bool.and_eq_true] at hl
        exact hld hl.2
    · show (wsl_inValidS G && x.sInReady) = (wsl_inValidS G && y.sInReady)
      have := fx LInV.sInReady
      simp only [lxn] at this
      rw [this, gi_inV hIG hIG' hG]
    · exact fun ho => vm_ob (fx LInV.sOutValid) (fx LInV.sOutByte) ho
  · intro _
    show G.MmemByte (wsl_rdSel G (lSgnU _ x)) = G'.MmemByte (wsl_rdSel G' (lSgnU _ y))
    have hst := gi_st hG
    have hi : wsl_isIDLE G = wsl_isIDLE G' := by simp only [wsl_isIDLE, hst]
    simp only [wsl_rdSel, hi, gi_addr hG, gi_M hG]
    rfl
  · show pI (wpP K (lPkU _ x)) = pI (wpP K' (lPkU _ y))
    apply pi_of_nrm
    apply wp_congr K K' _ _ (k_idle_op K hIK) (k_idle_op K' hIK') hK hKD
    refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, fx LInV.pOutValid, ?_, fx LInV.pDone⟩
    · show (x.loadEn && ll_idle _) = (y.loadEn && ll_idle _)
      simp only [ll_idle]; rw [Bool.and_comm, hidl, Bool.and_comm]; rfl
    · intro hc
      show x.loadData = y.loadData
      have hc' : (x.loadEn && ll_idle (⟨L, C, M, D, E, G, K⟩ : LSt)) = true := hc
      simp only [ll_idle, Bool.and_eq_true] at hc'
      exact hld hc'.2
    · show (wpl_inValidS K && x.pInReady) = (wpl_inValidS K && y.pInReady)
      have := fx LInV.pInReady
      simp only [lxn] at this
      rw [this, pi_inV hIK hIK' hK]
    · exact fun ho => vm_ob (fx LInV.pOutValid) (fx LInV.pOutByte) ho
  · intro _
    show K.MmemByte (wpr_addrR K) = K'.MmemByte (wpr_addrR K')
    rw [pi_addr hK, pi_M hK]

/-! ## The done pulse while idle -/

/-- The registers with the done pulse cleared. -/
def setD (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : HList Sparkle.IP.PQC.Proof.LayerStep.lS :=
  (lg_stR L, lg_launchR L, lg_opRunR L, lg_idxR L, lg_phR L, lg_endR L, lg_pR L, lg_mR L, lg_leftR L, lg_valR L, lg_rootR L, lg_adrsSh L, lg_layerR L, lg_treeR L, lg_leafR L, lg_hR L, lg_capR L, lg_jR L, lg_zR L, lg_iR L, lg_sjR L, lg_surR L, lg_cntR L, lg_lcR L, lg_aR L, lg_vR L, lg_wAR L, lg_kphR L, lg_kLvR L, lg_kIxR L, lg_kBR L, lg_failR L, lg_okR L, false, ())

/-- The registers as `LSim` keeps them: the done pulse `doneR` is ignored while idle (it is read by no step; an idle
    step clears it, so a run that idles must be related to one that starts at once). -/
def lZ (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : HList Sparkle.IP.PQC.Proof.LayerStep.lS :=
  if lg_stR L = 0#5 then setD L else L

def setDS (s : LSt) : LSt := ⟨setD s.L, s.C, s.Msig, s.Dsig, s.E, s.G, s.K⟩

set_option maxHeartbeats 4000000 in
/-- No step reads the done pulse. -/
theorem lp_setD (s : LSt) (x : LInV) : lP s x = lP (setDS s) x := rfl

theorem lxn_setD (s : LSt) (x : LInV) : lxn (setDS s) x = lxn s x := rfl

theorem linv_setD (s : LSt) (h : LInv s) : LInv (setDS s) :=
  ⟨h.E, h.G, h.K, h.la, h.op, h.req, h.v, h.eB, h.gB, h.kB⟩

theorem lz_st (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_stR (lZ L) = lg_stR L := by
  unfold lZ; split <;> rfl

/-- THE LAYER RELATION (see the header for what it keeps and what it ignores). -/
structure LSim (s s' : LSt) : Prop where
  L : lZ s.L = lZ s'.L
  C : s.C = s'.C
  M : s.Msig = s'.Msig
  D : lr_stR s = 23#5 → s.Dsig = s'.Dsig
  E : s.E = s'.E
  G : gI s.G = gI s'.G
  GD : (gCopyRun s.G || lr_vR s) = true → s.G.DmemByte = s'.G.DmemByte
  K : pI s.K = pI s'.K
  KD : pCopyRun s.K = true → s.K.DmemByte = s'.K.DmemByte

theorem lsim_refl (s : LSt) : LSim s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩

theorem lsim_of_x {s s' : LSt} (h : LSimX s s') : LSim s s' :=
  ⟨by rw [h.L], h.C, h.M, h.D, h.E, h.G, h.GD, h.K, h.KD⟩

/-- The registers agree except possibly for the done pulse while idle; so the done-pulse-cleared states are `LSimX`. -/
theorem lsimx_setD {s s' : LSt} (h : LSim s s') : LSimX (setDS s) (setDS s') ∨ LSimX s s' := by
  have hst : lr_stR s = lr_stR s' := by
    have := congrArg lg_stR h.L; rw [lz_st, lz_st] at this; exact this
  by_cases hi : lg_stR s.L = 0#5
  · have hi' : lg_stR s'.L = 0#5 := by rw [← hi]; exact hst.symm
    have hL : setD s.L = setD s'.L := by
      have := h.L; unfold lZ at this; simp only [hi, hi', ↓reduceIte] at this; exact this
    left
    exact ⟨hL, h.C, h.M, h.D, h.E, h.G, h.GD, h.K, h.KD⟩
  · have hi' : ¬ lg_stR s'.L = 0#5 := fun h' => hi (by
      have e : lg_stR s.L = lg_stR s'.L := hst
      rw [e]; exact h')
    have hL : s.L = s'.L := by
      have := h.L; unfold lZ at this; simp only [hi, hi', ↓reduceIte] at this; exact this
    right
    exact ⟨hL, h.C, h.M, h.D, h.E, h.G, h.GD, h.K, h.KD⟩

/-- THE LOCKSTEP CONGRUENCE: `LSim`-related reachable states that read the same inputs (`lxn`) step to `LSim`-related
    states. -/
theorem lsim_step (s s' : LSt) (x y : LInV) (hI : LInv s) (hI' : LInv s') (h : LSim s s')
    (hx : lxn s x = lxn s' y) : LSim (lP s x) (lP s' y) := by
  rcases lsimx_setD h with h2 | h2
  · rw [lp_setD s x, lp_setD s' y]
    exact lsim_of_x (lsimx_step _ _ x y (linv_setD s hI) (linv_setD s' hI') h2 (by rw [lxn_setD, lxn_setD]; exact hx))
  · exact lsim_of_x (lsimx_step _ _ x y hI hI' h2 hx)

end Sparkle.IP.PQC.Proof.LayerSim

#print axioms Sparkle.IP.PQC.Proof.LayerSim.l_xn
#print axioms Sparkle.IP.PQC.Proof.LayerSim.l_st
#print axioms Sparkle.IP.PQC.Proof.LayerSim.l_pop_nidle
#print axioms Sparkle.IP.PQC.Proof.LayerSim.lsimx_step
#print axioms Sparkle.IP.PQC.Proof.LayerSim.lp_setD
#print axioms Sparkle.IP.PQC.Proof.LayerSim.lsim_step
