/-
  IP.PQC.Proof.SubIdle — the HT layer's sub-units while they are idle without commands (notes section 15.10, plan
  item 2: "idle-hold lemmas for sub-units idle during another port's wait").

  While the layer waits on one port, the other sub-units are idle and get no command (`l_wait_cmds`: `start`,
  `loadEn`, `loadDigEn` low) and their ports give no `done` (`LQuiet`). For such a cycle:
  * `we_idle_hold`: the encoding unit's whole state is kept EXACTLY (when its done pulse is low); `we_idle_done`: an
    idle step without `start` stays idle and leaves the done pulse low;
  * `ws_idle_hold` / `wp_idle_hold`: the sign / public-key unit's state is kept up to its window relation (`gNrm` /
    `pNrm`: registers, adapter, both memories; the read latches and `sDataR` without a pending write are ignored). The
    side conditions (no launch pulse, no running operation, no pending write, `freshR` set at an idle state) come from
    the control invariants: `ws_idle_ctl` / `wp_idle_ctl` (with `InvG` / `InvK` of the previous state: the unit becomes
    idle only from `FE` or `IDLE`, where no operation runs, so no write enable is set into an idle state and `freshR`
    is set). The reset state is idle with `freshR` low; it is the same state in both configurations;
  * `ws_idle_latch`: the sign unit's chain-memory latch follows the external `rdAddr` (the layer's `aR`) while idle
    (`DmemByte` at the next cycle = the chain memory at `rdAddr`); read by the layer's copy only after `rdOk`.
  The whole layer state is NOT assumed to be held during a wait: these lemmas are per sub-unit, and the layer's own
  registers and shared signature memory are handled by `l_sig_nowrite` and the window lemma of the waited-for port.
-/
import IP.PQC.Proof.WencWin
import IP.PQC.Proof.WsgnWin
import IP.PQC.Proof.WpkWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.SubIdle

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv
open Sparkle.IP.PQC.Proof.WsgnWin (gNrm gNrmL gnrm_eq clNext_quiet)
open Sparkle.IP.PQC.Proof.WpkWin (pNrm pNrmL pnrm_eq)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)


set_option maxHeartbeats 16000000 in
/-- The encoding unit idle without command and without `done`: the state is kept exactly. -/
theorem we_idle_hold (s : WESt) (x : WEInV) (hst : wer_stR s = 0#3) (hla : wer_launchR s = false)
    (hop : wer_opRunR s = false) (hd : wer_doneR s = false) (hs : x.start = false) (hl : x.loadEn = false)
    (hdn : x.dn = false) : weP s x = s := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, ⟨⟩⟩, C⟩ := s
  simp only [wer_stR, wer_launchR, wer_opRunR, wer_idxR, wer_phR, wer_endR, wer_pR, wer_mR, wer_adrsSh, wer_layerR, wer_treeR, wer_leafR, wer_cntR, wer_capR, wer_sumR, wer_digR, wer_foundR, wer_failR, wer_doneR] at hst hla hop hd
  subst hst hla hop hd
  simp only [weP, weStepS, wer_stR, wer_launchR, wer_opRunR, wer_idxR, wer_phR, wer_endR, wer_pR, wer_mR, wer_adrsSh, wer_layerR, wer_treeR, wer_leafR, wer_cntR, wer_capR, wer_sumR, wer_digR, wer_foundR, wer_failR, wer_doneR, wen_stR, wen_launchR, wen_opRunR, wen_idxR, wen_phR, wen_endR, wen_pR, wen_mR, wen_adrsSh, wen_layerR, wen_treeR, wen_leafR, wen_cntR, wen_capR, wen_sumR, wen_digR, wen_foundR, wen_failR, wen_doneR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, wel_adrsC, wel_theByte, wel_inValidS, wel_inLastS, wel_accept, wel_opDone, wel_capO, wel_hiN, wel_loN, wel_ok375, wel_capHit, hs, hl, hdn]
  simp [vmux]
  obtain ⟨c1, c2, c3, ⟨⟩⟩ := C
  rfl

/-- An idle step without `start` stays idle with the done pulse low. -/
theorem we_idle_done (s : WESt) (x : WEInV) (hst : wer_stR s = 0#3) (hs : x.start = false) :
    wer_stR (weP s x) = 0#3 ∧ wer_doneR (weP s x) = false := by
  refine ⟨?_, ?_⟩
  · show wen_stR s x = _; simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, vmux, hst, hs]
  · show wen_doneR s x = _; simp [wen_doneR, wel_isFE, hst]


set_option maxHeartbeats 16000000 in
/-- The unit idle without command, without `done` and without a pending write: the state is kept up to `gNrm`. -/
theorem ws_idle_hold (s : WSSt) (x : WSInV) (hst : wsr_stR s = 0#5) (hla : wsr_launchR s = false)
    (hop : wsr_opRunR s = false) (hd : wsr_doneR s = false) (hsw : wsr_sWenR s = false)
    (hf : wsr_freshR s = true)
    (hs : x.start = false) (hl : x.loadEn = false) (hld : x.loadDigEn = false) (hdn : x.dn = false) : gNrm (wsP s x) = gNrm s := by
  apply gnrm_eq
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, ⟨⟩⟩, C, M1, M2, D1, D2⟩ := s
    simp only [wsr_stR, wsr_launchR, wsr_opRunR, wsr_freshR, wsr_kindR, wsr_segR, wsr_srcR, wsr_addrR, wsr_remR, wsr_curR, wsr_adrsSh, wsr_layerR, wsr_treeR, wsr_leafR, wsr_typeR, wsr_w2R, wsr_hR, wsr_ptrR, wsr_wptrR, wsr_sWenR, wsr_sDataR, wsr_doneR, wsr_digR, wsr_cntR, wsr_okR, wsr_wpR, wsr_pPR, wsr_pSR] at hst hla hop hd hsw
    subst hst hla hop hd hsw hf
    simp only [gNrmL, wsP, wsStepS, wsn_stR, wsn_launchR, wsn_opRunR, wsn_freshR, wsn_kindR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR, wsn_curR, wsn_adrsSh, wsn_layerR, wsn_treeR, wsn_leafR, wsn_typeR, wsn_w2R, wsn_hR, wsn_ptrR, wsn_wptrR, wsn_sWenR, wsn_sDataR, wsn_doneR, wsn_digR, wsn_cntR, wsn_okR, wsn_wpR, wsn_pPR, wsn_pSR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, wsl_kSEC, wsl_kCHAIN, wsl_kCOPY, wsl_kWR, wsl_isHash, wsl_srcMem, wsl_freshEff, wsl_adrsC, wsl_target, wsl_atTarget, wsl_segSel, wsl_desc, wsl_dSrc, wsl_dAddr, wsl_dLen, wsl_lastIdx, wsl_isLastSeg, wsl_wrActive, wsl_wEn, wsl_wData, wsl_rdSel, wsl_accM, wsl_segEndM, wsl_srcN, wsl_sN, wsl_pN, wsl_theByte, wsl_inValidS, wsl_inLastS, wsl_spDs, wsl_spOutLen, wsl_acceptHash, wsl_accept, wsl_segEnd, wsl_opDone, wsl_capCur, wsl_capSec, wsl_copyCur, wsl_rotCur, wsl_rotP, wsl_rotS, wsl_ldP, wsl_ldD, hs, hl, hdn, hld, wsr_stR, wsr_launchR, wsr_opRunR, wsr_freshR, wsr_kindR, wsr_segR, wsr_srcR, wsr_addrR, wsr_remR, wsr_curR, wsr_adrsSh, wsr_layerR, wsr_treeR, wsr_leafR, wsr_typeR, wsr_w2R, wsr_hR, wsr_ptrR, wsr_wptrR, wsr_sWenR, wsr_sDataR, wsr_doneR, wsr_digR, wsr_cntR, wsr_okR, wsr_wpR, wsr_pPR, wsr_pSR]
    simp [vmux]
  · show clNext s.C (wsr_launchR s && wsl_isHash s) (wsl_spDs s) (wsl_spOutLen s) x.dn = s.C
    rw [hla, hdn]; exact clNext_quiet _ _ _
  · funext a
    show (if wsl_wEn s && a == wsr_wptrR s then wsl_wData s else s.MmemByte a) = s.MmemByte a
    simp [wsl_wEn, wsl_wrActive, hsw, hop]
  · funext a
    show (if wsl_isIDLE s && x.loadEn && a == wsr_wpR s then x.loadData else s.MpsMem a) = s.MpsMem a
    simp [hl]

/-- An idle step without `start` stays idle with the done pulse low. -/
theorem ws_idle_done (s : WSSt) (x : WSInV) (hst : wsr_stR s = 0#5) (hs : x.start = false) :
    wsr_stR (wsP s x) = 0#5 ∧ wsr_doneR (wsP s x) = false := by
  refine ⟨?_, ?_⟩
  · show wsn_stR s x = _; simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, hst, hs]
  · show wsn_doneR s x = _; simp [wsn_doneR, wsl_isFE, hst]

/-- The unit becomes idle only from a state with no operation running, so no write enable, launch pulse or running
    operation is set into an idle state. -/
theorem ws_idle_ctl (s : WSSt) (x : WSInV) (hI : InvG s) (h0 : wsr_stR (wsP s x) = 0#5) :
    wsr_sWenR (wsP s x) = false ∧ wsr_freshR (wsP s x) = true := by
  have hop : wsr_opRunR s = false := by
    cases hx : wsr_opRunR s
    · rfl
    · exfalso
      have hW := (hI.op hx).1
      have e : wsr_stR (wsP s x) = wsn_stR s x := rfl
      rw [e] at h0
      unfold gIsW at hW
      rcases hW with h|h|h|h <;> simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D,
        wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L,
        wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h] at h0 <;> (try split at h0) <;> simp_all
  have hla : wsr_launchR s = false := by
    cases hx : wsr_launchR s
    · rfl
    · exfalso
      have hW := (hI.la hx).1
      have e : wsr_stR (wsP s x) = wsn_stR s x := rfl
      rw [e] at h0
      unfold gIsW at hW
      rcases hW with h|h|h|h <;> simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D,
        wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L,
        wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h] at h0 <;> (try split at h0) <;> simp_all
  refine ⟨?_, ?_⟩
  · show wsl_capSec s x = false
    simp [wsl_capSec, hop]
  · show wsn_freshR s x = true
    simp [wsn_freshR, wsl_accept, wsl_acceptHash, wsl_inValidS, wsl_segEnd, vmux, hla, hop]


set_option maxHeartbeats 16000000 in
/-- The unit idle without command, without `done` and without a pending write: the state is kept up to `pNrm`. -/
theorem wp_idle_hold (s : WPSt) (x : WPInV) (hst : wpr_stR s = 0#5) (hla : wpr_launchR s = false)
    (hop : wpr_opRunR s = false) (hd : wpr_doneR s = false) (hsw : wpr_sWenR s = false)
    (hf : wpr_freshR s = true)
    (hs : x.start = false) (hl : x.loadEn = false) (hdn : x.dn = false) : pNrm (wpP s x) = pNrm s := by
  apply pnrm_eq
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, ⟨⟩⟩, C, M1, M2, D1, D2⟩ := s
    simp only [wpr_stR, wpr_launchR, wpr_opRunR, wpr_freshR, wpr_kindR, wpr_segR, wpr_srcR, wpr_addrR, wpr_remR, wpr_curR, wpr_adrsSh, wpr_layerR, wpr_treeR, wpr_leafR, wpr_typeR, wpr_w2R, wpr_hR, wpr_ptrR, wpr_wptrR, wpr_sWenR, wpr_sDataR, wpr_doneR, wpr_wpR, wpr_pPR, wpr_pSR] at hst hla hop hd hsw
    subst hst hla hop hd hsw hf
    simp only [pNrmL, wpP, wpStepS, wpn_stR, wpn_launchR, wpn_opRunR, wpn_freshR, wpn_kindR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR, wpn_curR, wpn_adrsSh, wpn_layerR, wpn_treeR, wpn_leafR, wpn_typeR, wpn_w2R, wpn_hR, wpn_ptrR, wpn_wptrR, wpn_sWenR, wpn_sDataR, wpn_doneR, wpn_wpR, wpn_pPR, wpn_pSR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, wpl_kSEC, wpl_kCHAIN, wpl_kPKH, wpl_kCOPY, wpl_kWR, wpl_isHash, wpl_srcMem, wpl_freshEff, wpl_adrsC, wpl_segSel, wpl_desc, wpl_dSrc, wpl_dAddr, wpl_dLen, wpl_lastIdx, wpl_isLastSeg, wpl_wrActive, wpl_wEn, wpl_wData, wpl_accM, wpl_segEndM, wpl_srcN, wpl_sN, wpl_pN, wpl_theByte, wpl_inValidS, wpl_inLastS, wpl_spDs, wpl_spOutLen, wpl_acceptHash, wpl_accept, wpl_segEnd, wpl_opDone, wpl_capCur, wpl_capSec, wpl_copyCur, wpl_rotCur, wpl_rotP, wpl_rotS, wpl_ldP, hs, hl, hdn, wpr_stR, wpr_launchR, wpr_opRunR, wpr_freshR, wpr_kindR, wpr_segR, wpr_srcR, wpr_addrR, wpr_remR, wpr_curR, wpr_adrsSh, wpr_layerR, wpr_treeR, wpr_leafR, wpr_typeR, wpr_w2R, wpr_hR, wpr_ptrR, wpr_wptrR, wpr_sWenR, wpr_sDataR, wpr_doneR, wpr_wpR, wpr_pPR, wpr_pSR]
    simp [vmux]
  · show clNext s.C (wpr_launchR s && wpl_isHash s) (wpl_spDs s) (wpl_spOutLen s) x.dn = s.C
    rw [hla, hdn]; exact clNext_quiet _ _ _
  · funext a
    show (if wpl_wEn s && a == wpr_wptrR s then wpl_wData s else s.MmemByte a) = s.MmemByte a
    simp [wpl_wEn, wpl_wrActive, hsw, hop]
  · funext a
    show (if wpl_isIDLE s && x.loadEn && a == wpr_wpR s then x.loadData else s.MpsMem a) = s.MpsMem a
    simp [hl]

/-- An idle step without `start` stays idle with the done pulse low. -/
theorem wp_idle_done (s : WPSt) (x : WPInV) (hst : wpr_stR s = 0#5) (hs : x.start = false) :
    wpr_stR (wpP s x) = 0#5 ∧ wpr_doneR (wpP s x) = false := by
  refine ⟨?_, ?_⟩
  · show wpn_stR s x = _; simp [wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, hst, hs]
  · show wpn_doneR s x = _; simp [wpn_doneR, wpl_isFE, hst]

/-- The unit becomes idle only from a state with no operation running, so no write enable, launch pulse or running
    operation is set into an idle state. -/
theorem wp_idle_ctl (s : WPSt) (x : WPInV) (hI : InvK s) (h0 : wpr_stR (wpP s x) = 0#5) :
    wpr_sWenR (wpP s x) = false ∧ wpr_freshR (wpP s x) = true := by
  have hop : wpr_opRunR s = false := by
    cases hx : wpr_opRunR s
    · rfl
    · exfalso
      have hW := (hI.op hx).1
      have e : wpr_stR (wpP s x) = wpn_stR s x := rfl
      rw [e] at h0
      unfold kIsW at hW
      rcases hW with h|h|h|h|h <;> simp [wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D,
        wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L,
        wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h] at h0 <;> (try split at h0) <;> simp_all
  have hla : wpr_launchR s = false := by
    cases hx : wpr_launchR s
    · rfl
    · exfalso
      have hW := (hI.la hx).1
      have e : wpr_stR (wpP s x) = wpn_stR s x := rfl
      rw [e] at h0
      unfold kIsW at hW
      rcases hW with h|h|h|h|h <;> simp [wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D,
        wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L,
        wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h] at h0 <;> (try split at h0) <;> simp_all
  refine ⟨?_, ?_⟩
  · show wpl_capSec s x = false
    simp [wpl_capSec, hop]
  · show wpn_freshR s x = true
    simp [wpn_freshR, wpl_accept, wpl_acceptHash, wpl_inValidS, wpl_segEnd, vmux, hla, hop]


/-- While idle, the sign unit's chain-memory latch follows `rdAddr` (the layer's `aR`). -/
theorem ws_idle_latch (s : WSSt) (x : WSInV) (hst : wsr_stR s = 0#5) :
    (wsP s x).DmemByte = s.MmemByte x.rdAddr := by
  show s.MmemByte (wsl_rdSel s x) = _
  simp [wsl_rdSel, wsl_isIDLE, vmux, hst]

end Sparkle.IP.PQC.Proof.SubIdle

#print axioms Sparkle.IP.PQC.Proof.SubIdle.we_idle_hold
#print axioms Sparkle.IP.PQC.Proof.SubIdle.we_idle_done
#print axioms Sparkle.IP.PQC.Proof.SubIdle.ws_idle_hold
#print axioms Sparkle.IP.PQC.Proof.SubIdle.ws_idle_done
#print axioms Sparkle.IP.PQC.Proof.SubIdle.ws_idle_ctl
#print axioms Sparkle.IP.PQC.Proof.SubIdle.wp_idle_hold
#print axioms Sparkle.IP.PQC.Proof.SubIdle.wp_idle_done
#print axioms Sparkle.IP.PQC.Proof.SubIdle.wp_idle_ctl
#print axioms Sparkle.IP.PQC.Proof.SubIdle.ws_idle_latch
