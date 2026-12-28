/-
  IP.PQC.Proof.ForsPhases — FORS outside hash request windows (notes/pqc/shared-sponge.md, section 15.8): steps that
  read none of their inputs (`f_det`: not idle and no hash request running — this covers the launch cycles, the D / J /
  EV / EV2 / NX / TN / FE states and the whole of the non-hash operations copy and write, which make no sponge
  request), the idle steps that read only the command (`f_idle_det`) and hold otherwise (`f_idle_hold`), and the start
  of a hash request window (`launch_step`).
-/
import IP.PQC.Proof.ForsRequest

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- The command of an idle cycle: `start` with `treeIn` / `leafIn` / `nTIn`, `loadEn` with `loadData`, `loadIdxEn` with
    `loadIdx` (everything else 0). -/
def cmdX (x : FInV) : FInV :=
  ⟨x.start, x.loadEn, (if x.loadEn then x.loadData else 0#8), x.loadIdxEn, (if x.loadIdxEn then x.loadIdx else 0#10),
   (if x.start then x.treeIn else 0#64), (if x.start then x.leafIn else 0#32), (if x.start then x.nTIn else 0#5),
   0#12, false, false, 0#8, false⟩

macro "fall" : tactic => `(tactic| simp [fn_stR, fn_launchR, fn_opRunR, fn_freshR, fn_kindR, fn_segR, fn_srcR, fn_addrR, fn_remR, fn_curR, fn_adrsSh, fn_idxsR, fn_treeR, fn_leafR, fn_nTR, fn_cR, fn_qR, fn_jR, fn_ptrR, fn_zR, fn_iR, fn_lptrR, fn_typeR, fn_wptrR, fn_wtgtR, fn_skipR, fn_sbWR, fn_sWenR, fn_sDataR, fn_doneR, fn_okR, fn_wpR, fn_pPR, fn_pSR,
  fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, fl_wrActive, fl_segEndM, fl_accept, fl_acceptHash, fl_accM, fl_inValidS, fl_segEnd, fl_opDone, fl_capCur,
  fl_capSec, fl_copyCur, fl_rotCur, fl_rotP, fl_rotS, fl_ldP, fl_ldI, fl_pN, fl_sN, fl_kSEC, fl_kLEAF, fl_kNODE,
  fl_kROOTS, fl_kCOPY, fl_kWR, vmux, cmdX, *])

macro "fproj1" : tactic => `(tactic| simp only [nrmL, Prod.mk.injEq, fr_stR_fP, fr_launchR_fP, fr_opRunR_fP, fr_freshR_fP, fr_kindR_fP, fr_segR_fP, fr_srcR_fP, fr_addrR_fP, fr_remR_fP, fr_curR_fP, fr_adrsSh_fP, fr_idxsR_fP, fr_treeR_fP, fr_leafR_fP, fr_nTR_fP, fr_cR_fP, fr_qR_fP, fr_jR_fP, fr_ptrR_fP, fr_zR_fP, fr_iR_fP, fr_lptrR_fP, fr_typeR_fP, fr_wptrR_fP, fr_wtgtR_fP, fr_skipR_fP, fr_sbWR_fP, fr_sWenR_fP, fr_sDataR_fP, fr_doneR_fP, fr_okR_fP, fr_wpR_fP, fr_pPR_fP, fr_pSR_fP, fr_stR_nrm, fr_launchR_nrm, fr_opRunR_nrm, fr_freshR_nrm, fr_kindR_nrm, fr_segR_nrm, fr_srcR_nrm, fr_addrR_nrm, fr_remR_nrm, fr_curR_nrm, fr_adrsSh_nrm, fr_idxsR_nrm, fr_treeR_nrm, fr_leafR_nrm, fr_nTR_nrm, fr_cR_nrm, fr_qR_nrm, fr_jR_nrm, fr_ptrR_nrm, fr_zR_nrm, fr_iR_nrm, fr_lptrR_nrm, fr_typeR_nrm, fr_wptrR_nrm, fr_wtgtR_nrm, fr_skipR_nrm, fr_sbWR_nrm, fr_sWenR_nrm, fr_sDataR_nrm, fr_doneR_nrm, fr_okR_nrm, fr_wpR_nrm, fr_pPR_nrm, fr_pSR_nrm])

/-- The request register after a step. -/
theorem req_step (s : FSt) (x : FInV) :
    fReq (fP s x) = ((fr_launchR s && fl_isHash s) || (!x.dn && fReq s)) := by
  simp only [fReq, fP_C, clNext]
  cases fr_launchR s && fl_isHash s <;> cases x.dn <;> simp

theorem ds_step (s : FSt) (x : FInV) (h : (fr_launchR s && fl_isHash s) = false) :
    fDs (fP s x) = fDs s ∧ fLen (fP s x) = fLen s := by
  simp only [fDs, fLen, fP_C, clNext, h]; exact ⟨rfl, rfl⟩

/-- From a W state the next state is a W or a D state (never IDLE). -/
theorem w_next_ne0 (s : FSt) (x : FInV) (hW : fIsW s) : fn_stR s x ≠ 0#6 := by
  rcases hW with h|h|h|h|h|h|h|h|h <;> cases hd : fl_opDone s x <;> simp [fn_stR, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux, h, hd]

/-- A pending secBuf write never meets the idle state. -/
theorem sw_noidle (s : FSt) (x : FInV) (hI : InvF s) (h : fn_sWenR s x = true) : fn_stR s x ≠ 0#6 := by
  simp only [fn_sWenR, fl_capSec, band_def, Bool.and_eq_true] at h
  exact w_next_ne0 s x (hI.op h.1.1.2).1

set_option maxHeartbeats 4000000 in
/-- (busy, no hash request running) THE STEP READS NO INPUT (up to `nrm`; the port gives no `done`). -/
theorem f_det (s : FSt) (x : FInV) (hst : fr_stR s ≠ 0#6) (hr : (fr_opRunR s && fl_isHash s) = false)
    (hdn : x.dn = false) : nrm (fP s x) = nrm (fP s noX) := by
  have hid : fl_isIDLE s = false := by simp [fl_isIDLE, hst]
  by_cases ho : fr_opRunR s = true
  · have hh : fl_isHash s = false := by simpa [ho] using hr
    have hk : fr_kindR s = 4#3 ∨ fr_kindR s = 5#3 := by
      simp only [fl_isHash, fl_kCOPY, fl_kWR, bnot_def, band_def, Bool.and_eq_false_iff, Bool.not_eq_false',
        beq_iff_eq] at hh
      exact hh
    rcases hk with hk | hk
    · apply nrm_eq
      · fproj1; fall
      · simp [clNext, hdn]
      · rfl
      · rfl
      · rfl
      · funext a; simp [hid]
    · apply nrm_eq
      · fproj1; fall
      · simp [clNext, hdn]
      · rfl
      · rfl
      · rfl
      · funext a; simp [hid]
  · have ho' : fr_opRunR s = false := by simpa using ho
    apply nrm_eq
    · fproj1; fall
    · simp [clNext, hdn]
    · rfl
    · rfl
    · rfl
    · funext a; simp [hid]

set_option maxHeartbeats 4000000 in
/-- (idle, nothing running) THE STEP READS ONLY THE COMMAND. -/
theorem f_idle_det (s : FSt) (x : FInV) (hst : fr_stR s = 0#6) (hla : fr_launchR s = false)
    (hop : fr_opRunR s = false) (hdn : x.dn = false) : nrm (fP s x) = nrm (fP s (cmdX x)) := by
  apply nrm_eq
  · fproj1
    cases h1 : x.start <;> cases h2 : x.loadEn <;> cases h3 : x.loadIdxEn <;> fall
  · simp [clNext, hla, hdn, cmdX]
  · rfl
  · rfl
  · rfl
  · funext a; cases h2 : x.loadEn <;> simp [fl_isIDLE, hst, cmdX, h2]

set_option maxHeartbeats 4000000 in
/-- (idle, nothing running, no pending write) Without a command the state holds (up to `nrm`). -/
theorem f_idle_hold (s : FSt) (x : FInV) (hst : fr_stR s = 0#6) (hla : fr_launchR s = false)
    (hop : fr_opRunR s = false) (hsw : fr_sWenR s = false) (hreq : fReq s = false) (hs : x.start = false)
    (hl : x.loadEn = false) (hli : x.loadIdxEn = false) (hdn : x.dn = false) : nrm (fP s x) = nrm s := by
  apply nrm_eq
  · fproj1; fall
  · simp only [fReq] at hreq
    simp only [fP_C, clNext, hla, hdn, Bool.false_and, Bool.false_eq_true, ite_false, hreq]
    rw [← hreq]
  · funext a; simp [hsw]
  · funext a; simp [fl_wrActive, hop]
  · funext a; simp [fl_wrActive, hop]
  · funext a; simp [fl_isIDLE, hst, hl]

/-- From a hash launch (no `done`): the next state starts a request window (waiting, no pending write, `req` up). -/
theorem launch_step (s : FSt) (x : FInV) (hI : InvF s) (hla : fr_launchR s = true) (hh : fl_isHash s = true)
    (hdn : x.dn = false) : fWait (fP s x) ∧ fr_sWenR (fP s x) = false ∧ fReq (fP s x) = true := by
  obtain ⟨hW, hop⟩ := hI.la hla
  obtain ⟨hk, hl, hdr, hst⟩ := w_step s x hW
  have hod : fl_opDone s x = false := by simp [fl_opDone, vmux, hh, hdn]
  refine ⟨⟨by unfold fIsW; rw [fr_stR_fP, hst hod]; exact hW, ?_, hl, ?_, hdr⟩, ?_, ?_⟩
  · rw [fr_opRunR_fP, opRun_step, hla]; rfl
  · rw [isHash_of_kind s x hk, hh]
  · simp [fn_sWenR, fl_capSec, hop]
  · rw [req_step, hla, hh]; rfl

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_det
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_idle_det
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_idle_hold
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.launch_step
