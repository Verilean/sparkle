/-
  IP.PQC.Proof.ForsEvents — one cycle of FORS while a hash operation waits on the sponge, by port event
  (notes/pqc/shared-sponge.md, section 15.8). Up to `nrm`, the next state depends on the cycle only through the event:
  an accepted byte, no event, an output byte, an output byte with `done`. The canonical form of each step starts
  from `settle s` (the pending secBuf write committed, `freshR` set): the accept bubble and the lazy commit.
-/
import IP.PQC.Proof.ForsCongr

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- A hash operation waits on the sponge: a W state, the operation running, no launch pulse, a hash kind, no done
    pulse. -/
def fWait (s : FSt) : Prop :=
  fIsW s ∧ fr_opRunR s = true ∧ fr_launchR s = false ∧ fl_isHash s = true ∧ fr_doneR s = false

/-- Canonical inputs of the port events (every other input 0 / false). -/
def accX : FInV := ⟨false, false, 0#8, false, 0#10, 0#64, 0#32, 0#5, 0#12, true, false, 0#8, false⟩
def noX : FInV := ⟨false, false, 0#8, false, 0#10, 0#64, 0#32, 0#5, 0#12, false, false, 0#8, false⟩
def outX (b : BitVec 8) : FInV := ⟨false, false, 0#8, false, 0#10, 0#64, 0#32, 0#5, 0#12, false, true, b, false⟩
def outDoneX (b : BitVec 8) : FInV := ⟨false, false, 0#8, false, 0#10, 0#64, 0#32, 0#5, 0#12, false, true, b, true⟩

@[simp] theorem accX_start : accX.start = false := rfl
@[simp] theorem noX_start : noX.start = false := rfl
@[simp] theorem outX_start (b : BitVec 8) : (outX b).start = false := rfl
@[simp] theorem outDoneX_start (b : BitVec 8) : (outDoneX b).start = false := rfl
@[simp] theorem accX_loadEn : accX.loadEn = false := rfl
@[simp] theorem noX_loadEn : noX.loadEn = false := rfl
@[simp] theorem outX_loadEn (b : BitVec 8) : (outX b).loadEn = false := rfl
@[simp] theorem outDoneX_loadEn (b : BitVec 8) : (outDoneX b).loadEn = false := rfl
@[simp] theorem accX_loadData : accX.loadData = 0#8 := rfl
@[simp] theorem noX_loadData : noX.loadData = 0#8 := rfl
@[simp] theorem outX_loadData (b : BitVec 8) : (outX b).loadData = 0#8 := rfl
@[simp] theorem outDoneX_loadData (b : BitVec 8) : (outDoneX b).loadData = 0#8 := rfl
@[simp] theorem accX_loadIdxEn : accX.loadIdxEn = false := rfl
@[simp] theorem noX_loadIdxEn : noX.loadIdxEn = false := rfl
@[simp] theorem outX_loadIdxEn (b : BitVec 8) : (outX b).loadIdxEn = false := rfl
@[simp] theorem outDoneX_loadIdxEn (b : BitVec 8) : (outDoneX b).loadIdxEn = false := rfl
@[simp] theorem accX_loadIdx : accX.loadIdx = 0#10 := rfl
@[simp] theorem noX_loadIdx : noX.loadIdx = 0#10 := rfl
@[simp] theorem outX_loadIdx (b : BitVec 8) : (outX b).loadIdx = 0#10 := rfl
@[simp] theorem outDoneX_loadIdx (b : BitVec 8) : (outDoneX b).loadIdx = 0#10 := rfl
@[simp] theorem accX_treeIn : accX.treeIn = 0#64 := rfl
@[simp] theorem noX_treeIn : noX.treeIn = 0#64 := rfl
@[simp] theorem outX_treeIn (b : BitVec 8) : (outX b).treeIn = 0#64 := rfl
@[simp] theorem outDoneX_treeIn (b : BitVec 8) : (outDoneX b).treeIn = 0#64 := rfl
@[simp] theorem accX_leafIn : accX.leafIn = 0#32 := rfl
@[simp] theorem noX_leafIn : noX.leafIn = 0#32 := rfl
@[simp] theorem outX_leafIn (b : BitVec 8) : (outX b).leafIn = 0#32 := rfl
@[simp] theorem outDoneX_leafIn (b : BitVec 8) : (outDoneX b).leafIn = 0#32 := rfl
@[simp] theorem accX_nTIn : accX.nTIn = 0#5 := rfl
@[simp] theorem noX_nTIn : noX.nTIn = 0#5 := rfl
@[simp] theorem outX_nTIn (b : BitVec 8) : (outX b).nTIn = 0#5 := rfl
@[simp] theorem outDoneX_nTIn (b : BitVec 8) : (outDoneX b).nTIn = 0#5 := rfl
@[simp] theorem accX_rdAddr : accX.rdAddr = 0#12 := rfl
@[simp] theorem noX_rdAddr : noX.rdAddr = 0#12 := rfl
@[simp] theorem outX_rdAddr (b : BitVec 8) : (outX b).rdAddr = 0#12 := rfl
@[simp] theorem outDoneX_rdAddr (b : BitVec 8) : (outDoneX b).rdAddr = 0#12 := rfl
@[simp] theorem accX_rdy : accX.rdy = true := rfl
@[simp] theorem noX_rdy : noX.rdy = false := rfl
@[simp] theorem outX_rdy (b : BitVec 8) : (outX b).rdy = false := rfl
@[simp] theorem outDoneX_rdy (b : BitVec 8) : (outDoneX b).rdy = false := rfl
@[simp] theorem accX_ov : accX.ov = false := rfl
@[simp] theorem noX_ov : noX.ov = false := rfl
@[simp] theorem outX_ov (b : BitVec 8) : (outX b).ov = true := rfl
@[simp] theorem outDoneX_ov (b : BitVec 8) : (outDoneX b).ov = true := rfl
@[simp] theorem accX_ob : accX.ob = 0#8 := rfl
@[simp] theorem noX_ob : noX.ob = 0#8 := rfl
@[simp] theorem outX_ob (b : BitVec 8) : (outX b).ob = b := rfl
@[simp] theorem outDoneX_ob (b : BitVec 8) : (outDoneX b).ob = b := rfl
@[simp] theorem accX_dn : accX.dn = false := rfl
@[simp] theorem noX_dn : noX.dn = false := rfl
@[simp] theorem outX_dn (b : BitVec 8) : (outX b).dn = false := rfl
@[simp] theorem outDoneX_dn (b : BitVec 8) : (outDoneX b).dn = true := rfl

macro "fwin" : tactic => `(tactic| simp [fn_stR, fn_launchR, fn_opRunR, fn_freshR, fn_kindR, fn_segR, fn_srcR, fn_addrR, fn_remR, fn_curR, fn_adrsSh, fn_idxsR, fn_treeR, fn_leafR, fn_nTR, fn_cR, fn_qR, fn_jR, fn_ptrR, fn_zR, fn_iR, fn_lptrR, fn_typeR, fn_wptrR, fn_wtgtR, fn_skipR, fn_sbWR, fn_sWenR, fn_sDataR, fn_doneR, fn_okR, fn_wpR, fn_pPR, fn_pSR,
  fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, fl_wrActive, fl_segEndM, fl_accept, fl_segEnd, fl_opDone, fl_capCur, fl_capSec, fl_copyCur, fl_rotCur,
  fl_rotP, fl_rotS, fl_ldP, fl_ldI, fl_pN, fl_sN, vmux, *])

macro "fproj" : tactic => `(tactic| simp only [nrmL, Prod.mk.injEq, fr_stR_fP, fr_launchR_fP, fr_opRunR_fP, fr_freshR_fP, fr_kindR_fP, fr_segR_fP, fr_srcR_fP, fr_addrR_fP, fr_remR_fP, fr_curR_fP, fr_adrsSh_fP, fr_idxsR_fP, fr_treeR_fP, fr_leafR_fP, fr_nTR_fP, fr_cR_fP, fr_qR_fP, fr_jR_fP, fr_ptrR_fP, fr_zR_fP, fr_iR_fP, fr_lptrR_fP, fr_typeR_fP, fr_wptrR_fP, fr_wtgtR_fP, fr_skipR_fP, fr_sbWR_fP, fr_sWenR_fP, fr_sDataR_fP, fr_doneR_fP, fr_okR_fP, fr_wpR_fP, fr_pPR_fP, fr_pSR_fP, fr_stR_settle, fr_launchR_settle, fr_opRunR_settle, fr_freshR_settle, fr_kindR_settle, fr_segR_settle, fr_srcR_settle, fr_addrR_settle, fr_remR_settle, fr_curR_settle, fr_adrsSh_settle, fr_idxsR_settle, fr_treeR_settle, fr_leafR_settle, fr_nTR_settle, fr_cR_settle, fr_qR_settle, fr_jR_settle, fr_ptrR_settle, fr_zR_settle, fr_iR_settle, fr_lptrR_settle, fr_typeR_settle, fr_wptrR_settle, fr_wtgtR_settle, fr_skipR_settle, fr_sbWR_settle, fr_sWenR_settle, fr_sDataR_settle, fr_doneR_settle, fr_okR_settle, fr_wpR_settle, fr_pPR_settle, fr_pSR_settle])

theorem wait_settle (s : FSt) : fWait (settle s) ↔ fWait s := by
  simp only [fWait, fIsW, fr_stR_settle, fr_opRunR_settle, fr_launchR_settle, fl_isHash_settle, fr_doneR_settle]

/-- Waiting is kept by every cycle without `done`. -/
theorem wait_step (s : FSt) (x : FInV) (hw : fWait s) (hdn : x.dn = false) : fWait (fP s x) := by
  obtain ⟨hW, hop, hla, hh, hd⟩ := hw
  obtain ⟨hk, hl, hdr, hst⟩ := w_step s x hW
  have hod : fl_opDone s x = false := by simp [fl_opDone, vmux, hh, hdn]
  refine ⟨by unfold fIsW; rw [fr_stR_fP, hst hod]; exact hW, ?_, hl, ?_, hdr⟩
  · rw [fr_opRunR_fP, opRun_step, hla, hod, hop]; rfl
  · rw [isHash_of_kind s x hk, hh]

set_option maxHeartbeats 4000000 in
/-- (E2) No event: the step is `settle`. -/
theorem f_noev (s : FSt) (x : FInV) (hw : fWait s) (hacc : (fl_inValidS s && x.rdy) = false)
    (hov : x.ov = false) (hdn : x.dn = false) : nrm (fP s x) = nrm (settle s) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hacc' : fl_acceptHash s x = false := hacc
  have hM : fl_accM s x = false := hacc
  have hk : fl_kCOPY s = false ∧ fl_kWR s = false := by simpa [fl_isHash] using hh
  apply nrm_eq
  · fproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> fwin
  · simp [clNext, hla, hdn]
  · rfl
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [fl_isIDLE, h]

set_option maxHeartbeats 4000000 in
/-- (E1) An accepted byte: the step is the canonical accept from `settle s`. -/
theorem f_acc (s : FSt) (x : FInV) (hw : fWait s) (hv : fl_inValidS s = true) (hr : x.rdy = true)
    (hov : x.ov = false) (hdn : x.dn = false) : nrm (fP s x) = nrm (fP (settle s) accX) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : fl_acceptHash s x = true := by simp [fl_acceptHash, hv, hr]
  have hM : fl_accM s x = true := hA
  have hv2 : fl_inValidS (settle s) = true := by
    simp [fl_inValidS, fl_freshEff, hop, hh]
  have hA2 : fl_acceptHash (settle s) accX = true := by simp [fl_acceptHash, hv2]
  have hM2 : fl_accM (settle s) accX = true := hA2
  have hk : fl_kCOPY s = false ∧ fl_kWR s = false := by simpa [fl_isHash] using hh
  apply nrm_eq
  · fproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> fwin
  · simp [clNext, hla, hdn]
  · funext a; simp
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [fl_isIDLE, h]

set_option maxHeartbeats 4000000 in
/-- (E3) An output byte without `done` (nothing accepted): the canonical output step from `settle s`. -/
theorem f_out (s : FSt) (x : FInV) (hw : fWait s) (hacc : (fl_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = false) : nrm (fP s x) = nrm (fP (settle s) (outX x.ob)) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : fl_acceptHash s x = false := hacc
  have hM : fl_accM s x = false := hacc
  have hA2 : fl_acceptHash (settle s) (outX x.ob) = false := by simp [fl_acceptHash]
  have hM2 : fl_accM (settle s) (outX x.ob) = false := hA2
  have hk : fl_kCOPY s = false ∧ fl_kWR s = false := by simpa [fl_isHash] using hh
  apply nrm_eq
  · fproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> fwin
  · simp [clNext, hla, hdn]
  · funext a; simp
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [fl_isIDLE, h]

set_option maxHeartbeats 4000000 in
/-- (E4) The output byte with `done`: the canonical step from `settle s`. -/
theorem f_outdone (s : FSt) (x : FInV) (hw : fWait s) (hacc : (fl_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = true) : nrm (fP s x) = nrm (fP (settle s) (outDoneX x.ob)) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : fl_acceptHash s x = false := hacc
  have hM : fl_accM s x = false := hacc
  have hA2 : fl_acceptHash (settle s) (outDoneX x.ob) = false := by simp [fl_acceptHash]
  have hM2 : fl_accM (settle s) (outDoneX x.ob) = false := hA2
  have hk : fl_kCOPY s = false ∧ fl_kWR s = false := by simpa [fl_isHash] using hh
  apply nrm_eq
  · fproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> fwin
  · simp [clNext, hla, hdn]
  · funext a; simp
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; simp [fl_wrActive, hop, hk.2]
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [fl_isIDLE, h]

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.wait_step
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_noev
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_acc
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_out
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_outdone
