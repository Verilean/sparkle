/-
  IP.PQC.Proof.KeygenEvents — one cycle of keygen while a hash operation waits on the sponge, by port event
  (notes/pqc/shared-sponge.md, section 15.9). Up to `nrm`, the next state depends on the cycle only through the event:
  an accepted byte, no event, an output byte, an output byte with `done`. The canonical form of each step starts
  from `settle s` (the pending scratch / kept writes committed, `freshR` set): the accept bubble and the lazy commits.
-/
import IP.PQC.Proof.KeygenCongr

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- A hash operation waits on the sponge: a W state, the operation running, no launch pulse, a hash kind, no done
    pulse. -/
def kWait (s : KSt) : Prop :=
  kIsW s ∧ kr_opRunR s = true ∧ kr_launchR s = false ∧ kl_isHash s = true ∧ kr_doneR s = false

/-- Canonical inputs of the port events (every other input 0 / false). -/
def accX : KInV := ⟨false, 0#4, false, 0#8, 0#5, 0#10, 0#5, true, false, 0#8, false⟩
def noX : KInV := ⟨false, 0#4, false, 0#8, 0#5, 0#10, 0#5, false, false, 0#8, false⟩
def outX (b : BitVec 8) : KInV := ⟨false, 0#4, false, 0#8, 0#5, 0#10, 0#5, false, true, b, false⟩
def outDoneX (b : BitVec 8) : KInV := ⟨false, 0#4, false, 0#8, 0#5, 0#10, 0#5, false, true, b, true⟩

@[simp] theorem accX_start : accX.start = false := rfl
@[simp] theorem noX_start : noX.start = false := rfl
@[simp] theorem outX_start (b : BitVec 8) : (outX b).start = false := rfl
@[simp] theorem outDoneX_start (b : BitVec 8) : (outDoneX b).start = false := rfl
@[simp] theorem accX_bIn : accX.bIn = 0#4 := rfl
@[simp] theorem noX_bIn : noX.bIn = 0#4 := rfl
@[simp] theorem outX_bIn (b : BitVec 8) : (outX b).bIn = 0#4 := rfl
@[simp] theorem outDoneX_bIn (b : BitVec 8) : (outDoneX b).bIn = 0#4 := rfl
@[simp] theorem accX_loadEn : accX.loadEn = false := rfl
@[simp] theorem noX_loadEn : noX.loadEn = false := rfl
@[simp] theorem outX_loadEn (b : BitVec 8) : (outX b).loadEn = false := rfl
@[simp] theorem outDoneX_loadEn (b : BitVec 8) : (outDoneX b).loadEn = false := rfl
@[simp] theorem accX_loadData : accX.loadData = 0#8 := rfl
@[simp] theorem noX_loadData : noX.loadData = 0#8 := rfl
@[simp] theorem outX_loadData (b : BitVec 8) : (outX b).loadData = 0#8 := rfl
@[simp] theorem outDoneX_loadData (b : BitVec 8) : (outDoneX b).loadData = 0#8 := rfl
@[simp] theorem accX_rdLevel : accX.rdLevel = 0#5 := rfl
@[simp] theorem noX_rdLevel : noX.rdLevel = 0#5 := rfl
@[simp] theorem outX_rdLevel (b : BitVec 8) : (outX b).rdLevel = 0#5 := rfl
@[simp] theorem outDoneX_rdLevel (b : BitVec 8) : (outDoneX b).rdLevel = 0#5 := rfl
@[simp] theorem accX_rdIdx : accX.rdIdx = 0#10 := rfl
@[simp] theorem noX_rdIdx : noX.rdIdx = 0#10 := rfl
@[simp] theorem outX_rdIdx (b : BitVec 8) : (outX b).rdIdx = 0#10 := rfl
@[simp] theorem outDoneX_rdIdx (b : BitVec 8) : (outDoneX b).rdIdx = 0#10 := rfl
@[simp] theorem accX_rdByte : accX.rdByte = 0#5 := rfl
@[simp] theorem noX_rdByte : noX.rdByte = 0#5 := rfl
@[simp] theorem outX_rdByte (b : BitVec 8) : (outX b).rdByte = 0#5 := rfl
@[simp] theorem outDoneX_rdByte (b : BitVec 8) : (outDoneX b).rdByte = 0#5 := rfl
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

macro "kwin" : tactic => `(tactic| simp [kn_stR, kn_launchR, kn_opRunR, kn_freshR, kn_kindR, kn_segR, kn_srcR, kn_addrR, kn_remR, kn_curR, kn_pR, kn_adrsSh, kn_layerR, kn_leafR, kn_typeR, kn_w2R, kn_hR, kn_ptrR, kn_wptrR, kn_wptr2R, kn_rd2R, kn_prevR, kn_cntR, kn_bR, kn_ocntR, kn_sWenR, kn_sWen2R, kn_sDataR, kn_doneR, kn_kBankR, kn_kWBankR, kn_wpR, kn_pSR,
  kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, kl_wrActive, kl_wEn, kl_segEndM, kl_accept, kl_segEnd, kl_opDone, kl_outV, kl_capCur, kl_capM1, kl_capM2,
  kl_capP, kl_copyCur, kl_rotCur, kl_rotP, kl_rotS, kl_ldS, kl_sN, kl_wptr2Nx, kl_isIDLE_kP, clrA_kP, lnextV, clrA,
  lnext_eq, vmux, *])

theorem wait_settle (s : KSt) : kWait (settle s) ↔ kWait s := by
  simp only [kWait, kIsW, kr_stR_settle, kr_opRunR_settle, kr_launchR_settle, kl_isHash_settle, kr_doneR_settle]

/-- In a waiting state `addrR` is live (not cleared by `nrm`). -/
theorem wait_clrA {s : KSt} (h : kWait s) : clrA s = false := by
  obtain ⟨hW, -, hla, -⟩ := h
  simp [clrA, w_notidle s hW, hla, w_lnext hW]

/-- Waiting is kept by every cycle without `done`. -/
theorem wait_step (s : KSt) (x : KInV) (hw : kWait s) (hdn : x.dn = false) : kWait (kP s x) := by
  obtain ⟨hW, hop, hla, hh, hd⟩ := hw
  obtain ⟨hk, hl, hdr, hst⟩ := w_step s x hW
  have hod : kl_opDone s x = false := by simp [kl_opDone, vmux, hh, hdn]
  refine ⟨by unfold kIsW; rw [kr_stR_kP, hst hod]; exact hW, ?_, hl, ?_, hdr⟩
  · rw [kr_opRunR_kP, opRun_step, hla, hod, hop]; rfl
  · rw [isHash_of_kind s x hk, hh]

set_option maxHeartbeats 8000000 in
/-- (E2) No event: the step is `settle`. -/
theorem k_noev (s : KSt) (x : KInV) (hw : kWait s) (hacc : (kl_inValidS s && x.rdy) = false)
    (hov : x.ov = false) (hdn : x.dn = false) : nrm (kP s x) = nrm (settle s) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hacc' : kl_acceptHash s x = false := hacc
  have hM : kl_accM s x = false := hacc
  have hk : kl_kCOPY s = false ∧ kl_kWR s = false := by simpa [kl_isHash] using hh
  apply nrm_eq
  · kproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> kwin <;> rfl
  · simp [clNext, hla, hdn]
  · funext a; simp [kl_wEn, kl_wData, kl_wrActive, vmux, hop, hk.2]
  · funext a; simp
  · funext a; simp
  · funext a; simp
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [kl_isIDLE, h]

set_option maxHeartbeats 8000000 in
/-- (E1) An accepted byte: the step is the canonical accept from `settle s`. -/
theorem k_acc (s : KSt) (x : KInV) (hw : kWait s) (hv : kl_inValidS s = true) (hr : x.rdy = true)
    (hov : x.ov = false) (hdn : x.dn = false) : nrm (kP s x) = nrm (kP (settle s) accX) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : kl_acceptHash s x = true := by simp [kl_acceptHash, hv, hr]
  have hM : kl_accM s x = true := hA
  have hv2 : kl_inValidS (settle s) = true := by
    simp [kl_inValidS, kl_freshEff, hop, hh]
  have hA2 : kl_acceptHash (settle s) accX = true := by simp [kl_acceptHash, hv2]
  have hM2 : kl_accM (settle s) accX = true := hA2
  have hk : kl_kCOPY s = false ∧ kl_kWR s = false := by simpa [kl_isHash] using hh
  apply nrm_eq
  · kproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> kwin <;> rfl
  · simp [clNext, hla, hdn]
  · funext a; simp [kl_wEn, kl_wData, kl_wrActive, vmux, hop, hk.2]
  · funext a; simp
  · funext a; simp
  · funext a; simp
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [kl_isIDLE, h]

set_option maxHeartbeats 8000000 in
/-- (E3) An output byte without `done` (nothing accepted): the canonical output step from `settle s`. -/
theorem k_out (s : KSt) (x : KInV) (hw : kWait s) (hacc : (kl_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = false) : nrm (kP s x) = nrm (kP (settle s) (outX x.ob)) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : kl_acceptHash s x = false := hacc
  have hM : kl_accM s x = false := hacc
  have hA2 : kl_acceptHash (settle s) (outX x.ob) = false := by simp [kl_acceptHash]
  have hM2 : kl_accM (settle s) (outX x.ob) = false := hA2
  have hk : kl_kCOPY s = false ∧ kl_kWR s = false := by simpa [kl_isHash] using hh
  apply nrm_eq
  · kproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> kwin <;> rfl
  · simp [clNext, hla, hdn]
  · funext a; simp [kl_wEn, kl_wData, kl_wrActive, vmux, hop, hk.2]
  · funext a; simp
  · funext a; simp
  · funext a; simp
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [kl_isIDLE, h]

set_option maxHeartbeats 8000000 in
/-- (E4) The output byte with `done`: the canonical step from `settle s`. -/
theorem k_outdone (s : KSt) (x : KInV) (hw : kWait s) (hacc : (kl_inValidS s && x.rdy) = false)
    (hov : x.ov = true) (hdn : x.dn = true) : nrm (kP s x) = nrm (kP (settle s) (outDoneX x.ob)) := by
  obtain ⟨hst, hop, hla, hh, hd⟩ := hw
  have hA : kl_acceptHash s x = false := hacc
  have hM : kl_accM s x = false := hacc
  have hA2 : kl_acceptHash (settle s) (outDoneX x.ob) = false := by simp [kl_acceptHash]
  have hM2 : kl_accM (settle s) (outDoneX x.ob) = false := hA2
  have hk : kl_kCOPY s = false ∧ kl_kWR s = false := by simpa [kl_isHash] using hh
  apply nrm_eq
  · kproj
    rcases hst with h|h|h|h|h|h|h|h|h <;> kwin <;> rfl
  · simp [clNext, hla, hdn]
  · funext a; simp [kl_wEn, kl_wData, kl_wrActive, vmux, hop, hk.2]
  · funext a; simp
  · funext a; simp
  · funext a; simp
  · funext a; rcases hst with h|h|h|h|h|h|h|h|h <;> simp [kl_isIDLE, h]

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.wait_step
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_noev
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_acc
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_out
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_outdone