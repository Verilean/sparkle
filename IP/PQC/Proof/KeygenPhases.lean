/-
  IP.PQC.Proof.KeygenPhases — keygen outside hash request windows (notes/pqc/shared-sponge.md, section 15.9): steps that
  read none of their inputs (`k_det`: not idle and no hash request running — this covers the launch states and launch
  cycles, the D / LF / ND_I / CH_C / FE states and the whole of the non-hash operations copy and write, which make no
  sponge request), the idle steps that read only the command (`k_idle_det`; the idle read port's `rdLevel` / `rdIdx` /
  `rdByte` go only into `addrR`, which `nrm` ignores there) and hold otherwise (`k_idle_hold`), and the start of a hash
  request window (`launch_step`).
-/
import IP.PQC.Proof.KeygenRequest

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- The command of an idle cycle: `start` with `bIn`, `loadEn` with `loadData` (everything else 0). -/
def cmdX (x : KInV) : KInV :=
  ⟨x.start, (if x.start then x.bIn else 0#4), x.loadEn, (if x.loadEn then x.loadData else 0#8), 0#5, 0#10, 0#5,
   false, false, 0#8, false⟩

macro "kall" : tactic => `(tactic| simp [kn_stR, kn_launchR, kn_opRunR, kn_freshR, kn_kindR, kn_segR, kn_srcR, kn_addrR, kn_remR, kn_curR, kn_pR, kn_adrsSh, kn_layerR, kn_leafR, kn_typeR, kn_w2R, kn_hR, kn_ptrR, kn_wptrR, kn_wptr2R, kn_rd2R, kn_prevR, kn_cntR, kn_bR, kn_ocntR, kn_sWenR, kn_sWen2R, kn_sDataR, kn_doneR, kn_kBankR, kn_kWBankR, kn_wpR, kn_pSR,
  kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, kl_wrActive, kl_wEn, kl_segEndM, kl_accept, kl_acceptHash, kl_accM, kl_inValidS, kl_segEnd, kl_opDone, kl_outV,
  kl_capCur, kl_capM1, kl_capM2, kl_capP, kl_copyCur, kl_rotCur, kl_rotP, kl_rotS, kl_ldS, kl_sN, kl_wptr2Nx,
  kl_kSEC, kl_kCHAIN, kl_kPKH, kl_kCOPY, kl_kWR, kl_kKEYS, kl_kNODE, kl_kSUR, kl_kFOLD, kl_isIDLE_kP, clrA_kP, lnextV,
  clrA, lnext_eq, vmux, cmdX, *])

macro "kproj1" : tactic => `(tactic| simp only [nrmL, Prod.mk.injEq, kr_stR_kP, kr_launchR_kP, kr_opRunR_kP, kr_freshR_kP, kr_kindR_kP, kr_segR_kP, kr_srcR_kP, kr_addrR_kP, kr_remR_kP, kr_curR_kP, kr_pR_kP, kr_adrsSh_kP, kr_layerR_kP, kr_leafR_kP, kr_typeR_kP, kr_w2R_kP, kr_hR_kP, kr_ptrR_kP, kr_wptrR_kP, kr_wptr2R_kP, kr_rd2R_kP, kr_prevR_kP, kr_cntR_kP, kr_bR_kP, kr_ocntR_kP, kr_sWenR_kP, kr_sWen2R_kP, kr_sDataR_kP, kr_doneR_kP, kr_kBankR_kP, kr_kWBankR_kP, kr_wpR_kP, kr_pSR_kP])

/-- The request register after a step. -/
theorem req_step (s : KSt) (x : KInV) :
    kReq (kP s x) = ((kr_launchR s && kl_isHash s) || (!x.dn && kReq s)) := by
  simp only [kReq, kP_C, clNext]
  cases kr_launchR s && kl_isHash s <;> cases x.dn <;> simp

theorem ds_step (s : KSt) (x : KInV) (h : (kr_launchR s && kl_isHash s) = false) :
    kDs (kP s x) = kDs s ∧ kLen (kP s x) = kLen s := by
  simp only [kDs, kLen, kP_C, clNext, h]; exact ⟨rfl, rfl⟩

/-- From a W state the next state is a W or a D state (never IDLE). -/
theorem w_next_ne0 (s : KSt) (x : KInV) (hW : kIsW s) : kn_stR s x ≠ 0#6 := by
  rcases hW with h|h|h|h|h|h|h|h|h <;> cases hd : kl_opDone s x <;> simp [kn_stR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux, h, hd]

/-- A pending write never meets the idle state. -/
theorem sw_noidle (s : KSt) (x : KInV) (hI : InvK s) (h : kn_sWenR s x = true) : kn_stR s x ≠ 0#6 := by
  simp only [kn_sWenR, kl_capM1, kl_outV, band_def, Bool.and_eq_true] at h
  exact w_next_ne0 s x (hI.op h.1.2).1

theorem sw2_noidle (s : KSt) (x : KInV) (hI : InvK s) (h : kn_sWen2R s x = true) : kn_stR s x ≠ 0#6 := by
  simp only [kn_sWen2R, kl_capM2, kl_outV, band_def, Bool.and_eq_true] at h
  exact w_next_ne0 s x (hI.op h.1.2).1

set_option maxHeartbeats 8000000 in
/-- (busy, no hash request running) THE STEP READS NO INPUT (up to `nrm`; the port gives no `done`). -/
theorem k_det (s : KSt) (x : KInV) (hst : kr_stR s ≠ 0#6) (hr : (kr_opRunR s && kl_isHash s) = false)
    (hdn : x.dn = false) : nrm (kP s x) = nrm (kP s noX) := by
  have hid : kl_isIDLE s = false := by simp [kl_isIDLE, hst]
  by_cases ho : kr_opRunR s = true
  · have hh : kl_isHash s = false := by simpa [ho] using hr
    have hk : kr_kindR s = 3#4 ∨ kr_kindR s = 4#4 := by
      simp only [kl_isHash, kl_kCOPY, kl_kWR, bnot_def, band_def, Bool.and_eq_false_iff, Bool.not_eq_false',
        beq_iff_eq] at hh
      exact hh
    rcases hk with hk | hk
    · apply nrm_eq
      · kproj1; kall
      · simp [clNext, hdn]
      all_goals (funext a; simp [hid])
    · apply nrm_eq
      · kproj1; kall
      · simp [clNext, hdn]
      all_goals (funext a; simp [hid])
  · have ho' : kr_opRunR s = false := by simpa using ho
    apply nrm_eq
    · kproj1; kall
    · simp [clNext, hdn]
    all_goals (funext a; simp [hid])

set_option maxHeartbeats 8000000 in
/-- (idle, nothing running) THE STEP READS ONLY THE COMMAND. -/
theorem k_idle_det (s : KSt) (x : KInV) (hst : kr_stR s = 0#6) (hla : kr_launchR s = false)
    (hop : kr_opRunR s = false) (hdn : x.dn = false) : nrm (kP s x) = nrm (kP s (cmdX x)) := by
  apply nrm_eq
  · kproj1
    cases h1 : x.start <;> cases h2 : x.loadEn <;> kall
  · simp [clNext, hla, hdn, cmdX]
  · rfl
  · rfl
  · rfl
  · rfl
  · funext a; cases h2 : x.loadEn <;> simp [kl_isIDLE, hst, cmdX, h2]

set_option maxHeartbeats 8000000 in
/-- (idle, nothing running, no pending write) Without a command the state holds (up to `nrm`). -/
theorem k_idle_hold (s : KSt) (x : KInV) (hst : kr_stR s = 0#6) (hla : kr_launchR s = false)
    (hop : kr_opRunR s = false) (hsw : kr_sWenR s = false) (hsw2 : kr_sWen2R s = false)
    (hkwb : kr_kWBankR s = (kr_wptr2R s).extractLsb' 14 2) (hreq : kReq s = false) (hs : x.start = false)
    (hl : x.loadEn = false) (hdn : x.dn = false) : nrm (kP s x) = nrm s := by
  apply nrm_eq
  · kproj1; kall; simp [and3]
  · simp only [kReq] at hreq
    simp only [kP_C, clNext, hla, hdn, Bool.false_and, Bool.false_eq_true, ite_false, hreq]
    rw [← hreq]
  · funext a; simp [hsw, kl_wEn, kl_wrActive, hop]
  · funext a; simp [hsw2]
  · funext a; simp [hsw2]
  · funext a; simp [hsw2]
  · funext a; simp [kl_isIDLE, hst, hl]

/-- From a hash launch (no `done`): the next state starts a request window (waiting, no pending write, `LatK`,
    `req` up). -/
theorem launch_step (s : KSt) (x : KInV) (hI : InvK s) (hla : kr_launchR s = true) (hh : kl_isHash s = true)
    (hdn : x.dn = false) : kWait (kP s x) ∧ kr_sWenR (kP s x) = false ∧ kr_sWen2R (kP s x) = false ∧
      LatK (kP s x) ∧ kReq (kP s x) = true := by
  obtain ⟨hW, hop⟩ := hI.la hla
  obtain ⟨hk, hl, hdr, hst⟩ := w_step s x hW
  have hod : kl_opDone s x = false := by simp [kl_opDone, vmux, hh, hdn]
  refine ⟨⟨by unfold kIsW; rw [kr_stR_kP, hst hod]; exact hW, ?_, hl, ?_, hdr⟩, ?_, ?_, latK_launch s x hla, ?_⟩
  · rw [kr_opRunR_kP, opRun_step, hla]; rfl
  · rw [isHash_of_kind s x hk, hh]
  · simp [kn_sWenR, kl_capM1, kl_outV, hop]
  · simp [kn_sWen2R, kl_capM2, kl_outV, hop]
  · rw [req_step, hla, hh]; rfl

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_det
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_idle_det
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_idle_hold
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.launch_step
