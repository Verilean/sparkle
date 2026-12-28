/-
  IP.PQC.Proof.KeygenCongr — `nrm` is a congruence for one keygen step (`k_congr`, notes/pqc/shared-sponge.md, section
  15.9): no step reads `sDataR` without a pending write, the done pulse, `kBankR`, the kept / S latches, `freshR` while
  idle, or `addrR` while `clrA`; the scratch latch only in the copy. Also `settle`, the offered pair `kOffer`, the
  relation `KSim`.
-/
import IP.PQC.Proof.KeygenSim

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

@[simp] theorem nrm_C (s : KSt) : (nrm s).C = s.C := rfl
@[simp] theorem nrm_Mscr (s : KSt) : (nrm s).Mscr = s.Mscr := rfl
@[simp] theorem nrm_Mk0 (s : KSt) : (nrm s).Mk0 = s.Mk0 := rfl
@[simp] theorem nrm_Mk1 (s : KSt) : (nrm s).Mk1 = s.Mk1 := rfl
@[simp] theorem nrm_Mk2 (s : KSt) : (nrm s).Mk2 = s.Mk2 := rfl
@[simp] theorem nrm_Mps (s : KSt) : (nrm s).Mps = s.Mps := rfl
@[simp] theorem kr_stR_nrm (s : KSt) : kr_stR (nrm s) = kr_stR s := rfl
@[simp] theorem kr_launchR_nrm (s : KSt) : kr_launchR (nrm s) = kr_launchR s := rfl
@[simp] theorem kr_opRunR_nrm (s : KSt) : kr_opRunR (nrm s) = kr_opRunR s := rfl
@[simp] theorem kr_freshR_nrm (s : KSt) : kr_freshR (nrm s) = (if kl_isIDLE s then true else kr_freshR s) := rfl
@[simp] theorem kr_kindR_nrm (s : KSt) : kr_kindR (nrm s) = kr_kindR s := rfl
@[simp] theorem kr_segR_nrm (s : KSt) : kr_segR (nrm s) = kr_segR s := rfl
@[simp] theorem kr_srcR_nrm (s : KSt) : kr_srcR (nrm s) = kr_srcR s := rfl
@[simp] theorem kr_addrR_nrm (s : KSt) : kr_addrR (nrm s) = (if clrA s then 0#16 else kr_addrR s) := rfl
@[simp] theorem kr_remR_nrm (s : KSt) : kr_remR (nrm s) = kr_remR s := rfl
@[simp] theorem kr_curR_nrm (s : KSt) : kr_curR (nrm s) = kr_curR s := rfl
@[simp] theorem kr_pR_nrm (s : KSt) : kr_pR (nrm s) = kr_pR s := rfl
@[simp] theorem kr_adrsSh_nrm (s : KSt) : kr_adrsSh (nrm s) = kr_adrsSh s := rfl
@[simp] theorem kr_layerR_nrm (s : KSt) : kr_layerR (nrm s) = kr_layerR s := rfl
@[simp] theorem kr_leafR_nrm (s : KSt) : kr_leafR (nrm s) = kr_leafR s := rfl
@[simp] theorem kr_typeR_nrm (s : KSt) : kr_typeR (nrm s) = kr_typeR s := rfl
@[simp] theorem kr_w2R_nrm (s : KSt) : kr_w2R (nrm s) = kr_w2R s := rfl
@[simp] theorem kr_hR_nrm (s : KSt) : kr_hR (nrm s) = kr_hR s := rfl
@[simp] theorem kr_ptrR_nrm (s : KSt) : kr_ptrR (nrm s) = kr_ptrR s := rfl
@[simp] theorem kr_wptrR_nrm (s : KSt) : kr_wptrR (nrm s) = kr_wptrR s := rfl
@[simp] theorem kr_wptr2R_nrm (s : KSt) : kr_wptr2R (nrm s) = kr_wptr2R s := rfl
@[simp] theorem kr_rd2R_nrm (s : KSt) : kr_rd2R (nrm s) = kr_rd2R s := rfl
@[simp] theorem kr_prevR_nrm (s : KSt) : kr_prevR (nrm s) = kr_prevR s := rfl
@[simp] theorem kr_cntR_nrm (s : KSt) : kr_cntR (nrm s) = kr_cntR s := rfl
@[simp] theorem kr_bR_nrm (s : KSt) : kr_bR (nrm s) = kr_bR s := rfl
@[simp] theorem kr_ocntR_nrm (s : KSt) : kr_ocntR (nrm s) = kr_ocntR s := rfl
@[simp] theorem kr_sWenR_nrm (s : KSt) : kr_sWenR (nrm s) = kr_sWenR s := rfl
@[simp] theorem kr_sWen2R_nrm (s : KSt) : kr_sWen2R (nrm s) = kr_sWen2R s := rfl
@[simp] theorem kr_sDataR_nrm (s : KSt) : kr_sDataR (nrm s) = (if kr_sWenR s || kr_sWen2R s then kr_sDataR s else 0#8) := rfl
@[simp] theorem kr_doneR_nrm (s : KSt) : kr_doneR (nrm s) = false := rfl
@[simp] theorem kr_kBankR_nrm (s : KSt) : kr_kBankR (nrm s) = 0#2 := rfl
@[simp] theorem kr_kWBankR_nrm (s : KSt) : kr_kWBankR (nrm s) = kr_kWBankR s := rfl
@[simp] theorem kr_wpR_nrm (s : KSt) : kr_wpR (nrm s) = kr_wpR s := rfl
@[simp] theorem kr_pSR_nrm (s : KSt) : kr_pSR (nrm s) = kr_pSR s := rfl
theorem kl_isIDLE_nrm (s : KSt) : kl_isIDLE (nrm s) = kl_isIDLE s := rfl
@[simp] theorem clrA_nrm (s : KSt) : clrA (nrm s) = clrA s := rfl
@[simp] theorem lnext_nrm (s : KSt) : lnext (nrm s) = lnext s := rfl
theorem kl_isIDLE_kP (s : KSt) (x : KInV) : kl_isIDLE (kP s x) = (kn_stR s x == 0#6) := rfl

/-- The launch-pulse condition as a function of `stR` and `hR`. -/
def lnextV (st : BitVec 6) (h : BitVec 10) : Bool :=
  (st == 1#6) || (st == 4#6) || (st == 7#6) || (st == 13#6) || (st == 16#6) || (st == 21#6) || (st == 24#6) ||
    (st == 27#6) || ((st == 10#6) && !(h == 15#10))

theorem lnext_eq (s : KSt) : lnext s = lnextV (kr_stR s) (kr_hR s) := rfl

theorem clrA_kP (s : KSt) (x : KInV) :
    clrA (kP s x) = ((kn_stR s x == 0#6) || kn_launchR s x || lnextV (kn_stR s x) (kn_hR s x)) := rfl

theorem nrmL_kP (s : KSt) (x : KInV) : nrmL (kP s x) = (kn_stR s x, kn_launchR s x, kn_opRunR s x, (if kl_isIDLE (kP s x) then true else kn_freshR s x), kn_kindR s x, kn_segR s x, kn_srcR s x, (if clrA (kP s x) then 0#16 else kn_addrR s x), kn_remR s x, kn_curR s x, kn_pR s x, kn_adrsSh s x, kn_layerR s x, kn_leafR s x, kn_typeR s x, kn_w2R s x, kn_hR s x, kn_ptrR s x, kn_wptrR s x, kn_wptr2R s x, kn_rd2R s x, kn_prevR s x, kn_cntR s x, kn_bR s x, kn_ocntR s x, kn_sWenR s x, kn_sWen2R s x, (if kn_sWenR s x || kn_sWen2R s x then kn_sDataR s x else 0#8), false, 0#2, kn_kWBankR s x, kn_wpR s x, kn_pSR s x, ()) := rfl

/-- The register part of the state after a step, up to `nrm`, from the next values: the 28 registers `nrm` keeps
    as they are, and the three it keeps conditionally (`freshR`, `addrR`, `sDataR`). -/
theorem nrmL_kP_eq {s s' : KSt} {x x' : KInV}
    (h_stR : kn_stR s x = kn_stR s' x')
    (h_launchR : kn_launchR s x = kn_launchR s' x')
    (h_opRunR : kn_opRunR s x = kn_opRunR s' x')
    (h_kindR : kn_kindR s x = kn_kindR s' x')
    (h_segR : kn_segR s x = kn_segR s' x')
    (h_srcR : kn_srcR s x = kn_srcR s' x')
    (h_remR : kn_remR s x = kn_remR s' x')
    (h_curR : kn_curR s x = kn_curR s' x')
    (h_pR : kn_pR s x = kn_pR s' x')
    (h_adrsSh : kn_adrsSh s x = kn_adrsSh s' x')
    (h_layerR : kn_layerR s x = kn_layerR s' x')
    (h_leafR : kn_leafR s x = kn_leafR s' x')
    (h_typeR : kn_typeR s x = kn_typeR s' x')
    (h_w2R : kn_w2R s x = kn_w2R s' x')
    (h_hR : kn_hR s x = kn_hR s' x')
    (h_ptrR : kn_ptrR s x = kn_ptrR s' x')
    (h_wptrR : kn_wptrR s x = kn_wptrR s' x')
    (h_wptr2R : kn_wptr2R s x = kn_wptr2R s' x')
    (h_rd2R : kn_rd2R s x = kn_rd2R s' x')
    (h_prevR : kn_prevR s x = kn_prevR s' x')
    (h_cntR : kn_cntR s x = kn_cntR s' x')
    (h_bR : kn_bR s x = kn_bR s' x')
    (h_ocntR : kn_ocntR s x = kn_ocntR s' x')
    (h_sWenR : kn_sWenR s x = kn_sWenR s' x')
    (h_sWen2R : kn_sWen2R s x = kn_sWen2R s' x')
    (h_kWBankR : kn_kWBankR s x = kn_kWBankR s' x')
    (h_wpR : kn_wpR s x = kn_wpR s' x')
    (h_pSR : kn_pSR s x = kn_pSR s' x')
    (h_freshR : (if kl_isIDLE (kP s x) then true else kn_freshR s x) =
      (if kl_isIDLE (kP s' x') then true else kn_freshR s' x'))
    (h_addrR : (if clrA (kP s x) then 0#16 else kn_addrR s x) = (if clrA (kP s' x') then 0#16 else kn_addrR s' x'))
    (h_sDataR : (if kn_sWenR s x || kn_sWen2R s x then kn_sDataR s x else 0#8) =
      (if kn_sWenR s' x' || kn_sWen2R s' x' then kn_sDataR s' x' else 0#8)) :
    nrmL (kP s x) = nrmL (kP s' x') := by
  rw [nrmL_kP, nrmL_kP]
  rw [h_freshR, h_addrR, h_sDataR, h_stR, h_launchR, h_opRunR, h_kindR, h_segR, h_srcR, h_remR, h_curR, h_pR, h_adrsSh, h_layerR, h_leafR, h_typeR, h_w2R, h_hR, h_ptrR, h_wptrR, h_wptr2R, h_rd2R, h_prevR, h_cntR, h_bR, h_ocntR, h_sWenR, h_sWen2R, h_kWBankR, h_wpR, h_pSR]

theorem nrm_eq {s s' : KSt} (hL : nrmL s = nrmL s') (hC : s.C = s'.C) (h1 : s.Mscr = s'.Mscr)
    (h2 : s.Mk0 = s'.Mk0) (h3 : s.Mk1 = s'.Mk1) (h4 : s.Mk2 = s'.Mk2) (h5 : s.Mps = s'.Mps) : nrm s = nrm s' := by
  simp only [nrm, hL, hC, h1, h2, h3, h4, h5]

theorem ite_eq_of {α : Type} {c : Bool} {z a b : α} (h : c = false → a = b) :
    (if c = true then z else a) = (if c = true then z else b) := by
  cases c
  · simp [h rfl]
  · rfl

/-! ## `nrm` is a congruence for one step -/

/-- The state with only the ignored parts cleared that a non-idle step does not read; the scratch latch is kept when
    the step consumes it (`copyCur`, the copy scratch -> cur). -/
def cD (s : KSt) (x : KInV) : KSt :=
  ⟨csL s, s.C, s.Mscr, s.Mk0, s.Mk1, s.Mk2, s.Mps, (if kl_copyCur s x then s.Dscr else 0#8), 0#8, 0#8, 0#8, 0#8⟩

/-- `cD` without the scratch latch (the lets do not read latches). -/
def cD0 (s : KSt) : KSt := ⟨csL s, s.C, s.Mscr, s.Mk0, s.Mk1, s.Mk2, s.Mps, 0#8, 0#8, 0#8, 0#8, 0#8⟩

@[simp] theorem kr_stR_cD (s : KSt) (y : KInV) : kr_stR (cD s y) = kr_stR s := rfl
@[simp] theorem kr_launchR_cD (s : KSt) (y : KInV) : kr_launchR (cD s y) = kr_launchR s := rfl
@[simp] theorem kr_opRunR_cD (s : KSt) (y : KInV) : kr_opRunR (cD s y) = kr_opRunR s := rfl
@[simp] theorem kr_freshR_cD (s : KSt) (y : KInV) : kr_freshR (cD s y) = kr_freshR s := rfl
@[simp] theorem kr_kindR_cD (s : KSt) (y : KInV) : kr_kindR (cD s y) = kr_kindR s := rfl
@[simp] theorem kr_segR_cD (s : KSt) (y : KInV) : kr_segR (cD s y) = kr_segR s := rfl
@[simp] theorem kr_srcR_cD (s : KSt) (y : KInV) : kr_srcR (cD s y) = kr_srcR s := rfl
@[simp] theorem kr_addrR_cD (s : KSt) (y : KInV) : kr_addrR (cD s y) = (if clrA s then 0#16 else kr_addrR s) := rfl
@[simp] theorem kr_remR_cD (s : KSt) (y : KInV) : kr_remR (cD s y) = kr_remR s := rfl
@[simp] theorem kr_curR_cD (s : KSt) (y : KInV) : kr_curR (cD s y) = kr_curR s := rfl
@[simp] theorem kr_pR_cD (s : KSt) (y : KInV) : kr_pR (cD s y) = kr_pR s := rfl
@[simp] theorem kr_adrsSh_cD (s : KSt) (y : KInV) : kr_adrsSh (cD s y) = kr_adrsSh s := rfl
@[simp] theorem kr_layerR_cD (s : KSt) (y : KInV) : kr_layerR (cD s y) = kr_layerR s := rfl
@[simp] theorem kr_leafR_cD (s : KSt) (y : KInV) : kr_leafR (cD s y) = kr_leafR s := rfl
@[simp] theorem kr_typeR_cD (s : KSt) (y : KInV) : kr_typeR (cD s y) = kr_typeR s := rfl
@[simp] theorem kr_w2R_cD (s : KSt) (y : KInV) : kr_w2R (cD s y) = kr_w2R s := rfl
@[simp] theorem kr_hR_cD (s : KSt) (y : KInV) : kr_hR (cD s y) = kr_hR s := rfl
@[simp] theorem kr_ptrR_cD (s : KSt) (y : KInV) : kr_ptrR (cD s y) = kr_ptrR s := rfl
@[simp] theorem kr_wptrR_cD (s : KSt) (y : KInV) : kr_wptrR (cD s y) = kr_wptrR s := rfl
@[simp] theorem kr_wptr2R_cD (s : KSt) (y : KInV) : kr_wptr2R (cD s y) = kr_wptr2R s := rfl
@[simp] theorem kr_rd2R_cD (s : KSt) (y : KInV) : kr_rd2R (cD s y) = kr_rd2R s := rfl
@[simp] theorem kr_prevR_cD (s : KSt) (y : KInV) : kr_prevR (cD s y) = kr_prevR s := rfl
@[simp] theorem kr_cntR_cD (s : KSt) (y : KInV) : kr_cntR (cD s y) = kr_cntR s := rfl
@[simp] theorem kr_bR_cD (s : KSt) (y : KInV) : kr_bR (cD s y) = kr_bR s := rfl
@[simp] theorem kr_ocntR_cD (s : KSt) (y : KInV) : kr_ocntR (cD s y) = kr_ocntR s := rfl
@[simp] theorem kr_sWenR_cD (s : KSt) (y : KInV) : kr_sWenR (cD s y) = kr_sWenR s := rfl
@[simp] theorem kr_sWen2R_cD (s : KSt) (y : KInV) : kr_sWen2R (cD s y) = kr_sWen2R s := rfl
@[simp] theorem kr_sDataR_cD (s : KSt) (y : KInV) : kr_sDataR (cD s y) = (if kr_sWenR s || kr_sWen2R s then kr_sDataR s else 0#8) := rfl
@[simp] theorem kr_doneR_cD (s : KSt) (y : KInV) : kr_doneR (cD s y) = false := rfl
@[simp] theorem kr_kBankR_cD (s : KSt) (y : KInV) : kr_kBankR (cD s y) = 0#2 := rfl
@[simp] theorem kr_kWBankR_cD (s : KSt) (y : KInV) : kr_kWBankR (cD s y) = kr_kWBankR s := rfl
@[simp] theorem kr_wpR_cD (s : KSt) (y : KInV) : kr_wpR (cD s y) = kr_wpR s := rfl
@[simp] theorem kr_pSR_cD (s : KSt) (y : KInV) : kr_pSR (cD s y) = kr_pSR s := rfl
theorem kl_isIDLE_cD (s : KSt) (y : KInV) : kl_isIDLE (cD s y) = kl_isIDLE s := rfl
theorem kl_isIDLE_cD0 (s : KSt) : kl_isIDLE (cD0 s) = kl_isIDLE s := rfl
theorem kl_isKY_L_cD (s : KSt) (y : KInV) : kl_isKY_L (cD s y) = kl_isKY_L s := rfl
theorem kl_isKY_L_cD0 (s : KSt) : kl_isKY_L (cD0 s) = kl_isKY_L s := rfl
theorem kl_isKY_W_cD (s : KSt) (y : KInV) : kl_isKY_W (cD s y) = kl_isKY_W s := rfl
theorem kl_isKY_W_cD0 (s : KSt) : kl_isKY_W (cD0 s) = kl_isKY_W s := rfl
theorem kl_isKY_D_cD (s : KSt) (y : KInV) : kl_isKY_D (cD s y) = kl_isKY_D s := rfl
theorem kl_isKY_D_cD0 (s : KSt) : kl_isKY_D (cD0 s) = kl_isKY_D s := rfl
theorem kl_isSEC_L_cD (s : KSt) (y : KInV) : kl_isSEC_L (cD s y) = kl_isSEC_L s := rfl
theorem kl_isSEC_L_cD0 (s : KSt) : kl_isSEC_L (cD0 s) = kl_isSEC_L s := rfl
theorem kl_isSEC_W_cD (s : KSt) (y : KInV) : kl_isSEC_W (cD s y) = kl_isSEC_W s := rfl
theorem kl_isSEC_W_cD0 (s : KSt) : kl_isSEC_W (cD0 s) = kl_isSEC_W s := rfl
theorem kl_isSEC_D_cD (s : KSt) (y : KInV) : kl_isSEC_D (cD s y) = kl_isSEC_D s := rfl
theorem kl_isSEC_D_cD0 (s : KSt) : kl_isSEC_D (cD0 s) = kl_isSEC_D s := rfl
theorem kl_isCC_L_cD (s : KSt) (y : KInV) : kl_isCC_L (cD s y) = kl_isCC_L s := rfl
theorem kl_isCC_L_cD0 (s : KSt) : kl_isCC_L (cD0 s) = kl_isCC_L s := rfl
theorem kl_isCC_W_cD (s : KSt) (y : KInV) : kl_isCC_W (cD s y) = kl_isCC_W s := rfl
theorem kl_isCC_W_cD0 (s : KSt) : kl_isCC_W (cD0 s) = kl_isCC_W s := rfl
theorem kl_isCC_D_cD (s : KSt) (y : KInV) : kl_isCC_D (cD s y) = kl_isCC_D s := rfl
theorem kl_isCC_D_cD0 (s : KSt) : kl_isCC_D (cD0 s) = kl_isCC_D s := rfl
theorem kl_isCH_C_cD (s : KSt) (y : KInV) : kl_isCH_C (cD s y) = kl_isCH_C s := rfl
theorem kl_isCH_C_cD0 (s : KSt) : kl_isCH_C (cD0 s) = kl_isCH_C s := rfl
theorem kl_isCH_W_cD (s : KSt) (y : KInV) : kl_isCH_W (cD s y) = kl_isCH_W s := rfl
theorem kl_isCH_W_cD0 (s : KSt) : kl_isCH_W (cD0 s) = kl_isCH_W s := rfl
theorem kl_isCH_D_cD (s : KSt) (y : KInV) : kl_isCH_D (cD s y) = kl_isCH_D s := rfl
theorem kl_isCH_D_cD0 (s : KSt) : kl_isCH_D (cD0 s) = kl_isCH_D s := rfl
theorem kl_isCW_L_cD (s : KSt) (y : KInV) : kl_isCW_L (cD s y) = kl_isCW_L s := rfl
theorem kl_isCW_L_cD0 (s : KSt) : kl_isCW_L (cD0 s) = kl_isCW_L s := rfl
theorem kl_isCW_W_cD (s : KSt) (y : KInV) : kl_isCW_W (cD s y) = kl_isCW_W s := rfl
theorem kl_isCW_W_cD0 (s : KSt) : kl_isCW_W (cD0 s) = kl_isCW_W s := rfl
theorem kl_isCW_D_cD (s : KSt) (y : KInV) : kl_isCW_D (cD s y) = kl_isCW_D s := rfl
theorem kl_isCW_D_cD0 (s : KSt) : kl_isCW_D (cD0 s) = kl_isCW_D s := rfl
theorem kl_isPK_L_cD (s : KSt) (y : KInV) : kl_isPK_L (cD s y) = kl_isPK_L s := rfl
theorem kl_isPK_L_cD0 (s : KSt) : kl_isPK_L (cD0 s) = kl_isPK_L s := rfl
theorem kl_isPK_W_cD (s : KSt) (y : KInV) : kl_isPK_W (cD s y) = kl_isPK_W s := rfl
theorem kl_isPK_W_cD0 (s : KSt) : kl_isPK_W (cD0 s) = kl_isPK_W s := rfl
theorem kl_isPK_D_cD (s : KSt) (y : KInV) : kl_isPK_D (cD s y) = kl_isPK_D s := rfl
theorem kl_isPK_D_cD0 (s : KSt) : kl_isPK_D (cD0 s) = kl_isPK_D s := rfl
theorem kl_isLF_cD (s : KSt) (y : KInV) : kl_isLF (cD s y) = kl_isLF s := rfl
theorem kl_isLF_cD0 (s : KSt) : kl_isLF (cD0 s) = kl_isLF s := rfl
theorem kl_isND_I_cD (s : KSt) (y : KInV) : kl_isND_I (cD s y) = kl_isND_I s := rfl
theorem kl_isND_I_cD0 (s : KSt) : kl_isND_I (cD0 s) = kl_isND_I s := rfl
theorem kl_isND_L_cD (s : KSt) (y : KInV) : kl_isND_L (cD s y) = kl_isND_L s := rfl
theorem kl_isND_L_cD0 (s : KSt) : kl_isND_L (cD0 s) = kl_isND_L s := rfl
theorem kl_isND_W_cD (s : KSt) (y : KInV) : kl_isND_W (cD s y) = kl_isND_W s := rfl
theorem kl_isND_W_cD0 (s : KSt) : kl_isND_W (cD0 s) = kl_isND_W s := rfl
theorem kl_isND_D_cD (s : KSt) (y : KInV) : kl_isND_D (cD s y) = kl_isND_D s := rfl
theorem kl_isND_D_cD0 (s : KSt) : kl_isND_D (cD0 s) = kl_isND_D s := rfl
theorem kl_isSU_L_cD (s : KSt) (y : KInV) : kl_isSU_L (cD s y) = kl_isSU_L s := rfl
theorem kl_isSU_L_cD0 (s : KSt) : kl_isSU_L (cD0 s) = kl_isSU_L s := rfl
theorem kl_isSU_W_cD (s : KSt) (y : KInV) : kl_isSU_W (cD s y) = kl_isSU_W s := rfl
theorem kl_isSU_W_cD0 (s : KSt) : kl_isSU_W (cD0 s) = kl_isSU_W s := rfl
theorem kl_isSU_D_cD (s : KSt) (y : KInV) : kl_isSU_D (cD s y) = kl_isSU_D s := rfl
theorem kl_isSU_D_cD0 (s : KSt) : kl_isSU_D (cD0 s) = kl_isSU_D s := rfl
theorem kl_isFO_L_cD (s : KSt) (y : KInV) : kl_isFO_L (cD s y) = kl_isFO_L s := rfl
theorem kl_isFO_L_cD0 (s : KSt) : kl_isFO_L (cD0 s) = kl_isFO_L s := rfl
theorem kl_isFO_W_cD (s : KSt) (y : KInV) : kl_isFO_W (cD s y) = kl_isFO_W s := rfl
theorem kl_isFO_W_cD0 (s : KSt) : kl_isFO_W (cD0 s) = kl_isFO_W s := rfl
theorem kl_isFO_D_cD (s : KSt) (y : KInV) : kl_isFO_D (cD s y) = kl_isFO_D s := rfl
theorem kl_isFO_D_cD0 (s : KSt) : kl_isFO_D (cD0 s) = kl_isFO_D s := rfl
theorem kl_isFE_cD (s : KSt) (y : KInV) : kl_isFE (cD s y) = kl_isFE s := rfl
theorem kl_isFE_cD0 (s : KSt) : kl_isFE (cD0 s) = kl_isFE s := rfl
theorem kl_kSEC_cD (s : KSt) (y : KInV) : kl_kSEC (cD s y) = kl_kSEC s := rfl
theorem kl_kSEC_cD0 (s : KSt) : kl_kSEC (cD0 s) = kl_kSEC s := rfl
theorem kl_kCHAIN_cD (s : KSt) (y : KInV) : kl_kCHAIN (cD s y) = kl_kCHAIN s := rfl
theorem kl_kCHAIN_cD0 (s : KSt) : kl_kCHAIN (cD0 s) = kl_kCHAIN s := rfl
theorem kl_kPKH_cD (s : KSt) (y : KInV) : kl_kPKH (cD s y) = kl_kPKH s := rfl
theorem kl_kPKH_cD0 (s : KSt) : kl_kPKH (cD0 s) = kl_kPKH s := rfl
theorem kl_kCOPY_cD (s : KSt) (y : KInV) : kl_kCOPY (cD s y) = kl_kCOPY s := rfl
theorem kl_kCOPY_cD0 (s : KSt) : kl_kCOPY (cD0 s) = kl_kCOPY s := rfl
theorem kl_kWR_cD (s : KSt) (y : KInV) : kl_kWR (cD s y) = kl_kWR s := rfl
theorem kl_kWR_cD0 (s : KSt) : kl_kWR (cD0 s) = kl_kWR s := rfl
theorem kl_kKEYS_cD (s : KSt) (y : KInV) : kl_kKEYS (cD s y) = kl_kKEYS s := rfl
theorem kl_kKEYS_cD0 (s : KSt) : kl_kKEYS (cD0 s) = kl_kKEYS s := rfl
theorem kl_kNODE_cD (s : KSt) (y : KInV) : kl_kNODE (cD s y) = kl_kNODE s := rfl
theorem kl_kNODE_cD0 (s : KSt) : kl_kNODE (cD0 s) = kl_kNODE s := rfl
theorem kl_kSUR_cD (s : KSt) (y : KInV) : kl_kSUR (cD s y) = kl_kSUR s := rfl
theorem kl_kSUR_cD0 (s : KSt) : kl_kSUR (cD0 s) = kl_kSUR s := rfl
theorem kl_kFOLD_cD (s : KSt) (y : KInV) : kl_kFOLD (cD s y) = kl_kFOLD s := rfl
theorem kl_kFOLD_cD0 (s : KSt) : kl_kFOLD (cD0 s) = kl_kFOLD s := rfl
theorem kl_isHash_cD (s : KSt) (y : KInV) : kl_isHash (cD s y) = kl_isHash s := rfl
theorem kl_isHash_cD0 (s : KSt) : kl_isHash (cD0 s) = kl_isHash s := rfl
theorem kl_srcMem_cD (s : KSt) (y : KInV) : kl_srcMem (cD s y) = kl_srcMem s := rfl
theorem kl_srcMem_cD0 (s : KSt) : kl_srcMem (cD0 s) = kl_srcMem s := rfl
theorem kl_freshEff_cD (s : KSt) (y : KInV) : kl_freshEff (cD s y) = kl_freshEff s := rfl
theorem kl_freshEff_cD0 (s : KSt) : kl_freshEff (cD0 s) = kl_freshEff s := rfl
theorem kl_adrsC_cD (s : KSt) (y : KInV) : kl_adrsC (cD s y) = kl_adrsC s := rfl
theorem kl_adrsC_cD0 (s : KSt) : kl_adrsC (cD0 s) = kl_adrsC s := rfl
theorem kl_segSel_cD (s : KSt) (y : KInV) : kl_segSel (cD s y) = kl_segSel s := rfl
theorem kl_segSel_cD0 (s : KSt) : kl_segSel (cD0 s) = kl_segSel s := rfl
theorem kl_desc_cD (s : KSt) (y : KInV) : kl_desc (cD s y) = kl_desc s := rfl
theorem kl_desc_cD0 (s : KSt) : kl_desc (cD0 s) = kl_desc s := rfl
theorem kl_dSrc_cD (s : KSt) (y : KInV) : kl_dSrc (cD s y) = kl_dSrc s := rfl
theorem kl_dSrc_cD0 (s : KSt) : kl_dSrc (cD0 s) = kl_dSrc s := rfl
theorem kl_dAddr_cD (s : KSt) (y : KInV) : kl_dAddr (cD s y) = kl_dAddr s := rfl
theorem kl_dAddr_cD0 (s : KSt) : kl_dAddr (cD0 s) = kl_dAddr s := rfl
theorem kl_dLen_cD (s : KSt) (y : KInV) : kl_dLen (cD s y) = kl_dLen s := rfl
theorem kl_dLen_cD0 (s : KSt) : kl_dLen (cD0 s) = kl_dLen s := rfl
theorem kl_lastIdx_cD (s : KSt) (y : KInV) : kl_lastIdx (cD s y) = kl_lastIdx s := rfl
theorem kl_lastIdx_cD0 (s : KSt) : kl_lastIdx (cD0 s) = kl_lastIdx s := rfl
theorem kl_isLastSeg_cD (s : KSt) (y : KInV) : kl_isLastSeg (cD s y) = kl_isLastSeg s := rfl
theorem kl_isLastSeg_cD0 (s : KSt) : kl_isLastSeg (cD0 s) = kl_isLastSeg s := rfl
theorem kl_wrActive_cD (s : KSt) (y : KInV) : kl_wrActive (cD s y) = kl_wrActive s := rfl
theorem kl_wrActive_cD0 (s : KSt) : kl_wrActive (cD0 s) = kl_wrActive s := rfl
theorem kl_wEn_cD (s : KSt) (y : KInV) : kl_wEn (cD s y) = kl_wEn s := rfl
theorem kl_wEn_cD0 (s : KSt) : kl_wEn (cD0 s) = kl_wEn s := rfl
theorem kl_kWA_cD (s : KSt) (y : KInV) : kl_kWA (cD s y) = kl_kWA s := rfl
theorem kl_kWA_cD0 (s : KSt) : kl_kWA (cD0 s) = kl_kWA s := rfl
theorem kl_accM_cD (s : KSt) (y x : KInV) : kl_accM (cD s y) x = kl_accM s x := rfl
theorem kl_accM_cD0 (s : KSt) (x : KInV) : kl_accM (cD0 s) x = kl_accM s x := rfl
theorem kl_segEndM_cD (s : KSt) (y x : KInV) : kl_segEndM (cD s y) x = kl_segEndM s x := rfl
theorem kl_segEndM_cD0 (s : KSt) (x : KInV) : kl_segEndM (cD0 s) x = kl_segEndM s x := rfl
theorem kl_srcN_cD (s : KSt) (y x : KInV) : kl_srcN (cD s y) x = kl_srcN s x := rfl
theorem kl_srcN_cD0 (s : KSt) (x : KInV) : kl_srcN (cD0 s) x = kl_srcN s x := rfl
theorem kl_sN_cD (s : KSt) (y x : KInV) : kl_sN (cD s y) x = kl_sN s x := rfl
theorem kl_sN_cD0 (s : KSt) (x : KInV) : kl_sN (cD0 s) x = kl_sN s x := rfl
theorem kl_inValidS_cD (s : KSt) (y : KInV) : kl_inValidS (cD s y) = kl_inValidS s := rfl
theorem kl_inValidS_cD0 (s : KSt) : kl_inValidS (cD0 s) = kl_inValidS s := rfl
theorem kl_inLastS_cD (s : KSt) (y : KInV) : kl_inLastS (cD s y) = kl_inLastS s := rfl
theorem kl_inLastS_cD0 (s : KSt) : kl_inLastS (cD0 s) = kl_inLastS s := rfl
theorem kl_sds_cD (s : KSt) (y : KInV) : kl_sds (cD s y) = kl_sds s := rfl
theorem kl_sds_cD0 (s : KSt) : kl_sds (cD0 s) = kl_sds s := rfl
theorem kl_spDs_cD (s : KSt) (y : KInV) : kl_spDs (cD s y) = kl_spDs s := rfl
theorem kl_spDs_cD0 (s : KSt) : kl_spDs (cD0 s) = kl_spDs s := rfl
theorem kl_surLen_cD (s : KSt) (y : KInV) : kl_surLen (cD s y) = kl_surLen s := rfl
theorem kl_surLen_cD0 (s : KSt) : kl_surLen (cD0 s) = kl_surLen s := rfl
theorem kl_spOutLen_cD (s : KSt) (y : KInV) : kl_spOutLen (cD s y) = kl_spOutLen s := rfl
theorem kl_spOutLen_cD0 (s : KSt) : kl_spOutLen (cD0 s) = kl_spOutLen s := rfl
theorem kl_acceptHash_cD (s : KSt) (y x : KInV) : kl_acceptHash (cD s y) x = kl_acceptHash s x := rfl
theorem kl_acceptHash_cD0 (s : KSt) (x : KInV) : kl_acceptHash (cD0 s) x = kl_acceptHash s x := rfl
theorem kl_accept_cD (s : KSt) (y x : KInV) : kl_accept (cD s y) x = kl_accept s x := rfl
theorem kl_accept_cD0 (s : KSt) (x : KInV) : kl_accept (cD0 s) x = kl_accept s x := rfl
theorem kl_segEnd_cD (s : KSt) (y x : KInV) : kl_segEnd (cD s y) x = kl_segEnd s x := rfl
theorem kl_segEnd_cD0 (s : KSt) (x : KInV) : kl_segEnd (cD0 s) x = kl_segEnd s x := rfl
theorem kl_opDone_cD (s : KSt) (y x : KInV) : kl_opDone (cD s y) x = kl_opDone s x := rfl
theorem kl_opDone_cD0 (s : KSt) (x : KInV) : kl_opDone (cD0 s) x = kl_opDone s x := rfl
theorem kl_outV_cD (s : KSt) (y x : KInV) : kl_outV (cD s y) x = kl_outV s x := rfl
theorem kl_outV_cD0 (s : KSt) (x : KInV) : kl_outV (cD0 s) x = kl_outV s x := rfl
theorem kl_capCur_cD (s : KSt) (y x : KInV) : kl_capCur (cD s y) x = kl_capCur s x := rfl
theorem kl_capCur_cD0 (s : KSt) (x : KInV) : kl_capCur (cD0 s) x = kl_capCur s x := rfl
theorem kl_capM1_cD (s : KSt) (y x : KInV) : kl_capM1 (cD s y) x = kl_capM1 s x := rfl
theorem kl_capM1_cD0 (s : KSt) (x : KInV) : kl_capM1 (cD0 s) x = kl_capM1 s x := rfl
theorem kl_capM2_cD (s : KSt) (y x : KInV) : kl_capM2 (cD s y) x = kl_capM2 s x := rfl
theorem kl_capM2_cD0 (s : KSt) (x : KInV) : kl_capM2 (cD0 s) x = kl_capM2 s x := rfl
theorem kl_capP_cD (s : KSt) (y x : KInV) : kl_capP (cD s y) x = kl_capP s x := rfl
theorem kl_capP_cD0 (s : KSt) (x : KInV) : kl_capP (cD0 s) x = kl_capP s x := rfl
theorem kl_copyCur_cD (s : KSt) (y x : KInV) : kl_copyCur (cD s y) x = kl_copyCur s x := rfl
theorem kl_copyCur_cD0 (s : KSt) (x : KInV) : kl_copyCur (cD0 s) x = kl_copyCur s x := rfl
theorem kl_rotCur_cD (s : KSt) (y x : KInV) : kl_rotCur (cD s y) x = kl_rotCur s x := rfl
theorem kl_rotCur_cD0 (s : KSt) (x : KInV) : kl_rotCur (cD0 s) x = kl_rotCur s x := rfl
theorem kl_rotP_cD (s : KSt) (y x : KInV) : kl_rotP (cD s y) x = kl_rotP s x := rfl
theorem kl_rotP_cD0 (s : KSt) (x : KInV) : kl_rotP (cD0 s) x = kl_rotP s x := rfl
theorem kl_rotS_cD (s : KSt) (y x : KInV) : kl_rotS (cD s y) x = kl_rotS s x := rfl
theorem kl_rotS_cD0 (s : KSt) (x : KInV) : kl_rotS (cD0 s) x = kl_rotS s x := rfl
theorem kl_ldS_cD (s : KSt) (y x : KInV) : kl_ldS (cD s y) x = kl_ldS s x := rfl
theorem kl_ldS_cD0 (s : KSt) (x : KInV) : kl_ldS (cD0 s) x = kl_ldS s x := rfl
theorem kl_lastLeaf_cD (s : KSt) (y : KInV) : kl_lastLeaf (cD s y) = kl_lastLeaf s := rfl
theorem kl_lastLeaf_cD0 (s : KSt) : kl_lastLeaf (cD0 s) = kl_lastLeaf s := rfl
theorem kl_lvlEnd_cD (s : KSt) (y : KInV) : kl_lvlEnd (cD s y) = kl_lvlEnd s := rfl
theorem kl_lvlEnd_cD0 (s : KSt) : kl_lvlEnd (cD0 s) = kl_lvlEnd s := rfl
theorem kl_zEqB_cD (s : KSt) (y : KInV) : kl_zEqB (cD s y) = kl_zEqB s := rfl
theorem kl_zEqB_cD0 (s : KSt) : kl_zEqB (cD0 s) = kl_zEqB s := rfl
theorem kl_bp1_cD (s : KSt) (y : KInV) : kl_bp1 (cD s y) = kl_bp1 s := rfl
theorem kl_bp1_cD0 (s : KSt) : kl_bp1 (cD0 s) = kl_bp1 s := rfl
theorem kl_dd_cD (s : KSt) (y x : KInV) : kl_dd (cD s y) x = kl_dd s x := rfl
theorem kl_dd_cD0 (s : KSt) (x : KInV) : kl_dd (cD0 s) x = kl_dd s x := rfl
theorem kl_off_cD (s : KSt) (y x : KInV) : kl_off (cD s y) x = kl_off s x := rfl
theorem kl_off_cD0 (s : KSt) (x : KInV) : kl_off (cD0 s) x = kl_off s x := rfl
theorem kl_isSurSel_cD (s : KSt) (y x : KInV) : kl_isSurSel (cD s y) x = kl_isSurSel s x := rfl
theorem kl_isSurSel_cD0 (s : KSt) (x : KInV) : kl_isSurSel (cD0 s) x = kl_isSurSel s x := rfl
theorem kl_mm_cD (s : KSt) (y x : KInV) : kl_mm (cD s y) x = kl_mm s x := rfl
theorem kl_mm_cD0 (s : KSt) (x : KInV) : kl_mm (cD0 s) x = kl_mm s x := rfl
theorem kl_mm16_cD (s : KSt) (y x : KInV) : kl_mm16 (cD s y) x = kl_mm16 s x := rfl
theorem kl_mm16_cD0 (s : KSt) (x : KInV) : kl_mm16 (cD0 s) x = kl_mm16 s x := rfl
theorem kl_mul20_cD (s : KSt) (y x : KInV) : kl_mul20 (cD s y) x = kl_mul20 s x := rfl
theorem kl_mul20_cD0 (s : KSt) (x : KInV) : kl_mul20 (cD0 s) x = kl_mul20 s x := rfl
theorem kl_rb16_cD (s : KSt) (y x : KInV) : kl_rb16 (cD s y) x = kl_rb16 s x := rfl
theorem kl_rb16_cD0 (s : KSt) (x : KInV) : kl_rb16 (cD0 s) x = kl_rb16 s x := rfl
theorem kl_rdMain_cD (s : KSt) (y x : KInV) : kl_rdMain (cD s y) x = kl_rdMain s x := rfl
theorem kl_rdMain_cD0 (s : KSt) (x : KInV) : kl_rdMain (cD0 s) x = kl_rdMain s x := rfl
theorem kl_rdAddr_cD (s : KSt) (y x : KInV) : kl_rdAddr (cD s y) x = kl_rdAddr s x := rfl
theorem kl_rdAddr_cD0 (s : KSt) (x : KInV) : kl_rdAddr (cD0 s) x = kl_rdAddr s x := rfl
theorem kl_wptr2Nx_cD (s : KSt) (y : KInV) : kl_wptr2Nx (cD s y) = kl_wptr2Nx s := rfl
theorem kl_wptr2Nx_cD0 (s : KSt) : kl_wptr2Nx (cD0 s) = kl_wptr2Nx s := rfl
theorem kn_stR_cD (s : KSt) (x : KInV) : kn_stR (cD s x) x = kn_stR s x := rfl
theorem kn_launchR_cD (s : KSt) (x : KInV) : kn_launchR (cD s x) x = kn_launchR s x := rfl
theorem kn_opRunR_cD (s : KSt) (x : KInV) : kn_opRunR (cD s x) x = kn_opRunR s x := rfl
theorem kn_freshR_cD (s : KSt) (x : KInV) : kn_freshR (cD s x) x = kn_freshR s x := rfl
theorem kn_kindR_cD (s : KSt) (x : KInV) : kn_kindR (cD s x) x = kn_kindR s x := rfl
theorem kn_segR_cD (s : KSt) (x : KInV) : kn_segR (cD s x) x = kn_segR s x := rfl
theorem kn_srcR_cD (s : KSt) (x : KInV) : kn_srcR (cD s x) x = kn_srcR s x := rfl
theorem kn_remR_cD (s : KSt) (x : KInV) : kn_remR (cD s x) x = kn_remR s x := rfl
theorem kn_pR_cD (s : KSt) (x : KInV) : kn_pR (cD s x) x = kn_pR s x := rfl
theorem kn_adrsSh_cD (s : KSt) (x : KInV) : kn_adrsSh (cD s x) x = kn_adrsSh s x := rfl
theorem kn_layerR_cD (s : KSt) (x : KInV) : kn_layerR (cD s x) x = kn_layerR s x := rfl
theorem kn_leafR_cD (s : KSt) (x : KInV) : kn_leafR (cD s x) x = kn_leafR s x := rfl
theorem kn_typeR_cD (s : KSt) (x : KInV) : kn_typeR (cD s x) x = kn_typeR s x := rfl
theorem kn_w2R_cD (s : KSt) (x : KInV) : kn_w2R (cD s x) x = kn_w2R s x := rfl
theorem kn_hR_cD (s : KSt) (x : KInV) : kn_hR (cD s x) x = kn_hR s x := rfl
theorem kn_ptrR_cD (s : KSt) (x : KInV) : kn_ptrR (cD s x) x = kn_ptrR s x := rfl
theorem kn_wptrR_cD (s : KSt) (x : KInV) : kn_wptrR (cD s x) x = kn_wptrR s x := rfl
theorem kn_wptr2R_cD (s : KSt) (x : KInV) : kn_wptr2R (cD s x) x = kn_wptr2R s x := rfl
theorem kn_rd2R_cD (s : KSt) (x : KInV) : kn_rd2R (cD s x) x = kn_rd2R s x := rfl
theorem kn_prevR_cD (s : KSt) (x : KInV) : kn_prevR (cD s x) x = kn_prevR s x := rfl
theorem kn_cntR_cD (s : KSt) (x : KInV) : kn_cntR (cD s x) x = kn_cntR s x := rfl
theorem kn_bR_cD (s : KSt) (x : KInV) : kn_bR (cD s x) x = kn_bR s x := rfl
theorem kn_ocntR_cD (s : KSt) (x : KInV) : kn_ocntR (cD s x) x = kn_ocntR s x := rfl
theorem kn_sWenR_cD (s : KSt) (x : KInV) : kn_sWenR (cD s x) x = kn_sWenR s x := rfl
theorem kn_sWen2R_cD (s : KSt) (x : KInV) : kn_sWen2R (cD s x) x = kn_sWen2R s x := rfl
theorem kn_sDataR_cD (s : KSt) (x : KInV) : kn_sDataR (cD s x) x = kn_sDataR s x := rfl
theorem kn_doneR_cD (s : KSt) (x : KInV) : kn_doneR (cD s x) x = kn_doneR s x := rfl
theorem kn_kWBankR_cD (s : KSt) (x : KInV) : kn_kWBankR (cD s x) x = kn_kWBankR s x := rfl
theorem kn_wpR_cD (s : KSt) (x : KInV) : kn_wpR (cD s x) x = kn_wpR s x := rfl
theorem kn_pSR_cD (s : KSt) (x : KInV) : kn_pSR (cD s x) x = kn_pSR s x := rfl
-- not clean: addrR, curR, kBankR
theorem kn_curR_cD (s : KSt) (x : KInV) : kn_curR (cD s x) x = kn_curR s x := by
  unfold kn_curR
  rw [kl_copyCur_cD]
  cases h : kl_copyCur s x
  · simp only [vmux, h, Bool.false_eq_true, ite_false]; rfl
  · have hd : (cD s x).Dscr = s.Dscr := by simp [cD, h]
    simp only [vmux, h, ite_true, hd]; rfl

theorem clrA_kP_cD (s : KSt) (x : KInV) : clrA (kP (cD s x) x) = clrA (kP s x) := by
  rw [clrA_kP, clrA_kP, kn_stR_cD, kn_launchR_cD, kn_hR_cD]

/-- (non-idle) The step from `s` and from `cD s x` agree up to `nrm`. -/
theorem nrm_kP_cD (s : KSt) (x : KInV) (hi : kl_isIDLE s = false) : nrm (kP s x) = nrm (kP (cD s x) x) := by
  apply nrm_eq
  · apply nrmL_kP_eq (kn_stR_cD s x).symm (kn_launchR_cD s x).symm (kn_opRunR_cD s x).symm (kn_kindR_cD s x).symm (kn_segR_cD s x).symm (kn_srcR_cD s x).symm (kn_remR_cD s x).symm (kn_curR_cD s x).symm (kn_pR_cD s x).symm (kn_adrsSh_cD s x).symm (kn_layerR_cD s x).symm (kn_leafR_cD s x).symm (kn_typeR_cD s x).symm (kn_w2R_cD s x).symm (kn_hR_cD s x).symm (kn_ptrR_cD s x).symm (kn_wptrR_cD s x).symm (kn_wptr2R_cD s x).symm (kn_rd2R_cD s x).symm (kn_prevR_cD s x).symm (kn_cntR_cD s x).symm (kn_bR_cD s x).symm (kn_ocntR_cD s x).symm (kn_sWenR_cD s x).symm (kn_sWen2R_cD s x).symm (kn_kWBankR_cD s x).symm (kn_wpR_cD s x).symm (kn_pSR_cD s x).symm
    · rw [kl_isIDLE_kP, kl_isIDLE_kP, kn_stR_cD, kn_freshR_cD]
    · rw [clrA_kP_cD]
      apply ite_eq_of
      intro hcl
      by_cases hA : clrA s = true
      · have hln : lnext s = false := by
          have : kr_launchR (kP s x) = false := by
            simp only [clrA, Bool.or_eq_false_iff] at hcl; exact hcl.1.2
          rw [kr_launchR_kP, kn_launchR_lnext] at this; exact this
        have hl : kr_launchR s = true := by
          simp only [clrA, hi, hln, Bool.false_or, Bool.or_false] at hA; exact hA
        rw [addr_step, addr_step]
        simp only [kr_launchR_cD, hl, Bool.true_or, ite_true]; rfl
      · have h' : clrA s = false := by simpa using hA
        unfold kn_addrR
        simp only [kr_addrR_cD, h', Bool.false_eq_true, ite_false]; rfl
    · rw [kn_sWenR_cD, kn_sWen2R_cD, kn_sDataR_cD]
  · rfl
  · funext a
    have hw : kl_wEn (cD s x) = kl_wEn s := rfl
    have hwd : kl_wEn s = true → kl_wData (cD s x) = kl_wData s := by
      intro h
      unfold kl_wData
      rw [kl_wrActive_cD]
      cases hr : kl_wrActive s
      · have hs : kr_sWenR s = true := by simpa [kl_wEn, hr] using h
        simp only [vmux, kr_sDataR_cD, hs, Bool.true_or, ite_true, hr, Bool.false_eq_true, ite_false]
      · simp only [vmux, hr, ite_true]; rfl
    simp only [kP_Mscr, hw]
    cases h : kl_wEn s
    · simp; rfl
    · simp only [hwd h]; rfl
  all_goals first
    | rfl
    | (funext a; simp only [kP_Mk0, kP_Mk1, kP_Mk2, kr_sWen2R_cD, kr_kWBankR_cD, kl_kWA_cD, kr_sDataR_cD]
       by_cases h : kr_sWen2R s = true <;> simp [h, cD])

set_option maxHeartbeats 8000000 in
/-- (idle, nothing running) The step from `s` and from `nrm s` agree up to `nrm`. -/
theorem nrm_kP_idle (s : KSt) (x : KInV) (hst : kr_stR s = 0#6) (hla : kr_launchR s = false)
    (hop : kr_opRunR s = false) : nrm (kP s x) = nrm (kP (nrm s) x) := by
  apply nrm_eq
  · apply nrmL_kP_eq
    all_goals (try simp [kn_stR, kn_launchR, kn_opRunR, kn_freshR, kn_kindR, kn_segR, kn_srcR, kn_addrR, kn_remR, kn_curR, kn_pR, kn_adrsSh, kn_layerR, kn_leafR, kn_typeR, kn_w2R, kn_hR, kn_ptrR, kn_wptrR, kn_wptr2R, kn_rd2R, kn_prevR, kn_cntR, kn_bR, kn_ocntR, kn_sWenR, kn_sWen2R, kn_sDataR, kn_doneR, kn_kBankR, kn_kWBankR, kn_wpR, kn_pSR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, kl_accept, kl_acceptHash, kl_inValidS, kl_accM, kl_segEnd, kl_segEndM, kl_copyCur, kl_rotCur, kl_rotP, kl_rotS, kl_capCur, kl_capM1, kl_capM2, kl_capP, kl_outV, kl_ldS, kl_opDone, kl_sN, kl_srcN, kl_wrActive, kl_wEn, kl_wptr2Nx, vmux, kr_stR_nrm, kr_launchR_nrm, kr_opRunR_nrm, kr_freshR_nrm, kr_kindR_nrm, kr_segR_nrm, kr_srcR_nrm, kr_addrR_nrm, kr_remR_nrm, kr_curR_nrm, kr_pR_nrm, kr_adrsSh_nrm, kr_layerR_nrm, kr_leafR_nrm, kr_typeR_nrm, kr_w2R_nrm, kr_hR_nrm, kr_ptrR_nrm, kr_wptrR_nrm, kr_wptr2R_nrm, kr_rd2R_nrm, kr_prevR_nrm, kr_cntR_nrm, kr_bR_nrm, kr_ocntR_nrm, kr_sWenR_nrm, kr_sWen2R_nrm, kr_sDataR_nrm, kr_doneR_nrm, kr_kBankR_nrm, kr_kWBankR_nrm, kr_wpR_nrm, kr_pSR_nrm, kl_isIDLE_kP, clrA_kP, lnextV, hst, hla, hop])
    all_goals rfl
  · rfl
  · funext a
    simp only [kP_Mscr, nrm_Mscr]
    by_cases h : kr_sWenR s = true <;> simp [kl_wEn, kl_wData, kl_wrActive, vmux, h, hop]
  all_goals (funext a; simp only [kP_Mk0, kP_Mk1, kP_Mk2, kP_Mps, nrm_Mk0, nrm_Mk1, nrm_Mk2, nrm_Mps]
             try (by_cases h : kr_sWen2R s = true <;> simp [h, kl_kWA, kl_isIDLE_nrm]))

/-- (E0) `nrm` IS A CONGRUENCE: two states equal up to `nrm` step to states equal up to `nrm` on the same input,
    provided an idle state has no launch pulse and no running operation (`InvK`) and, if the step consumes the
    scratch latch (the copy), the two latches agree. -/
theorem k_congr (s s' : KSt) (x : KInV) (h : nrm s = nrm s')
    (hid : kr_stR s = 0#6 → kr_launchR s = false ∧ kr_opRunR s = false)
    (hscr : kl_copyCur s x = true → s.Dscr = s'.Dscr) : nrm (kP s x) = nrm (kP s' x) := by
  have hst : kr_stR s = kr_stR s' := by have := congrArg kr_stR h; exact this
  have hla : kr_launchR s = kr_launchR s' := by have := congrArg kr_launchR h; exact this
  have hop : kr_opRunR s = kr_opRunR s' := by have := congrArg kr_opRunR h; exact this
  by_cases hi : kr_stR s = 0#6
  · obtain ⟨h1, h2⟩ := hid hi
    rw [nrm_kP_idle s x hi h1 h2, nrm_kP_idle s' x (hst ▸ hi) (hla ▸ h1) (hop ▸ h2), h]
  · have hi' : kl_isIDLE s = false := by simp [kl_isIDLE, hi]
    have hi'' : kl_isIDLE s' = false := by simp [kl_isIDLE, ← hst, hi]
    rw [nrm_kP_cD s x hi', nrm_kP_cD s' x hi'']
    have hcs : csL s = csL s' := by
      have := congrArg KSt.L h
      simp only [nrm, nrmL, csL, hi', hi'', Bool.false_eq_true, ite_false] at this ⊢
      exact this
    have hC : s.C = s'.C := by have := congrArg KSt.C h; exact this
    have h1 : s.Mscr = s'.Mscr := by have := congrArg KSt.Mscr h; exact this
    have h2 : s.Mk0 = s'.Mk0 := by have := congrArg KSt.Mk0 h; exact this
    have h3 : s.Mk1 = s'.Mk1 := by have := congrArg KSt.Mk1 h; exact this
    have h4 : s.Mk2 = s'.Mk2 := by have := congrArg KSt.Mk2 h; exact this
    have h5 : s.Mps = s'.Mps := by have := congrArg KSt.Mps h; exact this
    have hcc : kl_copyCur s x = kl_copyCur s' x := by
      have e1 : kl_copyCur s x = kl_copyCur (cD0 s) x := (kl_copyCur_cD0 s x).symm
      have e2 : kl_copyCur s' x = kl_copyCur (cD0 s') x := (kl_copyCur_cD0 s' x).symm
      have e3 : cD0 s = cD0 s' := by unfold cD0; rw [hcs, hC, h1, h2, h3, h4, h5]
      rw [e1, e2, e3]
    have hD : cD s x = cD s' x := by
      unfold cD
      rw [hcs, hcc, hC, h1, h2, h3, h4, h5]
      cases hx : kl_copyCur s' x
      · rfl
      · rw [hscr (hcc ▸ hx)]
    rw [hD]

/-! ## `settle`, the offered pair, and the relation `KSim` -/

theorem settle_idem (s : KSt) : settle (settle s) = settle s := by
  simp only [settle, settleL, kr_stR_settle, kr_launchR_settle, kr_opRunR_settle, kr_freshR_settle, kr_kindR_settle, kr_segR_settle, kr_srcR_settle, kr_addrR_settle, kr_remR_settle, kr_curR_settle, kr_pR_settle, kr_adrsSh_settle, kr_layerR_settle, kr_leafR_settle, kr_typeR_settle, kr_w2R_settle, kr_hR_settle, kr_ptrR_settle, kr_wptrR_settle, kr_wptr2R_settle, kr_rd2R_settle, kr_prevR_settle, kr_cntR_settle, kr_bR_settle, kr_ocntR_settle, kr_sWenR_settle, kr_sWen2R_settle, kr_sDataR_settle, kr_doneR_settle, kr_kBankR_settle, kr_kWBankR_settle, kr_wpR_settle, kr_pSR_settle, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

theorem nrm_settle (s : KSt) : nrm (settle s) = nrm (settle (nrm s)) := by
  apply nrm_eq
  · simp only [nrmL, Prod.mk.injEq, kr_stR_settle, kr_launchR_settle, kr_opRunR_settle, kr_freshR_settle, kr_kindR_settle, kr_segR_settle, kr_srcR_settle, kr_addrR_settle, kr_remR_settle, kr_curR_settle, kr_pR_settle, kr_adrsSh_settle, kr_layerR_settle, kr_leafR_settle, kr_typeR_settle, kr_w2R_settle, kr_hR_settle, kr_ptrR_settle, kr_wptrR_settle, kr_wptr2R_settle, kr_rd2R_settle, kr_prevR_settle, kr_cntR_settle, kr_bR_settle, kr_ocntR_settle, kr_sWenR_settle, kr_sWen2R_settle, kr_sDataR_settle, kr_doneR_settle, kr_kBankR_settle, kr_kWBankR_settle, kr_wpR_settle, kr_pSR_settle, kr_stR_nrm, kr_launchR_nrm, kr_opRunR_nrm, kr_freshR_nrm, kr_kindR_nrm, kr_segR_nrm, kr_srcR_nrm, kr_addrR_nrm, kr_remR_nrm, kr_curR_nrm, kr_pR_nrm, kr_adrsSh_nrm, kr_layerR_nrm, kr_leafR_nrm, kr_typeR_nrm, kr_w2R_nrm, kr_hR_nrm, kr_ptrR_nrm, kr_wptrR_nrm, kr_wptr2R_nrm, kr_rd2R_nrm, kr_prevR_nrm, kr_cntR_nrm, kr_bR_nrm, kr_ocntR_nrm, kr_sWenR_nrm, kr_sWen2R_nrm, kr_sDataR_nrm, kr_doneR_nrm, kr_kBankR_nrm, kr_kWBankR_nrm, kr_wpR_nrm, kr_pSR_nrm, kl_isIDLE_settle, clrA_settle, clrA_nrm, kl_isIDLE_nrm]
    by_cases hc : clrA s = true <;> by_cases h1 : kr_sWenR s = true <;> by_cases h2 : kr_sWen2R s = true <;>
      simp [hc, h1, h2] <;> rfl
  · rfl
  · funext a
    simp only [settle_Mscr, kr_sWenR_nrm, kr_wptrR_nrm, kr_sDataR_nrm, nrm_Mscr]
    by_cases h : kr_sWenR s = true <;> simp [h]
  all_goals (funext a; simp only [settle_Mk0, settle_Mk1, settle_Mk2, settle_Mps, nrm_Mk0, nrm_Mk1, nrm_Mk2, nrm_Mps,
               kr_sWen2R_nrm, kr_kWBankR_nrm, kr_sDataR_nrm]
             try (by_cases h : kr_sWen2R s = true <;> simp [h, kl_kWA]))

/-- `settle` respects `nrm`. -/
theorem settle_congr {s s' : KSt} (h : nrm s = nrm s') : nrm (settle s) = nrm (settle s') := by
  rw [nrm_settle s, nrm_settle s', h]

/-- The kept read with the bank select and the bank words at the current read address. -/
def keptRd (s : KSt) : BitVec 8 :=
  vmux ((kr_addrR s).extractLsb' 14 2 == 0#2) (s.Mk0 (kl_kRA s))
    (vmux ((kr_addrR s).extractLsb' 14 2 == 1#2) (s.Mk1 (kl_kRA s)) (s.Mk2 (kl_kRA s)))

/-- The byte keygen offers (`theByte`) with the memory words at the current read addresses in place of the latches
    (the latches hold them when consumed: `Lat`, `LatK`). -/
def theByteF (s : KSt) : BitVec 8 :=
  vmux (kr_srcR s == 0#3) (s.Mscr ((kr_addrR s).extractLsb' 0 10))
  (vmux (kr_srcR s == 1#3) ((kr_curR s).extractLsb' 152 8)
  (vmux (kr_srcR s == 2#3) ((kr_adrsSh s).extractLsb' 168 8)
  (vmux (kr_srcR s == 3#3) ((kr_pR s).extractLsb' 152 8)
  (vmux (kr_srcR s == 4#3) (s.Mps ((0#2 : BitVec 2) ++ kr_pSR s)) (keptRd s)))))

/-- The pair keygen offers (`theByte`, `inLastS`), with the read values the latches hold when consumed. -/
def kOffer (s : KSt) : BitVec 8 × Bool := (theByteF s, kl_inLastS s)

/-- The offered pair does not read what `nrm` clears (where `addrR` is live). -/
theorem kOffer_nrm (s : KSt) (h : clrA s = false) : kOffer s = kOffer (nrm s) := by
  have ha : kr_addrR (nrm s) = kr_addrR s := by simp [h]
  show (theByteF s, kl_inLastS s) = (theByteF (nrm s), kl_inLastS (nrm s))
  simp only [theByteF, keptRd, kl_kRA, ha]
  rfl

/-- When keygen offers a byte (`inValidS`), the byte it offers is the one read from the current addresses (the latches
    were restored before this use). -/
theorem theByte_fresh (s : KSt) (hI : InvK s) (hL : Lat s) (hK : LatK s) (hv : kl_inValidS s = true) :
    kl_theByte s = theByteF s := by
  simp only [kl_inValidS, kl_freshEff, kl_srcMem, band_def, bor_def, bnot_def, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hv
  obtain ⟨⟨ho, -⟩, hf⟩ := hv
  obtain ⟨h6, h7, -, -, -⟩ := hI.src ho
  unfold kl_theByte theByteF
  rcases bv3_cases (kr_srcR s) with h | h | h | h | h | h | h | h
  · have hfr : kr_freshR s = true := by
      rcases hf with hf | hf
      · exact hf
      · simp [h] at hf
    simp [vmux, h, hL.scr ho hfr h]
  · simp [vmux, h]
  · simp [vmux, h]
  · simp [vmux, h]
  · simp [vmux, h, hL.ps ho]
  · have hfr : kr_freshR s = true := by
      rcases hf with hf | hf
      · exact hf
      · simp [h] at hf
    obtain ⟨k1, k2, k3, k4⟩ := hK ho hfr h
    simp [vmux, h, kl_memByte2, keptRd, k1, k2, k3, k4]
  · exact absurd h h6
  · exact absurd h h7

/-- THE RELATION between two keygen states: equal up to `nrm` (registers, adapter, memories; `doneR`, `sDataR`
    without a pending write, `freshR` while idle, `addrR` while `clrA`, `kBankR` and the latches ignored), and the read
    latches the next step or the offered byte may consume agree: the scratch latch when the feeder reads scratch
    (source 0, `freshR`, an operation running), the S latch whenever an operation runs, the bank select and the three
    kept latches when the feeder reads kept (source 5, `freshR`, an operation running). -/
def KSim (s s' : KSt) : Prop :=
  nrm s = nrm s' ∧
  (kr_opRunR s = true → kr_freshR s = true → kr_srcR s = 0#3 → s.Dscr = s'.Dscr) ∧
  (kr_opRunR s = true → s.Dps = s'.Dps) ∧
  (kr_opRunR s = true → kr_freshR s = true → kr_srcR s = 5#3 →
    kr_kBankR s = kr_kBankR s' ∧ s.Dk0 = s'.Dk0 ∧ s.Dk1 = s'.Dk1 ∧ s.Dk2 = s'.Dk2)

/-- States equal up to `nrm` that both satisfy `Lat` and `LatK` are `KSim`. -/
theorem ksim_of_lat {s s' : KSt} (h : nrm s = nrm s') (hI : InvK s) (hL : Lat s) (hL' : Lat s') (hK : LatK s)
    (hK' : LatK s') : KSim s s' := by
  have hop : kr_opRunR s = kr_opRunR s' := by have := congrArg kr_opRunR h; exact this
  have hst : kr_stR s = kr_stR s' := by have := congrArg kr_stR h; exact this
  have hfr0 := congrArg kr_freshR h
  simp only [kr_freshR_nrm, kl_isIDLE, ← hst] at hfr0
  have hsr : kr_srcR s = kr_srcR s' := by have := congrArg kr_srcR h; exact this
  have hps : kr_pSR s = kr_pSR s' := by have := congrArg kr_pSR h; exact this
  have hm1 : s.Mscr = s'.Mscr := by have := congrArg KSt.Mscr h; exact this
  have hm2 : s.Mk0 = s'.Mk0 := by have := congrArg KSt.Mk0 h; exact this
  have hm3 : s.Mk1 = s'.Mk1 := by have := congrArg KSt.Mk1 h; exact this
  have hm4 : s.Mk2 = s'.Mk2 := by have := congrArg KSt.Mk2 h; exact this
  have hm5 : s.Mps = s'.Mps := by have := congrArg KSt.Mps h; exact this
  have hW : kr_opRunR s = true → kIsW s ∧ kr_launchR s = false := fun ho => hI.op ho
  have hfr : kr_opRunR s = true → kr_freshR s = kr_freshR s' := by
    intro ho
    have hni : (kr_stR s == 0#6) = false := by simp [w_noidle (hW ho).1]
    simpa [hni] using hfr0
  have had : kr_opRunR s = true → kr_addrR s = kr_addrR s' := by
    intro ho
    have hc : clrA s = false := by
      simp [clrA, w_notidle s (hW ho).1, (hW ho).2, w_lnext (hW ho).1]
    have := congrArg kr_addrR h
    have hc' : clrA s' = false := by rw [← clrA_nrm s', ← h, clrA_nrm]; exact hc
    simpa [hc, hc'] using this
  refine ⟨h, fun a b c => ?_, fun a => ?_, fun a b c => ?_⟩
  · rw [hL.scr a b c, hL'.scr (hop ▸ a) (hfr a ▸ b) (hsr ▸ c), hm1, had a]
  · rw [hL.ps a, hL'.ps (hop ▸ a), hm5, hps]
  · obtain ⟨k1, k2, k3, k4⟩ := hK a b c
    obtain ⟨k1', k2', k3', k4'⟩ := hK' (hop ▸ a) (hfr a ▸ b) (hsr ▸ c)
    have hra : kl_kRA s = kl_kRA s' := by simp only [kl_kRA, had a]
    refine ⟨by rw [k1, k1', had a], by rw [k2, k2', hm2, hra], by rw [k3, k3', hm3, hra], by rw [k4, k4', hm4, hra]⟩

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_congr
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.settle_congr
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.theByte_fresh
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.ksim_of_lat
