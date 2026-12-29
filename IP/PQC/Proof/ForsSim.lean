/-
  IP.PQC.Proof.ForsSim — the FORS state machine `fP` (the split form of `fPhi`, `f_phi_split` by kernel `rfl`), and
  the relation `FSim` the FORS proofs compare states with (notes/pqc/shared-sponge.md, section 15.8).
-/
import IP.PQC.Proof.ForsSplit
import IP.PQC.Proof.Stutter

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- One cycle of FORS, written with the split definitions. -/
def fP (s : FSt) (x : FInV) : FSt :=
  { L := fStepS s x
    C := clNext s.C (fr_launchR s && fl_isHash s) (fl_spDs s) (fl_spOutLen s) x.dn
    Msec := fun a => if fr_sWenR s && a == fr_sbWR s then fr_sDataR s else s.Msec a
    Mwk := fun a => if (fl_wrActive s && !fr_wtgtR s) && a == (fr_wptrR s).extractLsb' 0 10 then fl_curByte s
      else s.Mwk a
    Msig := fun a => if (fl_wrActive s && fr_wtgtR s) && a == fr_wptrR s then fl_curByte s else s.Msig a
    Mps := fun a => if (fl_isIDLE s && x.loadEn) && a == fr_wpR s then x.loadData else s.Mps a
    Dsec := s.Msec ((fr_addrR s).extractLsb' 0 13)
    Dwk := s.Mwk ((fr_addrR s).extractLsb' 0 10)
    Dsig := s.Msig x.rdAddr
    Dps := s.Mps (fp_psMem_ra s x) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The split step IS the transcribed one (kernel `rfl`). -/
theorem f_phi_split (s : FSt) (x : FInV) : fPhi s x = fP s x := by kernel_rfl'

theorem f_run_split (x : Nat → FInV) (s0 : FSt) : ∀ t, run fPhi s0 x t = run fP s0 x t
  | 0 => rfl
  | t + 1 => by
    show fPhi (run fPhi s0 x t) (x t) = fP (run fP s0 x t) (x t)
    rw [f_run_split x s0 t, f_phi_split]

/-! ## The relation `FSim` -/

/-- The register state with the parts that no step reads cleared:
    * `doneR` (the one-cycle done pulse: an output only);
    * `sDataR` while no secBuf write is pending (`sWenR` low): it is read only as the write data, under `sWenR`;
    * `cR`, `qR`, `jR`, `ptrR` while idle (state IDLE): the idle step resets each of them and nothing else reads them
      there (with no launch pulse and no operation running, which the control invariant `InvF` gives);
    * `freshR` while idle: it is read only through `freshEff`, under a running operation (it is false only in the
      reset state, and true at every later idle cycle). Outside IDLE `freshR` is kept: the bubble after an accept from
      a memory is part of the compared state. -/
def nrmL (s : FSt) : HList fS :=
  (fr_stR s, fr_launchR s, fr_opRunR s, (if fl_isIDLE s then true else fr_freshR s), fr_kindR s, fr_segR s, fr_srcR s, fr_addrR s, fr_remR s, fr_curR s, fr_adrsSh s, fr_idxsR s, fr_treeR s, fr_leafR s, fr_nTR s, (if fl_isIDLE s then 0#5 else fr_cR s), (if fl_isIDLE s then 0#4 else fr_qR s), (if fl_isIDLE s then 0#10 else fr_jR s), (if fl_isIDLE s then 0#15 else fr_ptrR s), fr_zR s, fr_iR s, fr_lptrR s, fr_typeR s, fr_wptrR s, fr_wtgtR s, fr_skipR s, fr_sbWR s, fr_sWenR s, (if fr_sWenR s then fr_sDataR s else 0#8), false, fr_okR s, fr_wpR s, fr_pPR s, fr_pSR s, ())

/-- The state with the ignored parts cleared: `nrmL`, and the four read latches. The latches are not dropped
    silently: `Dsig` follows the external `rdAddr` and feeds only the output `rdData`; the other three are consumed only
    under the conditions of `Lat`, where they equal the memory word at the current read address (restored before use,
    `lat_step`), so a state that agrees with another up to `nrm` and satisfies `Lat` consumes the same values
    (`FSim`, `theByte_fresh`). -/
def nrm (s : FSt) : FSt := ⟨nrmL s, s.C, s.Msec, s.Mwk, s.Msig, s.Mps, 0#8, 0#8, 0#8, 0#8⟩

/-- The same without the idle clearing (used in the proof of `f_congr`). -/
def csL (s : FSt) : HList fS :=
  (fr_stR s, fr_launchR s, fr_opRunR s, fr_freshR s, fr_kindR s, fr_segR s, fr_srcR s, fr_addrR s, fr_remR s, fr_curR s, fr_adrsSh s, fr_idxsR s, fr_treeR s, fr_leafR s, fr_nTR s, fr_cR s, fr_qR s, fr_jR s, fr_ptrR s, fr_zR s, fr_iR s, fr_lptrR s, fr_typeR s, fr_wptrR s, fr_wtgtR s, fr_skipR s, fr_sbWR s, fr_sWenR s, (if fr_sWenR s then fr_sDataR s else 0#8), false, fr_okR s, fr_wpR s, fr_pPR s, fr_pSR s, ())

/-- The pending secBuf write committed (lazily: the next step commits it whatever the cycle shows) and `freshR` set
    (the bubble after an accept is over). -/
def settleL (s : FSt) : HList fS :=
  (fr_stR s, fr_launchR s, fr_opRunR s, true, fr_kindR s, fr_segR s, fr_srcR s, fr_addrR s, fr_remR s, fr_curR s, fr_adrsSh s, fr_idxsR s, fr_treeR s, fr_leafR s, fr_nTR s, fr_cR s, fr_qR s, fr_jR s, fr_ptrR s, fr_zR s, fr_iR s, fr_lptrR s, fr_typeR s, fr_wptrR s, fr_wtgtR s, fr_skipR s, (if fr_sWenR s then fr_sbWR s + 1#13 else fr_sbWR s), false, fr_sDataR s, fr_doneR s, fr_okR s, fr_wpR s, fr_pPR s, fr_pSR s, ())

def settle (s : FSt) : FSt :=
  { s with L := settleL s, Msec := fun a => if fr_sWenR s && a == fr_sbWR s then fr_sDataR s else s.Msec a }

/-! Projections of one step and of `settle` (definitional; simp lemmas). -/

@[simp] theorem fr_stR_fP (s : FSt) (x : FInV) : fr_stR (fP s x) = fn_stR s x := rfl
@[simp] theorem fr_launchR_fP (s : FSt) (x : FInV) : fr_launchR (fP s x) = fn_launchR s x := rfl
@[simp] theorem fr_opRunR_fP (s : FSt) (x : FInV) : fr_opRunR (fP s x) = fn_opRunR s x := rfl
@[simp] theorem fr_freshR_fP (s : FSt) (x : FInV) : fr_freshR (fP s x) = fn_freshR s x := rfl
@[simp] theorem fr_kindR_fP (s : FSt) (x : FInV) : fr_kindR (fP s x) = fn_kindR s x := rfl
@[simp] theorem fr_segR_fP (s : FSt) (x : FInV) : fr_segR (fP s x) = fn_segR s x := rfl
@[simp] theorem fr_srcR_fP (s : FSt) (x : FInV) : fr_srcR (fP s x) = fn_srcR s x := rfl
@[simp] theorem fr_addrR_fP (s : FSt) (x : FInV) : fr_addrR (fP s x) = fn_addrR s x := rfl
@[simp] theorem fr_remR_fP (s : FSt) (x : FInV) : fr_remR (fP s x) = fn_remR s x := rfl
@[simp] theorem fr_curR_fP (s : FSt) (x : FInV) : fr_curR (fP s x) = fn_curR s x := rfl
@[simp] theorem fr_adrsSh_fP (s : FSt) (x : FInV) : fr_adrsSh (fP s x) = fn_adrsSh s x := rfl
@[simp] theorem fr_idxsR_fP (s : FSt) (x : FInV) : fr_idxsR (fP s x) = fn_idxsR s x := rfl
@[simp] theorem fr_treeR_fP (s : FSt) (x : FInV) : fr_treeR (fP s x) = fn_treeR s x := rfl
@[simp] theorem fr_leafR_fP (s : FSt) (x : FInV) : fr_leafR (fP s x) = fn_leafR s x := rfl
@[simp] theorem fr_nTR_fP (s : FSt) (x : FInV) : fr_nTR (fP s x) = fn_nTR s x := rfl
@[simp] theorem fr_cR_fP (s : FSt) (x : FInV) : fr_cR (fP s x) = fn_cR s x := rfl
@[simp] theorem fr_qR_fP (s : FSt) (x : FInV) : fr_qR (fP s x) = fn_qR s x := rfl
@[simp] theorem fr_jR_fP (s : FSt) (x : FInV) : fr_jR (fP s x) = fn_jR s x := rfl
@[simp] theorem fr_ptrR_fP (s : FSt) (x : FInV) : fr_ptrR (fP s x) = fn_ptrR s x := rfl
@[simp] theorem fr_zR_fP (s : FSt) (x : FInV) : fr_zR (fP s x) = fn_zR s x := rfl
@[simp] theorem fr_iR_fP (s : FSt) (x : FInV) : fr_iR (fP s x) = fn_iR s x := rfl
@[simp] theorem fr_lptrR_fP (s : FSt) (x : FInV) : fr_lptrR (fP s x) = fn_lptrR s x := rfl
@[simp] theorem fr_typeR_fP (s : FSt) (x : FInV) : fr_typeR (fP s x) = fn_typeR s x := rfl
@[simp] theorem fr_wptrR_fP (s : FSt) (x : FInV) : fr_wptrR (fP s x) = fn_wptrR s x := rfl
@[simp] theorem fr_wtgtR_fP (s : FSt) (x : FInV) : fr_wtgtR (fP s x) = fn_wtgtR s x := rfl
@[simp] theorem fr_skipR_fP (s : FSt) (x : FInV) : fr_skipR (fP s x) = fn_skipR s x := rfl
@[simp] theorem fr_sbWR_fP (s : FSt) (x : FInV) : fr_sbWR (fP s x) = fn_sbWR s x := rfl
@[simp] theorem fr_sWenR_fP (s : FSt) (x : FInV) : fr_sWenR (fP s x) = fn_sWenR s x := rfl
@[simp] theorem fr_sDataR_fP (s : FSt) (x : FInV) : fr_sDataR (fP s x) = fn_sDataR s x := rfl
@[simp] theorem fr_doneR_fP (s : FSt) (x : FInV) : fr_doneR (fP s x) = fn_doneR s x := rfl
@[simp] theorem fr_okR_fP (s : FSt) (x : FInV) : fr_okR (fP s x) = fn_okR s x := rfl
@[simp] theorem fr_wpR_fP (s : FSt) (x : FInV) : fr_wpR (fP s x) = fn_wpR s x := rfl
@[simp] theorem fr_pPR_fP (s : FSt) (x : FInV) : fr_pPR (fP s x) = fn_pPR s x := rfl
@[simp] theorem fr_pSR_fP (s : FSt) (x : FInV) : fr_pSR (fP s x) = fn_pSR s x := rfl
@[simp] theorem fr_stR_settle (s : FSt) : fr_stR (settle s) = fr_stR s := rfl
@[simp] theorem fr_launchR_settle (s : FSt) : fr_launchR (settle s) = fr_launchR s := rfl
@[simp] theorem fr_opRunR_settle (s : FSt) : fr_opRunR (settle s) = fr_opRunR s := rfl
@[simp] theorem fr_freshR_settle (s : FSt) : fr_freshR (settle s) = true := rfl
@[simp] theorem fr_kindR_settle (s : FSt) : fr_kindR (settle s) = fr_kindR s := rfl
@[simp] theorem fr_segR_settle (s : FSt) : fr_segR (settle s) = fr_segR s := rfl
@[simp] theorem fr_srcR_settle (s : FSt) : fr_srcR (settle s) = fr_srcR s := rfl
@[simp] theorem fr_addrR_settle (s : FSt) : fr_addrR (settle s) = fr_addrR s := rfl
@[simp] theorem fr_remR_settle (s : FSt) : fr_remR (settle s) = fr_remR s := rfl
@[simp] theorem fr_curR_settle (s : FSt) : fr_curR (settle s) = fr_curR s := rfl
@[simp] theorem fr_adrsSh_settle (s : FSt) : fr_adrsSh (settle s) = fr_adrsSh s := rfl
@[simp] theorem fr_idxsR_settle (s : FSt) : fr_idxsR (settle s) = fr_idxsR s := rfl
@[simp] theorem fr_treeR_settle (s : FSt) : fr_treeR (settle s) = fr_treeR s := rfl
@[simp] theorem fr_leafR_settle (s : FSt) : fr_leafR (settle s) = fr_leafR s := rfl
@[simp] theorem fr_nTR_settle (s : FSt) : fr_nTR (settle s) = fr_nTR s := rfl
@[simp] theorem fr_cR_settle (s : FSt) : fr_cR (settle s) = fr_cR s := rfl
@[simp] theorem fr_qR_settle (s : FSt) : fr_qR (settle s) = fr_qR s := rfl
@[simp] theorem fr_jR_settle (s : FSt) : fr_jR (settle s) = fr_jR s := rfl
@[simp] theorem fr_ptrR_settle (s : FSt) : fr_ptrR (settle s) = fr_ptrR s := rfl
@[simp] theorem fr_zR_settle (s : FSt) : fr_zR (settle s) = fr_zR s := rfl
@[simp] theorem fr_iR_settle (s : FSt) : fr_iR (settle s) = fr_iR s := rfl
@[simp] theorem fr_lptrR_settle (s : FSt) : fr_lptrR (settle s) = fr_lptrR s := rfl
@[simp] theorem fr_typeR_settle (s : FSt) : fr_typeR (settle s) = fr_typeR s := rfl
@[simp] theorem fr_wptrR_settle (s : FSt) : fr_wptrR (settle s) = fr_wptrR s := rfl
@[simp] theorem fr_wtgtR_settle (s : FSt) : fr_wtgtR (settle s) = fr_wtgtR s := rfl
@[simp] theorem fr_skipR_settle (s : FSt) : fr_skipR (settle s) = fr_skipR s := rfl
@[simp] theorem fr_sbWR_settle (s : FSt) : fr_sbWR (settle s) = (if fr_sWenR s then fr_sbWR s + 1#13 else fr_sbWR s) := rfl
@[simp] theorem fr_sWenR_settle (s : FSt) : fr_sWenR (settle s) = false := rfl
@[simp] theorem fr_sDataR_settle (s : FSt) : fr_sDataR (settle s) = fr_sDataR s := rfl
@[simp] theorem fr_doneR_settle (s : FSt) : fr_doneR (settle s) = fr_doneR s := rfl
@[simp] theorem fr_okR_settle (s : FSt) : fr_okR (settle s) = fr_okR s := rfl
@[simp] theorem fr_wpR_settle (s : FSt) : fr_wpR (settle s) = fr_wpR s := rfl
@[simp] theorem fr_pPR_settle (s : FSt) : fr_pPR (settle s) = fr_pPR s := rfl
@[simp] theorem fr_pSR_settle (s : FSt) : fr_pSR (settle s) = fr_pSR s := rfl
@[simp] theorem fP_C (s : FSt) (x : FInV) :
    (fP s x).C = clNext s.C (fr_launchR s && fl_isHash s) (fl_spDs s) (fl_spOutLen s) x.dn := rfl
@[simp] theorem fP_Msec (s : FSt) (x : FInV) :
    (fP s x).Msec = fun a => if fr_sWenR s && a == fr_sbWR s then fr_sDataR s else s.Msec a := rfl
@[simp] theorem fP_Mwk (s : FSt) (x : FInV) : (fP s x).Mwk = fun a =>
    if (fl_wrActive s && !fr_wtgtR s) && a == (fr_wptrR s).extractLsb' 0 10 then fl_curByte s else s.Mwk a := rfl
@[simp] theorem fP_Msig (s : FSt) (x : FInV) : (fP s x).Msig = fun a =>
    if (fl_wrActive s && fr_wtgtR s) && a == fr_wptrR s then fl_curByte s else s.Msig a := rfl
@[simp] theorem fP_Mps (s : FSt) (x : FInV) : (fP s x).Mps = fun a =>
    if (fl_isIDLE s && x.loadEn) && a == fr_wpR s then x.loadData else s.Mps a := rfl
@[simp] theorem fP_Dsec (s : FSt) (x : FInV) : (fP s x).Dsec = s.Msec ((fr_addrR s).extractLsb' 0 13) := rfl
@[simp] theorem fP_Dwk (s : FSt) (x : FInV) : (fP s x).Dwk = s.Mwk ((fr_addrR s).extractLsb' 0 10) := rfl
@[simp] theorem fP_Dsig (s : FSt) (x : FInV) : (fP s x).Dsig = s.Msig x.rdAddr := rfl
@[simp] theorem fP_Dps (s : FSt) (x : FInV) : (fP s x).Dps = s.Mps (fp_psMem_ra s x) := rfl
@[simp] theorem settle_C (s : FSt) : (settle s).C = s.C := rfl
@[simp] theorem settle_Mwk (s : FSt) : (settle s).Mwk = s.Mwk := rfl
@[simp] theorem settle_Msig (s : FSt) : (settle s).Msig = s.Msig := rfl
@[simp] theorem settle_Mps (s : FSt) : (settle s).Mps = s.Mps := rfl
@[simp] theorem settle_Msec (s : FSt) :
    (settle s).Msec = fun a => if fr_sWenR s && a == fr_sbWR s then fr_sDataR s else s.Msec a := rfl
@[simp] theorem settle_Dsec (s : FSt) : (settle s).Dsec = s.Dsec := rfl
@[simp] theorem settle_Dwk (s : FSt) : (settle s).Dwk = s.Dwk := rfl
@[simp] theorem settle_Dps (s : FSt) : (settle s).Dps = s.Dps := rfl

/-! Lets that do not read `freshR` are the same after `settle` (definitional). -/

@[simp] theorem fl_isIDLE_settle (s : FSt) : fl_isIDLE (settle s) = fl_isIDLE s := rfl
@[simp] theorem fl_isSC_L_settle (s : FSt) : fl_isSC_L (settle s) = fl_isSC_L s := rfl
@[simp] theorem fl_isSC_W_settle (s : FSt) : fl_isSC_W (settle s) = fl_isSC_W s := rfl
@[simp] theorem fl_isSC_D_settle (s : FSt) : fl_isSC_D (settle s) = fl_isSC_D s := rfl
@[simp] theorem fl_isJ_settle (s : FSt) : fl_isJ (settle s) = fl_isJ s := rfl
@[simp] theorem fl_isCS_L_settle (s : FSt) : fl_isCS_L (settle s) = fl_isCS_L s := rfl
@[simp] theorem fl_isCS_W_settle (s : FSt) : fl_isCS_W (settle s) = fl_isCS_W s := rfl
@[simp] theorem fl_isCS_D_settle (s : FSt) : fl_isCS_D (settle s) = fl_isCS_D s := rfl
@[simp] theorem fl_isWS_L_settle (s : FSt) : fl_isWS_L (settle s) = fl_isWS_L s := rfl
@[simp] theorem fl_isWS_W_settle (s : FSt) : fl_isWS_W (settle s) = fl_isWS_W s := rfl
@[simp] theorem fl_isWS_D_settle (s : FSt) : fl_isWS_D (settle s) = fl_isWS_D s := rfl
@[simp] theorem fl_isLF_L_settle (s : FSt) : fl_isLF_L (settle s) = fl_isLF_L s := rfl
@[simp] theorem fl_isLF_W_settle (s : FSt) : fl_isLF_W (settle s) = fl_isLF_W s := rfl
@[simp] theorem fl_isLF_D_settle (s : FSt) : fl_isLF_D (settle s) = fl_isLF_D s := rfl
@[simp] theorem fl_isEV_settle (s : FSt) : fl_isEV (settle s) = fl_isEV s := rfl
@[simp] theorem fl_isPW_L_settle (s : FSt) : fl_isPW_L (settle s) = fl_isPW_L s := rfl
@[simp] theorem fl_isPW_W_settle (s : FSt) : fl_isPW_W (settle s) = fl_isPW_W s := rfl
@[simp] theorem fl_isPW_D_settle (s : FSt) : fl_isPW_D (settle s) = fl_isPW_D s := rfl
@[simp] theorem fl_isEV2_settle (s : FSt) : fl_isEV2 (settle s) = fl_isEV2 s := rfl
@[simp] theorem fl_isND_L_settle (s : FSt) : fl_isND_L (settle s) = fl_isND_L s := rfl
@[simp] theorem fl_isND_W_settle (s : FSt) : fl_isND_W (settle s) = fl_isND_W s := rfl
@[simp] theorem fl_isND_D_settle (s : FSt) : fl_isND_D (settle s) = fl_isND_D s := rfl
@[simp] theorem fl_isSP_L_settle (s : FSt) : fl_isSP_L (settle s) = fl_isSP_L s := rfl
@[simp] theorem fl_isSP_W_settle (s : FSt) : fl_isSP_W (settle s) = fl_isSP_W s := rfl
@[simp] theorem fl_isSP_D_settle (s : FSt) : fl_isSP_D (settle s) = fl_isSP_D s := rfl
@[simp] theorem fl_isNX_settle (s : FSt) : fl_isNX (settle s) = fl_isNX s := rfl
@[simp] theorem fl_isRW_L_settle (s : FSt) : fl_isRW_L (settle s) = fl_isRW_L s := rfl
@[simp] theorem fl_isRW_W_settle (s : FSt) : fl_isRW_W (settle s) = fl_isRW_W s := rfl
@[simp] theorem fl_isRW_D_settle (s : FSt) : fl_isRW_D (settle s) = fl_isRW_D s := rfl
@[simp] theorem fl_isTN_settle (s : FSt) : fl_isTN (settle s) = fl_isTN s := rfl
@[simp] theorem fl_isRT_L_settle (s : FSt) : fl_isRT_L (settle s) = fl_isRT_L s := rfl
@[simp] theorem fl_isRT_W_settle (s : FSt) : fl_isRT_W (settle s) = fl_isRT_W s := rfl
@[simp] theorem fl_isRT_D_settle (s : FSt) : fl_isRT_D (settle s) = fl_isRT_D s := rfl
@[simp] theorem fl_isFE_settle (s : FSt) : fl_isFE (settle s) = fl_isFE s := rfl
@[simp] theorem fl_kSEC_settle (s : FSt) : fl_kSEC (settle s) = fl_kSEC s := rfl
@[simp] theorem fl_kLEAF_settle (s : FSt) : fl_kLEAF (settle s) = fl_kLEAF s := rfl
@[simp] theorem fl_kNODE_settle (s : FSt) : fl_kNODE (settle s) = fl_kNODE s := rfl
@[simp] theorem fl_kROOTS_settle (s : FSt) : fl_kROOTS (settle s) = fl_kROOTS s := rfl
@[simp] theorem fl_kCOPY_settle (s : FSt) : fl_kCOPY (settle s) = fl_kCOPY s := rfl
@[simp] theorem fl_kWR_settle (s : FSt) : fl_kWR (settle s) = fl_kWR s := rfl
@[simp] theorem fl_isHash_settle (s : FSt) : fl_isHash (settle s) = fl_isHash s := rfl
@[simp] theorem fl_srcMem_settle (s : FSt) : fl_srcMem (settle s) = fl_srcMem s := rfl
@[simp] theorem fl_cShift_settle (s : FSt) : fl_cShift (settle s) = fl_cShift s := rfl
@[simp] theorem fl_w3_settle (s : FSt) : fl_w3 (settle s) = fl_w3 s := rfl
@[simp] theorem fl_adrsC_settle (s : FSt) : fl_adrsC (settle s) = fl_adrsC s := rfl
@[simp] theorem fl_rootsLen_settle (s : FSt) : fl_rootsLen (settle s) = fl_rootsLen s := rfl
@[simp] theorem fl_segSel_settle (s : FSt) : fl_segSel (settle s) = fl_segSel s := rfl
@[simp] theorem fl_desc_settle (s : FSt) : fl_desc (settle s) = fl_desc s := rfl
@[simp] theorem fl_dSrc_settle (s : FSt) : fl_dSrc (settle s) = fl_dSrc s := rfl
@[simp] theorem fl_dAddr_settle (s : FSt) : fl_dAddr (settle s) = fl_dAddr s := rfl
@[simp] theorem fl_dLen_settle (s : FSt) : fl_dLen (settle s) = fl_dLen s := rfl
@[simp] theorem fl_lastIdx_settle (s : FSt) : fl_lastIdx (settle s) = fl_lastIdx s := rfl
@[simp] theorem fl_isLastSeg_settle (s : FSt) : fl_isLastSeg (settle s) = fl_isLastSeg s := rfl
@[simp] theorem fl_wrActive_settle (s : FSt) : fl_wrActive (settle s) = fl_wrActive s := rfl
@[simp] theorem fl_curByte_settle (s : FSt) : fl_curByte (settle s) = fl_curByte s := rfl
@[simp] theorem fl_theByte_settle (s : FSt) : fl_theByte (settle s) = fl_theByte s := rfl
@[simp] theorem fl_inLastS_settle (s : FSt) : fl_inLastS (settle s) = fl_inLastS s := rfl
@[simp] theorem fl_spDs_settle (s : FSt) : fl_spDs (settle s) = fl_spDs s := rfl
@[simp] theorem fl_spOutLen_settle (s : FSt) : fl_spOutLen (settle s) = fl_spOutLen s := rfl
@[simp] theorem fl_capCur_settle (s : FSt) (x : FInV) : fl_capCur (settle s) x = fl_capCur s x := rfl
@[simp] theorem fl_capSec_settle (s : FSt) (x : FInV) : fl_capSec (settle s) x = fl_capSec s x := rfl
@[simp] theorem fl_skipZero_settle (s : FSt) : fl_skipZero (settle s) = fl_skipZero s := rfl
@[simp] theorem fl_ldP_settle (s : FSt) (x : FInV) : fl_ldP (settle s) x = fl_ldP s x := rfl
@[simp] theorem fl_ldI_settle (s : FSt) (x : FInV) : fl_ldI (settle s) x = fl_ldI s x := rfl
@[simp] theorem fl_sSel_settle (s : FSt) : fl_sSel (settle s) = fl_sSel s := rfl
@[simp] theorem fl_jEqS_settle (s : FSt) : fl_jEqS (settle s) = fl_jEqS s := rfl
@[simp] theorem fl_sShr_settle (s : FSt) : fl_sShr (settle s) = fl_sShr s := rfl
@[simp] theorem fl_sib_settle (s : FSt) : fl_sib (settle s) = fl_sib s := rfl
@[simp] theorem fl_zIs10_settle (s : FSt) : fl_zIs10 (settle s) = fl_zIs10 s := rfl
@[simp] theorem fl_sibMatch_settle (s : FSt) : fl_sibMatch (settle s) = fl_sibMatch s := rfl
@[simp] theorem fl_iOdd_settle (s : FSt) : fl_iOdd (settle s) = fl_iOdd s := rfl
@[simp] theorem fl_chunkEnd_settle (s : FSt) : fl_chunkEnd (settle s) = fl_chunkEnd s := rfl
@[simp] theorem fl_cNext_settle (s : FSt) : fl_cNext (settle s) = fl_cNext s := rfl
@[simp] theorem fl_lastTree_settle (s : FSt) : fl_lastTree (settle s) = fl_lastTree s := rfl
@[simp] theorem fl_z20_settle (s : FSt) : fl_z20 (settle s) = fl_z20 s := rfl
@[simp] theorem fl_sigBase_settle (s : FSt) : fl_sigBase (settle s) = fl_sigBase s := rfl
@[simp] theorem fl_rootsAddr_settle (s : FSt) : fl_rootsAddr (settle s) = fl_rootsAddr s := rfl

/-! ## Tactics -/

/-- The state flags (`isIDLE` .. `isFE`). -/
macro "fflags" : tactic => `(tactic| simp only [fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux] at *)

/-- Projections of `fP` / `settle` into their split definitions. -/
macro "fproj" : tactic => `(tactic| simp only [nrmL, Prod.mk.injEq, fr_stR_fP, fr_launchR_fP, fr_opRunR_fP, fr_freshR_fP, fr_kindR_fP, fr_segR_fP, fr_srcR_fP, fr_addrR_fP, fr_remR_fP, fr_curR_fP, fr_adrsSh_fP, fr_idxsR_fP, fr_treeR_fP, fr_leafR_fP, fr_nTR_fP, fr_cR_fP, fr_qR_fP, fr_jR_fP, fr_ptrR_fP, fr_zR_fP, fr_iR_fP, fr_lptrR_fP, fr_typeR_fP, fr_wptrR_fP, fr_wtgtR_fP, fr_skipR_fP, fr_sbWR_fP, fr_sWenR_fP, fr_sDataR_fP, fr_doneR_fP, fr_okR_fP, fr_wpR_fP, fr_pPR_fP, fr_pSR_fP, fr_stR_settle, fr_launchR_settle, fr_opRunR_settle, fr_freshR_settle, fr_kindR_settle, fr_segR_settle, fr_srcR_settle, fr_addrR_settle, fr_remR_settle, fr_curR_settle, fr_adrsSh_settle, fr_idxsR_settle, fr_treeR_settle, fr_leafR_settle, fr_nTR_settle, fr_cR_settle, fr_qR_settle, fr_jR_settle, fr_ptrR_settle, fr_zR_settle, fr_iR_settle, fr_lptrR_settle, fr_typeR_settle, fr_wptrR_settle, fr_wtgtR_settle, fr_skipR_settle, fr_sbWR_settle, fr_sWenR_settle, fr_sDataR_settle, fr_doneR_settle, fr_okR_settle, fr_wpR_settle, fr_pPR_settle, fr_pSR_settle])

/-! ## Descriptor sources -/

theorem ex_src (a : BitVec 3) (b : BitVec 15) (c : BitVec 10) : BitVec.extractLsb' 25 3 ((a ++ b) ++ c) = a := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (25 + i < 10) := by omega
  have h2 : ¬ (25 + i - 10 < 15) := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
  rw [show 25 + i - 10 - 15 = i by omega]
  simp [BitVec.getLsbD_eq_getElem hi]

theorem ex_src2 (a : BitVec 3) (b0 : BitVec 5) (b1 : BitVec 10) (c : BitVec 10) :
    BitVec.extractLsb' 25 3 ((a ++ (b0 ++ b1)) ++ c) = a := ex_src a (b0 ++ b1) c

theorem ex_src3 (c : BitVec 10) : BitVec.extractLsb' 25 3 (164096#18 ++ c) = 5#3 := by
  have h : (164096#18 : BitVec 18) = 5#3 ++ 256#15 := by decide
  rw [h]; exact ex_src 5#3 256#15 c

theorem bv3_cases (v : BitVec 3) : v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  revert v; decide

/-- The source a segment descriptor names, per kind (read in the descriptor table `desc`). -/
theorem dSrc_ok (s : FSt) : fl_dSrc s ≠ 6#3 ∧ fl_dSrc s ≠ 7#3 ∧
    (fr_kindR s = 0#3 → fl_dSrc s ≠ 0#3 ∧ fl_dSrc s ≠ 5#3) ∧ (fr_kindR s = 4#3 → fl_dSrc s = 0#3) ∧
    (fr_kindR s = 5#3 → fl_dSrc s = 1#3) := by
  unfold fl_dSrc fl_desc
  simp only [vmux, apply_ite (BitVec.extractLsb' 25 3)]
  rcases bv3_cases (fr_kindR s) with h | h | h | h | h | h | h | h <;>
    rcases bv3_cases (fl_segSel s) with g | g | g | g | g | g | g | g <;> simp [h, g, ex_src, ex_src2, ex_src3]

/-! ## The control invariant -/

/-- The states in which an operation is launched / running (SC_W, CS_W, WS_W, LF_W, PW_W, ND_W, SP_W, RW_W, RT_W). -/
def fIsW (s : FSt) : Prop := fr_stR s = 2#6 ∨ fr_stR s = 6#6 ∨ fr_stR s = 9#6 ∨ fr_stR s = 12#6 ∨ fr_stR s = 16#6 ∨
  fr_stR s = 20#6 ∨ fr_stR s = 23#6 ∨ fr_stR s = 27#6 ∨ fr_stR s = 31#6

/-- The adapter's registers: the request level and the latched `ds` / `len`. -/
abbrev fReq (s : FSt) : Bool := s.C.1
abbrev fDs (s : FSt) : BitVec 8 := s.C.2.1
abbrev fLen (s : FSt) : BitVec 16 := s.C.2.2.1

/-- The sources each kind's segments use (descriptor table): never 6 / 7; secrets (kind 0) never read secBuf (0) or
    wk (5); the copy (kind 4) reads secBuf; the write (kind 5) reads cur (1). -/
def srcOK (s : FSt) : Prop :=
  fr_srcR s ≠ 6#3 ∧ fr_srcR s ≠ 7#3 ∧ (fr_kindR s = 0#3 → fr_srcR s ≠ 0#3 ∧ fr_srcR s ≠ 5#3) ∧
    (fr_kindR s = 4#3 → fr_srcR s = 0#3) ∧ (fr_kindR s = 5#3 → fr_srcR s = 1#3)

/-- The reachable control invariant. -/
structure InvF (s : FSt) : Prop where
  la : fr_launchR s = true → fIsW s ∧ fr_opRunR s = false
  op : fr_opRunR s = true → fIsW s ∧ fr_launchR s = false
  req : fReq s = (fr_opRunR s && fl_isHash s)
  sw : fr_sWenR s = true → fr_kindR s = 0#3
  src : fr_opRunR s = true → srcOK s
  dn : fr_doneR s = true → fr_stR s = 0#6

theorem invF_init : InvF fS0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [fS0, fL0] at h

/-- In a W state the step keeps the kind, gives no launch pulse and no done pulse; without `opDone` it keeps the
    state. -/
theorem w_step (s : FSt) (x : FInV) (hW : fIsW s) :
    fn_kindR s x = fr_kindR s ∧ fn_launchR s x = false ∧ fn_doneR s x = false ∧
    (fl_opDone s x = false → fn_stR s x = fr_stR s) := by
  rcases hW with h|h|h|h|h|h|h|h|h <;> simp [fn_stR, fn_launchR, fn_kindR, fn_doneR, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux, h]

theorem isHash_of_kind (s : FSt) (x : FInV) (h : fn_kindR s x = fr_kindR s) : fl_isHash (fP s x) = fl_isHash s := by
  simp only [fl_isHash, fl_kCOPY, fl_kWR, fr_kindR_fP, h]

theorem kSEC_of_kind (s : FSt) (x : FInV) (h : fn_kindR s x = fr_kindR s) : fl_kSEC (fP s x) = fl_kSEC s := by
  simp only [fl_kSEC, fr_kindR_fP, h]

/-- Without a running operation nothing is accepted. -/
theorem accept_idle (s : FSt) (x : FInV) (h : fr_opRunR s = false) :
    fl_accept s x = false ∧ fl_acceptHash s x = false ∧ fl_accM s x = false ∧ fl_segEnd s x = false := by
  simp [fl_accept, fl_acceptHash, fl_accM, fl_segEnd, fl_inValidS, vmux, h]

theorem opDone_idle (s : FSt) (x : FInV) (hI : InvF s) (hq : fReq s = false → x.dn = false)
    (h : fr_opRunR s = false) : fl_opDone s x = false := by
  have hr : fReq s = false := by rw [hI.req, h]; rfl
  simp [fl_opDone, vmux, (accept_idle s x h).2.2.2, hq hr]

/-- The launch states (SC_L .. RT_L) step into W states. -/
theorem l_step (s : FSt) (x : FInV) (h : fn_launchR s x = true) : fIsW (fP s x) ∧ ¬ fIsW s := by
  simp only [fn_launchR, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux, band_def, bor_def, Bool.or_eq_true, beq_iff_eq] at h
  unfold fIsW
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h) <;> simp [fn_stR, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux, h]

set_option maxHeartbeats 4000000 in
theorem invF_step (s : FSt) (x : FInV) (hI : InvF s) (hq : fReq s = false → x.dn = false) : InvF (fP s x) := by
  have hla_op : fr_launchR s = true → fr_opRunR s = false := fun h => (hI.la h).2
  have hopR : fn_opRunR s x = (fr_launchR s || (!fl_opDone s x && fr_opRunR s)) := by
    simp only [fn_opRunR, vmux]; cases fr_launchR s <;> cases fl_opDone s x <;> simp
  -- when an operation is launched or running, the state is a W state
  have hW : fr_launchR s = true ∨ fr_opRunR s = true → fIsW s := by
    rintro (h | h)
    · exact (hI.la h).1
    · exact (hI.op h).1
  refine ⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- la
    obtain ⟨h1, h2⟩ := l_step s x h
    refine ⟨h1, ?_⟩
    have hl : fr_launchR s = false := by
      cases hx : fr_launchR s
      · rfl
      · exact absurd (hW (Or.inl hx)) h2
    have ho : fr_opRunR s = false := by
      cases hx : fr_opRunR s
      · rfl
      · exact absurd (hW (Or.inr hx)) h2
    show fn_opRunR s x = false
    rw [hopR, hl, ho]; simp
  · -- op
    show fIsW (fP s x) ∧ fn_launchR s x = false
    rw [fr_opRunR_fP, hopR] at h
    by_cases hl : fr_launchR s = true
    · have hw := (hI.la hl).1
      obtain ⟨-, h2, -, h4⟩ := w_step s x hw
      have hd := opDone_idle s x hI hq (hI.la hl).2
      exact ⟨by unfold fIsW; rw [fr_stR_fP, h4 hd]; exact hw, h2⟩
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      have hw := (hI.op ho).1
      obtain ⟨-, h2, -, h4⟩ := w_step s x hw
      exact ⟨by unfold fIsW; rw [fr_stR_fP, h4 hd]; exact hw, h2⟩
  · -- req
    show (clNext s.C (fr_launchR s && fl_isHash s) (fl_spDs s) (fl_spOutLen s) x.dn).1 = (fn_opRunR s x && fl_isHash (fP s x))
    rw [hopR]
    simp only [clNext]
    by_cases hlo : fr_launchR s = true ∨ fr_opRunR s = true
    · have hk := (w_step s x (hW hlo)).1
      rw [isHash_of_kind s x hk]
      have hr := hI.req
      simp only [fReq] at hr
      rw [hr]
      cases hh : fl_isHash s
      · simp
      · have hod : fl_opDone s x = x.dn := by simp [fl_opDone, vmux, hh]
        rw [hod]
        cases fr_launchR s <;> cases x.dn <;> cases fr_opRunR s <;> rfl
    · simp only [not_or, Bool.not_eq_true] at hlo
      obtain ⟨h1, h2⟩ := hlo
      have hr := hI.req
      simp only [fReq] at hr
      rw [h1, h2]
      rw [h2] at hr
      simp [hr]
  · -- sw
    simp only [fr_sWenR_fP, fn_sWenR, fl_capSec, band_def, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, ho⟩, hk⟩, -⟩ := h
    rw [fr_kindR_fP, (w_step s x (hW (Or.inr ho))).1]
    simpa [fl_kSEC] using hk
  · -- src
    rw [fr_opRunR_fP, hopR] at h
    have hlo : fr_launchR s = true ∨ fr_opRunR s = true := by
      cases hl : fr_launchR s
      · simp [hl] at h; exact Or.inr h.2
      · exact Or.inl rfl
    have hk := (w_step s x (hW hlo)).1
    have hs : fn_srcR s x = (if (fr_launchR s || fl_segEnd s x) = true then fl_dSrc s else fr_srcR s) := rfl
    obtain ⟨d1, d2, d3, d4, d5⟩ := dSrc_ok s
    unfold srcOK
    rw [fr_srcR_fP, fr_kindR_fP, hk, hs]
    split
    · exact ⟨d1, d2, d3, d4, d5⟩
    · have ho : fr_opRunR s = true := by
        rename_i hne
        cases hl : fr_launchR s
        · simp [hl] at h; exact h.2
        · simp [hl] at hne
      exact hI.src ho
  · -- dn
    simp only [fr_doneR_fP, fn_doneR, fl_isFE, beq_iff_eq] at h
    show fn_stR s x = 0#6
    simp [fn_stR, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L, fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2, fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D, fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, vmux, h]

/-! ## The read latches: restored before use -/

/-- The address `psMem` reads for the registers as they are (no accept in the cycle). -/
def raNow (s : FSt) : BitVec 7 :=
  vmux (fr_srcR s == 3#3) (((0#2 : BitVec 2) ++ fr_pPR s) : BitVec 7) ((((0#2 : BitVec 2) ++ fr_pSR s) : BitVec 7) + 20#7)

/-- The latches a step may consume hold the memory word at the current read address: secBuf when the feeder reads it
    (source 0, `freshR` set, an operation running), wk likewise (source 5), P||S whenever an operation reads it
    (sources 3 / 4). The sig latch is not here: it follows the external `rdAddr` and feeds only `rdData`. -/
structure Lat (s : FSt) : Prop where
  sec : fr_opRunR s = true → fr_freshR s = true → fr_srcR s = 0#3 → s.Dsec = s.Msec ((fr_addrR s).extractLsb' 0 13)
  wk : fr_opRunR s = true → fr_freshR s = true → fr_srcR s = 5#3 → s.Dwk = s.Mwk ((fr_addrR s).extractLsb' 0 10)
  ps : fr_opRunR s = true → (fr_srcR s = 3#3 ∨ fr_srcR s = 4#3) → s.Dps = s.Mps (raNow s)

theorem lat_init : Lat fS0 := ⟨fun h => by simp [fS0, fL0] at h, fun h => by simp [fS0, fL0] at h,
  fun h => by simp [fS0, fL0] at h⟩

theorem opRun_step (s : FSt) (x : FInV) : fn_opRunR s x = (fr_launchR s || (!fl_opDone s x && fr_opRunR s)) := by
  simp only [fn_opRunR, vmux]; cases fr_launchR s <;> cases fl_opDone s x <;> simp

theorem fresh_step (s : FSt) (x : FInV) :
    fn_freshR s x = !(fr_launchR s || (fl_accept s x && (fl_srcMem s || fl_segEnd s x))) := rfl

theorem src_step (s : FSt) (x : FInV) :
    fn_srcR s x = (if (fr_launchR s || fl_segEnd s x) = true then fl_dSrc s else fr_srcR s) := rfl

theorem addr_step (s : FSt) (x : FInV) : fn_addrR s x = (if (fr_launchR s || fl_segEnd s x) = true then fl_dAddr s
    else if (fl_accept s x && fl_srcMem s) = true then fr_addrR s + 1#15 else fr_addrR s) := rfl

theorem segEnd_acc (s : FSt) (x : FInV) (h : fl_segEnd s x = true) : fl_accept s x = true := by
  simp only [fl_segEnd, band_def, Bool.and_eq_true] at h; exact h.1

/-- After a step with `freshR` set and an operation running: no launch, the operation was running, no segment end,
    the source and (when nothing was accepted from a memory) the address are unchanged. -/
theorem fresh_facts (s : FSt) (x : FInV) (ho : fn_opRunR s x = true) (hf : fn_freshR s x = true) :
    fr_launchR s = false ∧ fr_opRunR s = true ∧ fl_segEnd s x = false ∧ fn_srcR s x = fr_srcR s ∧
    (fl_srcMem s = true → fl_accept s x = false ∧ fn_addrR s x = fr_addrR s) := by
  rw [fresh_step] at hf
  rw [opRun_step] at ho
  have hl : fr_launchR s = false := by cases h : fr_launchR s <;> simp_all
  have hse : fl_segEnd s x = false := by
    cases h : fl_segEnd s x
    · rfl
    · have := segEnd_acc s x h; simp_all
  have hop : fr_opRunR s = true := by simp_all
  refine ⟨hl, hop, hse, by rw [src_step, hl, hse]; rfl, fun hm => ?_⟩
  have ha : fl_accept s x = false := by cases h : fl_accept s x <;> simp_all
  exact ⟨ha, by rw [addr_step, hl, hse, ha]; rfl⟩

/-- Every state after a step satisfies `Lat` (the latch at `t + 1` is the memory at `t` at the address at `t`; the
    conditions of `Lat` exclude a change of the address and a write to it in that step). -/
theorem lat_step (s : FSt) (x : FInV) (hI : InvF s) : Lat (fP s x) := by
  refine ⟨fun ho hf hs => ?_, fun ho hf hs => ?_, fun ho hs => ?_⟩
  · rw [fr_opRunR_fP] at ho; rw [fr_freshR_fP] at hf; rw [fr_srcR_fP] at hs
    obtain ⟨hl, hop, hse, hsrc, hm⟩ := fresh_facts s x ho hf
    have hs0 : fr_srcR s = 0#3 := hsrc ▸ hs
    obtain ⟨-, haddr⟩ := hm (by simp [fl_srcMem, hs0])
    have hsw : fr_sWenR s = false := by
      cases h : fr_sWenR s
      · rfl
      · exact absurd hs0 ((hI.src hop).2.2.1 (hI.sw h)).1
    simp only [fP_Dsec, fP_Msec, fr_addrR_fP, haddr, hsw, Bool.false_and, Bool.false_eq_true, ite_false]
  · rw [fr_opRunR_fP] at ho; rw [fr_freshR_fP] at hf; rw [fr_srcR_fP] at hs
    obtain ⟨hl, hop, hse, hsrc, hm⟩ := fresh_facts s x ho hf
    have hs5 : fr_srcR s = 5#3 := hsrc ▸ hs
    obtain ⟨-, haddr⟩ := hm (by simp [fl_srcMem, hs5])
    have hwr : fl_wrActive s = false := by
      cases h : fl_wrActive s
      · rfl
      · simp only [fl_wrActive, fl_kWR, band_def, Bool.and_eq_true, beq_iff_eq] at h
        have := (hI.src hop).2.2.2.2 h.2
        rw [hs5] at this; exact absurd this (by decide)
    simp only [fP_Dwk, fP_Mwk, fr_addrR_fP, haddr, hwr, Bool.false_and, Bool.false_eq_true, ite_false]
  · rw [fr_opRunR_fP] at ho; rw [fr_srcR_fP] at hs
    rw [opRun_step] at ho
    have hlo : fr_launchR s = true ∨ fr_opRunR s = true := by
      cases h : fr_launchR s
      · simp [h] at ho; exact Or.inr ho.2
      · exact Or.inl rfl
    have hW : fIsW s := by rcases hlo with h | h; exact (hI.la h).1; exact (hI.op h).1
    have hid : fl_isIDLE s = false := by
      simp only [fl_isIDLE, beq_eq_false_iff_ne]; unfold fIsW at hW
      rcases hW with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    simp only [fP_Dps, fP_Mps, hid, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 1
    -- the read address of the step is the current address of the next state
    have hN : fl_srcN s x = fn_srcR s x := by
      rw [src_step]
      by_cases hh : fl_isHash s = true
      · have : fl_segEndM s x = fl_segEnd s x := by
          simp [fl_segEndM, fl_segEnd, fl_accept, fl_accM, fl_acceptHash, fl_inValidS, vmux, hh]
        simp only [fl_srcN, vmux, this, bor_def]
      · have hM : fl_segEndM s x = false := by simp [fl_segEndM, fl_accM, hh]
        simp only [fl_srcN, vmux, hM, Bool.or_false]
        by_cases hl : fr_launchR s = true
        · simp [hl]
        · by_cases hse : fl_segEnd s x = true
          · exfalso
            have hop : fr_opRunR s = true := by simpa [hl] using hlo
            have hk : fr_kindR s = 4#3 ∨ fr_kindR s = 5#3 := by
              simp only [fl_isHash, fl_kCOPY, fl_kWR, bnot_def, band_def, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
                Bool.not_true, beq_eq_false_iff_ne, not_and, ne_eq, Decidable.not_not] at hh
              by_cases h4 : fr_kindR s = 4#3
              · exact Or.inl h4
              · exact Or.inr (hh h4)
            rw [src_step] at hs
            simp only [hse, Bool.or_true, ite_true] at hs
            obtain ⟨-, -, -, d4, d5⟩ := dSrc_ok s
            rcases hk with hk | hk
            · rw [d4 hk] at hs; rcases hs with hs | hs <;> exact absurd hs (by decide)
            · rw [d5 hk] at hs; rcases hs with hs | hs <;> exact absurd hs (by decide)
          · simp only [Bool.not_eq_true] at hl hse
            simp [hl, hse]
    simp only [fp_psMem_ra, raNow, fr_srcR_fP, fr_pPR_fP, fr_pSR_fP, fn_pPR, fn_pSR, hN]

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_phi_split
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.invF_step
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.lat_step
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.dSrc_ok
