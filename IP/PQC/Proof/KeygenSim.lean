/-
  IP.PQC.Proof.KeygenSim — the keygen state machine `kP` (the split form of `kPhi`, `k_phi_split` by kernel `rfl`), the
  normal form `nrm` the keygen proofs compare states with, the canonical `settle`, the control invariant `InvK` and the
  read-latch invariants `Lat` / `LatK` (notes/pqc/shared-sponge.md, section 15.9). The simp-lemma lists are generated
  from IP/PQC/Proof/KeygenSplit.lean (one per register / let); the proofs are checked by the kernel as usual.
-/
import IP.PQC.Proof.KeygenSplit
import IP.PQC.Proof.Stutter

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- One cycle of keygen, written with the split definitions. -/
def kP (s : KSt) (x : KInV) : KSt :=
  { L := kStepS s x
    C := clNext s.C (kr_launchR s && kl_isHash s) (kl_spDs s) (kl_spOutLen s) x.dn
    Mscr := fun a => if kl_wEn s && a == kr_wptrR s then kl_wData s else s.Mscr a
    Mk0 := fun a => if (kr_sWen2R s && kr_kWBankR s == 0#2) && a == kl_kWA s then kr_sDataR s else s.Mk0 a
    Mk1 := fun a => if (kr_sWen2R s && kr_kWBankR s == 1#2) && a == kl_kWA s then kr_sDataR s else s.Mk1 a
    Mk2 := fun a => if (kr_sWen2R s && kr_kWBankR s == 2#2) && a == kl_kWA s then kr_sDataR s else s.Mk2 a
    Mps := fun a => if (kl_isIDLE s && x.loadEn) && a == kr_wpR s then x.loadData else s.Mps a
    Dscr := s.Mscr ((kr_addrR s).extractLsb' 0 10)
    Dk0 := s.Mk0 (kl_kRA s)
    Dk1 := s.Mk1 (kl_kRA s)
    Dk2 := s.Mk2 (kl_kRA s)
    Dps := s.Mps (kp_psMem_ra s x) }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The split step IS the transcribed one (kernel `rfl`). -/
theorem k_phi_split (s : KSt) (x : KInV) : kPhi s x = kP s x := by kernel_rfl'

theorem k_run_split (x : Nat → KInV) (s0 : KSt) : ∀ t, run kPhi s0 x t = run kP s0 x t
  | 0 => rfl
  | t + 1 => by
    show kPhi (run kPhi s0 x t) (x t) = kP (run kP s0 x t) (x t)
    rw [k_run_split x s0 t, k_phi_split]

/-! ## The normal form `nrm` -/

/-- The launch pulse the step gives (it reads no input): the launch states and the chain step `CH_C` with `h != 15`. -/
def lnext (s : KSt) : Bool := kn_launchR s ⟨false, 0#4, false, 0#8, 0#5, 0#10, 0#5, false, false, 0#8, false⟩

theorem kn_launchR_lnext (s : KSt) (x : KInV) : kn_launchR s x = lnext s := rfl

/-- `addrR` is dead: while idle it follows the external read inputs (`rdLevel` / `rdIdx` / `rdByte`, the idle read
    port) and the next state is idle or `KY_L`; at a launch state (no launch pulse, nothing running) the step keeps it and
    the next state carries the launch pulse; a launch pulse overwrites it with the descriptor address. Nothing else reads
    it in these states (the read latches and `kBankR`, which `nrm` ignores, are refreshed before they are used). -/
def clrA (s : KSt) : Bool := kl_isIDLE s || kr_launchR s || lnext s

/-- The register state with the parts that no step reads cleared (see `nrm`). -/
def nrmL (s : KSt) : HList kS :=
  (kr_stR s, kr_launchR s, kr_opRunR s, (if kl_isIDLE s then true else kr_freshR s), kr_kindR s, kr_segR s, kr_srcR s, (if clrA s then 0#16 else kr_addrR s), kr_remR s, kr_curR s, kr_pR s, kr_adrsSh s, kr_layerR s, kr_leafR s, kr_typeR s, kr_w2R s, kr_hR s, kr_ptrR s, kr_wptrR s, kr_wptr2R s, kr_rd2R s, kr_prevR s, kr_cntR s, kr_bR s, kr_ocntR s, kr_sWenR s, kr_sWen2R s, (if kr_sWenR s || kr_sWen2R s then kr_sDataR s else 0#8), false, 0#2, kr_kWBankR s, kr_wpR s, kr_pSR s, ())

/-- The state with the parts that no step reads cleared:
    * `doneR` (the one-cycle done pulse: an output only);
    * `sDataR` while no write is pending (`sWenR`, `sWen2R` both low): it is read only as the write data of scratch and
      of the kept banks, under those enables;
    * `freshR` while idle (it is read only through `freshEff`, under a running operation; false only in the reset state);
    * `addrR` while `clrA` (idle, a launch state, a launch pulse: see `clrA`);
    * `kBankR` and the five read latches. They are not dropped silently: they are read by no register update except the
      scratch latch in the copy (`copyCur`); the offered byte (`theByte`, the port's `inByte`) and `rdData` read them.
      `Lat` / `LatK` say they equal the memory word at the current read address whenever a step may consume them
      (restored before use: `lat_step`, `latK_step`), so two states equal up to `nrm` that satisfy them consume the same
      values (`KSim`, `theByte_fresh`). -/
def nrm (s : KSt) : KSt := ⟨nrmL s, s.C, s.Mscr, s.Mk0, s.Mk1, s.Mk2, s.Mps, 0#8, 0#8, 0#8, 0#8, 0#8⟩

/-- The same without the idle clearing of `freshR` (used in the proof of `k_congr`). -/
def csL (s : KSt) : HList kS :=
  (kr_stR s, kr_launchR s, kr_opRunR s, kr_freshR s, kr_kindR s, kr_segR s, kr_srcR s, (if clrA s then 0#16 else kr_addrR s), kr_remR s, kr_curR s, kr_pR s, kr_adrsSh s, kr_layerR s, kr_leafR s, kr_typeR s, kr_w2R s, kr_hR s, kr_ptrR s, kr_wptrR s, kr_wptr2R s, kr_rd2R s, kr_prevR s, kr_cntR s, kr_bR s, kr_ocntR s, kr_sWenR s, kr_sWen2R s, (if kr_sWenR s || kr_sWen2R s then kr_sDataR s else 0#8), false, 0#2, kr_kWBankR s, kr_wpR s, kr_pSR s, ())

/-- The pending writes committed (lazily: the next step commits them whatever the cycle shows: scratch at `wptrR`, the
    kept bank `kWBankR` at `wptr2R`, both pointers advanced) and `freshR` set (the bubble after an accept is over). -/
def settleL (s : KSt) : HList kS :=
  (kr_stR s, kr_launchR s, kr_opRunR s, true, kr_kindR s, kr_segR s, kr_srcR s, kr_addrR s, kr_remR s, kr_curR s, kr_pR s, kr_adrsSh s, kr_layerR s, kr_leafR s, kr_typeR s, kr_w2R s, kr_hR s, kr_ptrR s, (if kr_sWenR s then kr_wptrR s + 1#10 else kr_wptrR s), (if kr_sWen2R s then kr_wptr2R s + 1#16 else kr_wptr2R s), kr_rd2R s, kr_prevR s, kr_cntR s, kr_bR s, kr_ocntR s, false, false, kr_sDataR s, kr_doneR s, kr_kBankR s, ((if kr_sWen2R s then kr_wptr2R s + 1#16 else kr_wptr2R s).extractLsb' 14 2 &&& 3#2), kr_wpR s, kr_pSR s, ())

def settle (s : KSt) : KSt :=
  { s with L := settleL s,
           Mscr := fun a => if kr_sWenR s && a == kr_wptrR s then kr_sDataR s else s.Mscr a
           Mk0 := fun a => if (kr_sWen2R s && kr_kWBankR s == 0#2) && a == kl_kWA s then kr_sDataR s else s.Mk0 a
           Mk1 := fun a => if (kr_sWen2R s && kr_kWBankR s == 1#2) && a == kl_kWA s then kr_sDataR s else s.Mk1 a
           Mk2 := fun a => if (kr_sWen2R s && kr_kWBankR s == 2#2) && a == kl_kWA s then kr_sDataR s else s.Mk2 a }

/-! Projections of one step and of `settle` (definitional; simp lemmas). -/

@[simp] theorem kr_stR_kP (s : KSt) (x : KInV) : kr_stR (kP s x) = kn_stR s x := rfl
@[simp] theorem kr_launchR_kP (s : KSt) (x : KInV) : kr_launchR (kP s x) = kn_launchR s x := rfl
@[simp] theorem kr_opRunR_kP (s : KSt) (x : KInV) : kr_opRunR (kP s x) = kn_opRunR s x := rfl
@[simp] theorem kr_freshR_kP (s : KSt) (x : KInV) : kr_freshR (kP s x) = kn_freshR s x := rfl
@[simp] theorem kr_kindR_kP (s : KSt) (x : KInV) : kr_kindR (kP s x) = kn_kindR s x := rfl
@[simp] theorem kr_segR_kP (s : KSt) (x : KInV) : kr_segR (kP s x) = kn_segR s x := rfl
@[simp] theorem kr_srcR_kP (s : KSt) (x : KInV) : kr_srcR (kP s x) = kn_srcR s x := rfl
@[simp] theorem kr_addrR_kP (s : KSt) (x : KInV) : kr_addrR (kP s x) = kn_addrR s x := rfl
@[simp] theorem kr_remR_kP (s : KSt) (x : KInV) : kr_remR (kP s x) = kn_remR s x := rfl
@[simp] theorem kr_curR_kP (s : KSt) (x : KInV) : kr_curR (kP s x) = kn_curR s x := rfl
@[simp] theorem kr_pR_kP (s : KSt) (x : KInV) : kr_pR (kP s x) = kn_pR s x := rfl
@[simp] theorem kr_adrsSh_kP (s : KSt) (x : KInV) : kr_adrsSh (kP s x) = kn_adrsSh s x := rfl
@[simp] theorem kr_layerR_kP (s : KSt) (x : KInV) : kr_layerR (kP s x) = kn_layerR s x := rfl
@[simp] theorem kr_leafR_kP (s : KSt) (x : KInV) : kr_leafR (kP s x) = kn_leafR s x := rfl
@[simp] theorem kr_typeR_kP (s : KSt) (x : KInV) : kr_typeR (kP s x) = kn_typeR s x := rfl
@[simp] theorem kr_w2R_kP (s : KSt) (x : KInV) : kr_w2R (kP s x) = kn_w2R s x := rfl
@[simp] theorem kr_hR_kP (s : KSt) (x : KInV) : kr_hR (kP s x) = kn_hR s x := rfl
@[simp] theorem kr_ptrR_kP (s : KSt) (x : KInV) : kr_ptrR (kP s x) = kn_ptrR s x := rfl
@[simp] theorem kr_wptrR_kP (s : KSt) (x : KInV) : kr_wptrR (kP s x) = kn_wptrR s x := rfl
@[simp] theorem kr_wptr2R_kP (s : KSt) (x : KInV) : kr_wptr2R (kP s x) = kn_wptr2R s x := rfl
@[simp] theorem kr_rd2R_kP (s : KSt) (x : KInV) : kr_rd2R (kP s x) = kn_rd2R s x := rfl
@[simp] theorem kr_prevR_kP (s : KSt) (x : KInV) : kr_prevR (kP s x) = kn_prevR s x := rfl
@[simp] theorem kr_cntR_kP (s : KSt) (x : KInV) : kr_cntR (kP s x) = kn_cntR s x := rfl
@[simp] theorem kr_bR_kP (s : KSt) (x : KInV) : kr_bR (kP s x) = kn_bR s x := rfl
@[simp] theorem kr_ocntR_kP (s : KSt) (x : KInV) : kr_ocntR (kP s x) = kn_ocntR s x := rfl
@[simp] theorem kr_sWenR_kP (s : KSt) (x : KInV) : kr_sWenR (kP s x) = kn_sWenR s x := rfl
@[simp] theorem kr_sWen2R_kP (s : KSt) (x : KInV) : kr_sWen2R (kP s x) = kn_sWen2R s x := rfl
@[simp] theorem kr_sDataR_kP (s : KSt) (x : KInV) : kr_sDataR (kP s x) = kn_sDataR s x := rfl
@[simp] theorem kr_doneR_kP (s : KSt) (x : KInV) : kr_doneR (kP s x) = kn_doneR s x := rfl
@[simp] theorem kr_kBankR_kP (s : KSt) (x : KInV) : kr_kBankR (kP s x) = kn_kBankR s x := rfl
@[simp] theorem kr_kWBankR_kP (s : KSt) (x : KInV) : kr_kWBankR (kP s x) = kn_kWBankR s x := rfl
@[simp] theorem kr_wpR_kP (s : KSt) (x : KInV) : kr_wpR (kP s x) = kn_wpR s x := rfl
@[simp] theorem kr_pSR_kP (s : KSt) (x : KInV) : kr_pSR (kP s x) = kn_pSR s x := rfl
@[simp] theorem kr_stR_settle (s : KSt) : kr_stR (settle s) = kr_stR s := rfl
@[simp] theorem kr_launchR_settle (s : KSt) : kr_launchR (settle s) = kr_launchR s := rfl
@[simp] theorem kr_opRunR_settle (s : KSt) : kr_opRunR (settle s) = kr_opRunR s := rfl
@[simp] theorem kr_freshR_settle (s : KSt) : kr_freshR (settle s) = true := rfl
@[simp] theorem kr_kindR_settle (s : KSt) : kr_kindR (settle s) = kr_kindR s := rfl
@[simp] theorem kr_segR_settle (s : KSt) : kr_segR (settle s) = kr_segR s := rfl
@[simp] theorem kr_srcR_settle (s : KSt) : kr_srcR (settle s) = kr_srcR s := rfl
@[simp] theorem kr_addrR_settle (s : KSt) : kr_addrR (settle s) = kr_addrR s := rfl
@[simp] theorem kr_remR_settle (s : KSt) : kr_remR (settle s) = kr_remR s := rfl
@[simp] theorem kr_curR_settle (s : KSt) : kr_curR (settle s) = kr_curR s := rfl
@[simp] theorem kr_pR_settle (s : KSt) : kr_pR (settle s) = kr_pR s := rfl
@[simp] theorem kr_adrsSh_settle (s : KSt) : kr_adrsSh (settle s) = kr_adrsSh s := rfl
@[simp] theorem kr_layerR_settle (s : KSt) : kr_layerR (settle s) = kr_layerR s := rfl
@[simp] theorem kr_leafR_settle (s : KSt) : kr_leafR (settle s) = kr_leafR s := rfl
@[simp] theorem kr_typeR_settle (s : KSt) : kr_typeR (settle s) = kr_typeR s := rfl
@[simp] theorem kr_w2R_settle (s : KSt) : kr_w2R (settle s) = kr_w2R s := rfl
@[simp] theorem kr_hR_settle (s : KSt) : kr_hR (settle s) = kr_hR s := rfl
@[simp] theorem kr_ptrR_settle (s : KSt) : kr_ptrR (settle s) = kr_ptrR s := rfl
@[simp] theorem kr_wptrR_settle (s : KSt) : kr_wptrR (settle s) = (if kr_sWenR s then kr_wptrR s + 1#10 else kr_wptrR s) := rfl
@[simp] theorem kr_wptr2R_settle (s : KSt) : kr_wptr2R (settle s) = (if kr_sWen2R s then kr_wptr2R s + 1#16 else kr_wptr2R s) := rfl
@[simp] theorem kr_rd2R_settle (s : KSt) : kr_rd2R (settle s) = kr_rd2R s := rfl
@[simp] theorem kr_prevR_settle (s : KSt) : kr_prevR (settle s) = kr_prevR s := rfl
@[simp] theorem kr_cntR_settle (s : KSt) : kr_cntR (settle s) = kr_cntR s := rfl
@[simp] theorem kr_bR_settle (s : KSt) : kr_bR (settle s) = kr_bR s := rfl
@[simp] theorem kr_ocntR_settle (s : KSt) : kr_ocntR (settle s) = kr_ocntR s := rfl
@[simp] theorem kr_sWenR_settle (s : KSt) : kr_sWenR (settle s) = false := rfl
@[simp] theorem kr_sWen2R_settle (s : KSt) : kr_sWen2R (settle s) = false := rfl
@[simp] theorem kr_sDataR_settle (s : KSt) : kr_sDataR (settle s) = kr_sDataR s := rfl
@[simp] theorem kr_doneR_settle (s : KSt) : kr_doneR (settle s) = kr_doneR s := rfl
@[simp] theorem kr_kBankR_settle (s : KSt) : kr_kBankR (settle s) = kr_kBankR s := rfl
@[simp] theorem kr_kWBankR_settle (s : KSt) : kr_kWBankR (settle s) = ((if kr_sWen2R s then kr_wptr2R s + 1#16 else kr_wptr2R s).extractLsb' 14 2 &&& 3#2) := rfl
@[simp] theorem kr_wpR_settle (s : KSt) : kr_wpR (settle s) = kr_wpR s := rfl
@[simp] theorem kr_pSR_settle (s : KSt) : kr_pSR (settle s) = kr_pSR s := rfl
@[simp] theorem kP_C (s : KSt) (x : KInV) :
    (kP s x).C = clNext s.C (kr_launchR s && kl_isHash s) (kl_spDs s) (kl_spOutLen s) x.dn := rfl
@[simp] theorem kP_Mscr (s : KSt) (x : KInV) :
    (kP s x).Mscr = fun a => if kl_wEn s && a == kr_wptrR s then kl_wData s else s.Mscr a := rfl
@[simp] theorem kP_Mk0 (s : KSt) (x : KInV) : (kP s x).Mk0 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 0#2) && a == kl_kWA s then kr_sDataR s else s.Mk0 a := rfl
@[simp] theorem kP_Mk1 (s : KSt) (x : KInV) : (kP s x).Mk1 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 1#2) && a == kl_kWA s then kr_sDataR s else s.Mk1 a := rfl
@[simp] theorem kP_Mk2 (s : KSt) (x : KInV) : (kP s x).Mk2 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 2#2) && a == kl_kWA s then kr_sDataR s else s.Mk2 a := rfl
@[simp] theorem kP_Mps (s : KSt) (x : KInV) : (kP s x).Mps = fun a =>
    if (kl_isIDLE s && x.loadEn) && a == kr_wpR s then x.loadData else s.Mps a := rfl
@[simp] theorem kP_Dscr (s : KSt) (x : KInV) : (kP s x).Dscr = s.Mscr ((kr_addrR s).extractLsb' 0 10) := rfl
@[simp] theorem kP_Dk0 (s : KSt) (x : KInV) : (kP s x).Dk0 = s.Mk0 (kl_kRA s) := rfl
@[simp] theorem kP_Dk1 (s : KSt) (x : KInV) : (kP s x).Dk1 = s.Mk1 (kl_kRA s) := rfl
@[simp] theorem kP_Dk2 (s : KSt) (x : KInV) : (kP s x).Dk2 = s.Mk2 (kl_kRA s) := rfl
@[simp] theorem kP_Dps (s : KSt) (x : KInV) : (kP s x).Dps = s.Mps (kp_psMem_ra s x) := rfl
@[simp] theorem settle_C (s : KSt) : (settle s).C = s.C := rfl
@[simp] theorem settle_Mps (s : KSt) : (settle s).Mps = s.Mps := rfl
@[simp] theorem settle_Mscr (s : KSt) :
    (settle s).Mscr = fun a => if kr_sWenR s && a == kr_wptrR s then kr_sDataR s else s.Mscr a := rfl
@[simp] theorem settle_Mk0 (s : KSt) : (settle s).Mk0 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 0#2) && a == kl_kWA s then kr_sDataR s else s.Mk0 a := rfl
@[simp] theorem settle_Mk1 (s : KSt) : (settle s).Mk1 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 1#2) && a == kl_kWA s then kr_sDataR s else s.Mk1 a := rfl
@[simp] theorem settle_Mk2 (s : KSt) : (settle s).Mk2 = fun a =>
    if (kr_sWen2R s && kr_kWBankR s == 2#2) && a == kl_kWA s then kr_sDataR s else s.Mk2 a := rfl
@[simp] theorem settle_Dscr (s : KSt) : (settle s).Dscr = s.Dscr := rfl
@[simp] theorem settle_Dk0 (s : KSt) : (settle s).Dk0 = s.Dk0 := rfl
@[simp] theorem settle_Dk1 (s : KSt) : (settle s).Dk1 = s.Dk1 := rfl
@[simp] theorem settle_Dk2 (s : KSt) : (settle s).Dk2 = s.Dk2 := rfl
@[simp] theorem settle_Dps (s : KSt) : (settle s).Dps = s.Dps := rfl

/-! Lets that read nothing `settle` changes are the same after `settle` (definitional). -/

@[simp] theorem kl_isIDLE_settle (s : KSt) : kl_isIDLE (settle s) = kl_isIDLE s := rfl
@[simp] theorem kl_isKY_L_settle (s : KSt) : kl_isKY_L (settle s) = kl_isKY_L s := rfl
@[simp] theorem kl_isKY_W_settle (s : KSt) : kl_isKY_W (settle s) = kl_isKY_W s := rfl
@[simp] theorem kl_isKY_D_settle (s : KSt) : kl_isKY_D (settle s) = kl_isKY_D s := rfl
@[simp] theorem kl_isSEC_L_settle (s : KSt) : kl_isSEC_L (settle s) = kl_isSEC_L s := rfl
@[simp] theorem kl_isSEC_W_settle (s : KSt) : kl_isSEC_W (settle s) = kl_isSEC_W s := rfl
@[simp] theorem kl_isSEC_D_settle (s : KSt) : kl_isSEC_D (settle s) = kl_isSEC_D s := rfl
@[simp] theorem kl_isCC_L_settle (s : KSt) : kl_isCC_L (settle s) = kl_isCC_L s := rfl
@[simp] theorem kl_isCC_W_settle (s : KSt) : kl_isCC_W (settle s) = kl_isCC_W s := rfl
@[simp] theorem kl_isCC_D_settle (s : KSt) : kl_isCC_D (settle s) = kl_isCC_D s := rfl
@[simp] theorem kl_isCH_C_settle (s : KSt) : kl_isCH_C (settle s) = kl_isCH_C s := rfl
@[simp] theorem kl_isCH_W_settle (s : KSt) : kl_isCH_W (settle s) = kl_isCH_W s := rfl
@[simp] theorem kl_isCH_D_settle (s : KSt) : kl_isCH_D (settle s) = kl_isCH_D s := rfl
@[simp] theorem kl_isCW_L_settle (s : KSt) : kl_isCW_L (settle s) = kl_isCW_L s := rfl
@[simp] theorem kl_isCW_W_settle (s : KSt) : kl_isCW_W (settle s) = kl_isCW_W s := rfl
@[simp] theorem kl_isCW_D_settle (s : KSt) : kl_isCW_D (settle s) = kl_isCW_D s := rfl
@[simp] theorem kl_isPK_L_settle (s : KSt) : kl_isPK_L (settle s) = kl_isPK_L s := rfl
@[simp] theorem kl_isPK_W_settle (s : KSt) : kl_isPK_W (settle s) = kl_isPK_W s := rfl
@[simp] theorem kl_isPK_D_settle (s : KSt) : kl_isPK_D (settle s) = kl_isPK_D s := rfl
@[simp] theorem kl_isLF_settle (s : KSt) : kl_isLF (settle s) = kl_isLF s := rfl
@[simp] theorem kl_isND_I_settle (s : KSt) : kl_isND_I (settle s) = kl_isND_I s := rfl
@[simp] theorem kl_isND_L_settle (s : KSt) : kl_isND_L (settle s) = kl_isND_L s := rfl
@[simp] theorem kl_isND_W_settle (s : KSt) : kl_isND_W (settle s) = kl_isND_W s := rfl
@[simp] theorem kl_isND_D_settle (s : KSt) : kl_isND_D (settle s) = kl_isND_D s := rfl
@[simp] theorem kl_isSU_L_settle (s : KSt) : kl_isSU_L (settle s) = kl_isSU_L s := rfl
@[simp] theorem kl_isSU_W_settle (s : KSt) : kl_isSU_W (settle s) = kl_isSU_W s := rfl
@[simp] theorem kl_isSU_D_settle (s : KSt) : kl_isSU_D (settle s) = kl_isSU_D s := rfl
@[simp] theorem kl_isFO_L_settle (s : KSt) : kl_isFO_L (settle s) = kl_isFO_L s := rfl
@[simp] theorem kl_isFO_W_settle (s : KSt) : kl_isFO_W (settle s) = kl_isFO_W s := rfl
@[simp] theorem kl_isFO_D_settle (s : KSt) : kl_isFO_D (settle s) = kl_isFO_D s := rfl
@[simp] theorem kl_isFE_settle (s : KSt) : kl_isFE (settle s) = kl_isFE s := rfl
@[simp] theorem kl_kSEC_settle (s : KSt) : kl_kSEC (settle s) = kl_kSEC s := rfl
@[simp] theorem kl_kCHAIN_settle (s : KSt) : kl_kCHAIN (settle s) = kl_kCHAIN s := rfl
@[simp] theorem kl_kPKH_settle (s : KSt) : kl_kPKH (settle s) = kl_kPKH s := rfl
@[simp] theorem kl_kCOPY_settle (s : KSt) : kl_kCOPY (settle s) = kl_kCOPY s := rfl
@[simp] theorem kl_kWR_settle (s : KSt) : kl_kWR (settle s) = kl_kWR s := rfl
@[simp] theorem kl_kKEYS_settle (s : KSt) : kl_kKEYS (settle s) = kl_kKEYS s := rfl
@[simp] theorem kl_kNODE_settle (s : KSt) : kl_kNODE (settle s) = kl_kNODE s := rfl
@[simp] theorem kl_kSUR_settle (s : KSt) : kl_kSUR (settle s) = kl_kSUR s := rfl
@[simp] theorem kl_kFOLD_settle (s : KSt) : kl_kFOLD (settle s) = kl_kFOLD s := rfl
@[simp] theorem kl_isHash_settle (s : KSt) : kl_isHash (settle s) = kl_isHash s := rfl
@[simp] theorem kl_srcMem_settle (s : KSt) : kl_srcMem (settle s) = kl_srcMem s := rfl
@[simp] theorem kl_adrsC_settle (s : KSt) : kl_adrsC (settle s) = kl_adrsC s := rfl
@[simp] theorem kl_segSel_settle (s : KSt) : kl_segSel (settle s) = kl_segSel s := rfl
@[simp] theorem kl_desc_settle (s : KSt) : kl_desc (settle s) = kl_desc s := rfl
@[simp] theorem kl_dSrc_settle (s : KSt) : kl_dSrc (settle s) = kl_dSrc s := rfl
@[simp] theorem kl_dAddr_settle (s : KSt) : kl_dAddr (settle s) = kl_dAddr s := rfl
@[simp] theorem kl_dLen_settle (s : KSt) : kl_dLen (settle s) = kl_dLen s := rfl
@[simp] theorem kl_lastIdx_settle (s : KSt) : kl_lastIdx (settle s) = kl_lastIdx s := rfl
@[simp] theorem kl_isLastSeg_settle (s : KSt) : kl_isLastSeg (settle s) = kl_isLastSeg s := rfl
@[simp] theorem kl_wrActive_settle (s : KSt) : kl_wrActive (settle s) = kl_wrActive s := rfl
@[simp] theorem kl_wData_settle (s : KSt) : kl_wData (settle s) = kl_wData s := rfl
@[simp] theorem kl_kRA_settle (s : KSt) : kl_kRA (settle s) = kl_kRA s := rfl
@[simp] theorem kl_memByte2_settle (s : KSt) : kl_memByte2 (settle s) = kl_memByte2 s := rfl
@[simp] theorem kl_theByte_settle (s : KSt) : kl_theByte (settle s) = kl_theByte s := rfl
@[simp] theorem kl_inLastS_settle (s : KSt) : kl_inLastS (settle s) = kl_inLastS s := rfl
@[simp] theorem kl_sds_settle (s : KSt) : kl_sds (settle s) = kl_sds s := rfl
@[simp] theorem kl_spDs_settle (s : KSt) : kl_spDs (settle s) = kl_spDs s := rfl
@[simp] theorem kl_surLen_settle (s : KSt) : kl_surLen (settle s) = kl_surLen s := rfl
@[simp] theorem kl_spOutLen_settle (s : KSt) : kl_spOutLen (settle s) = kl_spOutLen s := rfl
@[simp] theorem kl_outV_settle (s : KSt) (x : KInV) : kl_outV (settle s) x = kl_outV s x := rfl
@[simp] theorem kl_capCur_settle (s : KSt) (x : KInV) : kl_capCur (settle s) x = kl_capCur s x := rfl
@[simp] theorem kl_capM1_settle (s : KSt) (x : KInV) : kl_capM1 (settle s) x = kl_capM1 s x := rfl
@[simp] theorem kl_capM2_settle (s : KSt) (x : KInV) : kl_capM2 (settle s) x = kl_capM2 s x := rfl
@[simp] theorem kl_capP_settle (s : KSt) (x : KInV) : kl_capP (settle s) x = kl_capP s x := rfl
@[simp] theorem kl_ldS_settle (s : KSt) (x : KInV) : kl_ldS (settle s) x = kl_ldS s x := rfl
@[simp] theorem kl_lastLeaf_settle (s : KSt) : kl_lastLeaf (settle s) = kl_lastLeaf s := rfl
@[simp] theorem kl_lvlEnd_settle (s : KSt) : kl_lvlEnd (settle s) = kl_lvlEnd s := rfl
@[simp] theorem kl_zEqB_settle (s : KSt) : kl_zEqB (settle s) = kl_zEqB s := rfl
@[simp] theorem kl_bp1_settle (s : KSt) : kl_bp1 (settle s) = kl_bp1 s := rfl
@[simp] theorem kl_dd_settle (s : KSt) (x : KInV) : kl_dd (settle s) x = kl_dd s x := rfl
@[simp] theorem kl_off_settle (s : KSt) (x : KInV) : kl_off (settle s) x = kl_off s x := rfl
@[simp] theorem kl_isSurSel_settle (s : KSt) (x : KInV) : kl_isSurSel (settle s) x = kl_isSurSel s x := rfl
@[simp] theorem kl_mm_settle (s : KSt) (x : KInV) : kl_mm (settle s) x = kl_mm s x := rfl
@[simp] theorem kl_mm16_settle (s : KSt) (x : KInV) : kl_mm16 (settle s) x = kl_mm16 s x := rfl
@[simp] theorem kl_mul20_settle (s : KSt) (x : KInV) : kl_mul20 (settle s) x = kl_mul20 s x := rfl
@[simp] theorem kl_rb16_settle (s : KSt) (x : KInV) : kl_rb16 (settle s) x = kl_rb16 s x := rfl
@[simp] theorem kl_rdMain_settle (s : KSt) (x : KInV) : kl_rdMain (settle s) x = kl_rdMain s x := rfl
@[simp] theorem kl_rdAddr_settle (s : KSt) (x : KInV) : kl_rdAddr (settle s) x = kl_rdAddr s x := rfl

@[simp] theorem lnext_settle (s : KSt) : lnext (settle s) = lnext s := rfl
@[simp] theorem clrA_settle (s : KSt) : clrA (settle s) = clrA s := rfl

/-! ## Tactics -/

/-- The state flags. -/
macro "kflags" : tactic => `(tactic| simp only [kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux] at *)

/-- Projections of `kP` / `settle` into their split definitions. -/
macro "kproj" : tactic => `(tactic| simp only [nrmL, Prod.mk.injEq, kr_stR_kP, kr_launchR_kP, kr_opRunR_kP, kr_freshR_kP, kr_kindR_kP, kr_segR_kP, kr_srcR_kP, kr_addrR_kP, kr_remR_kP, kr_curR_kP, kr_pR_kP, kr_adrsSh_kP, kr_layerR_kP, kr_leafR_kP, kr_typeR_kP, kr_w2R_kP, kr_hR_kP, kr_ptrR_kP, kr_wptrR_kP, kr_wptr2R_kP, kr_rd2R_kP, kr_prevR_kP, kr_cntR_kP, kr_bR_kP, kr_ocntR_kP, kr_sWenR_kP, kr_sWen2R_kP, kr_sDataR_kP, kr_doneR_kP, kr_kBankR_kP, kr_kWBankR_kP, kr_wpR_kP, kr_pSR_kP, kr_stR_settle, kr_launchR_settle, kr_opRunR_settle, kr_freshR_settle, kr_kindR_settle, kr_segR_settle, kr_srcR_settle, kr_addrR_settle, kr_remR_settle, kr_curR_settle, kr_pR_settle, kr_adrsSh_settle, kr_layerR_settle, kr_leafR_settle, kr_typeR_settle, kr_w2R_settle, kr_hR_settle, kr_ptrR_settle, kr_wptrR_settle, kr_wptr2R_settle, kr_rd2R_settle, kr_prevR_settle, kr_cntR_settle, kr_bR_settle, kr_ocntR_settle, kr_sWenR_settle, kr_sWen2R_settle, kr_sDataR_settle, kr_doneR_settle, kr_kBankR_settle, kr_kWBankR_settle, kr_wpR_settle, kr_pSR_settle])

/-! ## Descriptor sources -/

theorem ex_src (a : BitVec 3) (b : BitVec 16) (c : BitVec 10) : BitVec.extractLsb' 26 3 ((a ++ b) ++ c) = a := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (26 + i < 10) := by omega
  have h2 : ¬ (26 + i - 10 < 16) := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
  rw [show 26 + i - 10 - 16 = i by omega]
  simp [BitVec.getLsbD_eq_getElem hi]

theorem bv3_cases (v : BitVec 3) : v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  revert v; decide

theorem bv4_cases (v : BitVec 4) : v = 0#4 ∨ v = 1#4 ∨ v = 2#4 ∨ v = 3#4 ∨ v = 4#4 ∨ v = 5#4 ∨ v = 6#4 ∨ v = 7#4 ∨
    v = 8#4 ∨ v = 9#4 ∨ v = 10#4 ∨ v = 11#4 ∨ v = 12#4 ∨ v = 13#4 ∨ v = 14#4 ∨ v = 15#4 := by
  revert v; decide

theorem and3 (y : BitVec 2) : (y &&& 3#2) = y := by revert y; decide

set_option maxHeartbeats 4000000 in
/-- The source a segment descriptor names, per kind (read in the descriptor table `desc`): never 6 / 7; the secrets
    (kind 0) never read scratch (0) or kept (5); the copy (kind 3) reads scratch; the write (kind 4) reads cur (1). -/
theorem dSrc_ok (s : KSt) : kl_dSrc s ≠ 6#3 ∧ kl_dSrc s ≠ 7#3 ∧
    (kr_kindR s = 0#4 → kl_dSrc s ≠ 0#3 ∧ kl_dSrc s ≠ 5#3) ∧ (kr_kindR s = 3#4 → kl_dSrc s = 0#3) ∧
    (kr_kindR s = 4#4 → kl_dSrc s = 1#3) := by
  unfold kl_dSrc kl_desc
  simp only [vmux, apply_ite (BitVec.extractLsb' 26 3)]
  rcases bv4_cases (kr_kindR s) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases bv3_cases (kl_segSel s) with g | g | g | g | g | g | g | g <;> simp [h, g, ex_src]

/-! ## The control invariant -/

/-- The states in which an operation is launched / running (KY_W, SEC_W, CC_W, CH_W, CW_W, PK_W, ND_W, SU_W, FO_W). -/
def kIsW (s : KSt) : Prop := kr_stR s = 2#6 ∨ kr_stR s = 5#6 ∨ kr_stR s = 8#6 ∨ kr_stR s = 11#6 ∨ kr_stR s = 14#6 ∨
  kr_stR s = 17#6 ∨ kr_stR s = 22#6 ∨ kr_stR s = 25#6 ∨ kr_stR s = 28#6

/-- The adapter's registers: the request level and the latched `ds` / `len`. -/
abbrev kReq (s : KSt) : Bool := s.C.1
abbrev kDs (s : KSt) : BitVec 8 := s.C.2.1
abbrev kLen (s : KSt) : BitVec 16 := s.C.2.2.1

/-- The sources each kind's segments use (descriptor table). -/
def srcOK (s : KSt) : Prop :=
  kr_srcR s ≠ 6#3 ∧ kr_srcR s ≠ 7#3 ∧ (kr_kindR s = 0#4 → kr_srcR s ≠ 0#3 ∧ kr_srcR s ≠ 5#3) ∧
    (kr_kindR s = 3#4 → kr_srcR s = 0#3) ∧ (kr_kindR s = 4#4 → kr_srcR s = 1#3)

/-- The reachable control invariant. -/
structure InvK (s : KSt) : Prop where
  la : kr_launchR s = true → kIsW s ∧ kr_opRunR s = false
  op : kr_opRunR s = true → kIsW s ∧ kr_launchR s = false
  req : kReq s = (kr_opRunR s && kl_isHash s)
  sw : kr_sWenR s = true → kr_kindR s = 0#4
  src : kr_opRunR s = true → srcOK s
  dn : kr_doneR s = true → kr_stR s = 0#6
  kwb : kr_kWBankR s = (kr_wptr2R s).extractLsb' 14 2

theorem invK_init : InvK kS0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;> simp [kS0, kL0] at h

theorem w_noidle {s : KSt} (hW : kIsW s) : kr_stR s ≠ 0#6 := by
  unfold kIsW at hW; rcases hW with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem w_lnext {s : KSt} (hW : kIsW s) : lnext s = false := by
  unfold kIsW at hW
  rcases hW with h|h|h|h|h|h|h|h|h <;> simp [lnext, kn_launchR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, h]

/-- In a W state the step keeps the kind, gives no launch pulse and no done pulse; without `opDone` it keeps the
    state. -/
theorem w_step (s : KSt) (x : KInV) (hW : kIsW s) :
    kn_kindR s x = kr_kindR s ∧ kn_launchR s x = false ∧ kn_doneR s x = false ∧
    (kl_opDone s x = false → kn_stR s x = kr_stR s) := by
  rcases hW with h|h|h|h|h|h|h|h|h <;> simp [kn_stR, kn_launchR, kn_kindR, kn_doneR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux, h]

theorem isHash_of_kind (s : KSt) (x : KInV) (h : kn_kindR s x = kr_kindR s) : kl_isHash (kP s x) = kl_isHash s := by
  simp only [kl_isHash, kl_kCOPY, kl_kWR, kr_kindR_kP, h]

/-- Without a running operation nothing is accepted. -/
theorem accept_idle (s : KSt) (x : KInV) (h : kr_opRunR s = false) :
    kl_accept s x = false ∧ kl_acceptHash s x = false ∧ kl_accM s x = false ∧ kl_segEnd s x = false := by
  simp [kl_accept, kl_acceptHash, kl_accM, kl_segEnd, kl_inValidS, vmux, h]

theorem opDone_idle (s : KSt) (x : KInV) (hI : InvK s) (hq : kReq s = false → x.dn = false)
    (h : kr_opRunR s = false) : kl_opDone s x = false := by
  have hr : kReq s = false := by rw [hI.req, h]; rfl
  simp [kl_opDone, vmux, (accept_idle s x h).2.2.2, hq hr]

/-- The launch states step into W states. -/
theorem l_step (s : KSt) (x : KInV) (h : kn_launchR s x = true) : kIsW (kP s x) ∧ ¬ kIsW s := by
  simp only [kn_launchR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux, band_def, bor_def, bnot_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  unfold kIsW
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|⟨h, h'⟩) <;> simp [kn_stR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux, h] <;> simp_all

theorem opRun_step (s : KSt) (x : KInV) : kn_opRunR s x = (kr_launchR s || (!kl_opDone s x && kr_opRunR s)) := by
  simp only [kn_opRunR, vmux]; cases kr_launchR s <;> cases kl_opDone s x <;> simp

set_option maxHeartbeats 4000000 in
theorem invK_step (s : KSt) (x : KInV) (hI : InvK s) (hq : kReq s = false → x.dn = false) : InvK (kP s x) := by
  have hopR := opRun_step s x
  have hW : kr_launchR s = true ∨ kr_opRunR s = true → kIsW s := by
    rintro (h | h)
    · exact (hI.la h).1
    · exact (hI.op h).1
  refine ⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · -- la
    obtain ⟨h1, h2⟩ := l_step s x h
    refine ⟨h1, ?_⟩
    have hl : kr_launchR s = false := by
      cases hx : kr_launchR s
      · rfl
      · exact absurd (hW (Or.inl hx)) h2
    have ho : kr_opRunR s = false := by
      cases hx : kr_opRunR s
      · rfl
      · exact absurd (hW (Or.inr hx)) h2
    show kn_opRunR s x = false
    rw [hopR, hl, ho]; simp
  · -- op
    show kIsW (kP s x) ∧ kn_launchR s x = false
    rw [kr_opRunR_kP, hopR] at h
    by_cases hl : kr_launchR s = true
    · have hw := (hI.la hl).1
      obtain ⟨-, h2, -, h4⟩ := w_step s x hw
      have hd := opDone_idle s x hI hq (hI.la hl).2
      exact ⟨by unfold kIsW; rw [kr_stR_kP, h4 hd]; exact hw, h2⟩
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      have hw := (hI.op ho).1
      obtain ⟨-, h2, -, h4⟩ := w_step s x hw
      exact ⟨by unfold kIsW; rw [kr_stR_kP, h4 hd]; exact hw, h2⟩
  · -- req
    show (clNext s.C (kr_launchR s && kl_isHash s) (kl_spDs s) (kl_spOutLen s) x.dn).1 = (kn_opRunR s x && kl_isHash (kP s x))
    rw [hopR]
    simp only [clNext]
    by_cases hlo : kr_launchR s = true ∨ kr_opRunR s = true
    · have hk := (w_step s x (hW hlo)).1
      rw [isHash_of_kind s x hk]
      have hr := hI.req
      simp only [kReq] at hr
      rw [hr]
      cases hh : kl_isHash s
      · simp
      · have hod : kl_opDone s x = x.dn := by simp [kl_opDone, vmux, hh]
        rw [hod]
        cases kr_launchR s <;> cases x.dn <;> cases kr_opRunR s <;> rfl
    · simp only [not_or, Bool.not_eq_true] at hlo
      obtain ⟨h1, h2⟩ := hlo
      have hr := hI.req
      simp only [kReq] at hr
      rw [h1, h2]
      rw [h2] at hr
      simp [hr]
  · -- sw
    simp only [kr_sWenR_kP, kn_sWenR, kl_capM1, kl_outV, band_def, Bool.and_eq_true] at h
    obtain ⟨⟨-, ho⟩, hk⟩ := h
    rw [kr_kindR_kP, (w_step s x (hW (Or.inr ho))).1]
    simpa [kl_kSEC] using hk
  · -- src
    rw [kr_opRunR_kP, hopR] at h
    have hlo : kr_launchR s = true ∨ kr_opRunR s = true := by
      cases hl : kr_launchR s
      · simp [hl] at h; exact Or.inr h.2
      · exact Or.inl rfl
    have hk := (w_step s x (hW hlo)).1
    have hs : kn_srcR s x = (if (kr_launchR s || kl_segEnd s x) = true then kl_dSrc s else kr_srcR s) := rfl
    obtain ⟨d1, d2, d3, d4, d5⟩ := dSrc_ok s
    unfold srcOK
    rw [kr_srcR_kP, kr_kindR_kP, hk, hs]
    split
    · exact ⟨d1, d2, d3, d4, d5⟩
    · have ho : kr_opRunR s = true := by
        rename_i hne
        cases hl : kr_launchR s
        · simp [hl] at h; exact h.2
        · simp [hl] at hne
      exact hI.src ho
  · -- dn
    simp only [kr_doneR_kP, kn_doneR, kl_isFE, beq_iff_eq] at h
    show kn_stR s x = 0#6
    simp [kn_stR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W, kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF, kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE, vmux, h]
  · -- kwb
    show kn_kWBankR s x = (kn_wptr2R s x).extractLsb' 14 2
    simp only [kn_kWBankR, kn_wptr2R, and3]

/-! ## The read latches: restored before use -/

/-- The scratch latch holds the word at the current read address when the feeder reads it (source 0, `freshR` set, an
    operation running); the S latch whenever an operation runs (its read address is the next pointer, so it is always
    fresh). The kept banks' latches and `kBankR`: `LatK`. -/
structure Lat (s : KSt) : Prop where
  scr : kr_opRunR s = true → kr_freshR s = true → kr_srcR s = 0#3 → s.Dscr = s.Mscr ((kr_addrR s).extractLsb' 0 10)
  ps : kr_opRunR s = true → s.Dps = s.Mps ((0#2 : BitVec 2) ++ kr_pSR s)

/-- The kept read (source 5, `freshR` set, an operation running): the bank select and the three bank latches hold the
    words at the current read address. Unlike `Lat` this is not kept by every step: a kept write in the step before (an
    output byte of the same request two cycles earlier) may hit the read address. It holds after every step without a
    pending kept write (`latK_step`) and after a launch (`latK_launch`); within a request window the contract
    (`ordered`: no output byte before the last pair is accepted) gives it at every accept (IP/PQC/Proof/KeygenRequest.lean). -/
def LatK (s : KSt) : Prop :=
  kr_opRunR s = true → kr_freshR s = true → kr_srcR s = 5#3 →
    kr_kBankR s = (kr_addrR s).extractLsb' 14 2 ∧ s.Dk0 = s.Mk0 (kl_kRA s) ∧ s.Dk1 = s.Mk1 (kl_kRA s) ∧
    s.Dk2 = s.Mk2 (kl_kRA s)

theorem lat_init : Lat kS0 := ⟨fun h => by simp [kS0, kL0] at h, fun h => by simp [kS0, kL0] at h⟩

theorem fresh_step (s : KSt) (x : KInV) :
    kn_freshR s x = !(kr_launchR s || (kl_accept s x && (kl_srcMem s || kl_segEnd s x))) := rfl

theorem src_step (s : KSt) (x : KInV) :
    kn_srcR s x = (if (kr_launchR s || kl_segEnd s x) = true then kl_dSrc s else kr_srcR s) := rfl

theorem addr_step (s : KSt) (x : KInV) : kn_addrR s x = (if (kr_launchR s || kl_segEnd s x) = true then kl_dAddr s
    else if (kl_accept s x && kl_srcMem s) = true then kr_addrR s + 1#16
    else if kl_isIDLE s = true then kl_rdAddr s x else kr_addrR s) := rfl

theorem segEnd_acc (s : KSt) (x : KInV) (h : kl_segEnd s x = true) : kl_accept s x = true := by
  simp only [kl_segEnd, band_def, Bool.and_eq_true] at h; exact h.1

theorem w_notidle (s : KSt) (hW : kIsW s) : kl_isIDLE s = false := by
  simp only [kl_isIDLE, beq_eq_false_iff_ne]; exact w_noidle hW

/-- After a step with `freshR` set and an operation running: no launch, the operation was running, no segment end,
    the source and (when nothing was accepted from a memory) the address are unchanged. -/
theorem fresh_facts (s : KSt) (x : KInV) (hI : InvK s) (ho : kn_opRunR s x = true) (hf : kn_freshR s x = true) :
    kr_launchR s = false ∧ kr_opRunR s = true ∧ kl_segEnd s x = false ∧ kn_srcR s x = kr_srcR s ∧
    (kl_srcMem s = true → kl_accept s x = false ∧ kn_addrR s x = kr_addrR s) := by
  rw [fresh_step] at hf
  rw [opRun_step] at ho
  have hl : kr_launchR s = false := by cases h : kr_launchR s <;> simp_all
  have hse : kl_segEnd s x = false := by
    cases h : kl_segEnd s x
    · rfl
    · have := segEnd_acc s x h; simp_all
  have hop : kr_opRunR s = true := by simp_all
  have hid := w_notidle s (hI.op hop).1
  refine ⟨hl, hop, hse, by rw [src_step, hl, hse]; rfl, fun hm => ?_⟩
  have ha : kl_accept s x = false := by cases h : kl_accept s x <;> simp_all
  exact ⟨ha, by rw [addr_step, hl, hse, ha, hid]; rfl⟩

/-- Every state after a step satisfies `Lat` (the latch at `t + 1` is the memory at `t` at the address at `t`; the
    conditions of `Lat` exclude a change of the address and a write to it in that step). -/
theorem lat_step (s : KSt) (x : KInV) (hI : InvK s) : Lat (kP s x) := by
  refine ⟨fun ho hf hs => ?_, fun ho => ?_⟩
  · rw [kr_opRunR_kP] at ho; rw [kr_freshR_kP] at hf; rw [kr_srcR_kP] at hs
    obtain ⟨hl, hop, hse, hsrc, hm⟩ := fresh_facts s x hI ho hf
    have hs0 : kr_srcR s = 0#3 := hsrc ▸ hs
    obtain ⟨-, haddr⟩ := hm (by simp [kl_srcMem, hs0])
    have hsw : kr_sWenR s = false := by
      cases h : kr_sWenR s
      · rfl
      · exact absurd hs0 ((hI.src hop).2.2.1 (hI.sw h)).1
    have hwr : kl_wrActive s = false := by
      cases h : kl_wrActive s
      · rfl
      · simp only [kl_wrActive, kl_kWR, band_def, Bool.and_eq_true, beq_iff_eq] at h
        have := (hI.src hop).2.2.2.2 h.2
        rw [hs0] at this; exact absurd this (by decide)
    have hwe : kl_wEn s = false := by simp [kl_wEn, hsw, hwr]
    simp only [kP_Dscr, kP_Mscr, kr_addrR_kP, haddr, hwe, Bool.false_and, Bool.false_eq_true, ite_false]
  · rw [kr_opRunR_kP, opRun_step] at ho
    have hlo : kr_launchR s = true ∨ kr_opRunR s = true := by
      cases h : kr_launchR s
      · simp [h] at ho; exact Or.inr ho.2
      · exact Or.inl rfl
    have hW : kIsW s := by rcases hlo with h | h; exact (hI.la h).1; exact (hI.op h).1
    have hid := w_notidle s hW
    simp only [kP_Dps, kP_Mps, hid, Bool.false_and, Bool.false_eq_true, ite_false, kr_pSR_kP, kn_pSR]
    rfl

/-- Every state after a step without a pending kept write satisfies `LatK`. -/
theorem latK_step (s : KSt) (x : KInV) (hI : InvK s) (hw2 : kr_sWen2R s = false) : LatK (kP s x) := by
  intro ho hf hs
  rw [kr_opRunR_kP] at ho; rw [kr_freshR_kP] at hf; rw [kr_srcR_kP] at hs
  obtain ⟨hl, hop, hse, hsrc, hm⟩ := fresh_facts s x hI ho hf
  have hs5 : kr_srcR s = 5#3 := hsrc ▸ hs
  obtain ⟨-, haddr⟩ := hm (by simp [kl_srcMem, hs5])
  have hra : kl_kRA (kP s x) = kl_kRA s := by simp only [kl_kRA, kr_addrR_kP, haddr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kr_kBankR_kP, kn_kBankR, kr_addrR_kP, haddr, and3]
  · simp only [kP_Dk0, kP_Mk0, hra, hw2, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp only [kP_Dk1, kP_Mk1, hra, hw2, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp only [kP_Dk2, kP_Mk2, hra, hw2, Bool.false_and, Bool.false_eq_true, ite_false]

/-- After a launch pulse `freshR` is low: `LatK` holds vacuously. -/
theorem latK_launch (s : KSt) (x : KInV) (hl : kr_launchR s = true) : LatK (kP s x) := by
  intro _ hf _
  rw [kr_freshR_kP, fresh_step, hl] at hf; simp at hf

/-- Without a hash operation running (the copy and the write read scratch / cur), `LatK` holds vacuously. -/
theorem latK_noreq (s : KSt) (hI : InvK s) (h : kReq s = false) : LatK s := by
  intro ho _ hs
  exfalso
  have hh : kl_isHash s = false := by have := hI.req; rw [h, ho] at this; simpa using this.symm
  simp only [kl_isHash, kl_kCOPY, kl_kWR, bnot_def, band_def, Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_iff_eq] at hh
  obtain ⟨-, -, -, d3, d4⟩ := hI.src ho
  rcases hh with hk | hk
  · rw [d3 hk] at hs; exact absurd hs (by decide)
  · rw [d4 hk] at hs; exact absurd hs (by decide)

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_phi_split
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.invK_step
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.lat_step
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.latK_step
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.dSrc_ok
