/-
  IP.PQC.Proof.ForsSim — the FORS state machine `fP` (the split form of `fPhi`, `f_phi_split` by kernel `rfl`), and
  the relation `FSim` the FORS proofs compare states with (notes/pqc/shared-sponge.md, section 15.8).
-/
import IP.PQC.Proof.ForsSplit
import IP.PQC.Proof.Stutter

set_option linter.unusedVariables false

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

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_phi_split
