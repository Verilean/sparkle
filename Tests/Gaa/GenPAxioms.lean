import Sparkle.Gaa.GenPExamples
import Sparkle.Gaa.AxiomCheck

/-!
  Axiom allowlist for the general T4P statements, the stage (a) link through `lift0`, and the
  per-design theorems; plus controls for `gaa_circuitP` on malformed inputs.
-/

namespace Tests.Gaa.GenPAxioms

open Lean Elab Command
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.GenPExamples

#gaa_assert_axioms SysP.T4_toSignal SysP.T4_of_eq Sys.T4_via_lift0 Sys.state_lift0
  EP.sig_val EP.sigB_val nextP_val entsP_rel Rel.step check_eq

#gaa_assert_axioms fwdSig.eq_toSignal fwdSig.T4 owSig.eq_toSignal owSig.T4

/-- error: gaa_circuitP: expected a term of type `SysP Γ Δ w`, got a term of type Nat -/
#guard_msgs in
gaa_circuitP badNat (a) := (5 : Nat)

/-- error: gaa_circuitP: the rule system has 2 inputs, 1 names given -/
#guard_msgs in
gaa_circuitP badArity (a) := owSys

end Tests.Gaa.GenPAxioms
