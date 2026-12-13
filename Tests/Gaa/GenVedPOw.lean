import Tools.VedU1Deep
import Sparkle.Gaa.GenPExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `owSig` (port-annotated rules, `gaa_circuitP`) through the returned-IR check:
  `#verify_elab_deep` + `#ved_u1_deep` (U1Stmt), joined with the general T4P in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedPOw

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenPExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep owSig

#ved_u1_deep owSig

/-- IR output = `owSig` (U1Stmt); `owSig` = the `cycleP` iterate (general T4P). -/
theorem ow_endpoint :
    (∀ ea eb, SysP.T4 owSys (InsT.get _ (ea, (eb, ()))) (owSig ea eb)) ∧
      U1Stmt owSig.ved_contract owSig.ved_mod owSig :=
  ⟨owSig.T4, owSig.ved_u1⟩

#gaa_assert_axioms owSig.eq_toSignal owSig.T4 owSig.ved_u1 ow_endpoint

end Tests.Gaa.GenVedPOw
