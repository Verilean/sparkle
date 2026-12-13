import Tools.VedU1Deep
import Sparkle.Gaa.GenPExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `fwdSig` (port-annotated rules, `gaa_circuitP`) through the returned-IR check:
  `#verify_elab_deep` + `#ved_u1_deep` (U1Stmt), joined with the general T4P in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedPFwd

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenPExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep fwdSig

#ved_u1_deep fwdSig

/-- IR output = `fwdSig` (U1Stmt); `fwdSig` = the `cycleP` iterate (general T4P). -/
theorem fwd_endpoint :
    (∀ k, SysP.T4 fwdSys (InsT.get _ (k, ())) (fwdSig k)) ∧
      U1Stmt fwdSig.ved_contract fwdSig.ved_mod fwdSig :=
  ⟨fwdSig.T4, fwdSig.ved_u1⟩

#gaa_assert_axioms fwdSig.eq_toSignal fwdSig.T4 fwdSig.ved_u1 fwd_endpoint

end Tests.Gaa.GenVedPFwd
