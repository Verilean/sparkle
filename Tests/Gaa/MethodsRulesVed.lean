import Tools.VedU1Deep
import Sparkle.Gaa.MethodsRulesPipe
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit E, part 2: one attempt of the returned-IR check on the surface pipeline circuit
  `pipeRules` (`rules do` with instances and sharing): `#verify_elab_deep` and `#ved_u1_deep`.
  A measurement for the U1 fan-out work; no budget is raised and no tool is changed.  Not part of CI
  (lib `Tests.Gaa.MethodsRulesVed`).  Result: `notes/gaa/methods-report.md`, "Surface syntax".
-/

namespace Tests.Gaa.MethodsRulesVed

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.Surface

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pipeRules

#ved_u1_deep pipeRules

/-- IR output = `pipeRules` (U1Stmt); `pipeRules` = the `cycleP` iterate of the flattened schedule. -/
theorem pipeRules_endpoint :
    (∀ iv id rdy, SysP.T4 pipeRules.sys (InsT.get _ (iv, (id, (rdy, ())))) (pipeRules iv id rdy)) ∧
      U1Stmt pipeRules.ved_contract pipeRules.ved_mod pipeRules :=
  ⟨pipeRules.T4, pipeRules.ved_u1⟩

#gaa_assert_axioms pipeRules.eq_toSignal pipeRules.T4 pipeRules.ved_u1 pipeRules_endpoint

end Tests.Gaa.MethodsRulesVed
