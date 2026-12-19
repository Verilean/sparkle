import Tools.VedU1Deep
import Sparkle.Gaa.MethodsRulesPipe
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit E, part 2: the returned-IR check on the surface pipeline circuit `pipeRules` (`rules do` with instances and
  sharing): `#verify_elab_deep` and `#ved_u1_deep` in cone mode (option `sparkle.vedConeSplit`, off by default), as for the
  generated `pipeSig` (`Tests/Gaa/GenVedPipe.lean`).  The 8 000 000-heartbeat budget of the proof script is unchanged.
  About 18 minutes: not in build.yml; CI runs it in the VED workflow, part `gaa-pipe` (lib `Tests.Gaa.GenVedPipe`; not on
  Lean v4.32.1, see `notes/gaa/u1-fanout-report.md`, "Lean versions").  History: `notes/gaa/methods-report.md`,
  "Surface syntax"; `notes/gaa/u1-fanout-report.md`, rounds 3 and 4.
-/

namespace Tests.Gaa.MethodsRulesVed

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.Surface

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option maxHeartbeats 4000000 in
set_option sparkle.deepNoNative true in
set_option sparkle.deepFanOut true in
#verify_elab_deep pipeRules

set_option sparkle.vedConeSplit true in
#ved_u1_deep pipeRules

/-- IR output = `pipeRules` (U1Stmt); `pipeRules` = the `cycleP` iterate of the flattened schedule. -/
theorem pipeRules_endpoint :
    (∀ iv id rdy, SysP.T4 pipeRules.sys (InsT.get _ (iv, (id, (rdy, ())))) (pipeRules iv id rdy)) ∧
      U1Stmt pipeRules.ved_contract pipeRules.ved_mod pipeRules :=
  ⟨pipeRules.T4, pipeRules.ved_u1⟩

#gaa_assert_axioms pipeRules.eq_toSignal pipeRules.T4 pipeRules.ved_u1 pipeRules_endpoint

end Tests.Gaa.MethodsRulesVed
