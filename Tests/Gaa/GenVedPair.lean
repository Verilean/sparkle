import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `pairSig` (performance case: two 8-bit registers, three rules, two of them
  fire together, three Bool input ports) through `#verify_elab_deep` + `#ved_u1_deep` and the endpoint theorem
  `T4 ∧ U1Stmt`.  Before the widened fan-out shape of `Tools/VedU1Deep.lean` (two registers and three or more Bool
  inputs) `#ved_u1_deep pairSig` stopped at the 8 000 000-heartbeat budget (10 min); see `notes/gaa/u1-fanout-report.md`.
-/

namespace Tests.Gaa.GenVedPair

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pairSig

#ved_u1_deep pairSig

theorem pair_endpoint :
    (∀ ea eb ec d, Sys.T4 pairSys (InsT.get _ (ea, (eb, (ec, (d, ()))))) (pairSig ea eb ec d)) ∧
      U1Stmt pairSig.ved_contract pairSig.ved_mod pairSig :=
  ⟨pairSig.T4, pairSig.ved_u1⟩

#gaa_assert_axioms pairSig.eq_toSignal pairSig.T4 pairSig.ved_u1 pair_endpoint

end Tests.Gaa.GenVedPair
