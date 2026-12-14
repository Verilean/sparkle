import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `pairSig` through `#ved_u1_deep` in cone mode (option `sparkle.vedConeSplit`, off by default: every other test
  of this directory uses the default script).  The fast regression row of the mode that closes the pipeline
  (`Tests/Gaa/GenVedPipe.lean`, about 18 minutes, CI part `gaa-pipe` of the VED workflow).  See `notes/gaa/u1-fanout-report.md`, rounds 3 and 4.
-/

namespace Tests.Gaa.GenVedPairCone

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pairSig

set_option sparkle.vedConeSplit true in
#ved_u1_deep pairSig

theorem pair_cone_endpoint :
    (∀ ea eb ec d, Sys.T4 pairSys (InsT.get _ (ea, (eb, (ec, (d, ()))))) (pairSig ea eb ec d)) ∧
      U1Stmt pairSig.ved_contract pairSig.ved_mod pairSig :=
  ⟨pairSig.T4, pairSig.ved_u1⟩

#gaa_assert_axioms pairSig.eq_toSignal pairSig.T4 pairSig.ved_u1 pair_cone_endpoint

end Tests.Gaa.GenVedPairCone
