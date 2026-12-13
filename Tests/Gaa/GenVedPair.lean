import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `pairSig` (performance case: two 8-bit registers, three rules, two of them
  fire together) through `#verify_elab_deep`.

  `#ved_u1_deep pairSig` is NOT run: it was tried twice and the observed failure was the
  resource limit, U1 not proved.  With the default budget (`ved.u1.proofHeartbeats` 8000000)
  `simp` hit the heartbeat limit after 10 min 17 s; with 64000000 it hit `maxRecDepth` after
  62 min 27 s.  `pairSig.T4` and the deep trace are NOT a substitute for U1.  The returned-IR
  U1 for a design where two rules fire in one cycle is `Tests/Gaa/GenVedMf.lean`; see
  `notes/gaa/gen-report.md`.
-/

namespace Tests.Gaa.GenVedPair

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pairSig

#gaa_assert_axioms pairSig.eq_toSignal pairSig.T4

end Tests.Gaa.GenVedPair
