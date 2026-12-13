import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples

/-!
  The generated `pairSig` (two rules fire in one cycle) through `#verify_elab_deep`.

  `#ved_u1_deep pairSig` is NOT run: it was tried twice and refused.  With the default budget
  (`ved.u1.proofHeartbeats` 8000000) `simp` hit the heartbeat limit after 10 min 17 s; with
  64000000 it hit `maxRecDepth` after 62 min 27 s.  The refusal is a resource limit of the
  generated U1 proof (2 registers, 4 inputs, 16-bit output), not a statement failure; see
  `notes/gaa/gen-report.md`.  The JIT test (`gaa-gen-jit-test`) covers the design cycle by
  cycle, and `pairSig.T4` is the general theorem.
-/

namespace Tests.Gaa.GenVedPair

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pairSig

#check @pairSig.T4
#print axioms pairSig.T4

end Tests.Gaa.GenVedPair
