import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples

namespace Tests.Gaa.GenVedTest

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.GenExamples

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep counterSig

#ved_u1_deep counterSig

end Tests.Gaa.GenVedTest
