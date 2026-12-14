import Tools.VedU1Deep
import Sparkle.Gaa.MethodsPipeGen
import Sparkle.Gaa.AxiomCheck

namespace Tests.Gaa.ScratchConePipe

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.Pipe

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pipeSig

set_option ved.u1.proofHeartbeats 40000000 in
set_option sparkle.vedConeSplit true in
set_option sparkle.vedStageMarks true in
#ved_u1_deep pipeSig

end Tests.Gaa.ScratchConePipe
