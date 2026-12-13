import Tools.VedU1Deep
import Sparkle.Gaa.MethodsProbeA
namespace Tests.Gaa.MethodsVedProbeA
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.ProbeA
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide
set_option maxHeartbeats 0
set_option maxSteps 100000000
set_option sparkle.deepNoNative true in
#verify_elab_deep fifoSigA
#ved_u1_deep fifoSigA
end Tests.Gaa.MethodsVedProbeA
