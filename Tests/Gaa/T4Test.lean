import Tools.VedU1Deep
import Sparkle.Gaa.Lower

namespace Tests.Gaa.T4Test

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Lower

#guard_msgs (drop info) in
#verify_elab_deep counterSig

#ved_u1_deep counterSig
end Tests.Gaa.T4Test
