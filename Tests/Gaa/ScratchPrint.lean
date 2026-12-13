import Sparkle.Gaa.FifoCircuit
import Sparkle.Verification.CostCmd
import Sparkle.Library.Queue.SyncFIFO
open Sparkle.Gaa.FifoCircuit
open Sparkle.Verification.Cost
#verify_cost fifoSig { area := 0, depth := 0 }
#verify_cost fifoSig0 { area := 0, depth := 0 }
def syncTop (enqValid : Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) (enqData : Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain (BitVec 32)) (deqReady : Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) := Sparkle.Library.Queue.SyncFIFO.syncFIFO enqValid enqData deqReady
#verify_cost syncTop { area := 0, depth := 0 }
