import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped
import Sparkle.Library.Queue.SyncFIFO
import Sparkle.Gaa.FifoHand
open Sparkle.Core.Domain Sparkle.Core.Signal
def syncTop (enqValid : Signal defaultDomain Bool) (enqData : Signal defaultDomain (BitVec 32)) (deqReady : Signal defaultDomain Bool) := Sparkle.Library.Queue.SyncFIFO.syncFIFO enqValid enqData deqReady
#sim syncTop
#print syncTop.Sim.SimOutput
#print syncTop.Sim.SimInput
open Sparkle.Gaa.FifoHand
#sim handFifo
#print handFifo.Sim.SimOutput
#print handFifo.Sim.SimInput
