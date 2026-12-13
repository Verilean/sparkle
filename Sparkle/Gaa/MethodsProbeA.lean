import Sparkle.Gaa.GenPCmd
import Sparkle.Gaa.MethodsFifo
namespace Sparkle.Gaa.Methods.ProbeA
open Sparkle.Gaa Sparkle.Gaa.Gen
def sysA : SysP Fifo.Γ Fifo.Δ 32 := ⟨Fifo.init, Fifo.fifoSched, Fifo.firstE⟩
set_option maxHeartbeats 4000000 in
gaa_circuitP fifoSigA (enqValid enqData deqReady) := sysA
end Sparkle.Gaa.Methods.ProbeA
