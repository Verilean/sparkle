import Sparkle.Gaa.GenPCmd
import Sparkle.Gaa.Fifo

/-!
  GAA pipeline FIFO as a circuit (unit D, §7): the ported rule system `Fifo.fifoSched` of
  `Fifo.lean`, emitted by `gaa_circuitP`.

  Inputs `enqValid` (1), `enqData` (32), `deqReady` (1).  One 34-bit output
  `E = enq_ok ++ deq_ok ++ first` (bit 33 = `enq_ok`, bit 32 = `deq_ok`, bits 31..0 = `first`),
  evaluated on the cycle-start state and the same cycle's input.
-/

namespace Sparkle.Gaa.FifoCircuit

open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Fifo

/-- `enq_ok ++ deq_ok ++ first`. -/
def outE : E Γ Δ 34 := E.cat enqOkE (E.cat deqOkE firstE)

def fifoSys : SysP Γ Δ 34 := ⟨init, fifoSched, outE⟩

gaa_circuitP fifoSig (enqValid enqData deqReady) := fifoSys

/-- The same FIFO with every port at 0 (stage (a) behaviour), also as a circuit. -/
def fifoSys0 : SysP Γ Δ 34 := ⟨init, fifoSched0, outE⟩

gaa_circuitP fifoSig0 (enqValid enqData deqReady) := fifoSys0

end Sparkle.Gaa.FifoCircuit
