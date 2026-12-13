import Sparkle.Gaa.GenPCmd
import Sparkle.Gaa.MethodsPipeCircuit

/-!
  GAA unit E: the circuit of the flattened two-stage pipeline, made by `gaa_circuitP` from the
  `RuleP` values that `flatten` produced (`Pipe.flatten_sched`) and the returned observations
  (`Pipe.flatten_out`).  Nothing per design is proved by hand: `pipeSig.T4` is the general T4P.
-/

namespace Sparkle.Gaa.Methods.Pipe

open Sparkle.Gaa Sparkle.Gaa.Gen

set_option maxHeartbeats 4000000 in
gaa_circuitP pipeSig (inValid inData outReady) := sys

end Sparkle.Gaa.Methods.Pipe
