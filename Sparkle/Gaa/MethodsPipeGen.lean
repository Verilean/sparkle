import Sparkle.Gaa.GenPCmd
import Sparkle.Gaa.MethodsPipe

/-!
  GAA unit E: the circuit of the flattened two-stage pipeline, made by `gaa_circuitP` from the
  `RuleP` values that `flatten` produced (`Pipe.flatten_sched`) and the returned observations
  (`Pipe.flatten_out`).  Nothing per design is proved by hand: `pipeSig.T4` is the general T4P.
-/

namespace Sparkle.Gaa.Methods.Pipe

open Sparkle.Gaa Sparkle.Gaa.Gen

/-- The rule system of the pipeline: initial registers, the flattened schedule, the observations. -/
def sys : SysP ΓP ΔP 35 := ⟨init, sched, outE⟩

set_option maxHeartbeats 4000000 in
gaa_circuitP pipeSig (inValid inData outReady) := sys

end Sparkle.Gaa.Methods.Pipe
