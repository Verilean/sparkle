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


-- The same pipeline with every port at 0 (stage (a) behaviour): the throughput comparison.
set_option maxHeartbeats 4000000 in
gaa_circuitP pipeSig0 (inValid inData outReady) := sys0

/-! ### The theorems on the generated circuits

`pipeSig.T4` is the general T4P (`SysP.T4`) for the generated `pipeSig`; the statements of
`MethodsPipeCircuit.lean` are about any `x`, `o` with `SysP.T4 sys x o`. -/

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- The inputs of `pipeSig` as the port tuple that T4P speaks about. -/
abbrev pipeIns (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) : ∀ j : Fin ΔP.length, SigW (ΔP.get j) :=
  InsT.get _ (iv, (id, (rdy, ())))

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- Events are firings: `in_ok`, `out_ok` of the generated circuit hold iff `input`, `output` fired. -/
theorem pipeSig_events (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (inOkOf ((pipeSig iv id rdy).val t) = true ↔
        rI ∈ firedP sched (sys.state (pipeIns iv id rdy) t) (inAt (pipeIns iv id rdy) t)) ∧
    (outOkOf ((pipeSig iv id rdy).val t) = true ↔
        rO ∈ firedP sched (sys.state (pipeIns iv id rdy) t) (inAt (pipeIns iv id rdy) t)) :=
  circuit_events (pipeSig.T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- `stage1` fires iff `f1` is not empty and `f2` is not full after `output`; proved for the fixed
schedule `[output, stage1, input]` (the port checks of `stage1` and `input` pass whenever their
guards hold: `rS_check_L1`, `rI_check_L2`). -/
theorem pipeSig_stage1 (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    rS ∈ firedP sched (sys.state (pipeIns iv id rdy) t) (inAt (pipeIns iv id rdy) t) ↔
      q1 (sys.state (pipeIns iv id rdy) t) ≠ [] ∧
        (if oF (sys.state (pipeIns iv id rdy) t) (inAt (pipeIns iv id rdy) t)
          then (q2 (sys.state (pipeIns iv id rdy) t)).tail
          else q2 (sys.state (pipeIns iv id rdy) t)).length < 4 :=
  circuit_stage1 (pipeSig.T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- Conservation: the accepted inputs through `g` = the emitted outputs, then the content of `f2`,
then the content of `f1` through `g` (inputs from cycle 0 up to `t`, queues at state `t`). -/
theorem pipeSig_conservation (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (acceptedC (pipeIns iv id rdy) (pipeSig iv id rdy) t).map gFun =
      emittedC (pipeSig iv id rdy) t ++ q2 (sys.state (pipeIns iv id rdy) t) ++
        (q1 (sys.state (pipeIns iv id rdy) t)).map gFun :=
  circuit_conservation (pipeSig.T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
theorem pipeSig_bounds (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (q1 (sys.state (pipeIns iv id rdy) t)).length ≤ 4 ∧
      (q2 (sys.state (pipeIns iv id rdy) t)).length ≤ 4 :=
  circuit_bounds (pipeSig.T4 iv id rdy) t

end Sparkle.Gaa.Methods.Pipe
