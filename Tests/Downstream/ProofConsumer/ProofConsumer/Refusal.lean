import SparkleProof.Single

/-!
# Refusal: an intended refusal, pinned as the expected result

A circuit whose result is a pair is outside the single-output U1 entry.  The command reports
exactly this error and registers nothing.  `#guard_msgs (error)` makes the file fail if the
text changes, if the circuit is accepted, or if any other message (for example a heartbeat
or recursion limit, which does not read `REFUSED pair8 [multi-output]`) appears.  A refusal
is not a counterexample; it only says this entry made no claim.
-/

open Sparkle.Core.Domain Sparkle.Core.Signal

namespace ProofConsumer

def pair8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8 × BitVec 8) :=
  (fun v => (v, v)) <$> Signal.register 0#8 x

/--
error: VED U1 REFUSED ProofConsumer.pair8 [multi-output]: 2 output projections in one `Signal` (the synthesizer packs it into one port `out`); refused
-/
#guard_msgs (error) in
#ved_u1 pair8

-- No theorem was registered for the refused circuit.
/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from do
  return (← Lean.getEnv).contains `ProofConsumer.pair8.ved_u1

end ProofConsumer
