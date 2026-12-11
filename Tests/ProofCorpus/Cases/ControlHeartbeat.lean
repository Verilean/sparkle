-- Corpus control control-heartbeat: the heartbeat limit is hit inside the entry.
-- `delay8` is accepted with the default limit (case accept-delay8).  Here the same command runs
-- under a tiny limit.  Depending on where the limit is hit the entry reports `VED U1 REFUSED
-- delay8 [proof|kernel|checker]: … heartbeats …` or lets the exception propagate; either way
-- this is a RESOURCE LIMIT, not a refusal of the circuit.  The runner must classify it as
-- timeout-or-resource-limit and never as expected-refusal.
import SparkleProof.Single

open Sparkle.Core.Domain Sparkle.Core.Signal

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

set_option maxHeartbeats 20 in
#ved_u1 delay8
