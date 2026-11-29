-- Corpus case refuse-pair8: an intended refusal, NOT pinned with #guard_msgs.
-- The refusal is the file's error message; the runner classifies it by matching that message
-- (exit code 1 alone is not enough).  Same circuit as docs/research/examples/Delay8.lean `pair8`.
import SparkleProof.Single

open Sparkle.Core.Domain Sparkle.Core.Signal

def pair8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8 × BitVec 8) :=
  (fun v => (v, v)) <$> Signal.register 0#8 x

#ved_u1 pair8
