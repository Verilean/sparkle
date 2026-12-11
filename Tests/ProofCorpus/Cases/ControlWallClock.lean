-- Corpus control control-wallclock: the wall-clock limit of the manifest row is hit.
-- The file itself is harmless (it sleeps longer than the limit).  The runner kills the process
-- and must classify the result as timeout-or-resource-limit, never as expected-refusal: a limit
-- being hit says nothing about whether a circuit is supported.
import SparkleProof.Single

#eval IO.sleep 20000
