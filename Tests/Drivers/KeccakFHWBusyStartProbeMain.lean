/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  keccakF1600HW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: the pulse RESTARTS the permutation with the new input lanes: the first request's done never comes, done fires 25 cycles after the second start; a pulse on the last busy cycle (+24) lets the first done pulse fire with the unfinished state (a done with a wrong value). Cause: the lane / round registers are reloaded on start without an idle guard (IP/Crypto/Keccak256HW.lean).
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.KeccakFHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.KeccakFHWJITTest.probeMain
