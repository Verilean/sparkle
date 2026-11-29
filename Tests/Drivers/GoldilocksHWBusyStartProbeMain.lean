/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  goldilocks mulHW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: the pulse RESTARTS the multiply (every register is reloaded): the first request's done never comes, done fires 66 cycles after the second start with the second product; a pulse on the last busy cycle (+65) additionally lets the first done pulse fire with the partial accumulator (a done with a wrong value). Cause: aR/bR/accR/cntR are reloaded on start without an idle guard (IP/Crypto/GoldilocksHW.lean, the 'Signal.mux start ...' updates).
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.GoldilocksHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.GoldilocksHWJITTest.probeMain
