/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  gmulHW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: the pulse RESTARTS the multiply: the first request's done never comes, done fires 129 cycles after the second start; a pulse on the last busy cycle (+128) lets the first done pulse fire with the unfinished product. Cause: zR/vR/xR/cnt reloaded on start without an idle guard (IP/Crypto/GHASHHW.lean, gmulHW). The operands use even x so the dropped-last-bit defect (gmul-hw-jit-test) does not interfere.
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.GmulHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.GmulHWJITTest.probeMain
