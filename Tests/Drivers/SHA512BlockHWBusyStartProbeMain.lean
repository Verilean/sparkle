/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  sha512BlockHW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: the pulse RESTARTS the compression (a..h, seeds, the 16-word window and the counter are reloaded): the first request's done never comes, done fires 82 cycles after the second start with the second block's digest. Judged against the model with sigma1 rotating by 63 (see sha512-block-hw-jit-test), so only the restart is reported. Cause: no idle guard on start in IP/Crypto/SHA512BlockHW.lean.
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.SHA512BlockHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.SHA512BlockHWJITTest.probeMain
