/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  rlpHeaderHW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: a start inside the busy window CORRUPTS the header being emitted: lenR/listR/hLenR/cntR are reloaded mid-header, so bytes of the new header replace the rest of the old one (e.g. len 300 list header c9 01 2c interrupted at +1 by len 5: byte 0 becomes 0x85 at cycle 6, the 0x2c byte is lost, done comes one cycle early). Cause: lenR/listR/hLenR/cntR <~ mux start ... with no idle guard in IP/Crypto/RLPHW.lean (cntR start priority).
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.RLPHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.RLPHWJITTest.probeMain
