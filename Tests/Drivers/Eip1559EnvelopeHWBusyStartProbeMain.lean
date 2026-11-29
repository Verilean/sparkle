/-
  NOT IN CI — probe for a design defect (found by the co-sim, design left unchanged).
  eip1559EnvelopeHW: a `start` pulse while a request is in flight.  Convention checked (the
  one the earlier fixes adopted): the second pulse is ignored and the first request
  completes with its own result.
  Observed: a start inside the busy window CORRUPTS the header being emitted: the type byte 0x02 is emitted again (valid = start OR inner valid, byte = start ? 0x02 : inner byte, both combinational on start), bodyLen is re-latched mid-header and the inner RLP emitter restarts; observed at +1: a spurious 0x02 at cycle 5, then 0xc5 replaces the expected 0x01 0x2c, done early. Cause: lenR / innerStartR reload and the combinational start terms in IP/Crypto/Eip1559EnvelopeHW.lean, plus the RLPHW start priority.
  See the module header of the test file for the inputs and cycles.
-/
import Tests.IP.Crypto.Eip1559EnvelopeHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Crypto.Eip1559EnvelopeHWJITTest.probeMain
