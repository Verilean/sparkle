/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is fixed.

  Defect: `IP.Net.Ethernet.rxFramer` payload state is sticky ("Sticky at 14 until
  rxSop re-arms the parser") and `payloadValid := inPayload && valid` is a
  combinational function of the OLD state.  So in the sop cycle of every frame
  after the first (state still PAYLOAD from the previous frame, `valid` high
  because sop is aligned with byte 0), `payloadValid` is 1 and `payloadByte` is
  the new frame's first DMAC byte: a phantom payload beat before the header of
  the new frame.

  Inputs: two frames back to back on the byte interface, each 14 header bytes
  + 4 payload bytes, 5 idle cycles between them (rxValid low).
  Cycle: the sop cycle of frame 2.
  Expected: payloadValid = 0 (header phase).  Observed: payloadValid = 1,
  payloadByte = DMAC byte 0 of frame 2.
  Suspected source: IP/Net/Ethernet.lean, `let payloadValid := inPayload &&& valid`
  (rxFramer), with `st` only cleared by `sop`.
  Fix idea: gate with `~~~sop`, or return to idle on `rxEop`.
-/
import Tests.IP.Net.EthernetHWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.NetHW
open Sparkle.Tests.IP.Net.EthernetHWJITTest

namespace Sparkle.Tests.IP.Net.EthernetRxSopPayloadHWJITProbe

def main : IO Unit := do
  let rx ← ethRxTop.Sim.load
  let f1 := frameBytes 0x0102030405FF 0xAABBCCDDEE01 0x0806 [1, 2, 3, 4]
  let f2 := frameBytes 0x112233445566 0x778899AABBCC 0x0800 [5, 6, 7, 8]
  let (r1, a) := rxFrame (rxIdle #[] 3 1) f1 0 5
  let (r2, b) := rxFrame (rxIdle r1 5 6) f2 0 7
  let rows := rxIdle r2 6 8
  let tr ← runJit rx.handle 6 rows
  let errs := rxErrors tr #[a, b] true
  JIT.destroy rx.handle
  if errs.isEmpty then
    IO.println "PASS: no phantom payload beat at the sop cycle"
  else
    for e in errs do IO.println s!"  ✗ {e}"
    IO.println s!"  (sop cycle of frame 2 = {b.sop})"
    IO.println "FAIL (known defect: sticky payload state, see header)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.EthernetRxSopPayloadHWJITProbe
