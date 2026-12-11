/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is fixed.

  Defect: `IP.Net.UsbWebServer.usbWebServer` sends only the FIRST byte of its
  response.  `txSequencer` presents one response byte per cycle (`valid` high for 74
  consecutive cycles, then `frameEnd`); `slipFramerHW` forwards them and `uartTxHW`
  accepts a byte only while idle (one byte per 10 * (bitDiv + 1) cycles), but nothing
  in the top-level wiring uses `framer.txReady` or the UART busy flag to hold the
  sequencer, so every byte after the first is dropped and the closing END never goes out.
  Inputs: a SLIP-framed IPv4 + TCP + "GET / HTTP/1.0\r\n\r\n" request as 8-N-1 UART
  bytes at bitDiv 7 (8 cycles per bit).
  Expected: 77 UART frames = SLIP escape of `respPacketBytes` (74 bytes, two 0xC0 escaped
  as DB DC) + closing END.  Observed: one frame, 0x45 (the first IPv4 header byte), at
  cycle 3802; same for every GET (4 GETs -> 4 frames of 0x45).
  Suspected source: IP/Net/UsbWebServer.lean `usbWebServer`: `txSeq` is wired to
  `slipFramerHW` / `uartTxHW` with no backpressure (txSequencer must advance only when
  the framer / UART can take a byte).
-/
import Tests.IP.Net.UsbWebServerHWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.UsbWebServerHWJITTest

namespace Sparkle.Tests.IP.Net.UsbWebServerE2EHWJITProbe

def main : IO Unit := do
  let top ← usbWebServerTop.Sim.load
  let ok ← e2e top.handle true
  JIT.destroy top.handle
  if ok then IO.println "PASS"
  else
    IO.println "FAIL (known defect: usbWebServer sends only the first response byte)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.UsbWebServerE2EHWJITProbe
