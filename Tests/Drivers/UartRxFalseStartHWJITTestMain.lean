/-
  `uartRxHW` false start (CI group `usb-webserver`): a low pulse shorter than
  half a bit, followed by a high line, is not a start bit; the receiver checks
  the line again at the start bit's midpoint and returns to idle when it is
  high (otherwise it would report a phantom 0xFF).  Glitches of 1, 3 and
  cpb/2 - 1 cycles at bitDiv = 15 and 7, then real frames 0x5A and 0xA5 (the
  second right after a glitch): exactly those two bytes are reported.  The
  framing-error and back-to-back cases are re-run in the same executable.
-/
import Tests.IP.Net.UartHWJITTest

def main : IO Unit := Sparkle.Tests.IP.Net.UartHWJITTest.mainFalseStart
