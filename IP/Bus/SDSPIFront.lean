/-
  IP.Bus.SDSPIFront — SD-card SPI byte front end with an independent chip select.

  `SPIHW.spiMasterHW` drives its own `cs` low on `start` and high again after
  every byte.  An SD card in SPI mode needs CS low across a whole command
  frame (6 bytes), the response polling and, for a block read, the data token,
  512 data bytes and 2 CRC bytes.  A per-byte CS release aborts the command
  (the card treats the rising CS as the end of the frame).

  Approach (a): wrap `spiMasterHW` unchanged (mode 0: CPOL=0, CPHA=0), ignore
  its `cs` output, and keep an independent CS register held by the controller:

      csAssert : Bool        — level, held for the whole byte sequence
      start    : Bool        — pulse: send `mosiByte` (accepted only while
                               CS is asserted and no byte is running)
      mosiByte, bitDiv, misoBit as in SPIHW (bitDiv = cycles per SCLK
      half-period − 1, so SCLK = sysclk / (2 (bitDiv+1)))

      sclk, mosi : SPI lines (SCLK idles low)
      cs         : Bool — active low, = not (csAssert delayed by one cycle)
      rxByte     : BitVec 8 — byte clocked in, valid while `done` and until the
                    next byte
      done       : Bool — 1-cycle pulse, byte finished (from SPIHW)
      busy       : Bool — a byte is in progress (set the cycle after an
                    accepted `start`, cleared the cycle after `done`)

  Contract:
  - `cs` goes low one cycle after `csAssert` rises and stays low while
    `csAssert` is held; the controller holds `csAssert` until the last byte's
    `done` has been seen.
  - `start` is a one-cycle pulse accepted only while CS is asserted and `busy`
    is low.  In the cycle of `done`, `busy` is still high (and SPIHW is still
    in its post state), so a `start` pulse in that cycle is **dropped**.  The
    earliest accepted `start` is the cycle after `done`; the gap between bytes
    is then set by the controller's delay, not by this block.
-/
import Sparkle
import IP.Bus.SPIHW

namespace Sparkle.IP.Bus.SDSPIFront

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.IP.Bus.SPIHW

structure FrontOut (dom : DomainConfig) where
  sclk   : Signal dom Bool
  mosi   : Signal dom Bool
  cs     : Signal dom Bool
  rxByte : Signal dom (BitVec 8)
  done   : Signal dom Bool
  busy   : Signal dom Bool

instance {dom : DomainConfig} :
    Sparkle.Core.HasDomain (FrontOut dom) dom := ⟨⟩

def sdSpiFront {dom : DomainConfig}
    (csAssert : Signal dom Bool)
    (start : Signal dom Bool)
    (bitDiv : Signal dom (BitVec 16))
    (mosiByte : Signal dom (BitVec 8))
    (misoBit : Signal dom Bool) :
    FrontOut dom :=
  circuit do
    let csLowR ← Signal.reg false
    let busyR ← Signal.reg false
    let csLowSig := (csLowR : Signal dom Bool)
    let busySig := (busyR : Signal dom Bool)

    -- start only while CS is asserted and no byte is running
    let ok := (csLowSig &&& (~~~busySig : Signal dom Bool) : Signal dom Bool)
    let startG := (start &&& ok : Signal dom Bool)

    let m := spiMasterHW startG (Signal.pure false) (Signal.pure false)
               bitDiv mosiByte misoBit

    csLowR <~ csAssert
    busyR <~ Signal.mux startG (Signal.pure true)
               (Signal.mux m.done (Signal.pure false) busySig)

    return ({ sclk := m.sclk, mosi := m.mosi, cs := (~~~csLowSig : Signal dom Bool),
              rxByte := m.misoByte, done := m.done, busy := busySig } : FrontOut dom)

end Sparkle.IP.Bus.SDSPIFront
