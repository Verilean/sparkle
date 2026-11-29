/-
  Cycle-accurate JIT co-sim of `eip1559EnvelopeHW` (generic
  `HeaderStreamHWJITHarness`).  Ports after `#sim`: inputs start = 0, bodyLen = 1;
  outputs headerByte = 0, headerValid = 1, done = 2.

  Pure reference: `#[0x02] ++ RLP.encodeLength bodyLen 0xc0`.  Checked on every
  cycle: after a start at cycle s, byte 0 (0x02) is valid on the start cycle s
  itself (combinational on `start`), NOT on s+1 (the inner RLP emitter is kicked a
  register later: a one-cycle bubble, although the module doc says "back-to-back"),
  the RLP list-header bytes on s+2 .. s+K+1 and `done` once at s+K+2; the core
  accepts a new start from s+K+2 (back-to-back); bodyLen is junk on every cycle
  without a start; lengths 0, 1, 55, 56, 255, 256, 2047, three gap schedules.
  NOT checked here: starts inside the busy window (probe
  `eip1559-envelope-hw-busy-start-probe`), the body bytes (the caller's).
-/
import IP.Crypto.Codec.RLP
import IP.Crypto.Eip1559EnvelopeHW
import Tests.IP.Crypto.HeaderStreamHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.Eip1559EnvelopeHW
open Sparkle.Tests.IP.Crypto.HeaderStreamHW

namespace Sparkle.Tests.IP.Crypto.Eip1559EnvelopeHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def envTop (start : Signal defaultDomain Bool) (bodyLen : Signal defaultDomain (BitVec 11)) :
    EnvOut defaultDomain :=
  eip1559EnvelopeHW start bodyLen

#sim envTop

def mkDut (h : JITHandle) : Dut where
  handle := h
  set := fun st l _ => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat l)
  read := do
    let byte := (← JIT.getOutput h 0).toNat
    let valid := (← JIT.getOutput h 1) != 0
    let done := (← JIT.getOutput h 2) != 0
    pure { valid, byte, done }

def shape : Shape where
  name := "eip1559EnvelopeHW"
  byteOff := fun j => if j == 0 then 0 else j + 1
  doneOff := fun k => k + 1
  busyEnd := fun k => k

/-- `0x02` on the start cycle, then the RLP list header (from +2, after the bubble). -/
def ref : Ref := fun l _ =>
  #[2] ++ (Sparkle.IP.Crypto.RLP.encodeLength l 0xc0).map (·.toNat)

def items : Array (Nat × Bool) :=
  #[(0, true), (1, true), (55, true), (56, true), (255, true), (256, true), (2047, true), (7, true), (300, true)]

def n (evs : Array Ev) : Nat := evs.back!.cycle + 12

def main : IO Unit := do
  IO.println "=== eip1559EnvelopeHW — cycle-accurate JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← envTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for gaps in [#[0], #[1, 3, 0, 5], #[9]] do
    let evs := sched shape ref items gaps
    ok := (← runCase (mkDut h) shape ref s!"gaps={gaps.toList}" evs (n evs)) && ok
  IO.println "-- negative controls"
  let evs := sched shape ref items #[1]
  ok := (← syntheticControls shape ref evs (n evs)) && ok
  ok := (← liveControls (mkDut h) shape ref evs (n evs)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while the header is being emitted must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== eip1559EnvelopeHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← envTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for off in [1, 2, 3, 4] do
    let evs : Array Ev := #[{ cycle := 4, len := 300, isList := true }, { cycle := 4 + off, len := 5, isList := true },
                            { cycle := 24, len := 56, isList := true }]
    ok := (← runCase (mkDut h) shape ref s!"second start at +{off}" evs 44) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.Eip1559EnvelopeHWJITTest
