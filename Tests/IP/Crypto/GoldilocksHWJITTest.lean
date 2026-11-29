/-
  Done-once-per-request JIT co-sim of `GoldilocksHW.mulHW` (generic harness
  `DoneHWJITHarness`).  Ports after `#sim`: inputs start = 0, aIn = 1, bIn = 2;
  outputs result = 0, done = 1.

  Reference: `Goldilocks.mul` (pure data).  Requests: canonical operands (< p) incl.
  0, 1, p-1, 2^32, 2^32-1, products that need the reduce-after-double path, plus
  seeded random pairs; run back to back with several gap schedules.  Operands are
  held while busy for one schedule and garbage-driven for the rest (the core latches
  them at start, so both must agree).  Checked per request: `done` exactly once in
  [1, 80] after the start pulse with a single fixed latency, product = reference at
  `done`, result unchanged until the next start, no `done` in the prologue / after
  the last request.  Start while busy: see `goldilocks-hw-busy-start-probe`.
  NOT checked: operands >= p (outside the field-element domain).
-/
import IP.Crypto.Proof.Goldilocks
import IP.Crypto.GoldilocksHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.GoldilocksHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.GoldilocksHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def goldTop (start : Signal defaultDomain Bool) (a b : Signal defaultDomain (BitVec 64)) :
    MulOut defaultDomain :=
  mulHW start a b

#sim goldTop

def mkDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat ins[0]!)
    JIT.setInput h 2 (UInt64.ofNat ins[1]!)
  junk := fun seed => do
    JIT.setInput h 0 0
    JIT.setInput h 1 (UInt64.ofNat (garbage seed 1 64))
    JIT.setInput h 2 (UInt64.ofNat (garbage seed 2 64))
  read := do
    let r := (← JIT.getOutput h 0).toNat
    let done := (← JIT.getOutput h 1) != 0
    pure { done, outs := #[r] }

def spec : Spec := { name := "goldilocksMulHW", minLat := 1, maxLat := 80, fixedLatency := true }

def p : Nat := Sparkle.IP.Crypto.Goldilocks.p

def request (a b : Nat) : Req :=
  { inputs := #[a, b], expect := some #[Sparkle.IP.Crypto.Goldilocks.mul a b] }

def pairs : Array (Nat × Nat) := Id.run do
  let mut ps : Array (Nat × Nat) :=
    #[(7, 11), (0, 12345), (12345, 0), (1, p - 1), (p - 1, p - 1), (2, p - 1), (1 <<< 32, 1 <<< 32),
      ((1 <<< 32) - 1, (1 <<< 32) - 1), (0xFFFFFFFF00000000, 0xFFFFFFFF), (0, 0), (1, 1),
      (0x123456789ABCDEF, 0xFEDCBA987654321), (p - 2, 3), (p - 1, 2)]
  let mut x := 4242
  for _ in [0:20] do
    x := lcg x
    let a := (x >>> 7) % p
    x := lcg x
    ps := ps.push (a, (x >>> 7) % p)
  return ps

def main : IO Unit := do
  IO.println "=== Goldilocks mulHW — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← goldTop.Sim.load
  let h := sim.handle
  let mut ok := true
  let reqs := pairs.map fun (a, b) => request a b
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[30], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec reqs) && ok
  ok := (← busyStartControl (mkDut h true) spec (request 7 11) (request 5 13) 20) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a multiply is running must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== Goldilocks mulHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← goldTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec (request 7 11) (request 5 13) [1, 2, 30, 64, 65]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.GoldilocksHWJITTest
