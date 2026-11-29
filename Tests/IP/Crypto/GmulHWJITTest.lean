/-
  Done-once-per-request JIT co-sim of `GHASHHW.gmulHW`, the GF(2^128) multiplier
  (generic harness `DoneHWJITHarness`).  Ports after `#sim` (128-bit values are 4
  consecutive 32-bit words, low word first): inputs start = 0, xIn = 1..4,
  yIn = 5..8; outputs result = 0..3, done = 4.

  Reference: `GHASH.gmul` (pure data), which equals the NIST GCM test-case-2 products for the
  listed hash-key pairs; requests include odd x (bit 0 set), the case a 127-iteration
  multiplier gets wrong.  Requests: 0, 1, the GCM identity element
  (MSB set), all ones, sparse operands, the NIST GCM test-case-2 hash-key product, and
  seeded random pairs, back to back with three gap schedules (operands held while busy
  for two, garbage for the third).  Checked per request: `done` exactly once in
  [1, 200] after the start pulse, one fixed latency, product = reference at `done`,
  unchanged until the next start, no `done` before the first start / after the last
  request.  Start while busy: `gmul-hw-busy-start-probe`.
-/
import IP.Crypto.Codec.GHASH
import IP.Crypto.GHASHHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.GHASHHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.GmulHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def gmulTop (start : Signal defaultDomain Bool) (x y : Signal defaultDomain (BitVec 128)) :
    GMulOut defaultDomain :=
  gmulHW start x y

#sim gmulTop

def mkDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    setWords h 1 4 ins[0]!
    setWords h 5 4 ins[1]!
  junk := fun seed => do
    JIT.setInput h 0 0
    setWords h 1 4 (garbage seed 1 128)
    setWords h 5 4 (garbage seed 2 128)
  read := do
    let r ← getWords h 0 4
    let done := (← JIT.getOutput h 4) != 0
    pure { done, outs := #[r] }

def spec : Spec := { name := "gmulHW", minLat := 1, maxLat := 200, fixedLatency := true }

def request (x y : Nat) : Req :=
  { inputs := #[x, y],
    expect := some #[(Sparkle.IP.Crypto.GHASH.gmul (BitVec.ofNat 128 x) (BitVec.ofNat 128 y)).toNat] }

def full : Nat := (1 <<< 128) - 1

def pairs : Array (Nat × Nat) := Id.run do
  let mut ps : Array (Nat × Nat) :=
    #[(0, 0), (1, 1), (1 <<< 127, 1 <<< 127), (1 <<< 127, 0x66e94bd4ef8a2c3b884cfa59ca342b2e), (full, full),
      (0, full), (full, 0), (1, full), (0x0388dace60b6a392f328c2b971b2fe78, 0x66e94bd4ef8a2c3b884cfa59ca342b2e),
      (0x5e2ec746917062882c85b0685353deb7, 0x66e94bd4ef8a2c3b884cfa59ca342b2e)]
  let mut x := 31337
  for _ in [0:8] do
    x := lcg x
    let a := garbage x 3 128
    x := lcg x
    ps := ps.push (a, garbage x 4 128)
  return ps

def main : IO Unit := do
  IO.println "=== gmulHW — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← gmulTop.Sim.load
  let h := sim.handle
  let mut ok := true
  let reqs := pairs.map fun (a, b) => request a b
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[40], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec reqs) && ok
  ok := (← busyVerdictControls spec) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a multiply is running must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== gmulHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← gmulTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec (request 4 5) (request 8 9) [1, 2, 60, 127, 128]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.GmulHWJITTest
