/-
  Done-once-per-request JIT co-sim of `Keccak256HW.keccakF1600HW`, the iterative
  Keccak-f[1600] permutation (generic harness `DoneHWJITHarness`).  Ports after
  `#sim`: inputs start = 0, in0..in24 = 1..25 (64-bit lanes); outputs l0..l24 =
  0..24, round = 25, done = 26.  The round counter is not compared (it moves while
  busy); the 25 lanes are.

  Reference: `Keccak256.keccakF` (pure data).  Requests: the all-zero state, a state
  with one bit set per lane, all-ones, and seeded random states; two chained
  permutations (second input = first output); back to back with three gap schedules
  (inputs held while busy for two, garbage for the third).  Checked per request:
  `done` exactly once in [1, 60], one fixed latency, 25 lanes = reference at `done`,
  unchanged until the next start, no `done` before the first start / after the last
  request.  Start while busy: `keccakf-hw-busy-start-probe`.
-/
import IP.Crypto.Proof.Keccak256
import IP.Crypto.Keccak256HW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.Keccak256HW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.KeccakFHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def kfTop (start : Signal defaultDomain Bool)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 :
      Signal defaultDomain (BitVec 64)) : KeccakFOut defaultDomain :=
  keccakF1600HW start i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24

#sim kfTop

def mkDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    for i in [0:25] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat ins[i]!)
  junk := fun seed => do
    JIT.setInput h 0 0
    for i in [0:25] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat (garbage seed (1 + i) 64))
  read := do
    let mut outs := #[]
    for i in [0:25] do outs := outs.push (← JIT.getOutput h i.toUInt32).toNat
    let done := (← JIT.getOutput h 26) != 0
    pure { done, outs }

def spec : Spec := { name := "keccakF1600HW", minLat := 1, maxLat := 60, fixedLatency := true }

def request (st : Array Nat) : Req :=
  { inputs := st,
    expect := some ((Sparkle.IP.Crypto.Keccak256.keccakF (st.map (BitVec.ofNat 64))).map (·.toNat)) }

def reqs : Array Req := Id.run do
  let m : Nat := (1 <<< 64) - 1
  let mut rs : Array Req := #[request (Array.replicate 25 0), request (Array.replicate 25 m),
    request ((List.range 25).toArray.map fun i => 1 <<< (i * 2 + 1)), request ((List.range 25).toArray.map fun i => i)]
  let first := request (Array.replicate 25 0)
  rs := rs.push (request (first.expect.getD #[]))
  let mut x := 99
  for _ in [0:5] do
    let mut st := #[]
    for _ in [0:25] do
      x := lcg x
      st := st.push (garbage x 7 64)
    rs := rs.push (request st)
  return rs

def main : IO Unit := do
  IO.println "=== keccakF1600HW — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← kfTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[10], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec reqs) && ok
  ok := (← busyVerdictControls spec) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a permutation is running must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== keccakF1600HW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← kfTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec reqs[0]! reqs[1]! [1, 2, 10, 24]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.KeccakFHWJITTest
