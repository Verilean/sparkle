/-
  Done-once-per-request JIT co-sim of `SHA512BlockHW.sha512BlockHW` (generic harness
  `DoneHWJITHarness`).  Ports after `#sim`: inputs start = 0, hIn0..7 = 1..8,
  win0..15 = 9..24 (64-bit); outputs out0..7 = 0..7, done = 8 (the packed 513-bit
  view is not read).

  Reference: `SHA512.compressBlock hIn block` (pure data); the "abc" digest is also checked
  against the FIPS 180-4 vector (ddaf35a193617aba cc417349ae204131 …).  Requests: the SHA-512
  initial value with the padded blocks of "" and "abc", the output of the "abc" block
  fed as the state of an empty padded block (request 5; not a two-block message of a real
  112-byte input), all-zero and
  all-ones state/block, seeded random (state, block) pairs; back to back with three
  gap schedules (inputs held while busy for two, garbage for the third).  Checked per
  request: `done` exactly once in [1, 200], one fixed latency, digest words =
  reference at `done`, unchanged until the next start, no `done` before the first
  start / after the last request.  Start while busy: `sha512-block-hw-busy-start-probe`.
-/
import IP.Crypto.Proof.SHA512
import IP.Crypto.SHA512BlockHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.SHA512BlockHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.SHA512BlockHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def sha512BlockTop (start : Signal defaultDomain Bool)
    (h0 h1 h2 h3 h4 h5 h6 h7 : Signal defaultDomain (BitVec 64))
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Signal defaultDomain (BitVec 64)) :
    BlockOut defaultDomain :=
  sha512BlockHW start h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15

#sim sha512BlockTop

def mkDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    for i in [0:24] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat ins[i]!)
  junk := fun seed => do
    JIT.setInput h 0 0
    for i in [0:24] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat (garbage seed (1 + i) 64))
  read := do
    let mut outs := #[]
    for i in [0:8] do outs := outs.push (← JIT.getOutput h i.toUInt32).toNat
    let done := (← JIT.getOutput h 8) != 0
    pure { done, outs }

def spec : Spec := { name := "sha512BlockHW", minLat := 1, maxLat := 200, fixedLatency := true }

def request (hs : Array Nat) (blk : Array Nat) : Req :=
  let ref := Sparkle.IP.Crypto.SHA512.compressBlock (hs.map (BitVec.ofNat 64)) (blk.map (BitVec.ofNat 64))
  { inputs := hs ++ blk, expect := some (ref.map (·.toNat)) }

def initH : Array Nat := Sparkle.IP.Crypto.SHA512.initH.map (·.toNat)

/-- First block of the padded message (up to 111 bytes: a single block). -/
def padOne (msg : Array UInt8) : Array Nat := Id.run do
  let bitLen := msg.size * 8
  let mut p := msg.push 0x80
  while p.size % 128 != 112 do p := p.push 0
  for _ in [0:8] do p := p.push 0
  for i in [0:8] do p := p.push (UInt8.ofNat ((bitLen >>> ((7 - i) * 8)) &&& 0xFF))
  return (List.range 16).toArray.map fun i =>
    (List.range 8).foldl (fun a j => (a <<< 8) ||| (p[i * 8 + j]!).toNat) 0

def reqs : Array Req := Id.run do
  let abc := padOne "abc".toUTF8.toList.toArray
  let empty := padOne #[]
  let mut rs : Array Req := #[request initH abc, request initH empty,
    request (Array.replicate 8 0) (Array.replicate 16 0),
    request (Array.replicate 8 ((1 <<< 64) - 1)) (Array.replicate 16 ((1 <<< 64) - 1)),
    request initH (Array.replicate 16 ((1 <<< 64) - 1))]
  -- chained second block: state = output of the first
  let first := request initH abc
  rs := rs.push (request (first.expect.getD #[]) empty)
  let mut x := 2024
  for _ in [0:4] do
    let mut hs := #[]
    let mut ws := #[]
    for _ in [0:8] do
      x := lcg x
      hs := hs.push (garbage x 5 64)
    for _ in [0:16] do
      x := lcg x
      ws := ws.push (garbage x 6 64)
    rs := rs.push (request hs ws)
  return rs

def main : IO Unit := do
  IO.println "=== sha512BlockHW — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← sha512BlockTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[30], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  let abcDigest := (reqs[0]!.expect.getD #[])
  let fips : Array Nat := #[0xddaf35a193617aba, 0xcc417349ae204131, 0x12e6fa4e89a97ea2, 0x0a9eeee64b55d39a,
    0x2192992a274fc1a8, 0x36ba3c23a3feebbd, 0x454d4423643ce80e, 0x2a9ac94fa54ca49f]
  let fipsOk := abcDigest == fips
  IO.println s!"  {if fipsOk then "✓" else "✗"} reference digest of \"abc\" = FIPS 180-4 vector"
  ok := fipsOk && ok
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec reqs) && ok
  ok := (← busyVerdictControls spec) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a block is being compressed must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== sha512BlockHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← sha512BlockTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec reqs[0]! reqs[1]! [1, 2, 40, 80]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.SHA512BlockHWJITTest
