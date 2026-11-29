/-
  STATUS: NOT IN CI — this test FAILS because it finds a design defect in
  `sha512BlockHW` (`IP/Crypto/SHA512BlockHW.lean`, the message-schedule word
  `sig1w14`): σ1(x) = ROTR19 ⊕ ROTR61 ⊕ SHR6 is built as
  `rotr w14 c19 c45 ^ rotr w14 c63 c1 ^ shr w14 c6`, i.e. the second rotation is ROTR63
  (shift 63, complement 1) instead of ROTR61 (shift 61, complement 3) — the comment
  above it says "61 → left-shift 3".  Inferred from the source (the tests do not prove it
  for inputs not run): the schedule is only used from round 16 on and is all-zero for an
  all-zero block, which would explain why the all-zero request is the one that matches.
  Observed, per request (10 requests: 4 of them randomly seeded; three runs against the
  reference with gap schedules [0], [1, 4, 0, 7], [30]; the output prints only the first 8
  errors per run): request 2 (all-zero state and block) matched in every run; requests 0, 1,
  3, 4, 5, 6, 7, 8 mismatched in every run (request 9 is cut by the 8-error cap, so its result is not shown in
  the output).  E.g. state = SHA-512 IV, block = padded "abc": expected 0xddaf35a193617aba…
  (FIPS 180-4), observed 0xac88ce737552f7cf… at the `done` cycle (+82).  The "diagnosis"
  section re-runs the 10 requests once (gaps [3]) against a pure model identical to
  `compressBlock` except σ1 uses ROTR63, and all of them match; that is consistent with the σ1 cause on these
  requests and does not exclude other deviations on inputs not run.  The previous test
  (`sha512-hw-test`) never ran the FSM (pure-data cross-check only), hence it did not see
  it.  `hmacSha512HW` / `ckdPrivHW` compose this block engine, and their own tests (HMAC /
  BIP-32 CKD) show a different mismatch on their vectors (see their headers).

  Done-once-per-request JIT co-sim of `SHA512BlockHW.sha512BlockHW` (generic harness
  `DoneHWJITHarness`).  Ports after `#sim`: inputs start = 0, hIn0..7 = 1..8,
  win0..15 = 9..24 (64-bit); outputs out0..7 = 0..7, done = 8 (the packed 513-bit
  view is not read).

  Reference: `SHA512.compressBlock hIn block` (pure data).  Requests: the SHA-512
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

def shaTop (start : Signal defaultDomain Bool)
    (h0 h1 h2 h3 h4 h5 h6 h7 : Signal defaultDomain (BitVec 64))
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Signal defaultDomain (BitVec 64)) :
    BlockOut defaultDomain :=
  sha512BlockHW start h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15

#sim shaTop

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

/-- `compressBlock` with σ1's second rotation replaced by `rot2` (61 is FIPS; the
    hardware uses 63). -/
def compressMut (rot2 : Nat) (h : Array (BitVec 64)) (block : Array (BitVec 64)) : Array (BitVec 64) := Id.run do
  let sig1 := fun (x : BitVec 64) =>
    (Sparkle.IP.Crypto.SHA512.rotr64 x 19) ^^^ (Sparkle.IP.Crypto.SHA512.rotr64 x rot2) ^^^ (Sparkle.IP.Crypto.SHA512.shr64 x 6)
  let mut w : Array (BitVec 64) := Array.replicate 80 0#64
  for i in [0:16] do w := w.set! i (block.getD i 0#64)
  for i in [16:80] do
    w := w.set! i (sig1 w[i - 2]! + w[i - 7]! + Sparkle.IP.Crypto.SHA512.smallSigma0 w[i - 15]! + w[i - 16]!)
  let mut v := h
  for t in [0:80] do
    let t1 := v[7]! + Sparkle.IP.Crypto.SHA512.bigSigma1 v[4]! + Sparkle.IP.Crypto.SHA512.chFn v[4]! v[5]! v[6]!
      + Sparkle.IP.Crypto.SHA512.kTable[t]! + w[t]!
    let t2 := Sparkle.IP.Crypto.SHA512.bigSigma0 v[0]! + Sparkle.IP.Crypto.SHA512.majFn v[0]! v[1]! v[2]!
    v := #[t1 + t2, v[0]!, v[1]!, v[2]!, v[3]! + t1, v[4]!, v[5]!, v[6]!]
  return (List.range 8).toArray.map fun i => h[i]! + v[i]!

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

/-- The reference with the hardware's σ1 deviation (see STATUS): isolates the handshake
    checks from the value defect. -/
def mutReqs : Array Req := reqs.map fun r =>
  { r with expect := some ((compressMut 63 ((r.inputs.extract 0 8).map (BitVec.ofNat 64)) ((r.inputs.extract 8 24).map (BitVec.ofNat 64))).map (·.toNat)) }

def main : IO Unit := do
  IO.println "=== sha512BlockHW — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← shaTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[30], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  IO.println "-- diagnosis: references from a model with sigma1 using ROTR63 instead of ROTR61 (expected to pass)"
  let diag ← runCase (mkDut h true) spec mutReqs #[3]
  IO.println s!"  {if diag then "✓" else "✗"} hardware = FIPS model except sigma1's second rotation (63 instead of 61)"
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec mutReqs) && ok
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
  let sim ← shaTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec mutReqs[0]! mutReqs[1]! [1, 2, 40, 80]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.SHA512BlockHWJITTest
