/-
  STATUS: NOT IN CI — this test FAILS because it finds a design defect in `hmacSha512HW`
  (`IP/Crypto/HMACSHA512HW.lean`): the controller has ONE set of chaining registers
  (p0..p7, written at every block ack) and uses it both as the chaining value `bhIn` and, in
  phase 4 (outer block 2), as the message words `bWin0..7`.  Phase 4 must hash
  `inner digest ‖ 0x80 ‖ 0… ‖ len 192*8`, but the inner digest (the result of phase 2) has been
  overwritten by the result of phase 3 (outer block 1) by then, so the controller feeds the
  OUTER-BLOCK-1 chaining value as the message: the digest it produces is not HMAC-SHA-512.
  Observed (7 requests: all-zero / all-ones key and message, BIP-32 style, random; engine
  latencies 1, 2, 5, 82): in every run the 4th `blkStart` (cycle start + 1 + 3 (lat + 1))
  carries message words 0..7 that differ from the expected inner digest (printed for all 7
  requests at each latency), and the digest at `done` differs from `Bip39.hmacSha512 key msg`
  (the output prints only the first 8 errors per run, so the digest mismatch is visible for
  request 0).  Cause, inferred from the source (not proven by the tests): the module has one
  register set p0..p7 (`latchW` on every `blkAck`, `selW … p0..p7` for bWin0..7), so the inner
  digest is overwritten by the outer-block-1 result before phase 4, which is then fed as the
  message.  The "diagnosis" section re-runs the same 7 requests at the same four latencies
  against a model in which block 4's message words are the chaining value; all its checks pass
  (4 `blkStart` pulses at start + 1 + k (lat + 1), the operands of the 4 blocks, `done` once at
  start + 4 (lat + 1) + 1, digest, stability, nothing outside the requests).  That is
  consistent with the inferred cause on these vectors; it does not exclude other deviations on
  inputs not run.  `ckdPrivHW` (BIP-32) is built on this controller and shows the same block 4
  mismatch on its vectors (`bip32-ckd-hw-jit-test`); the previous tests (pure-data
  cross-check) did not run the FSM.

  Closed-loop cycle-accurate JIT co-sim of the controller `HMACSHA512HW.hmacSha512HW`
  (generic `DoneHWJITHarness` + `BlockEngineJITHarness`).  The SHA-512 block engine
  is NOT instantiated: the testbench plays it cycle by cycle from the pure FIPS
  `compressBlock` (latency `lat` between the `blkStart` cycle and the `blkDone`
  cycle, result ports garbage when `blkDone` is low), so this test is independent of
  the value defect in `sha512BlockHW` (see `sha512-block-hw-jit-test`).

  Ports after `#sim`: inputs start = 0, k0..k3 = 1..4, m0..m4 = 5..9, blkOut0..7 =
  10..17, blkDone = 18; outputs out0..7 = 0..7, done = 8, blkStart = 9, bhIn0..7 =
  10..17, bWin0..15 = 18..33.

  Reference: `Bip39.hmacSha512` (pure data, 32-byte key, 37-byte message).  Requests:
  all-zero / all-ones key and message, BIP-32 style hardened messages
  (0x00 ‖ ser256 ‖ ser32) and seeded random ones.  Key and message are held from the
  start pulse until `done` (the controller does not latch them; they feed the pad
  words combinationally in every phase), garbage-driven while idle.  Checked per
  request and per engine latency (1, 2, 5, 82): `done` exactly once, at exactly
  start + 4 (lat + 1) + 1 (one fixed latency), digest = reference at `done` and stable
  until the next start; the engine receives exactly 4 `blkStart` pulses, at
  start + 1 + k (lat + 1), with the expected (hIn, message words) of the 4 blocks
  (inner block 1 = IV + ipad words, inner block 2 = chained + message / 0x80 /
  len 165*8, outer block 1 = IV + opad, outer block 2 = chained inner digest / 0x80 /
  len 192*8); no `blkStart` or `done` outside a request.  A stale `blkDone` while idle
  is covered by the garbage-free engine model only (it never raises `blkDone` without
  a start).  Start while busy: `hmac-sha512-hw-busy-start-probe` (and `ckdPrivHW`, which
  adds no state of its own, behaves the same).
-/
import IP.Crypto.Codec.Bip39
import IP.Crypto.Proof.SHA512
import IP.Crypto.HMACSHA512HW
import Tests.IP.Crypto.BlockEngineJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.HMACSHA512HW
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine

namespace Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def hmacTop (start : Signal defaultDomain Bool)
    (k0 k1 k2 k3 : Signal defaultDomain (BitVec 64))
    (m0 m1 m2 m3 m4 : Signal defaultDomain (BitVec 64))
    (b0 b1 b2 b3 b4 b5 b6 b7 : Signal defaultDomain (BitVec 64))
    (bd : Signal defaultDomain Bool) : HmacOut defaultDomain :=
  hmacSha512HW start k0 k1 k2 k3 m0 m1 m2 m3 m4 b0 b1 b2 b3 b4 b5 b6 b7 bd

#sim hmacTop

def mkDut (h : JITHandle) : Dut where
  handle := h
  hold := true
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    for i in [0:9] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat ins[i]!)
  junk := fun seed => do
    JIT.setInput h 0 0
    for i in [0:9] do JIT.setInput h (1 + i).toUInt32 (UInt64.ofNat (garbage seed (1 + i) 64))
  read := do
    let mut outs := #[]
    for i in [0:8] do outs := outs.push (← JIT.getOutput h i.toUInt32).toNat
    let done := (← JIT.getOutput h 8) != 0
    pure { done, outs }

def mkEDut (h : JITHandle) (lat : Nat) : EDut where
  dut := mkDut h
  setEngine := fun dn outs => do
    JIT.setInput h 18 (if dn then 1 else 0)
    for i in [0:8] do JIT.setInput h (10 + i).toUInt32 (UInt64.ofNat outs[i]!)
  readEngine := do
    let bs := (← JIT.getOutput h 9) != 0
    let mut hin := #[]
    for i in [0:8] do hin := hin.push (← JIT.getOutput h (10 + i).toUInt32).toNat
    let mut win := #[]
    for i in [0:16] do win := win.push (← JIT.getOutput h (18 + i).toUInt32).toNat
    pure (bs, { hIn := hin, win := win })
  model := fun b =>
    (Sparkle.IP.Crypto.SHA512.compressBlock (b.hIn.map (BitVec.ofNat 64)) (b.win.map (BitVec.ofNat 64))).map (·.toNat)
  lat := lat

def spec (lat : Nat) : Spec :=
  { name := "hmacSha512HW", minLat := 4 * (lat + 1) + 1, maxLat := 4 * (lat + 1) + 1, fixedLatency := true }

def wordsOf (bs : Array UInt8) : Array Nat :=
  (List.range (bs.size / 8)).toArray.map fun i =>
    (List.range 8).foldl (fun a j => (a <<< 8) ||| (bs[i * 8 + j]!).toNat) 0

def initH : Array Nat := Sparkle.IP.Crypto.SHA512.initH.map (·.toNat)

def compress (h blk : Array Nat) : Array Nat :=
  (Sparkle.IP.Crypto.SHA512.compressBlock (h.map (BitVec.ofNat 64)) (blk.map (BitVec.ofNat 64))).map (·.toNat)

/-- Request from a 32-byte key and a 37-byte message: the input words, the expected digest
    words and the 4 expected engine blocks. -/
def request (mutd : Bool) (key msg : Array UInt8) : Req × Array Block :=
  let kw := wordsOf key
  let mpad := msg ++ Array.replicate 3 0
  let mw := wordsOf mpad
  let m4 := mw[4]!
  let ipad := (kw.map (· ^^^ 0x3636363636363636)) ++ Array.replicate 12 0x3636363636363636
  let opad := (kw.map (· ^^^ 0x5c5c5c5c5c5c5c5c)) ++ Array.replicate 12 0x5c5c5c5c5c5c5c5c
  let b1 : Block := { hIn := initH, win := ipad }
  let c1 := compress initH ipad
  let w2 := #[mw[0]!, mw[1]!, mw[2]!, mw[3]!, m4 ||| 0x800000] ++ Array.replicate 10 0 ++ #[1320]
  let b2 : Block := { hIn := c1, win := w2 }
  let inner := compress c1 w2
  let b3 : Block := { hIn := initH, win := opad }
  let c3 := compress initH opad
  -- mutd: the (defective) hardware's block 4 message = the chaining value c3 instead of the inner digest
  let w4 := (if mutd then c3 else inner) ++ #[0x8000000000000000] ++ Array.replicate 6 0 ++ #[1536]
  let b4 : Block := { hIn := c3, win := w4 }
  let digest := if mutd then compress c3 w4 else wordsOf (Sparkle.IP.Crypto.Bip39.hmacSha512 key msg)
  ({ inputs := kw ++ #[mw[0]!, mw[1]!, mw[2]!, mw[3]!, m4], expect := some digest }, #[b1, b2, b3, b4])

def bip32Msg (i : Nat) : Array UInt8 :=
  #[0] ++ (Array.replicate 31 (UInt8.ofNat (0x11 * (i % 15)))).push (UInt8.ofNat i) ++
    #[0x80, 0, 0, UInt8.ofNat i]

def reqsOf (mutd : Bool) : Array (Req × Array Block) := Id.run do
  let mut rs := #[request mutd (Array.replicate 32 0) (Array.replicate 37 0),
    request mutd (Array.replicate 32 0xFF) (Array.replicate 37 0xFF),
    request mutd ((List.range 32).toArray.map UInt8.ofNat) (bip32Msg 3),
    request mutd ((List.range 32).toArray.map fun i => UInt8.ofNat (255 - i)) (bip32Msg 9)]
  let mut x := 8675309
  for _ in [0:3] do
    let mut k : Array UInt8 := #[]
    let mut m : Array UInt8 := #[]
    for _ in [0:32] do
      x := lcg x
      k := k.push (UInt8.ofNat ((x >>> 11) % 256))
    for _ in [0:37] do
      x := lcg x
      m := m.push (UInt8.ofNat ((x >>> 11) % 256))
    rs := rs.push (request mutd k m)
  return rs

def main : IO Unit := do
  IO.println "=== hmacSha512HW controller — closed-loop JIT co-sim (block engine modelled) ==="
  (← IO.getStdout).flush
  let sim ← hmacTop.Sim.load
  let h := sim.handle
  let mut ok := true
  let reqs := reqsOf false
  let reqsM := reqsOf true
  -- the model chain used for the expected blocks must itself equal the pure HMAC
  let chainOk := reqs.all fun (r, bs) => some (compress bs[3]!.hIn bs[3]!.win) == r.expect
  ok := (← check "reference: 4-block chain = Bip39.hmacSha512 for every request" chainOk) && ok
  let rq := reqs.map (·.1)
  let ex := reqs.map (·.2)
  IO.println "-- specification (HMAC-SHA-512): expected to fail, see STATUS"
  for (lat, gaps) in [(1, #[0]), (2, #[1, 4, 0, 7]), (5, #[3]), (82, #[0, 20])] do
    ok := (← runCase (mkEDut h lat) (spec lat) rq ex gaps) && ok
  IO.println "-- diagnosis: references from the model whose block 4 message words are the chaining value (expected to pass)"
  let rqM := reqsM.map (·.1)
  let exM := reqsM.map (·.2)
  for (lat, gaps) in [(1, #[0]), (2, #[1, 4, 0, 7]), (5, #[3]), (82, #[0, 20])] do
    ok := (← runCase (mkEDut h lat) (spec lat) rqM exM gaps) && ok
  IO.println "-- negative controls on the live design (diagnosis references)"
  let (tr, starts, events) ← runEngine (mkEDut h 2) rqM #[2] (spec 2)
  let rot := (List.range rqM.size).toArray.map fun i => rqM[(i + 1) % rqM.size]!.expect
  ok := (← check "unmodified run passes"
    ((doneErrors (spec 2) tr starts (rqM.map (·.expect))).isEmpty &&
     (engineErrors "x" 2 starts events exM tr.size).isEmpty)) && ok
  ok := (← check "digests of other requests flagged" (!(doneErrors (spec 2) tr starts rot).isEmpty)) && ok
  let exRot := (List.range exM.size).toArray.map fun i => exM[(i + 1) % exM.size]!
  ok := (← check "blocks of other requests flagged" (!(engineErrors "x" 2 starts events exRot tr.size).isEmpty)) && ok
  ok := (← check "wrong engine latency in the expectation flagged" (!(engineErrors "x" 3 starts events exM tr.size).isEmpty)) && ok
  ok := (← check "a missing block in the expectation is flagged"
    (!(engineErrors "x" 2 starts events (exM.map (·.pop)) tr.size).isEmpty)) && ok
  ok := (← check "latency window one cycle late flagged"
    (!(doneErrors { spec 2 with minLat := 14, maxLat := 14 } tr starts (rqM.map (·.expect))).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a request is in flight must be ignored (judged against the diagnosis
    references so the block-4 defect does not interfere). -/
def probeMain : IO Unit := do
  IO.println "=== hmacSha512HW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← hmacTop.Sim.load
  let h := sim.handle
  let rs := reqsOf true
  let mut ok := true
  for lat in [2, 5] do
    ok := (← busyStartEngineCase (mkEDut h lat) (spec lat) rs[0]!.1 rs[1]!.1 [1, 2, 3, lat + 2, 2 * lat + 4, 3 * lat + 6]) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest
