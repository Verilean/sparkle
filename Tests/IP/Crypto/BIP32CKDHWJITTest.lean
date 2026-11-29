/-
  STATUS: NOT IN CI — this test FAILS because `ckdPrivHW` inherits the defect of `hmacSha512HW`
  (see the STATUS of `HMACSHA512HWJITTest.lean`): the controller feeds the outer-block-1 chaining
  value instead of the inner digest as the message of the 4th block, so I = HMAC-SHA-512 is wrong and
  with it `childKey` and the child chain code.  Observed (8 requests per run, engine latencies 1, 3, 82): in every run the 4th `blkStart`
  carries message words 0..7 that differ from the expected inner digest (printed for the
  requests of each run).  The child key / chain code at `done` are also checked against the values
  computed from `Bip39.hmacSha512`, but the output prints only the first 8 errors per run, and
  with 8 requests these are all block 4 errors, so the `done` values' mismatch is not shown in
  the output (the errors list holds it only if the check fails there; not observed here).  Cause,
  inferred from the source (not proven by the tests): the inherited single p0..p7 register set
  of `hmacSha512HW`.  The "diagnosis" section re-runs the same requests at the same latencies
  against the model whose block 4 message words are the chaining value; all its checks pass
  (the (kpar + IL) mod n post-processing and chain-code split for these vectors, the handshake,
  the `blkStart` cycles and operands, `done` timing).  That is consistent with the inferred
  cause on these vectors; it does not exclude other deviations on inputs not run.

  Closed-loop cycle-accurate JIT co-sim of `BIP32CKDHW.ckdPrivHW` (generic
  `DoneHWJITHarness` + `BlockEngineJITHarness`); the SHA-512 block engine is played by
  the testbench from the pure FIPS `compressBlock` (see `hmac-sha512-hw-jit-test`, which
  covers the inner HMAC controller; this test reuses its request builder).

  Ports after `#sim` (256-bit values = 8 consecutive 32-bit words, low word first): inputs
  start = 0, kpar = 1..8, k0..k3 = 9..12, m0..m4 = 13..17, blkOut0..7 = 18..25, blkDone = 26;
  outputs childKey = 0..7, cc0..cc3 = 8..11, done = 12, blkStart = 13, bhIn0..7 = 14..21,
  bWin0..15 = 22..37.

  Reference: `childKey = (kpar + IL) mod n`, `childChainCode = I[32:64]` with
  `I = Bip39.hmacSha512 chainCode msg` (the module's documented post-processing, as
  `Bip32.ckdPriv`).  Requests: parent keys 0, 1, n - 1 (forces the conditional
  subtract), n - IL (sum = n exactly: child 0, wraps), random below n, with hardened-style
  and random 37-byte messages.  Checked, per engine latency 1 / 3 / 82: `done` exactly
  once at start + 4 (lat + 1) + 1, child key and the 4 chain-code words = reference at
  `done` and stable until the next start, exactly the 4 expected engine blocks at the
  expected cycles, nothing outside the requests.  childKey is combinational in `kpar` (and the chain code / message feed the HMAC controller every
  phase), so the inputs must be held until `done` and the outputs are only checked AT `done`, not as
  stable afterwards.  NOT checked: parent keys >= n and
  I_L >= n (the module does not signal them; `ckdPriv` returns none).  Start while
  busy: not probed here: the wrapper adds no state, see `hmac-sha512-hw-busy-start-probe`.
-/
import IP.Crypto.Codec.Bip32
import IP.Crypto.Proof.Secp256k1ECDSA
import IP.Crypto.BIP32CKDHW
import Tests.IP.Crypto.HMACSHA512HWJITTest

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.BIP32CKDHW
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine
open Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest (wordsOf initH compress)

namespace Sparkle.Tests.IP.Crypto.BIP32CKDHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def ckdTop (start : Signal defaultDomain Bool) (kpar : Signal defaultDomain (BitVec 256))
    (k0 k1 k2 k3 : Signal defaultDomain (BitVec 64))
    (m0 m1 m2 m3 m4 : Signal defaultDomain (BitVec 64))
    (b0 b1 b2 b3 b4 b5 b6 b7 : Signal defaultDomain (BitVec 64))
    (bd : Signal defaultDomain Bool) : CkdOut defaultDomain :=
  ckdPrivHW start kpar k0 k1 k2 k3 m0 m1 m2 m3 m4 b0 b1 b2 b3 b4 b5 b6 b7 bd

#sim ckdTop

def mkDut (h : JITHandle) : Dut where
  handle := h
  hold := true
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    setWords h 1 8 ins[0]!
    for i in [0:9] do JIT.setInput h (9 + i).toUInt32 (UInt64.ofNat ins[1 + i]!)
  junk := fun seed => do
    JIT.setInput h 0 0
    setWords h 1 8 (garbage seed 1 256)
    for i in [0:9] do JIT.setInput h (9 + i).toUInt32 (UInt64.ofNat (garbage seed (2 + i) 64))
  read := do
    let ck ← getWords h 0 8
    let mut outs := #[ck]
    for i in [0:4] do outs := outs.push (← JIT.getOutput h (8 + i).toUInt32).toNat
    let done := (← JIT.getOutput h 12) != 0
    pure { done, outs }

def mkEDut (h : JITHandle) (lat : Nat) : EDut where
  dut := mkDut h
  setEngine := fun dn outs => do
    JIT.setInput h 26 (if dn then 1 else 0)
    for i in [0:8] do JIT.setInput h (18 + i).toUInt32 (UInt64.ofNat outs[i]!)
  readEngine := do
    let bs := (← JIT.getOutput h 13) != 0
    let mut hin := #[]
    for i in [0:8] do hin := hin.push (← JIT.getOutput h (14 + i).toUInt32).toNat
    let mut win := #[]
    for i in [0:16] do win := win.push (← JIT.getOutput h (22 + i).toUInt32).toNat
    pure (bs, { hIn := hin, win := win })
  model := fun b => compress b.hIn b.win
  lat := lat

def spec (lat : Nat) : Spec :=
  { name := "ckdPrivHW", minLat := 4 * (lat + 1) + 1, maxLat := 4 * (lat + 1) + 1, fixedLatency := true, stable := false }

def n : Nat := Sparkle.IP.Crypto.Secp256k1ECDSA.n

/-- Request (parent key, chain code bytes, 37-byte message): inputs, expected
    (childKey, cc0..cc3) and the 4 engine blocks. -/
def request (mutd : Bool) (kpar : Nat) (cc msg : Array UInt8) : Req × Array Block :=
  let (r, blocks) := Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest.request mutd cc msg
  let dig := r.expect.getD #[]
  let il := (dig.extract 0 4).foldl (fun a w => (a <<< 64) ||| w) 0
  ({ inputs := #[kpar] ++ r.inputs, expect := some (#[(kpar + il) % n] ++ dig.extract 4 8) }, blocks)

/-- the IL word of a (cc, msg) pair, to craft kpar = n - IL -/
def ilOf (mutd : Bool) (cc msg : Array UInt8) : Nat :=
  let (r, _) := Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest.request mutd cc msg
  ((r.expect.getD #[]).extract 0 4).foldl (fun a w => (a <<< 64) ||| w) 0

def reqsOf (mutd : Bool) : Array (Req × Array Block) := Id.run do
  let cc := (List.range 32).toArray.map fun i => UInt8.ofNat (i + 1)
  let msg := Sparkle.Tests.IP.Crypto.HMACSHA512HWJITTest.bip32Msg 5
  let il := ilOf mutd cc msg
  let mut rs := #[request mutd 0 cc msg, request mutd 1 cc msg, request mutd (n - 1) cc msg,
    request mutd (n - il) cc msg,           -- kpar + IL = n exactly: child wraps to 0
    request mutd (n - il - 1) cc msg,       -- kpar + IL = n - 1: no subtract
    request mutd (n - 1) (Array.replicate 32 0xFF) (Array.replicate 37 0xFF)]
  let mut x := 1234567
  for _ in [0:3] do
    let mut c : Array UInt8 := #[]
    let mut m : Array UInt8 := #[]
    for _ in [0:32] do
      x := lcg x
      c := c.push (UInt8.ofNat ((x >>> 13) % 256))
    for _ in [0:37] do
      x := lcg x
      m := m.push (UInt8.ofNat ((x >>> 13) % 256))
    x := lcg x
    rs := rs.push (request mutd (garbage x 9 256 % n) c m)
  return rs

def main : IO Unit := do
  IO.println "=== ckdPrivHW — closed-loop JIT co-sim (block engine modelled) ==="
  (← IO.getStdout).flush
  let sim ← ckdTop.Sim.load
  let h := sim.handle
  let mut ok := true
  let rq := (reqsOf false).map (·.1)
  let ex := (reqsOf false).map (·.2)
  IO.println "-- specification (BIP-32 CKDpriv): expected to fail, see STATUS"
  for (lat, gaps) in [(1, #[0]), (3, #[1, 4, 0, 7]), (82, #[2])] do
    ok := (← runCase (mkEDut h lat) (spec lat) rq ex gaps) && ok
  IO.println "-- diagnosis: references from the model whose block 4 message words are the chaining value (expected to pass)"
  let rqM := (reqsOf true).map (·.1)
  let exM := (reqsOf true).map (·.2)
  for (lat, gaps) in [(1, #[0]), (3, #[1, 4, 0, 7]), (82, #[2])] do
    ok := (← runCase (mkEDut h lat) (spec lat) rqM exM gaps) && ok
  IO.println "-- negative controls on the live design (diagnosis references)"
  let (tr, starts, events) ← runEngine (mkEDut h 3) rqM #[2] (spec 3)
  let rot := (List.range rqM.size).toArray.map fun i => rqM[(i + 1) % rqM.size]!.expect
  ok := (← check "unmodified run passes"
    ((doneErrors (spec 3) tr starts (rqM.map (·.expect))).isEmpty &&
     (engineErrors "x" 3 starts events exM tr.size).isEmpty)) && ok
  ok := (← check "outputs of other requests flagged" (!(doneErrors (spec 3) tr starts rot).isEmpty)) && ok
  -- a child key off by one (a missing / extra conditional subtract) is flagged
  let off1 := rqM.map fun r => (r.expect.map fun e => #[(e[0]! + 1) % n] ++ e.extract 1 5)
  ok := (← check "child key off by one flagged" (!(doneErrors (spec 3) tr starts off1).isEmpty)) && ok
  let exRot := (List.range exM.size).toArray.map fun i => exM[(i + 1) % exM.size]!
  ok := (← check "blocks of other requests flagged" (!(engineErrors "x" 3 starts events exRot tr.size).isEmpty)) && ok
  ok := (← check "latency window one cycle late flagged"
    (!(doneErrors { spec 3 with minLat := 18, maxLat := 18 } tr starts (rqM.map (·.expect))).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.BIP32CKDHWJITTest
