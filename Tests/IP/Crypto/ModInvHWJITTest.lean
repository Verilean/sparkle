/-
  Closed-loop cycle-accurate JIT co-sim of the controller `ModInvHW.modInvHW` (Fermat
  inverse, a^(m-2) mod m) with the field multiplier played by the testbench from pure
  arithmetic (`BlockEngineJITHarness`: `mulStart` captures (mulA, mulB), `mulDone` and
  the product (a·b mod m) arrive `lat` cycles later, garbage on the result port otherwise).

  Ports after `#sim` (256-bit values are 8 consecutive 32-bit words, low word first):
  inputs start = 0, aIn = 1..8, expBits = 9..16, mulResult = 17..24, mulDone = 25;
  outputs result = 0..7, done = 8, mulStart = 9, mulA = 10..17, mulB = 18..25.

  Moduli: the secp256k1 field prime p and group order n (`expBits = m - 2`, as the
  module doc prescribes).  Requests: a = 0 (Fermat gives 0), 1, 2, m - 1, m - 2, a small
  and a random 256-bit residue, and `expBits` = 0 / 1 / all-ones (the controller is
  exponent-agnostic: result = a^e mod m for any e, which also covers the "bit clear"
  path).  Reference: square-and-multiply on the pure arithmetic, and for e = m - 2 the
  pure `Secp256k1Field.inv`.  Checked, for engine latencies 1 and 3: `done` exactly once
  at exactly start + 512 (lat + 1) + 1 (one fixed latency), result = reference at `done` and
  stable until the next start (aIn / expBits are latched at start: garbage afterwards in
  one run, held in the other), the multiplier is started exactly 512 times per request
  (the result-multiply is issued even when the exponent bit is clear: data-independent
  timing, as documented) with the expected operands in order at start + 1 + k (lat + 1),
  and no `mulStart` / `done` outside a request.  Start while busy:
  `mod-inv-hw-busy-start-probe`.
-/
import IP.Crypto.Proof.Secp256k1Field
import IP.Crypto.Proof.Secp256k1ECDSA
import IP.Crypto.ModInvHW
import Tests.IP.Crypto.BlockEngineJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.ModInvHW
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine

namespace Sparkle.Tests.IP.Crypto.ModInvHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def invTop (start : Signal defaultDomain Bool) (a e mr : Signal defaultDomain (BitVec 256))
    (md : Signal defaultDomain Bool) : ModInvOut defaultDomain :=
  modInvHW start a e mr md

#sim invTop

def mkDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    setWords h 1 8 ins[0]!
    setWords h 9 8 ins[1]!
  junk := fun seed => do
    JIT.setInput h 0 0
    setWords h 1 8 (garbage seed 1 256)
    setWords h 9 8 (garbage seed 2 256)
  read := do
    let r ← getWords h 0 8
    let done := (← JIT.getOutput h 8) != 0
    pure { done, outs := #[r] }

/-- multiplier model: product mod m (the result is a single 256-bit word) -/
def mkEDut (h : JITHandle) (hold : Bool) (m lat : Nat) : EDut where
  dut := mkDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 25 (if dn then 1 else 0)
    let v := if dn then outs[0]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) 0
    setWords h 17 8 v
  readEngine := do
    let bs := (← JIT.getOutput h 9) != 0
    let a ← getWords h 10 8
    let b ← getWords h 18 8
    pure (bs, { hIn := #[], win := #[a, b] })
  model := fun blk => #[(blk.win[0]! * blk.win[1]!) % m]
  lat := lat

def spec (lat : Nat) : Spec :=
  { name := "modInvHW", minLat := 512 * (lat + 1) + 1, maxLat := 512 * (lat + 1) + 1, fixedLatency := true }

/-- Reference: the 512 multiplier operand pairs and the result of the LSB-first
    square-and-multiply of `a^e mod m` as the module sequences it. -/
def refRun (m a e : Nat) : Array Block × Nat := Id.run do
  let mut res := 1
  let mut b := a
  let mut blks : Array Block := #[]
  for i in [0:256] do
    blks := blks.push { hIn := #[], win := #[res, b] }
    if e.testBit i then res := (res * b) % m
    blks := blks.push { hIn := #[], win := #[b, b] }
    b := (b * b) % m
  return (blks, res)

def request (m a e : Nat) : Req × Array Block :=
  let (blks, r) := refRun m a e
  ({ inputs := #[a, e], expect := some #[r] }, blks)

def full : Nat := (1 <<< 256) - 1

def reqsFor (m : Nat) : Array (Req × Array Block) := Id.run do
  let e := m - 2
  let mut rs := #[request m 0 e, request m 1 e, request m 2 e, request m (m - 1) e, request m (m - 2) e,
    request m 0xdeadbeef e, request m (garbage 5 1 256 % m) e,
    request m 7 0, request m 7 1, request m 7 full]
  return rs

def main : IO Unit := do
  IO.println "=== modInvHW controller — closed-loop JIT co-sim (field multiplier modelled) ==="
  (← IO.getStdout).flush
  let sim ← invTop.Sim.load
  let h := sim.handle
  let mut ok := true
  let p := Sparkle.IP.Crypto.Secp256k1Field.p
  let n := Sparkle.IP.Crypto.Secp256k1ECDSA.n
  -- reference sanity: for e = p - 2 the square-and-multiply equals the pure inverse
  let rs := reqsFor p
  ok := (← check "reference: 2^(p-2) = Secp256k1Field.inv 2 and inv 7 * 7 = 1"
    ((rs[2]!.1.expect == some #[Sparkle.IP.Crypto.Secp256k1Field.inv 2]) &&
     ((Sparkle.IP.Crypto.Secp256k1Field.inv 0xdeadbeef * 0xdeadbeef) % p == 1))) && ok
  for (m, name) in [(p, "p"), (n, "n")] do
    let rs := reqsFor m
    let rq := rs.map (·.1)
    let ex := rs.map (·.2)
    for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[2, 0, 5])] do
      let e := mkEDut h hold m lat
      let tag := s!"m={name}"
      let (er, dr) ← recordDrive (e)
      let (tr, starts, events) ← runEngine er rq gaps (spec lat)
      ok := (← driveCase "modInvHW" hold (← dr.get) tr starts) && ok
      let errs := doneErrors { spec lat with name := s!"modInvHW {tag}" } tr starts (rq.map (·.expect)) ++
        engineErrors s!"modInvHW {tag}" lat starts events ex tr.size
      IO.println s!"  · {tag} lat={lat} hold={hold}: {rq.size} requests, {tr.size} cycles, {events.size} multiplier ops"
      for x in errs.toList.take 6 do IO.println s!"  ✗ {x}"
      IO.println s!"  {if errs.isEmpty then "✓" else "✗"} {tag} lat={lat} hold={hold}: done once, result = a^e mod m, 512 multiplier ops per request in order"
      ok := errs.isEmpty && ok
  IO.println "-- negative controls on the live design"
  let rs := reqsFor p
  let rq := rs.map (·.1)
  let ex := rs.map (·.2)
  let (tr, starts, events) ← runEngine (mkEDut h true p 1) rq #[1] (spec 1)
  let rot := (List.range rq.size).toArray.map fun i => rq[(i + 1) % rq.size]!.expect
  ok := (← check "unmodified run passes"
    ((doneErrors (spec 1) tr starts (rq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events ex tr.size).isEmpty)) && ok
  ok := (← check "results of other requests flagged" (!(doneErrors (spec 1) tr starts rot).isEmpty)) && ok
  let exRot := (List.range ex.size).toArray.map fun i => ex[(i + 1) % ex.size]!
  ok := (← check "operand sequences of other requests flagged" (!(engineErrors "x" 1 starts events exRot tr.size).isEmpty)) && ok
  ok := (← check "latency window one cycle late flagged"
    (!(doneErrors { spec 1 with minLat := 1026, maxLat := 1026 } tr starts (rq.map (·.expect))).isEmpty)) && ok
  ok := (← check "a missing multiplier op flagged" (!(engineErrors "x" 1 starts events (ex.map (·.pop)) tr.size).isEmpty)) && ok
  ok := (← check "wrong engine latency in the expectation flagged" (!(engineErrors "x" 2 starts events ex tr.size).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while an inverse is running must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== modInvHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← invTop.Sim.load
  let h := sim.handle
  let p := Sparkle.IP.Crypto.Secp256k1Field.p
  let (ra, _) := request p 3 (p - 2)
  let (rb, _) := request p 5 (p - 2)
  let lat := 1
  let mut ok := true
  for off in [1, 2, 3, 100, 500, 1023] do
    -- same as the done-harness busyStart, with the multiplier answering via the engine model
    let e := mkEDut h true p lat
    JIT.reset h
    let due ← IO.mkRef (none : Option (Nat × Array Nat))
    let mut tr : Array Obs := #[]
    for c in [0:512 * (lat + 1) + off + 20] do
      let ins := if c < off then ra.inputs else rb.inputs
      e.dut.set ins (c == 0 || c == off)
      match ← due.get with
      | some (dc, res) =>
        if dc == c then
          e.setEngine true res
          due.set none
        else e.setEngine false #[0]
      | none => e.setEngine false #[0]
      JIT.eval h
      tr := tr.push (← e.dut.read)
      let (bs, blk) ← e.readEngine
      if bs then due.set (some (c + lat, e.model blk))
      JIT.tick h
    let (good, desc) := busyVerdict (spec lat) ra rb off tr
    IO.println s!"  {if good then "✓" else "✗"} modInvHW: {desc}"
    ok := ok && good
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.ModInvHWJITTest
