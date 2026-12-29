/-
  JIT co-sim of the narrow Keccak-f[1600] candidate `Keccak256Narrow.keccakF1600Narrow16`
  (16 slices per cycle, notes/pqc/keccak-narrow.md) against

  * the Lean reference `IP.Crypto.Keccak256.keccakF` (every request),
  * the baseline core `keccakF1600HW` run on the same inputs in the same process,
  * the Keccak-256 known answers of "" and "abc" (first lane of the digest),

  on the existing Keccak-f vectors (zero, all ones, one bit per lane, 0..24, chained) and seeded random states.
  Protocol checks: done exactly once, fixed latency 101, outputs stable until the next start, back to back
  (three gap schedules, inputs held / replaced by garbage), start while busy ignored, reset in the middle of a
  run followed by a full call, and the harness' own negative controls.
  Ports as `keccakF1600HW`: start = 0, in0..in24 = 1..25; l0..l24 = 0..24, round = 25, done = 26.
-/
import IP.Crypto.Proof.Keccak256
import IP.Crypto.Keccak256HW
import IP.Crypto.Keccak256Narrow
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.KeccakNarrowJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def narrowTop (start : Signal defaultDomain Bool)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 :
      Signal defaultDomain (BitVec 64)) : Sparkle.IP.Crypto.Keccak256HW.KeccakFOut defaultDomain :=
  Sparkle.IP.Crypto.Keccak256Narrow.keccakF1600Narrow16 start i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
    i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24

def baseTop (start : Signal defaultDomain Bool)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 :
      Signal defaultDomain (BitVec 64)) : Sparkle.IP.Crypto.Keccak256HW.KeccakFOut defaultDomain :=
  Sparkle.IP.Crypto.Keccak256HW.keccakF1600HW start i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
    i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24

#sim narrowTop
#sim baseTop

def latency : Nat := 101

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

def spec : Spec := { name := "keccakF1600Narrow16", minLat := 1, maxLat := 130, fixedLatency := true }

def reference (st : Array Nat) : Array Nat :=
  (Sparkle.IP.Crypto.Keccak256.keccakF (st.map (BitVec.ofNat 64))).map (·.toNat)

def request (st : Array Nat) : Req := { inputs := st, expect := some (reference st) }

def lane (i v : Nat) (st : Array Nat) : Array Nat := st.set! i v

/-- Keccak-256 absorbing block of a short message (pad 0x01 ... 0x80), little-endian lanes. -/
def absorbBlock (msg : List Nat) : Array Nat := Id.run do
  let mut bytes : Array Nat := Array.replicate 200 0
  for i in [0:msg.length] do bytes := bytes.set! i msg[i]!
  bytes := bytes.set! msg.length (bytes[msg.length]! ||| 0x01)
  bytes := bytes.set! 135 (bytes[135]! ||| 0x80)
  let mut st : Array Nat := #[]
  for l in [0:25] do
    let mut v := 0
    for b in [0:8] do v := v ||| (bytes[8 * l + b]! <<< (8 * b))
    st := st.push v
  return st

def reqs : Array Req := Id.run do
  let m : Nat := (1 <<< 64) - 1
  let mut rs : Array Req := #[request (Array.replicate 25 0), request (Array.replicate 25 m),
    request ((List.range 25).toArray.map fun i => 1 <<< (i * 2 + 1)), request ((List.range 25).toArray.map fun i => i),
    request (absorbBlock []), request (absorbBlock [0x61, 0x62, 0x63])]
  rs := rs.push (request (reference (Array.replicate 25 0)))   -- chained: second input = first output
  -- one bit per lane position and slice-boundary patterns
  rs := rs.push (request ((List.range 25).toArray.map fun i => 1 <<< ((i * 7) % 64)))
  rs := rs.push (request ((List.range 25).toArray.map fun i => (1 <<< 63) ||| (1 <<< (16 * (i % 4)))))
  let mut x := 99
  for _ in [0:10] do
    let mut st := #[]
    for _ in [0:25] do
      x := lcg x
      st := st.push (garbage x 7 64)
    rs := rs.push (request st)
  return rs

/-- Run one request on a handle: start, wait for done, return (latency, lanes). -/
def runOnce (h : JITHandle) (ins : Array Nat) (maxWait : Nat) : IO (Option (Nat × Array Nat)) := do
  let d := mkDut h true
  let step := fun (f : IO Unit) => do
    f; JIT.eval h; let o ← d.read; JIT.tick h; pure o
  let mut o ← step (d.set ins true)
  let mut c := 0
  while !o.done && c < maxWait do
    o ← step (d.set ins false)
    c := c + 1
  pure (if o.done then some (c, o.outs) else none)

/-- The candidate against the baseline core (and the reference) on every request. -/
def againstBaseline (hn hb : JITHandle) : IO Bool := do
  JIT.reset hn; JIT.reset hb
  let mut ok := true
  let mut n := 0
  for r in reqs do
    let a ← runOnce hn r.inputs 200
    let b ← runOnce hb r.inputs 200
    match a, b with
    | some (la, oa), some (lb, ob) =>
      let good := oa == ob && some oa == r.expect && la == latency && lb == 25
      if !good then
        IO.println s!"  ✗ request {n}: latency narrow {la} base {lb}, narrow = base {oa == ob}, narrow = reference {some oa == r.expect}"
      ok := ok && good
    | _, _ =>
      IO.println s!"  ✗ request {n}: no done"
      ok := false
    n := n + 1
  IO.println s!"  {if ok then "✓" else "✗"} narrow = baseline = Lean reference on {reqs.size} states; latencies {latency} / 25"
  pure ok

/-- Keccak-256("") and ("abc") digests: first lane of the permuted state. -/
def knownAnswers (h : JITHandle) : IO Bool := do
  JIT.reset h
  let mut ok := true
  for (name, msg, lane0) in [("", ([] : List Nat), 0x3c23f7860146d2c5), ("abc", [0x61, 0x62, 0x63], 0x4fa945ea7a65034e)] do
    let r ← runOnce h (absorbBlock msg) 200
    let good := match r with | some (_, o) => o[0]! == lane0 | none => false
    IO.println s!"  {if good then "✓" else "✗"} Keccak-256(\"{name}\") first lane = 0x{String.ofList (Nat.toDigits 16 lane0)}"
    ok := ok && good
  pure ok

/-- Reset in the middle of a run: no `done`, lanes back to 0, and the next full call is right. -/
def resetMidRun (h : JITHandle) : IO Bool := do
  let d := mkDut h true
  let step := fun (f : IO Unit) => do
    f; JIT.eval h; let o ← d.read; JIT.tick h; pure o
  let a := reqs[3]!
  let b := reqs[6]!
  let mut ok := true
  for k in [2, 5, 40, 100, 101] do
    JIT.reset h
    let mut o ← step (d.set a.inputs true)
    let mut doneBefore := o.done
    for _ in [0:k] do
      o ← step (d.set a.inputs false)
      doneBefore := doneBefore || o.done
    JIT.reset h
    JIT.eval h
    let z ← d.read
    -- after the reset: idle, lanes 0, then 130 quiet cycles without done
    let mut quiet := !z.done && z.outs == Array.replicate 25 0
    for i in [0:130] do
      o ← step (d.junk (5 + i))
      quiet := quiet && !o.done
    -- and a full call afterwards
    let r ← runOnce h b.inputs 200
    let good := quiet && (match r with | some (l, outs) => l == latency && some outs == b.expect | none => false)
    IO.println s!"  {if good then "✓" else "✗"} reset after +{k} cycles of a run (done before reset: {doneBefore}): idle, no done, lanes 0, next call right"
    ok := ok && good
  pure ok

def main : IO Unit := do
  IO.println "=== keccakF1600Narrow16 — JIT co-sim vs keccakF reference and keccakF1600HW ==="
  (← IO.getStdout).flush
  let simN ← narrowTop.Sim.load
  let simB ← baseTop.Sim.load
  let h := simN.handle
  let mut ok := true
  ok := (← againstBaseline h simB.handle) && ok
  ok := (← knownAnswers h) && ok
  for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[10], true)] do
    ok := (← runCase (mkDut h hold) spec reqs gaps) && ok
  IO.println "-- start while busy (ignored)"
  for hold in [true, false] do
    ok := (← busyStartCase (mkDut h hold) spec reqs[0]! reqs[1]! [1, 2, 3, 4, 5, 10, 50, 99, 100]) && ok
  IO.println "-- reset in the middle of a run"
  ok := (← resetMidRun h) && ok
  IO.println "-- negative controls on the live design"
  ok := (← liveControls (mkDut h true) spec reqs) && ok
  ok := (← busyVerdictControls spec) && ok
  JIT.destroy h
  JIT.destroy simB.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.KeccakNarrowJITTest
