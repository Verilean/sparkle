/-
  Closed-loop JIT driver for controllers that delegate work to an external block
  engine over a start / done handshake (`hmacSha512HW`, `ckdPrivHW`: SHA-512 block
  compressor).  The engine is modelled in the testbench, cycle by cycle, from the
  pure reference: when the controller pulses `blkStart` at cycle c, the engine
  captures the operand ports (`hIn`, `win`) of that cycle and, `lat` cycles later (cycle
  c + lat, lat >= 1), presents `blkDone` for one cycle together with the pure result
  (`model hIn win`) on the result ports; at every other cycle the result ports carry
  garbage and `blkDone` is low.  A new `blkStart` while a block is pending replaces
  it (the real engine restarts on `start`).

  `runEngine` runs requests back to back like `DoneHWJITHarness.run` (operands held
  from the start pulse until `done`, garbage while idle and in the gaps) and returns
  the `done` trace plus every `blkStart` event (cycle, hIn, win); `engineErrors`
  checks per request that the controller asked the engine for exactly the expected
  blocks in order (operands equal), each at its expected cycle, never while a block
  was pending, and nothing outside the requests.
-/
import Tests.IP.Crypto.DoneHWJITHarness

namespace Sparkle.Tests.IP.Crypto.BlockEngine

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW

structure Block where
  hIn : Array Nat
  win : Array Nat
  deriving BEq, Inhabited

structure EDut where
  dut : Dut
  /-- drive blkDone and the 8 result words -/
  setEngine : Bool → Array Nat → IO Unit
  /-- blkStart, the 8 hIn words, the 16 message words (after eval) -/
  readEngine : IO (Bool × Block)
  /-- the engine function (pure reference) -/
  model : Block → Array Nat
  lat : Nat

structure Event where
  cycle : Nat
  blk : Block
  deriving Inhabited

def garbageWords (seed : Nat) : Array Nat :=
  (List.range 8).toArray.map fun i => garbage seed (50 + i) 64

def runEngine (e : EDut) (reqs : Array Req) (gaps : Array Nat) (spec : Spec) :
    IO (Array Obs × Array Nat × Array Event) := do
  JIT.reset e.dut.handle
  let due ← IO.mkRef (none : Option (Nat × Array Nat))
  let mut tr : Array Obs := #[]
  let mut starts : Array Nat := #[]
  let mut events : Array Event := #[]
  let mut seed := 4711
  let step := fun (f : IO Unit) (c : Nat) (seedE : Nat) => do
    f
    -- engine inputs for this cycle
    match ← due.get with
    | some (dc, res) =>
      if dc == c then
        e.setEngine true res
        due.set none
      else e.setEngine false (garbageWords seedE)
    | none => e.setEngine false (garbageWords seedE)
    JIT.eval e.dut.handle
    let o ← e.dut.read
    let (bs, blk) ← e.readEngine
    if bs then
      due.set (some (c + e.lat, e.model blk))
    JIT.tick e.dut.handle
    pure (o, bs, blk)
  let push := fun (r : Obs × Bool × Block) (c : Nat) => do
    pure (r.1, if r.2.1 then some { cycle := c, blk := r.2.2 : Event } else none)
  for _ in [0:6] do
    seed := lcg seed
    let c := tr.size
    let r ← step (e.dut.junk seed) c seed
    let (o, ev) ← push r c
    tr := tr.push o
    if let some x := ev then events := events.push x
  for i in [0:reqs.size] do
    starts := starts.push tr.size
    let c := tr.size
    seed := lcg seed
    let r ← step (e.dut.set reqs[i]!.inputs true) c seed
    let (o, ev) ← push r c
    tr := tr.push o
    if let some x := ev then events := events.push x
    let mut seen := o.done
    let mut waited := 0
    while !seen && waited < spec.maxLat + 6 do
      seed := lcg seed
      let c := tr.size
      let r ← step (e.dut.set reqs[i]!.inputs false) c seed
      let (o, ev) ← push r c
      tr := tr.push o
      if let some x := ev then events := events.push x
      seen := o.done
      waited := waited + 1
    for _ in [0:gaps[i % gaps.size]!] do
      seed := lcg seed
      let c := tr.size
      let r ← step (e.dut.junk seed) c seed
      let (o, ev) ← push r c
      tr := tr.push o
      if let some x := ev then events := events.push x
  for _ in [0:24] do
    seed := lcg seed
    let c := tr.size
    let r ← step (e.dut.junk seed) c seed
    let (o, ev) ← push r c
    tr := tr.push o
    if let some x := ev then events := events.push x
  pure (tr, starts, events)

/-- Per request: the engine was asked for exactly `exp[i]` (operands) in order, block k at
    cycle `start + 1 + k * (lat + 1)` (the controller issues a block the cycle after the
    previous one completed), and no `blkStart` anywhere else. -/
def engineErrors (name : String) (lat : Nat) (starts : Array Nat) (events : Array Event)
    (exp : Array (Array Block)) (n : Nat) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut used := 0
  for i in [0:starts.size] do
    let s := starts[i]!
    let hi := if i + 1 < starts.size then starts[i+1]! else n
    let evs := events.filter fun x => x.cycle ≥ s && x.cycle < hi
    used := used + evs.size
    let ex := exp[i]!
    if evs.size != ex.size then
      errs := errs.push s!"{name} request {i}: {evs.size} blkStart pulses {evs.toList.map (·.cycle - s)}, expected {ex.size}"
    for k in [0:min evs.size ex.size] do
      let want := s + 1 + k * (lat + 1)
      if evs[k]!.cycle != want then
        errs := errs.push s!"{name} request {i} block {k}: blkStart at +{evs[k]!.cycle - s}, expected +{want - s}"
      if evs[k]!.blk.hIn != ex[k]!.hIn then
        errs := errs.push s!"{name} request {i} block {k}: hIn {(evs[k]!.blk.hIn.toList.take 2).map hexN}.., expected {(ex[k]!.hIn.toList.take 2).map hexN}.."
      if evs[k]!.blk.win != ex[k]!.win then
        let bad := (List.range 16).filter fun j => evs[k]!.blk.win[j]! != ex[k]!.win[j]!
        errs := errs.push s!"{name} request {i} block {k}: message words {bad} differ from the expected block"
  if used != events.size then
    errs := errs.push s!"{name}: {events.size - used} blkStart pulses outside any request"
  return errs

/-- Run, check `done` (value, once, latency, stable) with `doneErrors` and the engine traffic with
    `engineErrors`; prints a summary and returns success. -/
def runCase (e : EDut) (spec : Spec) (reqs : Array Req) (exp : Array (Array Block)) (gaps : Array Nat) : IO Bool := do
  let (tr, starts, events) ← runEngine e reqs gaps spec
  let errs := doneErrors spec tr starts (reqs.map (·.expect)) ++ engineErrors spec.name e.lat starts events exp tr.size
  let dones := (List.range tr.size).filter fun c => tr[c]!.done && (c == 0 || !tr[c-1]!.done)
  let lats := (List.range starts.size).filterMap fun i => dones.find? (· ≥ starts[i]!) |>.map (· - starts[i]!)
  let tag := s!"{spec.name} lat={e.lat} gaps={gaps.toList}"
  IO.println s!"  · {tag}: {reqs.size} requests, {tr.size} cycles, {events.size} engine blocks, done latencies {lats.take 6}.."
  if errs.isEmpty then
    IO.println s!"  ✓ {tag}: done once per request, digest = reference, engine traffic = expected blocks at the expected cycles"
  else
    for x in errs.toList.take 8 do IO.println s!"  ✗ {tag}: {x}"
  pure errs.isEmpty

end Sparkle.Tests.IP.Crypto.BlockEngine
