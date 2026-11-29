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

  `runEngine` runs requests back to back like `DoneHWJITHarness.run` (with `hold = true`
  the operands are held from the start pulse until `done`; with `hold = false` they are
  garbage while busy; garbage while idle and in the gaps in both modes) and returns
  the `done` trace plus every `blkStart` event (cycle, hIn, win); `engineErrors`
  checks per request that the controller asked the engine for exactly the expected
  blocks in order (operands equal; an expected block with an empty `win` only counts
  and times the pulse), each at its expected cycle, never while a block was pending,
  and nothing outside the requests.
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

/-- One clock cycle: `f seed` applies the DUT inputs, the engine drives its ports from the
    pending state, eval, sample, observe a `blkStart`, tick. -/
def engineCycle (e : EDut) (due : IO.Ref (Option (Nat × Array Nat))) (trR : IO.Ref (Array Obs))
    (evR : IO.Ref (Array Event)) (seedR : IO.Ref Nat) (f : Nat → IO Unit) : IO Obs := do
  let c := (← trR.get).size
  let seed ← seedR.modifyGet fun s => let s' := lcg s; (s', s')
  f seed
  match ← due.get with
  | some (dc, res) =>
    if dc == c then
      e.setEngine true res
      due.set none
    else e.setEngine false (garbageWords seed)
  | none => e.setEngine false (garbageWords seed)
  JIT.eval e.dut.handle
  let o ← e.dut.read
  let (bs, blk) ← e.readEngine
  if bs then
    due.set (some (c + e.lat, e.model blk))
    evR.modify (·.push { cycle := c, blk })
  JIT.tick e.dut.handle
  trR.modify (·.push o)
  pure o

def runEngine (e : EDut) (reqs : Array Req) (gaps : Array Nat) (spec : Spec) :
    IO (Array Obs × Array Nat × Array Event) := do
  JIT.reset e.dut.handle
  let due ← IO.mkRef (none : Option (Nat × Array Nat))
  let trR ← IO.mkRef (#[] : Array Obs)
  let evR ← IO.mkRef (#[] : Array Event)
  let seedR ← IO.mkRef 4711
  let mut starts : Array Nat := #[]
  let cyc := engineCycle e due trR evR seedR
  for _ in [0:6] do discard (cyc e.dut.junk)
  for i in [0:reqs.size] do
    starts := starts.push (← trR.get).size
    let o ← cyc fun _ => e.dut.set reqs[i]!.inputs true
    let mut seen := o.done
    let mut waited := 0
    while !seen && waited < spec.maxLat + 6 do
      -- busy cycles: operands held (hold = true) or garbage (hold = false), like `DoneHW.run`
      let o ← cyc fun seed => if e.dut.hold then e.dut.set reqs[i]!.inputs false else e.dut.junk seed
      seen := o.done
      waited := waited + 1
    for _ in [0:gaps[i % gaps.size]!] do discard (cyc e.dut.junk)
  for _ in [0:24] do discard (cyc e.dut.junk)
  pure (← trR.get, starts, ← evR.get)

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
      if ex[k]!.win.size > 0 && evs[k]!.blk.hIn != ex[k]!.hIn then
        errs := errs.push s!"{name} request {i} block {k}: hIn {(evs[k]!.blk.hIn.toList.take 2).map hexN}.., expected {(ex[k]!.hIn.toList.take 2).map hexN}.."
      if ex[k]!.win.size > 0 && evs[k]!.blk.win != ex[k]!.win then
        let bad := (List.range (max ex[k]!.win.size evs[k]!.blk.win.size)).filter fun j => evs[k]!.blk.win[j]? != ex[k]!.win[j]?
        errs := errs.push s!"{name} request {i} block {k}: message words {bad} differ from the expected block"
  if used != events.size then
    errs := errs.push s!"{name}: {events.size - used} blkStart pulses outside any request"
  return errs

/-! ## Input-drive record

How the DUT inputs were driven in every cycle (the n-th entry = cycle n), recorded by wrapping the
`Dut.set` / `Dut.junk` callbacks.  With `hold = false` the busy cycles must be garbage, otherwise
"inputs are latched at start" is not tested. -/

inductive Drive | start | hold | junk
  deriving BEq, Inhabited

def Drive.name : Drive → String
  | .start => "start" | .hold => "held operands" | .junk => "garbage"

/-- `e` with its drive callbacks logging into the returned ref. -/
def recordDrive (e : EDut) : IO (EDut × IO.Ref (Array Drive)) := do
  let r ← IO.mkRef (#[] : Array Drive)
  let d := e.dut
  let d' : Dut := { d with
    set := fun inp lvl => do r.modify (·.push (if lvl then .start else .hold)); d.set inp lvl
    junk := fun seed => do r.modify (·.push .junk); d.junk seed }
  pure ({ e with dut := d' }, r)

/-- Per request: cycle `start` is driven with `start`, every busy cycle after it (up to and including
    the `done` cycle) is `held operands` (hold) or `garbage` (not hold); at least one busy cycle
    exists overall (otherwise the check would be void). -/
def driveErrors (hold : Bool) (log : Array Drive) (tr : Array Obs) (starts : Array Nat) : Array String := Id.run do
  let want : Drive := if hold then .hold else .junk
  let mut errs : Array String := #[]
  let mut busy := 0
  if log.size != tr.size then
    errs := errs.push s!"drive log has {log.size} entries for {tr.size} cycles"
  for i in [0:starts.size] do
    let s := starts[i]!
    if log[s]? != some .start then errs := errs.push s!"request {i}: cycle {s} not driven as start"
    let d := ((List.range (tr.size - s)).find? fun k => tr[s + k]!.done).getD 0
    for c in [s+1:s+d+1] do
      busy := busy + 1
      if log[c]? != some want then
        errs := errs.push s!"request {i}: busy cycle +{c - s} driven as {(log[c]?.getD .junk).name}, expected {want.name}"
  if busy == 0 then errs := errs.push "no busy cycle observed"
  return errs

/-- Drive record of a `runEngine` run through `recordDrive`: accepted for the DUT's own mode, and the
    controls (one busy cycle driven in the other mode; the checker told the other mode) are rejected. -/
def driveCase (tag : String) (hold : Bool) (log : Array Drive) (tr : Array Obs) (starts : Array Nat) : IO Bool := do
  let good := (driveErrors hold log tr starts).isEmpty
  let s0 := starts[0]!
  let flipped := log.set! (s0 + 1) (if hold then .junk else .hold)
  let rejTamper := !(driveErrors hold flipped tr starts).isEmpty
  let rejMode := !(driveErrors (!hold) log tr starts).isEmpty
  IO.println s!"  {if good then "✓" else "✗"} {tag} hold={hold}: busy cycles driven as {if hold then "held operands" else "garbage"}"
  IO.println s!"  {if rejTamper then "✓" else "✗"} {tag} hold={hold} control: one busy cycle driven in the other mode is rejected"
  IO.println s!"  {if rejMode then "✓" else "✗"} {tag} hold={hold} control: the other mode's expectation is rejected"
  pure (good && rejTamper && rejMode)

/-- Run, check `done` (value, once, latency, stable) with `doneErrors` and the engine traffic with
    `engineErrors`; prints a summary and returns success. -/
def runCase (e : EDut) (spec : Spec) (reqs : Array Req) (exp : Array (Array Block)) (gaps : Array Nat) : IO Bool := do
  let (tr, starts, events) ← runEngine e reqs gaps spec
  let errs := engineErrors spec.name e.lat starts events exp tr.size ++ doneErrors spec tr starts (reqs.map (·.expect))
  let dones := (List.range tr.size).filter fun c => tr[c]!.done && (c == 0 || !tr[c-1]!.done)
  let lats := (List.range starts.size).filterMap fun i => dones.find? (· ≥ starts[i]!) |>.map (· - starts[i]!)
  let tag := s!"{spec.name} lat={e.lat} gaps={gaps.toList}"
  IO.println s!"  · {tag}: {reqs.size} requests, {tr.size} cycles, {events.size} engine blocks, done latencies {lats.take 6}.."
  if errs.isEmpty then
    IO.println s!"  ✓ {tag}: done once per request, digest = reference, engine traffic = expected blocks at the expected cycles"
  else
    for x in errs.toList.take 8 do IO.println s!"  ✗ {tag}: {x}"
  pure errs.isEmpty

/-- Start while busy, closed loop: request `a` is started at cycle 0, a second `start` (request `b`)
    arrives `off` cycles later; the engine restarts on a new `blkStart` like the real one.  Judged by
    `busyVerdict` (the second pulse must be ignored: one `done`, with the outputs of `a`). -/
def busyStartEngine (e : EDut) (spec : Spec) (a b : Req) (off : Nat) : IO (Bool × String) := do
  JIT.reset e.dut.handle
  let due ← IO.mkRef (none : Option (Nat × Array Nat))
  let trR ← IO.mkRef (#[] : Array Obs)
  let evR ← IO.mkRef (#[] : Array Event)
  let seedR ← IO.mkRef 99
  let cyc := engineCycle e due trR evR seedR
  for _ in [0:4] do discard (cyc e.dut.junk)
  let n := spec.maxLat + off + 12
  for c in [0:n] do
    if c == 0 then discard (cyc fun _ => e.dut.set a.inputs true)
    else if c == off then discard (cyc fun _ => e.dut.set b.inputs true)
    else discard (cyc fun _ => e.dut.set (if c < off then a.inputs else b.inputs) false)
  let tr := (← trR.get).extract 4 (4 + n)
  pure (busyVerdict spec a b off tr)

def busyStartEngineCase (e : EDut) (spec : Spec) (a b : Req) (offs : List Nat) : IO Bool := do
  let mut ok := true
  for off in offs do
    let (good, desc) ← busyStartEngine e spec a b off
    IO.println s!"  {if good then "✓" else "✗"} {spec.name} lat={e.lat}: {desc}"
    ok := ok && good
  pure ok

end Sparkle.Tests.IP.Crypto.BlockEngine
