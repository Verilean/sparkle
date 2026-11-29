/-
  Cycle-accurate JIT co-sim of the AES-GCM glue in `AESGCMHW`: the inc32 counter block
  generator `gcmCounterHW` and the tag accumulator FSM `gcmTagAccumulatorHW` (the AES block and
  the GF(2^128) multiplier are separate cores: `gmulHW` is covered by `gmul-hw-jit-test`).

  1. Counter.  Ports after `#sim` (128-bit values = 4 consecutive 32-bit words, low word
     first): inputs start = 0, step = 1, j0In = 2..5; output counter = 0..3.  Model: on every
     clock edge ctr <- j0In if start, else inc32(ctr) (low 32 bits + 1 mod 2^32, high 96 bits kept)
     if step, else ctr.  Checked on every cycle of 4 x 3000 random cycles (start / step density
     varied, j0In garbage on every cycle, low word 0xFFFFFFFE / 0xFFFFFFFF / 0 / random so the
     wrap is exercised) plus directed cases: start and step in the same cycle -> start wins,
     wrap 0xFFFFFFFF -> 0 keeps the IV, 2^32 + 3 steps.
  2. Tag accumulator.  Ports: inputs start = 0, blockValid = 1, mulDone = 2, blockIn = 3..6,
     mulResult = 7..10; outputs y = 0..3, mulX = 4..7, fire = 8, ready = 9.  The multiplier is
     played by the testbench from the pure `GHASH.gmul` with a fixed H: `fire` captures
     `mulX`, `mulDone` + the product arrive `lat` cycles later (garbage on `mulResult` otherwise).
     Pure reference Y_i = gmul(Y_{i-1} xor C_i, H) (natural, arbitrary blocks).  Checked on every
     cycle, lat 1 / 2 / 7: `ready` = 1 and `y` = 0 after `start`; a block offered on a ready cycle
     fires in that same cycle with mulX = Y xor C, `ready` low from the next cycle for lat cycles,
     `y` unchanged until `ready` returns, then Y_i at that cycle; `blockValid` pulses with a
     garbage block while busy are ignored and produce no `fire`; messages of 1..6 blocks back to
     back and after idle cycles, a fresh `start` between messages.
  NOT checked here: `mulDone` while idle (the accumulator latches `mulResult` whenever `mulDone`
  is high — see `gcm-tag-acc-stale-done-probe`), `start` while busy.
-/
import IP.Crypto.Codec.GHASH
import IP.Crypto.AESGCMHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.AESGCMHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.AESGCMHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def ctrTop (start step : Signal defaultDomain Bool) (j0 : Signal defaultDomain (BitVec 128)) :
    CounterOut defaultDomain :=
  gcmCounterHW start step j0

#sim ctrTop

def accTop (start valid done : Signal defaultDomain Bool) (blk res : Signal defaultDomain (BitVec 128)) :
    TagOut defaultDomain :=
  gcmTagAccumulatorHW start valid done blk res

#sim accTop

def gm (x y : Nat) : Nat :=
  (Sparkle.IP.Crypto.GHASH.gmul (BitVec.ofNat 128 x) (BitVec.ofNat 128 y)).toNat

def inc32 (v : Nat) : Nat := (v - (v % (1 <<< 32))) + ((v % (1 <<< 32)) + 1) % (1 <<< 32)

/-- Counter trace over a stimulus: the observed counter value of every cycle (JIT run, no judging). -/
def counterTrace (h : JITHandle) (stim : Array (Bool × Bool × Nat)) : IO (Array Nat) := do
  JIT.reset h
  let mut tr : Array Nat := #[]
  for c in [0:stim.size] do
    let (st, sp, j0) := stim[c]!
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (if sp then 1 else 0)
    setWords h 2 4 j0
    JIT.eval h
    tr := tr.push (← getWords h 0 4)
    JIT.tick h
  return tr

/-- Pure checker: the counter trace against the inc32 model (on every clock edge ctr <- j0 if start,
    inc32 ctr if step, else ctr); one error per differing cycle. -/
def counterCheck (name : String) (stim : Array (Bool × Bool × Nat)) (tr : Array Nat) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut model := 0
  if tr.size != stim.size then
    errs := errs.push s!"{name}: trace has {tr.size} cycles, stimulus {stim.size}"
  for c in [0:min tr.size stim.size] do
    let (st, sp, j0) := stim[c]!
    if tr[c]! != model then
      errs := errs.push s!"{name} cycle {c}: counter {hexN tr[c]!}, expected {hexN model}"
    model := if st then j0 else if sp then inc32 model else model
  return errs

def counterRun (h : JITHandle) (name : String) (stim : Array (Bool × Bool × Nat)) : IO (Array String) := do
  pure (counterCheck name stim (← counterTrace h stim))

def randStim (seed : Nat) (n : Nat) (pStart pStep : Nat) : Array (Bool × Bool × Nat) := Id.run do
  let mut x := seed
  let mut out := #[]
  for _ in [0:n] do
    x := lcg x
    let st := decide ((x >>> 12) % 100 < pStart)
    x := lcg x
    let sp := decide ((x >>> 12) % 100 < pStep)
    x := lcg x
    let kind := (x >>> 12) % 4
    let g := garbage x 3 128
    let j0 := if kind == 0 then (g - g % (1 <<< 32)) + 0xFFFFFFFE
      else if kind == 1 then (g - g % (1 <<< 32)) + 0xFFFFFFFF
      else if kind == 2 then g - g % (1 <<< 32) else g
    out := out.push (st, sp, j0)
  return out

structure Obs where
  y : Nat
  mulX : Nat
  fire : Bool
  ready : Bool

def readAcc (h : JITHandle) : IO Obs := do
  pure { y := ← getWords h 0 4, mulX := ← getWords h 4 4,
         fire := (← JIT.getOutput h 8) != 0, ready := (← JIT.getOutput h 9) != 0 }

structure A where
  h : JITHandle
  errs : IO.Ref (Array String)
  seed : IO.Ref Nat
  cycle : IO.Ref Nat
  due : IO.Ref (Option (Nat × Nat))

/-- One cycle of the accumulator with the testbench multiplier (answers when its due cycle is reached). -/
def accStep (a : A) (st valid : Bool) (blk : Nat) : IO Obs := do
  let c ← a.cycle.get
  let sd ← a.seed.modifyGet fun x => let y := lcg x; (y, y)
  JIT.setInput a.h 0 (if st then 1 else 0)
  JIT.setInput a.h 1 (if valid then 1 else 0)
  setWords a.h 3 4 blk
  match ← a.due.get with
  | some (dc, r) =>
    if dc == c then
      JIT.setInput a.h 2 1
      setWords a.h 7 4 r
      a.due.set none
    else
      JIT.setInput a.h 2 0
      setWords a.h 7 4 (garbage sd 5 128)
  | none =>
    JIT.setInput a.h 2 0
    setWords a.h 7 4 (garbage sd 5 128)
  JIT.eval a.h
  let o ← readAcc a.h
  JIT.tick a.h
  a.cycle.modify (· + 1)
  pure o

def accFail (a : A) (msg : String) : IO Unit := do
  let c ← a.cycle.get
  a.errs.modify (·.push s!"cycle {c}: {msg}")

def accIdle (a : A) (salt : Nat) : IO Obs := do
  let sd ← a.seed.modifyGet fun x => let y := lcg x; (y, y)
  accStep a false false (garbage sd salt 128)

/-- One block: the accept cycle (fire in the same cycle), `lat` busy cycles with garbage-block
    `blockValid` pulses, then the first ready cycle. -/
def accBlock (a : A) (name : String) (lat ans hv y blk : Nat) : IO Nat := do
  let x := y ^^^ blk
  let y' := gm x hv
  let c0 ← a.cycle.get
  let o ← accStep a false true blk
  if !o.fire || o.mulX != x || !o.ready || o.y != y then
    accFail a s!"{name}: accept cycle fire {o.fire} mulX {hexN o.mulX} (expected {hexN x}) ready {o.ready} y {hexN o.y}"
  a.due.set (some (c0 + ans, y'))
  for k in [1:lat + 1] do
    let sd ← a.seed.modifyGet fun x => let y := lcg x; (y, y)
    let o ← accStep a false ((sd >>> 20) % 2 == 0) (garbage sd 2 128)
    if o.ready || o.fire || o.y != y then
      accFail a s!"{name}: busy +{k}: ready {o.ready} fire {o.fire} y {hexN o.y} (expected busy, y unchanged)"
  let o ← accIdle a 2
  if !o.ready || o.y != y' then
    accFail a s!"{name}: ready/y at +{lat + 1}: ready {o.ready} y {hexN o.y}, expected ready and {hexN y'}"
  pure y'

/-- Accumulator run over messages of blocks; returns the errors. -/
def accRun (h : JITHandle) (name : String) (lat : Nat) (hv : Nat) (msgs : Array (Array Nat)) (gap : Nat)
    (ans : Nat := lat) : IO (Array String) := do
  JIT.reset h
  let a : A := { h, errs := ← IO.mkRef #[], seed := ← IO.mkRef 4242, cycle := ← IO.mkRef 0, due := ← IO.mkRef none }
  for m in [0:msgs.size] do
    discard (accStep a true false 0)
    let o ← accIdle a 1
    if o.y != 0 || !o.ready then accFail a s!"{name} msg {m}: after start y = {hexN o.y}, ready = {o.ready}"
    let mut y := 0
    for i in [0:msgs[m]!.size] do
      for _ in [0:(gap + i) % 4] do
        let o ← accIdle a 3
        if o.y != y || !o.ready || o.fire then accFail a s!"{name} msg {m} blk {i}: idle cycle y {hexN o.y} ready {o.ready} fire {o.fire}"
      y ← accBlock a s!"{name} msg {m} blk {i}" lat ans hv y msgs[m]![i]!
  a.errs.get

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

def hKey : Nat := 0x66e94bd4ef8a2c3b884cfa59ca342b2e

def blocksOf (seed n : Nat) : Array Nat := (List.range n).toArray.map fun i => garbage (seed + i * 17) 6 128

def main : IO Unit := do
  IO.println "=== AES-GCM glue (gcmCounterHW, gcmTagAccumulatorHW) — cycle-accurate JIT co-sim ==="
  (← IO.getStdout).flush
  let csim ← ctrTop.Sim.load
  let ch := csim.handle
  let mut ok := true
  -- 1. counter
  let mut cerrs : Array String := #[]
  let mut ncyc := 0
  for (seed, ps, pp) in [(11, 5, 50), (12, 20, 80), (13, 1, 95), (14, 50, 50)] do
    let stim := randStim seed 3000 ps pp
    ncyc := ncyc + stim.size
    cerrs := cerrs ++ (← counterRun ch s!"rand{seed}" stim)
  let w := 0xFFFFFFFF
  let iv := 0x0102030405060708090a0b0c00000000
  let directed : Array (Bool × Bool × Nat) :=
    #[(true, false, iv + w), (false, true, 0), (false, true, 5), (false, true, 6), (false, false, 7),
      (true, true, iv + 9), (false, true, 1), (true, false, iv + w - 1), (false, true, 0), (false, true, 0), (false, true, 0),
      (false, false, 0)] ++ (Array.replicate 70 (false, true, 3)) ++ #[(false, false, 0)]
  cerrs := cerrs ++ (← counterRun ch "directed" directed)
  for e in cerrs.toList.take 6 do IO.println s!"  ✗ {e}"
  ok := (← check s!"gcmCounterHW: {ncyc + directed.size} cycles vs the inc32 model (wrap, start priority, high 96 bits kept)" cerrs.isEmpty) && ok
  JIT.destroy ch
  -- counter checker: accepts the correct (live) trace and rejects each kind of fault injected into it
  let csim2 ← ctrTop.Sim.load
  let ch2 := csim2.handle
  let dtr ← counterTrace ch2 directed
  JIT.destroy ch2
  ok := (← check "counter control: the correct directed trace is accepted" (counterCheck "x" directed dtr).isEmpty) && ok
  let wrap := (List.range dtr.size).find? fun c => c > 0 && dtr[c]! % (1 <<< 32) == 0 && dtr[c-1]! % (1 <<< 32) == w
  let wc := wrap.getD 0
  ok := (← check s!"counter control: the directed trace contains a 32-bit wrap (cycle {wc})" wrap.isSome) && ok
  ok := (← check "counter control: a wrong value (low bit flipped, cycle 3) is rejected"
    (!(counterCheck "x" directed (dtr.modify 3 (· ^^^ 1))).isEmpty)) && ok
  ok := (← check s!"counter control: the upper 96 bits changing on the 32-bit wrap (cycle {wc}) is rejected"
    (!(counterCheck "x" directed (dtr.modify wc (· + (1 <<< 32)))).isEmpty)) && ok
  ok := (← check "counter control: the update one cycle late (trace delayed by 1) is rejected"
    (!(counterCheck "x" directed (#[0] ++ dtr.pop)).isEmpty)) && ok
  ok := (← check "counter control: the update one cycle early (trace advanced by 1) is rejected"
    (!(counterCheck "x" directed (dtr.extract 1 dtr.size ++ #[dtr.back!])).isEmpty)) && ok
  ok := (← check "counter control: a stimulus whose steps are one cycle later than the trace is rejected"
    (!(counterCheck "x" (#[(false, false, 0)] ++ directed.pop) dtr).isEmpty)) && ok
  -- 2. accumulator
  let asim ← accTop.Sim.load
  let ah := asim.handle
  let msgs := #[blocksOf 1 1, blocksOf 2 2, blocksOf 3 3, blocksOf 4 6, blocksOf 5 4, #[0, 1, (1 <<< 128) - 1]]
  for (lat, gap) in [(1, 0), (2, 1), (7, 3)] do
    let errs ← accRun ah s!"lat={lat}" lat hKey msgs gap
    for e in errs.toList.take 6 do IO.println s!"  ✗ {e}"
    ok := (← check s!"gcmTagAccumulatorHW lat={lat}: {msgs.size} messages, fire / mulX / ready / y every cycle" errs.isEmpty) && ok
  IO.println "-- accumulator controls (multiplier latency; unrelated to the counter)"
  let e2 ← accRun ah "x" 2 hKey msgs 0 (ans := 3)
  ok := (← check "accumulator: multiplier answering a cycle later than the expected latency flagged" (!e2.isEmpty)) && ok
  let e3 ← accRun ah "x" 3 hKey msgs 0 (ans := 2)
  ok := (← check "accumulator: multiplier answering a cycle earlier than the expected latency flagged" (!e3.isEmpty)) && ok
  JIT.destroy ah
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a `mulDone` pulse while the accumulator is idle (e.g. the completion of a multiply left running
    by a `start`) must not change Y. -/
def staleDoneMain : IO Unit := do
  IO.println "=== gcmTagAccumulatorHW — stale mulDone while idle ==="
  (← IO.getStdout).flush
  let asim ← accTop.Sim.load
  let h := asim.handle
  JIT.reset h
  let step := fun (st valid dn : Bool) (blk res : Nat) => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (if valid then 1 else 0)
    setWords h 3 4 blk
    JIT.setInput h 2 (if dn then 1 else 0)
    setWords h 7 4 res
    JIT.eval h
    let o ← readAcc h
    JIT.tick h
    pure o
  discard (step true false false 0 0)
  discard (step false false false 0 0)
  let o ← step false false true 0 0xABCDEF   -- mulDone with no multiply in flight
  let o2 ← step false false false 0 0
  IO.println s!"  y after a stray mulDone: {hexN o2.y} (idle before: {hexN o.y}), ready {o2.ready}"
  let good := o2.y == 0 && o2.ready
  IO.println s!"  {if good then "✓" else "✗"} an idle accumulator ignores mulDone"
  JIT.destroy h
  if !good then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.AESGCMHWJITTest
