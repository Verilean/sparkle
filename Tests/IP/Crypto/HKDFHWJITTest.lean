/-
  Cycle-accurate JIT co-sim of the HKDF-Expand counter FSM `HKDFHW.hkdfExpandHW`, with the
  HMAC-SHA-256 round played by the testbench from the pure `HKDF.hmacSha256`: when
  `hmacTrig` pulses at cycle c the testbench captures (counter, tPrev) and presents
  `blockDone` for one cycle at c + lat with `blockIn` = T(counter) =
  HMAC(PRK, T(counter-1) ‖ info ‖ counter) (T(0) empty), garbage on `blockIn` and a spurious
  `blockDone` pulse pattern otherwise (see "junk").

  Ports after `#sim` (256-bit values are 8 consecutive 32-bit words, low word first):
  inputs start = 0, nBlocks = 1, blockIn = 2..9, blockDone = 10; outputs counter = 0,
  tPrev = 1..8, hmacTrig = 9, done = 10.

  Protocol promised by the module doc and checked on every cycle: after a start at cycle s
  with N rounds (lat = L): `hmacTrig` is high for exactly one cycle per round, at
  s + 1 + k (L + 1) for round k = 0..N-1, with counter = k + 1 and tPrev = T(k) (0 for k = 0)
  on that cycle; `done` is STICKY: low from the start until it rises at s + N (L + 1) + 1 (the
  cycle after the last T is latched), then high until the next start (cleared on the cycle
  after it), tPrev = T(N) and counter = N from then on; no `hmacTrig` outside the rounds.
  `nBlocks` is latched at start (garbage afterwards); `blockDone` / `blockIn` are ignored
  while idle, while triggering and after done (the testbench pulses `blockDone` with garbage
  data on random such cycles, never on the cycle of an expected ack).  N = 1, 2, 3, 7, 32,
  255, lat 1 / 2 / 5, back to back and with gaps; a start in the middle of a derivation (the
  documented reset) restarts cleanly: the result equals a fresh request begun at that
  cycle.  NOT checked: nBlocks = 0 (RFC 5869 N >= 1; the FSM compares `cnt == n` after the
  first round, so 0 would run 256 rounds).
-/
import IP.Crypto.Codec.HKDF
import IP.Crypto.HKDFHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.HKDFHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.HKDFHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def hkdfTop (start : Signal defaultDomain Bool) (n : Signal defaultDomain (BitVec 8))
    (bin : Signal defaultDomain (BitVec 256)) (bd : Signal defaultDomain Bool) :
    HkdfExpandOut defaultDomain :=
  hkdfExpandHW start n bin bd

#sim hkdfTop

structure Obs where
  counter : Nat
  tPrev : Nat
  trig : Bool
  done : Bool
  deriving Inhabited

def readObs (h : JITHandle) : IO Obs := do
  pure { counter := (← JIT.getOutput h 0).toNat, tPrev := ← getWords h 1 8,
         trig := (← JIT.getOutput h 9) != 0, done := (← JIT.getOutput h 10) != 0 }

def natBytes (v : Nat) : Array UInt8 := (List.range 32).toArray.map fun i => UInt8.ofNat ((v >>> ((31 - i) * 8)) &&& 0xFF)
def bytesNat (bs : Array UInt8) : Nat := bs.foldl (fun a b => (a <<< 8) ||| b.toNat) 0

def prk : Array UInt8 := (List.range 32).toArray.map fun i => UInt8.ofNat (0xA0 + i)
def info : Array UInt8 := "ctx".toUTF8.toList.toArray

/-- T(1..N): T(i) = HMAC(PRK, T(i-1) ‖ info ‖ i), as bytes-to-nat (index 0 = T(0) = 0). -/
def tChain (n : Nat) : Array Nat := Id.run do
  let mut ts : Array Nat := #[0]
  let mut prev : Array UInt8 := #[]
  for i in [1:n + 1] do
    let t := Sparkle.IP.Crypto.HKDF.hmacSha256 prk (prev ++ info ++ #[UInt8.ofNat i])
    ts := ts.push (bytesNat t)
    prev := t
  return ts

/-- T for the round the testbench sees: from (counter, tPrev) as the HW presents them. -/
def hmacRound (counter tPrev : Nat) : Nat :=
  let prev := if counter == 1 then #[] else natBytes tPrev
  bytesNat (Sparkle.IP.Crypto.HKDF.hmacSha256 prk (prev ++ info ++ #[UInt8.ofNat counter]))

structure Ev where
  cycle : Nat
  n : Nat
  deriving Inhabited

/-- Drive: starts at the listed cycles (each with its N), run `total` cycles; the testbench
    HMAC answers each trig after `lat`; junk blockDone pulses on idle/trig/done cycles. -/
def run (h : JITHandle) (lat : Nat) (evs : Array Ev) (total : Nat) : IO (Array Obs) := do
  JIT.reset h
  let mut tr : Array Obs := #[]
  let mut due : Option (Nat × Nat) := none
  let mut seed := 77
  for c in [0:total] do
    seed := lcg seed
    let ev := evs.find? (·.cycle == c)
    JIT.setInput h 0 (if ev.isSome then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat (match ev with | some e => e.n | none => (seed >>> 9) % 256))
    -- engine
    match due with
    | some (dc, t) =>
      if dc == c then
        JIT.setInput h 10 1
        setWords h 2 8 t
        due := none
      else
        JIT.setInput h 10 0
        setWords h 2 8 (garbage seed 1 256)
    | none =>
      -- spurious blockDone with garbage while no round is pending (ignored by contract)
      JIT.setInput h 10 (if (seed >>> 17) % 4 == 0 then 1 else 0)
      setWords h 2 8 (garbage seed 2 256)
    JIT.eval h
    let o ← readObs h
    if ev.isSome then due := none
    if o.trig then due := some (c + lat, hmacRound o.counter o.tPrev)
    tr := tr.push o
    JIT.tick h
  pure tr

/-- Expected-trace check for starts `evs` (each later start must be after the previous done,
    or be a documented reset: the previous derivation is then abandoned). -/
def errorsFor (name : String) (lat : Nat) (evs : Array Ev) (tr : Array Obs) : Array String := Id.run do
  let mut errs : Array String := #[]
  let ts := tChain 255
  -- expected per-cycle: trig, done, counter@trig, tPrev@trig
  let n := tr.size
  let mut expTrig : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut expDone : Array Bool := Array.replicate n false
  let mut expEnd : Array (Option (Nat × Nat)) := Array.replicate n none  -- (counter, tPrev) once done
  for i in [0:evs.size] do
    let s := evs[i]!.cycle
    let nb := evs[i]!.n
    -- the old derivation's registered outputs are still visible on the cycle of the next start
    let hi := min n (if i + 1 < evs.size then evs[i+1]!.cycle + 1 else n)
    for k in [0:nb] do
      let c := s + 1 + k * (lat + 1)
      if c < hi then expTrig := expTrig.set! c (some (k + 1, ts[k]!))
    let d := s + nb * (lat + 1) + 1
    for c in [d:hi] do
      expDone := expDone.set! c true
      expEnd := expEnd.set! c (some (nb, ts[nb]!))
  for c in [0:n] do
    let o := tr[c]!
    if o.trig != (expTrig[c]!).isSome then
      errs := errs.push s!"{name} cycle {c}: hmacTrig = {o.trig}, expected {(expTrig[c]!).isSome}"
    if let some (cnt, t) := expTrig[c]! then
      if o.counter != cnt || o.tPrev != t then
        errs := errs.push s!"{name} cycle {c}: counter {o.counter} / tPrev {hexN (o.tPrev % 65536)}.. at a trig, expected {cnt} / {hexN (t % 65536)}.."
    if o.done != expDone[c]! then
      errs := errs.push s!"{name} cycle {c}: done = {o.done}, expected {expDone[c]!}"
    if let some (cnt, t) := expEnd[c]! then
      if o.counter != cnt || o.tPrev != t then
        errs := errs.push s!"{name} cycle {c}: after done counter {o.counter} / tPrev {hexN (o.tPrev % 65536)}.., expected {cnt} / {hexN (t % 65536)}.."
  return errs

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

def main : IO Unit := do
  IO.println "=== hkdfExpandHW — cycle-accurate JIT co-sim (HMAC round modelled) ==="
  (← IO.getStdout).flush
  let sim ← hkdfTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for lat in [1, 2, 5] do
    -- back to back: each start on the cycle after the previous done+1 (done cycle itself is allowed)
    let ns := #[1, 2, 3, 7, 32, 255, 1]
    let mut evs : Array Ev := #[]
    let mut c := 4
    for k in [0:ns.size] do
      evs := evs.push { cycle := c, n := ns[k]! }
      c := c + ns[k]! * (lat + 1) + 1 + [0, 3, 1, 6][k % 4]!
    let total := c + 12
    let tr ← run h lat evs total
    let errs := errorsFor s!"lat={lat}" lat evs tr
    for e in errs.toList.take 6 do IO.println s!"  ✗ {e}"
    IO.println s!"  {if errs.isEmpty then "✓" else "✗"} lat={lat}: {evs.size} derivations (N = {ns.toList}), {total} cycles, rounds / done / counter / tPrev every cycle"
    ok := errs.isEmpty && ok
  -- start in the middle of a derivation (the documented reset) behaves as a fresh start
  for lat in [1, 3] do
    let evs : Array Ev := #[{ cycle := 4, n := 5 }, { cycle := 4 + 2 * (lat + 1) + 1, n := 3 }, { cycle := 4 + 2 * (lat + 1) + 1 + 3 * (lat + 1) + 4, n := 2 }]
    let tr ← run h lat evs (evs.back!.cycle + 3 * (lat + 1) + 10)
    -- the aborted round-3 answer is dropped by the testbench engine (it restarts on a new trig)
    let errs := errorsFor s!"lat={lat} restart" lat evs tr
    for e in errs.toList.take 6 do IO.println s!"  ✗ {e}"
    IO.println s!"  {if errs.isEmpty then "✓" else "✗"} lat={lat}: start mid-derivation (reset) then fresh derivations match the model"
    ok := errs.isEmpty && ok
  IO.println "-- negative controls on the live design"
  let evs : Array Ev := #[{ cycle := 4, n := 3 }, { cycle := 30, n := 2 }]
  let tr ← run h 2 evs 60
  ok := (← check "unmodified run passes" (errorsFor "x" 2 evs tr).isEmpty) && ok
  ok := (← check "other N in the model flagged" (!(errorsFor "x" 2 #[{ cycle := 4, n := 4 }, { cycle := 30, n := 2 }] tr).isEmpty)) && ok
  ok := (← check "wrong latency in the model flagged" (!(errorsFor "x" 3 evs tr).isEmpty)) && ok
  ok := (← check "a flipped tPrev bit flagged"
    (!(errorsFor "x" 2 evs (tr.modify 16 fun o => { o with tPrev := o.tPrev ^^^ 1 })).isEmpty)) && ok
  ok := (← check "a dropped done flagged"
    (!(errorsFor "x" 2 evs (tr.modify 20 fun o => { o with done := false })).isEmpty)) && ok
  ok := (← check "a spurious trig flagged"
    (!(errorsFor "x" 2 evs (tr.modify 40 fun o => { o with trig := true })).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.HKDFHWJITTest
