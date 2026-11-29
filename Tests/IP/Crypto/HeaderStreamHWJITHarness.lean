/-
  Cycle-by-cycle driver and checker for the byte-serial header emitters
  (`rlpHeaderHW`, `eip1559EnvelopeHW`): `start` + length in, a `valid`-qualified
  byte stream and a `done` strobe out.

  The expected per-cycle trace (`expectTrace`) is built from a schedule of start
  pulses: a start is accepted only when the core is idle (`acceptedFrom`), a start
  pulse inside the busy window is ignored (this is the documented protocol: a
  header is emitted exactly once per accepted start); each accepted start yields
  the header bytes on `valid` at fixed offsets and one `done` strobe one cycle
  after the last byte.  `streamErrors` compares the observed trace with it on
  every cycle (valid, byte while valid, done), so a spurious or missing byte, a
  wrong byte, an extra / missing / shifted done, and anything outside the
  windows are all reported.  Inputs other than `start` are junk on every cycle
  that does not carry an (accepted or ignored) start, so a core that samples them
  late is caught.
-/
import Sparkle.Core.JIT

namespace Sparkle.Tests.IP.Crypto.HeaderStreamHW

open Sparkle.Core.JIT

structure Shape where
  name : String
  /-- cycle offset (from the start pulse) of header byte j -/
  byteOff : Nat → Nat
  /-- cycle offset of the `done` strobe, as a function of the header length K -/
  doneOff : Nat → Nat
  /-- last cycle offset at which a further start is ignored (busy), given K;
      a start at `busyEnd K + 1` is accepted -/
  busyEnd : Nat → Nat

structure Ev where
  cycle : Nat
  len : Nat
  isList : Bool
  deriving Inhabited

structure Obs where
  valid : Bool
  byte : Nat
  done : Bool
  deriving Inhabited, BEq

/-- The header bytes of a request: the pure reference (`prefixOf len isList`). -/
abbrev Ref := Nat → Bool → Array Nat

/-- Expected trace over `n` cycles plus the accepted starts (index, cycle). -/
def expectTrace (sh : Shape) (ref : Ref) (evs : Array Ev) (n : Nat) :
    Array (Option Nat) × Array Bool × Array Nat := Id.run do
  -- bytes: Option Nat per cycle (some b = valid with byte b)
  let mut bytes : Array (Option Nat) := Array.replicate n none
  let mut dones : Array Bool := Array.replicate n false
  let mut acc : Array Nat := #[]
  let mut freeAt := 0
  for i in [0:evs.size] do
    let e := evs[i]!
    if e.cycle >= freeAt then
      let hdr := ref e.len e.isList
      let k := hdr.size
      for j in [0:k] do
        let c := e.cycle + sh.byteOff j
        if c < n then bytes := bytes.set! c (some hdr[j]!)
      let dc := e.cycle + sh.doneOff k
      if dc < n then dones := dones.set! dc true
      freeAt := e.cycle + sh.busyEnd k + 1
      acc := acc.push i
  return (bytes, dones, acc)

def hexN (b : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 b)

def streamErrors (sh : Shape) (ref : Ref) (evs : Array Ev) (tr : Array Obs) : Array String := Id.run do
  let (bytes, dones, _) := expectTrace sh ref evs tr.size
  let mut errs : Array String := #[]
  for c in [0:tr.size] do
    let o := tr[c]!
    let msg :=
      match bytes[c]! with
      | some b =>
        if !o.valid then some s!"valid low, expected byte {hexN b}"
        else if o.byte != b then some s!"byte {hexN o.byte}, expected {hexN b}"
        else none
      | none => if o.valid then some s!"unexpected valid byte {hexN o.byte}" else none
    match msg with
    | some m => errs := errs.push s!"{sh.name} cycle {c}: {m}"
    | none => pure ()
    if o.done != dones[c]! then
      errs := errs.push s!"{sh.name} cycle {c}: done = {o.done}, expected {dones[c]!}"
  return errs

structure Dut where
  handle : JITHandle
  /-- apply start level, length, isList -/
  set : Bool → Nat → Bool → IO Unit
  read : IO Obs

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- Drive `n` cycles; at the cycle of each event the start is pulsed (the length /
    isList are the event's), on every other cycle start is low and length /
    isList are junk (0..2047, random). -/
def run (d : Dut) (evs : Array Ev) (n : Nat) : IO (Array Obs) := do
  JIT.reset d.handle
  let mut tr : Array Obs := #[]
  let mut seed := 12345
  for c in [0:n] do
    seed := lcg seed
    match evs.find? (·.cycle == c) with
    | some e => d.set true e.len e.isList
    | none => d.set false ((seed >>> 8) % 2048) ((seed >>> 30) % 2 == 1)
    JIT.eval d.handle
    tr := tr.push (← d.read)
    JIT.tick d.handle
  pure tr

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

/-- Run a schedule and compare it with the model; prints a summary. -/
def runCase (d : Dut) (sh : Shape) (ref : Ref) (label : String) (evs : Array Ev) (n : Nat) : IO Bool := do
  let tr ← run d evs n
  let errs := streamErrors sh ref evs tr
  let (_, _, acc) := expectTrace sh ref evs n
  IO.println s!"  · {sh.name} {label}: {evs.size} starts ({acc.size} accepted), {n} cycles"
  if errs.isEmpty then IO.println s!"  ✓ {sh.name} {label}: every cycle matches"
  else for e in errs.toList.take 6 do IO.println s!"  ✗ {sh.name} {label}: {e}"
  pure errs.isEmpty

/-- Live controls: a wrong reference and a shifted done must be flagged on a real run. -/
def liveControls (d : Dut) (sh : Shape) (ref : Ref) (evs : Array Ev) (n : Nat) : IO Bool := do
  let tr ← run d evs n
  let mut ok ← check s!"{sh.name}: the unmodified run passes" (streamErrors sh ref evs tr).isEmpty
  let wrongRef : Ref := fun l b => ref (l + 1) b
  ok := (← check s!"{sh.name}: reference for another length flagged"
    (!(streamErrors sh wrongRef evs tr).isEmpty)) && ok
  let listRef : Ref := fun l b => ref l (!b)
  ok := (← check s!"{sh.name}: reference for the other kind flagged"
    (evs.all (fun e => ref e.len e.isList == ref e.len !e.isList) || !(streamErrors sh listRef evs tr).isEmpty)) && ok
  let late := { sh with doneOff := fun k => sh.doneOff k + 1 }
  ok := (← check s!"{sh.name}: done expected a cycle late flagged"
    (!(streamErrors late ref evs tr).isEmpty)) && ok
  let early := { sh with byteOff := fun j => sh.byteOff j + 1, doneOff := fun k => sh.doneOff k + 1 }
  ok := (← check s!"{sh.name}: byte stream expected a cycle late flagged"
    (!(streamErrors early ref evs tr).isEmpty)) && ok
  pure ok

/-- Ideal trace built from the model itself. -/
def idealTrace (sh : Shape) (ref : Ref) (evs : Array Ev) (n : Nat) : Array Obs :=
  let (bytes, dones, _) := expectTrace sh ref evs n
  (List.range n).toArray.map fun c =>
    { valid := (bytes[c]!).isSome, byte := (bytes[c]!).getD 0, done := dones[c]! }

/-- Synthetic controls (no JIT): the ideal trace is accepted, each single defect is rejected. -/
def syntheticControls (sh : Shape) (ref : Ref) (evs : Array Ev) (n : Nat) : IO Bool := do
  let good := idealTrace sh ref evs n
  let e0 := evs[0]!
  let c0 := e0.cycle + sh.byteOff 0
  let d0 := e0.cycle + sh.doneOff (ref e0.len e0.isList).size
  let errs := fun t => streamErrors sh ref evs t
  let mut ok ← check s!"synthetic {sh.name}: ideal trace accepted" (errs good).isEmpty
  ok := (← check "synthetic: wrong byte rejected"
    (!(errs (good.modify c0 fun o => { o with byte := o.byte ^^^ 1 })).isEmpty)) && ok
  ok := (← check "synthetic: dropped valid rejected"
    (!(errs (good.modify c0 fun o => { o with valid := false })).isEmpty)) && ok
  ok := (← check "synthetic: spurious valid byte rejected"
    (!(errs (good.modify (n - 1) fun o => { o with valid := true })).isEmpty)) && ok
  ok := (← check "synthetic: missing done rejected"
    (!(errs (good.modify d0 fun o => { o with done := false })).isEmpty)) && ok
  ok := (← check "synthetic: extra done rejected"
    (!(errs (good.modify (n - 1) fun o => { o with done := true })).isEmpty)) && ok
  ok := (← check "synthetic: done a cycle late rejected"
    (!(errs ((good.modify d0 fun o => { o with done := false }).modify (d0 + 1) fun o => { o with done := true })).isEmpty)) && ok
  pure ok

/-- Back-to-back schedule: request i+1 starts `gaps[i % gaps.size]` cycles after the
    core becomes free again (0 = the first cycle the start is accepted). -/
def sched (sh : Shape) (ref : Ref) (items : Array (Nat × Bool)) (gaps : Array Nat) (first : Nat := 4) :
    Array Ev := Id.run do
  let mut evs : Array Ev := #[]
  let mut c := first
  for i in [0:items.size] do
    let (l, b) := items[i]!
    evs := evs.push { cycle := c, len := l, isList := b }
    c := c + sh.busyEnd (ref l b).size + 1 + gaps[i % gaps.size]!
  pure evs

end Sparkle.Tests.IP.Crypto.HeaderStreamHW
