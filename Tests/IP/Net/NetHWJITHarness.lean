/-
  Shared pieces of the cycle-accurate JIT co-sim tests of the network
  parsers / builders (ARP, Ethernet, ICMP, IPv4, TCP, HTTP).

  * `runJit`   drives a `#sim`-generated JIT handle with one input row per
                cycle (input index = position in the top's parameter list),
                samples every output after `eval`, before `tick`.
  * `Model`    is a documented cycle model (`step state ins = (outs, state')`)
                written next to each test; `runModel` produces the expected
                row per cycle, `diffRows` compares row by row.
  * `parserPacketErrors` is the handshake checker for the byte-stream
                parsers: one `done` pulse per packet exactly one cycle after
                its last byte, fields equal to the pure parse of the packet at
                `done`, fields unchanged until the next packet, no `done` in
                between (reuses the crypto `doneErrors` for the once-per-request
                part).
  * `burstErrors` is the handshake checker for the byte emitters: `valid`
                high for exactly the burst's bytes, `last` on the final byte,
                the byte stream equal to the pure packet.
-/
import Sparkle.Core.JIT
import Tests.IP.Crypto.DoneHWJITHarness

namespace Sparkle.Tests.IP.Net.NetHW

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW

abbrev Row := Array Nat

/-- One cycle: apply inputs, `eval`, read `nOut` outputs, `tick`. -/
def stepJit (h : JITHandle) (nOut : Nat) (ins : Row) : IO Row := do
  for i in [0:ins.size] do JIT.setInput h i.toUInt32 (UInt64.ofNat ins[i]!)
  JIT.eval h
  let mut o : Row := #[]
  for j in [0:nOut] do o := o.push (← JIT.getOutput h j.toUInt32).toNat
  JIT.tick h
  pure o

def runJit (h : JITHandle) (nOut : Nat) (ins : Array Row) : IO (Array Row) := do
  JIT.reset h
  let mut tr : Array Row := #[]
  for r in ins do tr := tr.push (← stepJit h nOut r)
  pure tr

structure Model where
  init : Array Nat
  /-- state, inputs ↦ (outputs this cycle, next state) -/
  step : Array Nat → Row → Row × Array Nat

def runModel (m : Model) (ins : Array Row) : Array Row := Id.run do
  let mut st := m.init
  let mut tr : Array Row := #[]
  for r in ins do
    let (o, s') := m.step st r
    tr := tr.push o
    st := s'
  return tr

/-- First mismatches between expected and observed rows; `norm` is applied to
    both first (e.g. blank a don't-care byte while `valid` is low). -/
def diffRows (names : Array String) (exp got : Array Row) (norm : Row → Row := id) : Array String := Id.run do
  let mut out : Array String := #[]
  if exp.size != got.size then out := out.push s!"length {got.size} ≠ {exp.size}"
  for c in [0:min exp.size got.size] do
    let e := norm exp[c]!
    let g := norm got[c]!
    if e != g && out.size < 5 then
      let mut bad : List String := []
      for j in [0:e.size] do
        if e[j]! != g[j]! then bad := bad ++ [s!"{names[j]!}: got 0x{String.ofList (Nat.toDigits 16 g[j]!)}, expected 0x{String.ofList (Nat.toDigits 16 e[j]!)}"]
      out := out.push s!"cycle {c}: {bad}"
  return out

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- Pseudo-random Nat below `m` from the seed (high bits). -/
def rnd (seed m : Nat) : Nat := (seed / 65536) % m

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

/-! ## Stimulus builders

  A stimulus is an array of input rows plus the list of byte beats it carries,
  so the checkers know which cycle each byte was presented. -/

structure Beat where
  cycle : Nat
  byte : Nat

/-- Build a byte-stream stimulus.  `mk byte valid sop` makes one input row,
    `idle` is the row for a no-beat cycle (`seed` lets the caller put junk on
    the data lines while `valid` is low). -/
structure Stream where
  rows : Array Row := #[]
  /-- per packet: (sop cycle, last byte cycle, bytes) -/
  pkts : Array (Nat × Nat × List Nat) := #[]
  seed : Nat := 4242

def Stream.idle (s : Stream) (mk : Nat → Bool → Bool → Row) (n : Nat) : Stream := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := { s with seed := lcg s.seed }
    s := { s with rows := s.rows.push (mk (rnd s.seed 256) false false) }
  return s

/-- One packet, bytes presented with `gap` junk cycles (valid low) between
    beats; `sop` high on the first beat. -/
def Stream.packet (s : Stream) (mk : Nat → Bool → Bool → Row) (bytes : List Nat) (gap : Nat) : Stream := Id.run do
  let mut s := s
  let sop := s.rows.size
  let mut last := sop
  let mut first := true
  for b in bytes do
    if !first then s := s.idle mk gap
    last := s.rows.size
    s := { s with rows := s.rows.push (mk b true first) }
    first := false
  return { s with pkts := s.pkts.push (sop, last, bytes) }

/-! ## Handshake checkers -/

/-- Every expected event cycle must lie inside the observed trace: an event the
    trace is too short to show would otherwise be skipped silently. -/
def eventsInRange (name : String) (n : Nat) (events : List (String × Nat)) : Array String :=
  (events.filter fun (_, c) => c >= n).toArray.map fun (what, c) =>
    s!"{name}: expected {what} at cycle {c} is outside the observed trace ({n} cycles)"

/-- The parser checker WITHOUT the range pre-check (`parserPacketErrors` below adds it).
    Kept separate only so that `rangeControls` can show a trace that this part alone
    accepts and the full checker rejects. -/
def parserPacketErrorsNoRange (name : String) (tr : Array Row) (pkts : Array (Nat × Nat × List Nat))
    (doneCol : Nat) (fieldCols : Array Nat) (fields : List Nat → Array Nat) : Array String := Id.run do
  let obs : Array Obs := tr.map fun r => { done := r[doneCol]! != 0, outs := fieldCols.map (r[·]!) }
  let spec : Spec := { name, minLat := 1, maxLat := tr.size, maxWidth := 1, stable := true }
  let starts := pkts.map (·.1)
  let exps := pkts.map fun p => some (fields p.2.2)
  let mut errs := doneErrors spec obs starts exps
  -- done exactly one cycle after the last byte of its packet
  for p in pkts do
    let c := p.2.1 + 1
    if c < tr.size && tr[c]![doneCol]! == 0 then
      errs := errs.push s!"{name}: no done one cycle after the last byte (cycle {p.2.1}, expected done at {c})"
  return errs

/-- Parser checker.  `doneCol` / `fieldCols` are output columns; `fields p` is
    the field vector the pure parse of packet `p` must give.  Every expected event
    must lie inside the trace (`eventsInRange`). -/
def parserPacketErrors (name : String) (tr : Array Row) (pkts : Array (Nat × Nat × List Nat))
    (doneCol : Nat) (fieldCols : Array Nat) (fields : List Nat → Array Nat) : Array String :=
  let oob := eventsInRange name tr.size (pkts.toList.flatMap fun p =>
    [("the first byte", p.1), ("the last byte", p.2.1), ("done (one cycle after the last byte)", p.2.1 + 1)])
  if !oob.isEmpty then oob.extract 0 6
  else parserPacketErrorsNoRange name tr pkts doneCol fieldCols fields

/-- Burst checker.  Column `validCol`, `byteCol`, optional `lastCol` / `startCol`;
    `bursts[i] = (trigger cycle, expected bytes)`; the burst's bytes appear on
    cycles trigger+1 .. trigger+n, `last` on trigger+n, `start` on trigger. -/
def burstErrors (name : String) (tr : Array Row) (validCol byteCol : Nat) (lastCol startCol : Option Nat)
    (bursts : Array (Nat × List Nat)) : Array String := Id.run do
  let n := tr.size
  let oob := eventsInRange name n (bursts.toList.flatMap fun (t, bs) =>
    ("start", t) :: (if bs.isEmpty then [] else [("the last byte of the burst", t + bs.length)]))
  if !oob.isEmpty then return oob.extract 0 6
  let mut errs : Array String := #[]
  let mut expValid : Array Bool := Array.replicate n false
  let mut expLast : Array Bool := Array.replicate n false
  let mut expStart : Array Bool := Array.replicate n false
  for (t, bs) in bursts do
    expStart := expStart.set! t true
    for k in [0:bs.length] do
      let c := t + 1 + k
      if c < n then
        expValid := expValid.set! c true
        if k + 1 == bs.length then expLast := expLast.set! c true
        if tr[c]![byteCol]! != bs[k]! && errs.size < 6 then
          errs := errs.push s!"{name}: byte {k} of the burst at {t}: got {hex tr[c]![byteCol]!}, expected {hex bs[k]!}"
  for c in [0:n] do
    if (tr[c]![validCol]! != 0) != expValid[c]! && errs.size < 6 then
      errs := errs.push s!"{name}: valid = {tr[c]![validCol]!} at cycle {c}, expected {if expValid[c]! then 1 else 0}"
    match lastCol with
    | some lc => if (tr[c]![lc]! != 0) != expLast[c]! && errs.size < 6 then
        errs := errs.push s!"{name}: last = {tr[c]![lc]!} at cycle {c}, expected {if expLast[c]! then 1 else 0}"
    | none => pure ()
    match startCol with
    | some sc => if (tr[c]![sc]! != 0) != expStart[c]! && errs.size < 6 then
        errs := errs.push s!"{name}: start = {tr[c]![sc]!} at cycle {c}, expected {if expStart[c]! then 1 else 0}"
    | none => pure ()
  return errs

/-- Controls of the range check of `parserPacketErrors` / `burstErrors` on synthetic
    traces: a normal trace is accepted; an empty trace, a cut in the middle and a cut
    just before the last expected cycle are rejected. -/
def rangeControls : IO Bool := do
  let mut ok := true
  -- parser: column 0 = done, column 1 = field; packet cycles 0..3, done expected at 4
  let pkts : Array (Nat × Nat × List Nat) := #[(0, 3, [1, 2, 3, 4])]
  let ptr (n : Nat) (early := false) : Array Row := (Array.range n).map fun c => #[if c == (if early then 1 else 4) then 1 else 0, if c >= 4 then 7 else 0]
  let pe (n : Nat) (early := false) := parserPacketErrors "ctl" (ptr n early) pkts 0 #[1] (fun _ => #[7])
  ok := (← check "range control: parser checker accepts a normal trace (8 cycles)" (pe 8).isEmpty) && ok
  ok := (← check "range control: parser checker rejects an empty trace" (!(pe 0).isEmpty)) && ok
  ok := (← check "range control: parser checker rejects a cut in the middle (2 cycles)" (!(pe 2).isEmpty)) && ok
  ok := (← check "range control: parser checker rejects a 3-cycle trace with an early done (done at 1, packet 0..3)" (!(pe 3 true).isEmpty)) && ok
  ok := (← check "range control: parser checker rejects a cut just before the expected done (4 cycles)" (!(pe 4).isEmpty)) && ok
  -- A trace that only the range check rejects: done at 1 with the right field 7, stable
  -- afterwards, cut before the expected done at 4.  Without the range check the done
  -- check at 4 is skipped and no error is reported; with it the trace is rejected.
  -- If the range check is removed, the second check below fails.
  let cutGood : Array Row := #[#[0, 0], #[1, 7], #[0, 7]]
  ok := (← check "range control: without the range check, the cut trace with a correct early done is accepted (the hole)"
    (parserPacketErrorsNoRange "ctl" cutGood pkts 0 #[1] (fun _ => #[7])).isEmpty) && ok
  ok := (← check "range control: the parser checker rejects that cut trace (expected done at 4 is outside 3 cycles)"
    (!(parserPacketErrors "ctl" cutGood pkts 0 #[1] (fun _ => #[7])).isEmpty)) && ok
  -- burst: column 0 = valid, column 1 = byte; trigger at 3, bytes 1, 2 on cycles 4, 5
  let btr (n : Nat) : Array Row := (Array.range n).map fun c => #[if c == 4 || c == 5 then 1 else 0, if c == 4 then 1 else if c == 5 then 2 else 0]
  let be (n : Nat) := burstErrors "ctl" (btr n) 0 1 none none #[(3, [1, 2])]
  ok := (← check "range control: burst checker accepts a normal trace (8 cycles)" (be 8).isEmpty) && ok
  ok := (← check "range control: burst checker rejects an empty trace" (!(be 0).isEmpty)) && ok
  ok := (← check "range control: burst checker rejects a cut in the middle (4 cycles)" (!(be 4).isEmpty)) && ok
  ok := (← check "range control: burst checker rejects a cut just before the last byte (5 cycles, last byte on 5)" (!(be 5).isEmpty)) && ok
  pure ok

/-- Big-endian concatenation of `n` bytes of value `v`. -/
def beBytes (n v : Nat) : List Nat := (List.range n).map fun k => (v >>> (8 * (n - 1 - k))) % 256

/-- Big-endian value of a byte list. -/
def beVal (bs : List Nat) : Nat := bs.foldl (fun a b => a * 256 + b) 0

def report (tag : String) (errs : Array String) : IO Bool := do
  if errs.isEmpty then IO.println s!"  ✓ {tag}"
  else for e in errs.toList.take 6 do IO.println s!"  ✗ {tag}: {e}"
  pure errs.isEmpty

def normBurst (validCol byteCol : Nat) (r : Row) : Row :=
  if r[validCol]! == 0 then r.set! byteCol 0 else r

/-- Random cycle stimulus of byte-stream parsers: packets with aborts, gaps,
    valid without sop and sop while busy. -/
def randRows (mk : Nat → Bool → Bool → Row) (gen : Nat → List Nat) (cycles seed0 : Nat) : Array Row := Id.run do
  let mut rows : Array Row := #[]
  let mut seed := seed0
  let mut cur : List Nat := []
  let mut first := true
  while rows.size < cycles do
    seed := lcg seed
    let r := rnd seed 100
    if !cur.isEmpty then
      if r < 80 then
        rows := rows.push (mk cur.head! true first); cur := cur.tail; first := false
      else if r < 90 then rows := rows.push (mk (rnd (lcg seed) 256) false false)
      else cur := []
    else
      if r < 30 then
        seed := lcg seed
        cur := gen seed; first := true
      else if r < 40 then rows := rows.push (mk (rnd (lcg seed) 256) true false)
      else rows := rows.push (mk (rnd (lcg seed) 256) false false)
  return rows

def randCase (name : String) (h : JITHandle) (nOut : Nat) (m : Model) (names : Array String) (norm : Row → Row)
    (events : Array (String × Nat)) (rows : Array Row) : IO Bool := do
  let tr ← runJit h nOut rows
  let cnt := events.map fun (n, c) => s!"{n}={(tr.filter (·[c]! != 0)).size}"
  report s!"{name}: {rows.size} random cycles ({", ".intercalate cnt.toList} cycles), every output = model"
    (diffRows names (runModel m rows) tr norm)

end Sparkle.Tests.IP.Net.NetHW
