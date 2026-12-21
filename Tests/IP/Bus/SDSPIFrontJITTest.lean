/-
  JIT co-sim of `IP.Bus.SDSPIFront.sdSpiFront` (SPIHW wrapped, independent CS).

  Closed loop per cycle: a controller (issues `start` `lat` cycles after `done`,
  holds `csAssert` across the whole byte sequence) and an SD card model on the
  pins (SPI mode 0).  The card model drops the frame when CS rises (as a real
  card does) and answers: CMD0 -> FF, R1=0x01; CMD17 -> FF, R1=0x00, FF, token
  0xFE, 512 data bytes, 2 CRC bytes (fixed filler, not a real CRC).

  Checks: CS low for the whole sequence and high only after it; SCLK idle low;
  MOSI at every rising edge = the bytes, MSB first; MISO bytes captured at
  `done`; per-byte gap (last SCLK edge of byte n -> first SCLK edge of byte
  n+1) in system cycles.  Negative control: the same run with CS taken from
  SPIHW's own `cs` (per-byte release) must be flagged, and the card then
  answers nothing.
-/
import IP.Bus.SPIHW
import IP.Bus.SDSPIFront
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Bus.SPIHW
open Sparkle.IP.Bus.SDSPIFront

namespace Sparkle.Tests.IP.Bus.SDSPIFrontJITTest

set_option maxRecDepth 100000

-- ports: in csAssert=0 start=1 bitDiv=2 mosiByte=3 misoBit=4;
--        out sclk=0 mosi=1 cs=2 rxByte=3 done=4 busy=5
def frontTop (csAssert start : Signal defaultDomain Bool)
    (bitDiv : Signal defaultDomain (BitVec 16)) (mosiByte : Signal defaultDomain (BitVec 8))
    (misoBit : Signal defaultDomain Bool) : FrontOut defaultDomain :=
  sdSpiFront csAssert start bitDiv mosiByte misoBit

#sim frontTop

-- Negative control top: plain SPIHW mode 0, `cs` is SPIHW's own.
-- ports: in start=0 bitDiv=1 mosiByte=2 misoBit=3; out sclk=0 mosi=1 cs=2 misoByte=3 done=4
def ownTop (start : Signal defaultDomain Bool)
    (bitDiv : Signal defaultDomain (BitVec 16)) (mosiByte : Signal defaultDomain (BitVec 8))
    (misoBit : Signal defaultDomain Bool) : MasterOut defaultDomain :=
  spiMasterHW start (Signal.pure false) (Signal.pure false) bitDiv mosiByte misoBit

#sim ownTop

structure Cyc where
  sclk : Bool
  mosi : Bool
  cs : Bool
  done : Bool
  rx : Nat
  deriving Inhabited

def hexB (b : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 b)

/-! ## Card model -/

structure Card where
  prevS : Bool := false
  prevCs : Bool := true
  bits : Nat := 0          -- rising edges in current byte
  sh : Nat := 0
  cur : Nat := 0xFF        -- byte being output
  inBytes : Array Nat := #[]
  queue : Array Nat := #[]
  qi : Nat := 0
  aborted : Nat := 0       -- number of frames dropped by a CS rise with bytes pending

def dataByte (i : Nat) : Nat := (i * 7 + 3) % 256

def respFor (cmd : Nat) : Array Nat :=
  if cmd == 0 then #[0xFF, 0x01]
  else if cmd == 17 then
    #[0xFF, 0x00, 0xFF, 0xFE] ++ (Array.range 512).map dataByte ++ #[0x12, 0x34]
  else #[]

def Card.step (c : Card) (sclk mosi cs : Bool) : Card × Bool := Id.run do
  let mut c := c
  if cs then
    if !c.prevCs && (c.inBytes.size > 0 && c.inBytes.size < 6 || c.qi < c.queue.size) then
      c := { c with aborted := c.aborted + 1 }
    c := { c with bits := 0, sh := 0, cur := 0xFF, inBytes := #[], queue := #[], qi := 0 }
  else if sclk && !c.prevS then
    let sh := (c.sh * 2 + (if mosi then 1 else 0)) % 256
    let bits := c.bits + 1
    if bits == 8 then
      let ib := c.inBytes.push sh
      let mut q := c.queue
      let mut qi := c.qi
      if ib.size == 6 && ib[0]! >>> 6 == 1 then
        q := respFor (ib[0]! % 64); qi := 0
      let nxt := if qi < q.size then q[qi]! else 0xFF
      c := { c with bits := 0, sh := 0, cur := nxt, inBytes := ib, queue := q, qi := qi + 1 }
    else
      c := { c with bits := bits, sh := sh }
  let bit := ((c.cur >>> (7 - c.bits)) &&& 1) == 1
  c := { c with prevS := sclk, prevCs := cs }
  (c, bit)

/-! ## Closed-loop run -/

/-- `own` = negative control (CS from SPIHW). `lat` = cycles from `done` to
    the next `start`. Returns the trace and the card. -/
def run (h : JITHandle) (own : Bool) (bd lat : Nat) (tx : Array Nat) : IO (Array Cyc × Card) := do
  JIT.reset h
  JIT.setInput h (if own then 1 else 2) (UInt64.ofNat bd)
  let n := tx.size
  let mut tr : Array Cyc := #[]
  let mut card : Card := {}
  let mut idx := 0
  let mut waiting := false      -- a byte is in flight
  let mut nextStart := 4
  let mut releaseAt : Option Nat := none
  let mut t := 0
  let limit := 40 + n * (16 * (bd + 1) + lat + 12)
  while t < limit do
    let csA := t ≥ 2 && (match releaseAt with | some r => t < r | none => true)
    let doStart := !waiting && idx < n && t ≥ nextStart
    if !own then
      JIT.setInput h 0 (if csA then 1 else 0)
      JIT.setInput h 1 (if doStart then 1 else 0)
      if doStart then JIT.setInput h 3 (UInt64.ofNat tx[idx]!)
    else
      JIT.setInput h 0 (if doStart then 1 else 0)
      if doStart then JIT.setInput h 2 (UInt64.ofNat tx[idx]!)
    JIT.eval h
    let sclk := (← JIT.getOutput h 0) != 0
    let mosi := (← JIT.getOutput h 1) != 0
    let cs := (← JIT.getOutput h 2) != 0
    let rx := (← JIT.getOutput h 3).toNat
    let done := (← JIT.getOutput h 4) != 0
    let (c', bit) := card.step sclk mosi cs
    card := c'
    JIT.setInput h (if own then 3 else 4) (if bit then 1 else 0)
    JIT.eval h
    tr := tr.push { sclk, mosi, cs, done, rx }
    if doStart then waiting := true
    if done && waiting then
      waiting := false; idx := idx + 1; nextStart := t + lat
      if idx == n then releaseAt := some (t + lat + 2)
    JIT.tick h
    t := t + 1
    if t > 0 && idx == n && !waiting && (match releaseAt with | some r => t > r + 6 | none => false) then
      break
  pure (tr, card)

/-! ## Analysis -/

structure Res where
  errs : Array String := #[]
  rises : Array Nat := #[]      -- cycle each rising edge becomes visible
  falls : Array Nat := #[]
  dones : Array Nat := #[]
  rxBytes : Array Nat := #[]
  csLowCycles : Nat := 0
  csLowRuns : Nat := 0

def analyse (tr : Array Cyc) (tx : Array Nat) : Res := Id.run do
  let mut r : Res := {}
  let n := tx.size
  let mut prevS := false
  let mut prevCs := true
  let mut bitsSeen : Array Bool := #[]
  for t in [:tr.size] do
    let c := tr[t]!
    if c.sclk && !prevS then
      r := { r with rises := r.rises.push t }
      bitsSeen := bitsSeen.push c.mosi
      -- MOSI must also be stable in the cycle before the edge
      if t > 0 && tr[t-1]!.mosi != c.mosi then
        r := { r with errs := r.errs.push s!"MOSI changed at rising edge cycle {t}" }
    if !c.sclk && prevS then r := { r with falls := r.falls.push t }
    if c.done then r := { r with dones := r.dones.push t, rxBytes := r.rxBytes.push c.rx }
    if !c.cs then r := { r with csLowCycles := r.csLowCycles + 1 }
    if !c.cs && prevCs then r := { r with csLowRuns := r.csLowRuns + 1 }
    if c.cs && c.sclk then r := { r with errs := r.errs.push s!"SCLK high while CS high (cycle {t})" }
    if c.done && c.sclk then r := { r with errs := r.errs.push s!"SCLK not idle low at done (cycle {t})" }
    prevS := c.sclk; prevCs := c.cs
  -- one CS-low interval, covering every SCLK edge, exactly one release
  if r.csLowRuns != 1 then
    r := { r with errs := r.errs.push s!"CS fell {r.csLowRuns} times, expected 1 (CS released between bytes)" }
  if r.rises.size != 8 * n then
    r := { r with errs := r.errs.push s!"{r.rises.size} rising edges, expected {8 * n}" }
  if r.dones.size != n then
    r := { r with errs := r.errs.push s!"{r.dones.size} done pulses, expected {n}" }
  -- CS low before the first edge and high after the last done
  match r.rises[0]?, r.falls.back? with
  | some t0, some tl =>
    if tr[t0 - 1]!.cs then r := { r with errs := r.errs.push "CS not low before the first SCLK edge" }
    if tr[tl]!.cs then r := { r with errs := r.errs.push "CS high at the last SCLK edge" }
    if !(tr.back!.cs) then r := { r with errs := r.errs.push "CS still low at end of run" }
  | _, _ => r := { r with errs := r.errs.push "no SCLK edges" }
  -- MOSI bits MSB first
  let expBits := tx.foldl (fun acc b => acc ++ (List.range 8).map (fun k => ((b >>> (7 - k)) &&& 1) == 1)) []
  if bitsSeen.toList != expBits then
    r := { r with errs := r.errs.push "MOSI bit stream (sampled at rising edges) differs from the bytes" }
  pure r

/-- gap = fall(last edge of byte k) -> rise(first edge of byte k+1); period = rise to rise. -/
def gaps (r : Res) : Array Nat × Array Nat := Id.run do
  let nb := r.rises.size / 8
  let mut g := #[]
  let mut p := #[]
  for k in [:nb - 1] do
    g := g.push (r.rises[8 * (k + 1)]! - r.falls[8 * k + 7]!)
    p := p.push (r.rises[8 * (k + 1)]! - r.rises[8 * k]!)
  pure (g, p)

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

def cmd0 : Array Nat := #[0x40, 0, 0, 0, 0, 0x95] ++ Array.replicate 8 0xFF
def cmd17 : Array Nat := #[0x51, 0, 0, 0, 0, 0xFF] ++ Array.replicate 518 0xFF

/-! ## Start-acceptance contract (direct pulses, no closed loop) -/

structure PulseRes where
  csFirstLow : Option Nat := none   -- first cycle `cs` output is low
  dones : Nat := 0                  -- bytes finished
  secondBusy : Bool := false        -- busy rose again after the first done
  doneAt : Option Nat := none

/-- csAssert rises at cycle 2; one `start` pulse at cycle 4 (byte 0xA5); a
    second one-cycle `start` pulse (byte 0x3C) either in the cycle `done` is
    seen (`sameCycle`, applied combinationally before the clock edge) or in the
    next cycle. No other pulses. Counts finished bytes and records busy. -/
def pulseRun (h : JITHandle) (bd : Nat) (sameCycle : Bool) : IO PulseRes := do
  JIT.reset h
  JIT.setInput h 2 (UInt64.ofNat bd)
  let mut r : PulseRes := {}
  let mut pendingNext := false
  for t in [0:40 + 3 * 16 * (bd + 1)] do
    JIT.setInput h 0 (if t ≥ 2 then 1 else 0)
    let st1 := t == 4
    JIT.setInput h 1 (if st1 || pendingNext then 1 else 0)
    if st1 then JIT.setInput h 3 0xA5
    if pendingNext then JIT.setInput h 3 0x3C
    pendingNext := false
    JIT.setInput h 4 1
    JIT.eval h
    let cs := (← JIT.getOutput h 2) != 0
    let done := (← JIT.getOutput h 4) != 0
    let busy := (← JIT.getOutput h 5) != 0
    if !cs && r.csFirstLow.isNone then r := { r with csFirstLow := some t }
    if busy && r.doneAt.isSome && t > r.doneAt.get! + 0 then
      r := { r with secondBusy := true }
    if done then
      r := { r with dones := r.dones + 1 }
      if r.doneAt.isNone then
        r := { r with doneAt := some t }
        if sameCycle then
          JIT.setInput h 1 1
          JIT.setInput h 3 0x3C
          JIT.eval h
        else
          pendingNext := true
    JIT.tick h
    JIT.setInput h 1 0
  pure r

def main : IO Unit := do
  IO.println "=== sdSpiFront — JIT co-sim (independent CS, SD SPI mode 0) ==="
  (← IO.getStdout).flush
  let mut ok := true
  let sim ← frontTop.Sim.load
  let h := sim.handle
  let sim2 ← ownTop.Sim.load
  let h2 := sim2.handle

  IO.println "-- multi-byte sequence A5 3C FF 00 81 (bitDiv=1, start 1 cycle after done)"
  let seq : Array Nat := #[0xA5, 0x3C, 0xFF, 0x00, 0x81]
  let (tr, _) ← run h false 1 1 seq
  let r := analyse tr seq
  for e in r.errs do IO.println s!"    {e}"
  ok := (← check "CS low across the whole sequence, one release at the end; SCLK idle low; MOSI = bytes MSB first"
          r.errs.isEmpty) && ok
  ok := (← check s!"rx at done = tx bytes' response (card idle, FF)" (r.rxBytes.all (· == 0xFF))) && ok

  IO.println "-- CMD0 frame (40 00 00 00 00 95) + 0xFF polling"
  let (tr0, c0) ← run h false 1 1 cmd0
  let r0 := analyse tr0 cmd0
  for e in r0.errs do IO.println s!"    {e}"
  ok := (← check "CMD0: CS/SCLK/MOSI bit stream exact" r0.errs.isEmpty) && ok
  ok := (← check s!"CMD0: R1 = 0x01 captured at rx byte 7 (rx = {r0.rxBytes.toList.map hexB})"
          (r0.rxBytes.size == 14 && r0.rxBytes[7]! == 0x01
           && ((List.range r0.rxBytes.size).all (fun i => i == 7 || r0.rxBytes[i]! == 0xFF)))) && ok
  ok := (← check "CMD0: no frame aborted by CS" (c0.aborted == 0)) && ok

  IO.println "-- CMD17 frame (51 00 00 00 00 FF) + 518 x 0xFF"
  let (tr17, c17) ← run h false 1 1 cmd17
  let r17 := analyse tr17 cmd17
  for e in r17.errs do IO.println s!"    {e}"
  ok := (← check "CMD17: CS/SCLK/MOSI bit stream exact (524 bytes)" r17.errs.isEmpty) && ok
  let rx := r17.rxBytes
  let dataOk := rx.size == 524 && (List.range 512).all (fun i => rx[10 + i]! == dataByte i)
  ok := (← check "CMD17: R1=0x00 at byte 7, token 0xFE at byte 9, 512 data bytes, 2 CRC bytes"
          (rx.size == 524 && rx[6]! == 0xFF && rx[7]! == 0x00 && rx[8]! == 0xFF && rx[9]! == 0xFE
           && dataOk && rx[522]! == 0x12 && rx[523]! == 0x34)) && ok
  ok := (← check "CMD17: no frame aborted by CS" (c17.aborted == 0)) && ok

  IO.println "-- per-byte gap (system cycles, last SCLK edge of byte n -> first SCLK edge of byte n+1)"
  IO.println "  | bitDiv | start after done | gap (cycles) | rise-to-rise (cycles/byte) |"
  IO.println "  |---|---|---|---|"
  let mut gapOk := true
  for bd in [0, 1, 3, 7] do
    for lat in [1, 2] do
      let (trg, _) ← run h false bd lat seq
      let rg := analyse trg seq
      let (g, p) := gaps rg
      let gmin := g.foldl min 1000000
      let gmax := g.foldl max 0
      let pmin := p.foldl min 1000000
      let pmax := p.foldl max 0
      IO.println s!"  | {bd} | {lat} | {gmin}{if gmin != gmax then s!"..{gmax}" else ""} | {pmin}{if pmin != pmax then s!"..{pmax}" else ""} |"
      gapOk := gapOk && rg.errs.isEmpty && gmin == gmax && pmin == pmax && g.size == seq.size - 1
  ok := (← check "gap constant at every byte boundary, all runs clean" gapOk) && ok

  IO.println "-- negative control: CS from SPIHW's own cs (per-byte release)"
  let (tro, co) ← run h2 true 1 1 seq
  let ro := analyse tro seq
  ok := (← check s!"multi-byte sequence flagged ({ro.errs.size} errors, CS fell {ro.csLowRuns} times)"
          (!ro.errs.isEmpty && ro.csLowRuns == seq.size)) && ok
  let (tro0, co0) ← run h2 true 1 1 cmd0
  let ro0 := analyse tro0 cmd0
  ok := (← check s!"CMD0 flagged and R1 not delivered (rx = {ro0.rxBytes.toList.map hexB}, card aborted frames: {co0.aborted})"
          (!ro0.errs.isEmpty && !(ro0.rxBytes.size > 7 && ro0.rxBytes[7]! == 0x01))) && ok
  let _ := co
  IO.println "-- start acceptance contract (bitDiv=1, direct pulses)"
  let pS ← pulseRun h 1 true
  let pN ← pulseRun h 1 false
  IO.println s!"    same-cycle pulse: done at {pS.doneAt}, bytes {pS.dones}, busy again {pS.secondBusy}"
  IO.println s!"    next-cycle pulse: done at {pN.doneAt}, bytes {pN.dones}, busy again {pN.secondBusy}"
  ok := (← check "a one-cycle start in the cycle of done is not accepted (1 byte, busy stays low)"
    (pS.dones == 1 && !pS.secondBusy)) && ok
  ok := (← check "a one-cycle start in the cycle after done is accepted (2 bytes, busy rises again)"
    (pN.dones == 2 && pN.secondBusy)) && ok
  ok := (← check s!"cs goes low one cycle after csAssert rises (csAssert at 2, cs low at {pN.csFirstLow})"
    (pN.csFirstLow == some 3)) && ok
  JIT.destroy h
  JIT.destroy h2
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Bus.SDSPIFrontJITTest
