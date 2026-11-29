/-
  JIT co-sim of the generated hardware of the four small "framing" bus blocks
  (LIN, MIL-STD-1553, S.BUS, CRSF), checked cycle by cycle on the compiled
  circuits.  The existing `*HWTest`s feed one short vector through the Signal
  interpreter and look at a few samples.  None of these four IPs has a frame
  controller: each file holds small datapath blocks whose "frame done / error"
  indications are derived values, so those are what is checked.

  * `checksumHW` (LIN; start, byteIn, valid → acc, chk).  Reference: the
    documented per-cycle model (start beats valid, valid folds one byte with
    end-around carry, otherwise hold) and, per frame, `LIN.computeChecksum` /
    `LIN.frameChecksum` (classic and enhanced).  Frame error indication: after a
    received frame's checksum byte has been folded in, `acc = 0xFF` iff the
    checksum is right (a flipped data bit, a wrong checksum byte, a wrong PID
    all leave `acc ≠ 0xFF`).  `pidParityHW` (combinational): all 64 IDs vs
    `LIN.pidParity`, and over all 256 PID bytes "parity bits equal the wire's"
    iff `LIN.decodePid` accepts.
  * `crc8HW` (CRSF; start, byteIn, valid → crc).  Reference: `CRSF.crc8Step`
    per cycle (random start / valid / bytes) and per frame `CRSF.frameCrc`;
    error indication: the register after type + payload + CRC byte is 0 for
    every frame `CRSF.buildFrame` makes (for 3 real frame kinds and random
    payloads), non-zero after each tried corruption (bit 0 and bit 7 flipped
    in every byte position of the frame).
  * `frameAccumulatorHW` (S.BUS; start, byteIn, valid → idx, headerOk,
    footerOk, ch0).  Reference: documented per-cycle model (including the
    5-bit index wrap) and, per frame, `SBUS.buildFrame` / `unpackChannels`:
    `footerOk` is high in exactly one cycle (the one that presents byte 24)
    for every good frame - also with idle gaps and junk on `byteIn` while
    `valid` is low - and never for a bad header, a bad footer, a short frame
    cut off by the next `start`, or while `valid` is low; `ch0` equals
    `unpackChannels[0]` once bytes 1 and 2 are in; `headerOk` rises the cycle
    after byte 0 and stays until the next `start`.
  * `oddParityHW` (MIL1553; content → parity): all 65536 contents vs
    `MIL1553.oddParity`; vs the last bit of `MIL1553.encodeWord` only on the
    sampled contents (every 251st, the first 64 and the last ~36).
    `manchesterEncoderHW` (bitIn, enable, start → line): per-cycle model
    (`start` clears the phase and beats `enable`, `enable` toggles it), and
    per word: the 40 half-bit levels for the 20 bits of `encodeWord`
    decode back to the same bits, every bit cell has a mid-bit transition, and
    gaps in `enable` just hold the level.

  Not checked: bit timing of the 1553 / LIN / UART line (no HW), the
  S.BUS flag byte (not exposed), channels 1-15 (not exposed).

  Synthetic controls for every comparison run first (no JIT): the ideal trace
  must be accepted and a flipped sample, a one-cycle delay, a held value and a
  spurious / missing strobe must be rejected.  Live controls: a reference with
  another polynomial / parity / convention must be rejected.
-/
import IP.Bus.LINHW
import IP.Bus.LIN
import IP.Bus.CRSFHW
import IP.Bus.CRSF
import IP.Bus.SBUSHW
import IP.Bus.SBUS
import IP.Bus.MIL1553HW
import IP.Bus.MIL1553
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Bus

namespace Sparkle.Tests.IP.Bus.BusFramingHWJITTest

set_option maxRecDepth 100000

def linChkTop (start : Signal defaultDomain Bool) (byteIn : Signal defaultDomain (BitVec 8))
    (valid : Signal defaultDomain Bool) : LINHW.ChkOut defaultDomain :=
  LINHW.checksumHW start byteIn valid

def linPidTop (idIn : Signal defaultDomain (BitVec 6)) : LINHW.PidOut defaultDomain :=
  LINHW.pidParityHW idIn

def crsfTop (start : Signal defaultDomain Bool) (byteIn : Signal defaultDomain (BitVec 8))
    (valid : Signal defaultDomain Bool) : CRSFHW.CRC8Out defaultDomain :=
  CRSFHW.crc8HW start byteIn valid

def sbusTop (start : Signal defaultDomain Bool) (byteIn : Signal defaultDomain (BitVec 8))
    (valid : Signal defaultDomain Bool) : SBUSHW.FrameOut defaultDomain :=
  SBUSHW.frameAccumulatorHW start byteIn valid

def milParTop (content : Signal defaultDomain (BitVec 16)) : MIL1553HW.ParityOut defaultDomain :=
  MIL1553HW.oddParityHW content

def milManTop (bitIn enable start : Signal defaultDomain Bool) : MIL1553HW.ManOut defaultDomain :=
  MIL1553HW.manchesterEncoderHW bitIn enable start

#sim linChkTop
#sim linPidTop
#sim crsfTop
#sim sbusTop
#sim milParTop
#sim milManTop

def check (name : String) (cond : Bool) : IO Bool := do
  IO.println s!"  {if cond then "✓" else "✗"} {name}"
  pure cond

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
def rnd (x : Nat) : Nat × Nat := let y := lcg x; (y, y / 4294967296)

/-! ## Generic helpers -/

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Drive one input vector per cycle, sample every output after `eval`, then tick. -/
def runVec (h : JITHandle) (nOut : Nat) (ins : Array (Array Nat)) : IO (Array (Array Nat)) := do
  JIT.reset h
  let mut out := #[]
  for v in ins do
    for i in [0:v.size] do
      JIT.setInput h i.toUInt32 (UInt64.ofNat v[i]!)
    JIT.eval h
    let mut row := #[]
    for o in [0:nOut] do
      row := row.push (← JIT.getOutput h o.toUInt32).toNat
    out := out.push row
    JIT.tick h
  pure out

def col (t : Array (Array Nat)) (i : Nat) : Array Nat := t.map (·[i]!)

def traceErrors (what : String) (exp act : Array Nat) : Array String := Id.run do
  let mut errs := #[]
  if exp.size != act.size then errs := errs.push s!"{what}: {act.size} samples, expected {exp.size}"
  for c in [0:min exp.size act.size] do
    if exp[c]! != act[c]! && errs.size < 3 then
      errs := errs.push s!"{what}: cycle {c}: {act[c]!}, expected {exp[c]!}"
  return errs

/-- The comparison must accept `t` and reject a flip, a delay, a held value. -/
def traceControls (what : String) (t : Array Nat) : IO Bool := do
  let mut ok ← check s!"{what}: ideal trace accepted" (traceErrors what t t).isEmpty
  ok := (← check s!"{what}: single flipped sample rejected"
    (!(traceErrors what t (t.modify (t.size / 2) (· + 1))).isEmpty)) && ok
  ok := (← check s!"{what}: one-cycle delay rejected"
    (!(traceErrors what t (#[t[0]!] ++ t.pop)).isEmpty)) && ok
  ok := (← check s!"{what}: held value rejected"
    (!(traceErrors what t (Array.replicate t.size t[0]!)).isEmpty)) && ok
  pure ok

/-- Strobe-count controls: exactly `k` high cycles required. -/
def strobeControls (what : String) (t : Array Nat) : IO Bool := do
  let mut ok := true
  let n := (t.filter (· != 0)).size
  ok := (← check s!"{what}: ideal strobe trace has {n} strobes, accepted" (traceErrors what t t).isEmpty) && ok
  let firstHigh := (t.findIdx? (· != 0)).getD 0
  ok := (← check s!"{what}: spurious extra strobe rejected"
    (!(traceErrors what t (t.modify 1 fun _ => 1)).isEmpty || t[1]! != 0)) && ok
  ok := (← check s!"{what}: missing strobe rejected"
    (!(traceErrors what t (t.modify firstHigh fun _ => 0)).isEmpty)) && ok
  ok := (← check s!"{what}: strobe one cycle late rejected"
    (!(traceErrors what t (#[0] ++ t.pop)).isEmpty)) && ok
  pure ok

/-! ## LIN checksum -/

/-- Documented per-cycle model: (acc before the cycle's inputs). -/
def linRef (wrongCarry : Bool) (ins : Array (Nat × Nat × Nat)) : Array (Array Nat) := Id.run do
  let mut acc := 0
  let mut out := #[]
  for (s, b, v) in ins do
    out := out.push #[acc, 255 - acc]
    acc := if s != 0 then 0 else if v != 0 then
        (let t := acc + b
         if t ≥ 256 then (if wrongCarry then t &&& 0xFF else (t + 1) &&& 0xFF) else t)
      else acc
  return out

def linRandom (n seed : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut x := seed
  let mut ins := #[]
  for _ in [0:n] do
    let (x1, a) := rnd x
    let (x2, b) := rnd x1
    x := x2
    -- bytes biased to 0xFF / 0x80 / 0 so carries chain
    let byte := match a % 6 with | 0 => 0xFF | 1 => 0x80 | 2 => 0 | _ => b % 256
    ins := ins.push (b2n (a % 23 == 0), byte, b2n ((a / 5) % 4 != 0))
  return ins

def toVec (ins : Array (Nat × Nat × Nat)) : Array (Array Nat) := ins.map fun (a, b, c) => #[a, b, c]

/-- A received frame: idle gap, start, bytes (each followed by `gap` idle cycles
    with junk on byteIn), then `tail` idle cycles. -/
def linFrameStim (bytes : Array UInt8) (junk : Nat) (gap : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[(0, junk, 0), (0, junk, 0), (1, junk, 0)]
  for b in bytes do
    out := out.push (0, b.toNat, 1)
    for _ in [0:gap] do out := out.push (0, junk, 0)
  out := out.push (0, junk, 0)
  return out

def linSuite (chk pid : JITHandle) : IO Bool := do
  IO.println "-- LIN checksum (checksumHW): controls"
  let mut ok := true
  ok := (← traceControls "lin acc" (col (linRef false (linRandom 600 3)) 0)) && ok
  IO.println "-- LIN checksum: random start / valid / byte streams vs the model, per cycle"
  for seed in [1, 2, 3, 4] do
    let ins := linRandom 3000 seed
    let act ← runVec chk 2 (toVec ins)
    let errs := traceErrors "lin acc" (col (linRef false ins) 0) (col act 0)
      ++ traceErrors "lin chk" (col (linRef false ins) 1) (col act 1)
    IO.println s!"  · seed {seed}: 3000 cycles, {(ins.filter fun (s, _, _) => s != 0).size} starts, {(ins.filter fun (_, _, v) => v != 0).size} bytes"
    ok := (← check s!"seed {seed}: acc and chk equal the model every cycle" errs.isEmpty) && ok
    for e in errs do IO.println s!"    {e}"
  IO.println "-- LIN checksum: frames (classic / enhanced) vs computeChecksum, gaps with junk on byteIn"
  let datas : Array (Array UInt8) := #[#[], #[0xFF], #[0xFF, 0xFF, 0xFF, 0xFF], #[0x4A, 0x55, 0x93, 0xE5],
    #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80], #[0, 0, 0, 0, 0, 0, 0, 0], #[1, 2, 3, 4, 5, 6, 7, 8]]
  let mut frames := 0
  let mut accepted := 0
  for d in datas do
    for lid in [0, 1, 0x3C, 0x3D, 0x3F, 0x15] do
      for gap in [0, 2] do
        for enhanced in [false, true] do
          let f : LIN.Frame := { id := lid, data := d, checksum := (if enhanced then LIN.ChecksumKind.enhanced else LIN.ChecksumKind.classic) }
          let sumIn := if enhanced then #[LIN.encodePid lid] ++ d else d
          let c := LIN.frameChecksum f
          let ins := linFrameStim sumIn 0xA5 gap
          let act ← runVec chk 2 (toVec ins)
          let finalAcc := (act[act.size - 1]!)[1]!      -- chk = 255 - acc after the last byte
          frames := frames + 1
          let good := finalAcc == c.toNat && (col act 0 == col (linRef false ins) 0)
          -- receive: fold the transmitted checksum byte in, acc must become 0xFF
          let insRx := linFrameStim (sumIn.push c) 0xA5 gap
          let actRx ← runVec chk 2 (toVec insRx)
          let rxOk := (actRx[actRx.size - 1]!)[0]! == 0xFF
          -- corrupt: wrong checksum byte and flipped data bit must not give 0xFF
          let bad1 ← runVec chk 2 (toVec (linFrameStim (sumIn.push (c ^^^ 0x10)) 0xA5 gap))
          let flipped := if sumIn.size > 0 then sumIn.modify (sumIn.size - 1) (· ^^^ 0x01) else sumIn
          let bad2 ← runVec chk 2 (toVec (linFrameStim (flipped.push c) 0xA5 gap))
          let badRejected := (bad1[bad1.size - 1]!)[0]! != 0xFF &&
            (sumIn.size == 0 || (bad2[bad2.size - 1]!)[0]! != 0xFF)
          if good && rxOk && badRejected then accepted := accepted + 1
          else IO.println s!"    ✗ id={lid} data={d} gap={gap} enhanced={enhanced}: tx={good} rx={rxOk} badRejected={badRejected}"
  ok := (← check s!"{frames} frames: transmit checksum = computeChecksum, receive gives acc = 0xFF, corrupted frames do not ({accepted}/{frames})"
    (accepted == frames)) && ok
  IO.println "-- LIN PID parity (pidParityHW): all IDs"
  let mut pidOk := true
  for id in [0:64] do
    let r ← runVec pid 1 #[#[id]]
    if r[0]![0]! != LIN.pidParity id then
      pidOk := false
      IO.println s!"    id {id}: parity {r[0]![0]!}, expected {LIN.pidParity id}"
  ok := (← check "64 IDs: parity = LIN.pidParity" pidOk) && ok
  let mut decOk := true
  let mut accepts := 0
  for pb in [0:256] do
    let r ← runVec pid 1 #[#[pb &&& 0x3F]]
    let hwAccepts := r[0]![0]! == (pb >>> 6)
    if hwAccepts then accepts := accepts + 1
    if hwAccepts != (LIN.decodePid (UInt8.ofNat pb)).isSome then
      decOk := false
      IO.println s!"    pid byte {pb}: hw accepts={hwAccepts}"
  ok := (← check s!"256 PID bytes: parity compare accepts exactly the bytes decodePid accepts ({accepts} = 64)"
    (decOk && accepts == 64)) && ok
  IO.println "-- LIN: live negative controls"
  let ins := linRandom 3000 11
  let act ← runVec chk 2 (toVec ins)
  ok := (← check "model without end-around carry flags the run"
    (!(traceErrors "acc" (col (linRef true ins) 0) (col act 0)).isEmpty)) && ok
  ok := (← check "model ignoring `start` priority flags the run"
    (!(traceErrors "acc" (col (linRef false (ins.map fun (s, b, v) => (if v != 0 then 0 else s, b, v))) 0) (col act 0)).isEmpty)) && ok
  pure ok

/-! ## CRSF CRC-8 -/

def crsfRef (poly : Bool) (ins : Array (Nat × Nat × Nat)) : Array Nat := Id.run do
  let mut crc := 0
  let mut hist : Array UInt8 := #[]   -- bytes folded since the last start (CRSF.crc8 starts from 0)
  let mut out := #[]
  for (s, b, v) in ins do
    out := out.push crc
    hist := if s != 0 then #[] else if v != 0 then hist.push (UInt8.ofNat b) else hist
    crc := if s != 0 then 0 else if v != 0 then
        (if poly then (CRSF.crc8 hist).toNat
         else
           -- wrong polynomial (control): CRC-8/0x07
           Id.run do
             let mut c := crc ^^^ b
             for _ in [0:8] do
               c := if c &&& 0x80 != 0 then ((c <<< 1) &&& 0xFF) ^^^ 0x07 else (c <<< 1) &&& 0xFF
             return c)
      else crc
  return out

def crsfStim (bytes : Array UInt8) (gap : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[(0, 0x77, 0), (1, 0x55, 0)]
  for b in bytes do
    out := out.push (0, b.toNat, 1)
    for _ in [0:gap] do out := out.push (0, 0x33, 0)
  out := out.push (0, 0x44, 0)
  return out

def crsfSuite (h : JITHandle) : IO Bool := do
  IO.println "-- CRSF CRC-8 (crc8HW): controls"
  let mut ok := true
  ok := (← traceControls "crsf" (crsfRef true (linRandom 600 5))) && ok
  IO.println "-- CRSF CRC-8: random start / valid / byte streams vs crc8Step, per cycle"
  for seed in [1, 2, 3, 4] do
    let ins := linRandom 3000 seed
    let act ← runVec h 1 (toVec ins)
    let errs := traceErrors "crsf" (crsfRef true ins) (col act 0)
    ok := (← check s!"seed {seed}: crc register equals crc8Step every cycle" errs.isEmpty) && ok
    for e in errs do IO.println s!"    {e}"
  IO.println "-- CRSF CRC-8: real frames (CRC and residue), corrupted frames"
  let ch := (Array.range 16).map fun i => (i * 123 + 7) % 2048
  let frames : Array CRSF.Frame := #[
    { sync := CRSF.syncFC, ftype := CRSF.typeRcChannels, payload := CRSF.packChannels ch },
    { sync := CRSF.syncTX, ftype := CRSF.typeLinkStats, payload := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10] },
    { sync := CRSF.syncFC, ftype := CRSF.typeBatterySensor, payload := #[0xFF, 0xFF, 0xFF, 0, 0, 0, 0xFF, 0x80] },
    { sync := CRSF.syncFC, ftype := CRSF.typeGps, payload := #[] }]
  let mut rnd0 := 99
  let mut allFrames := frames
  for _ in [0:12] do
    let (x1, a) := rnd rnd0
    rnd0 := x1
    let n := a % 40
    let mut p : Array UInt8 := #[]
    for _ in [0:n] do
      rnd0 := lcg rnd0
      p := p.push (UInt8.ofNat (rnd0 / 4294967296 % 256))
    allFrames := allFrames.push { sync := CRSF.syncFC, ftype := UInt8.ofNat (a % 256), payload := p }
  let mut good := 0
  let mut tot := 0
  for f in allFrames do
    let wire := CRSF.buildFrame f      -- sync, len, type, payload, crc
    let body := wire.extract 2 (wire.size - 1)  -- type + payload (CRC covers these)
    for gap in [0, 3] do
      let ins := crsfStim body gap
      let act ← runVec h 1 (toVec ins)
      let crcOk := (act[act.size - 1]!)[0]! == (CRSF.frameCrc f).toNat
        && (traceErrors "crsf" (crsfRef true ins) (col act 0)).isEmpty
      let insRx := crsfStim (body.push wire.back!) gap
      let actRx ← runVec h 1 (toVec insRx)
      let resid := (actRx[actRx.size - 1]!)[0]! == 0
      -- every single-byte corruption (each position, flip bit 0 / 7) must leave a non-zero register
      let mut detected := true
      let full := body.push wire.back!
      for i in [0:full.size] do
        for m in [(0x01 : UInt8), 0x80] do
          let a ← runVec h 1 (toVec (crsfStim (full.modify i (· ^^^ m)) 0))
          if (a[a.size - 1]!)[0]! == 0 then detected := false
      tot := tot + 1
      if crcOk && resid && detected then good := good + 1
      else IO.println s!"    ✗ type=0x{String.ofList (Nat.toDigits 16 f.ftype.toNat)} len={f.payload.size} gap={gap}: crc={crcOk} residue0={resid} corruptionDetected={detected}"
  ok := (← check s!"{tot} frames: register = frameCrc after the body, 0 after the CRC byte, every tried corruption (bit 0 / bit 7 flip of each byte) leaves it non-zero ({good}/{tot})"
    (good == tot)) && ok
  IO.println "-- CRSF: live negative control"
  let ins := linRandom 3000 13
  let act ← runVec h 1 (toVec ins)
  ok := (← check "reference with another polynomial flags the run"
    (!(traceErrors "crsf" (crsfRef false ins) (col act 0)).isEmpty)) && ok
  pure ok

/-! ## S.BUS frame accumulator -/

/-- Documented per-cycle model: outputs (idx, headerOk, footerOk, ch0) of each cycle. -/
def sbusRef (noStale : Bool) (ins : Array (Nat × Nat × Nat)) : Array (Array Nat) := Id.run do
  let mut idx := 0
  let mut hdr := false
  let mut b1 := 0
  let mut b2 := 0
  let mut out := #[]
  for (s, b, v) in ins do
    let ftr := v != 0 && idx == 24 && b == 0 && (hdr || noStale)
    out := out.push #[idx, b2n hdr, b2n ftr, ((b2 &&& 7) <<< 8) ||| b1]
    let hdrNow := v != 0 && idx == 0 && b == 0x0F
    if v != 0 && idx == 1 then b1 := b
    if v != 0 && idx == 2 then b2 := b
    idx := if s != 0 then 0 else if v != 0 then (idx + 1) % 32 else idx
    hdr := if s != 0 then false else (hdr || hdrNow)
  return out

/-- One frame stimulus: start cycle (junk byte), bytes with random idle gaps (junk on
    byteIn, valid low), trailing idle.  Returns the stimulus and the cycle index of each
    byte presented. -/
def sbusFrameStim (seed : Nat) (bytes : Array UInt8) (maxGap : Nat) :
    Array (Nat × Nat × Nat) × Array Nat := Id.run do
  let mut x := seed
  let mut out : Array (Nat × Nat × Nat) := #[(1, 0x0F, 0)]
  let mut atp : Array Nat := #[]
  for b in bytes do
    let (x1, a) := rnd x
    x := x1
    for _ in [0:(if maxGap == 0 then 0 else a % (maxGap + 1))] do
      let (x2, j) := rnd x
      x := x2
      -- junk, including header / footer values, while valid is low
      out := out.push (0, (match j % 3 with | 0 => 0x0F | 1 => 0 | _ => j % 256), 0)
    atp := atp.push out.size
    out := out.push (0, b.toNat, 1)
  for _ in [0:3] do out := out.push (0, 0, 0)
  return (out, atp)

def sbusRandom (n seed : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut x := seed
  let mut ins := #[]
  for _ in [0:n] do
    let (x1, a) := rnd x
    let (x2, b) := rnd x1
    x := x2
    let byte := match a % 5 with | 0 => 0x0F | 1 => 0 | _ => b % 256
    ins := ins.push (b2n (a % 41 == 0), byte, b2n ((a / 7) % 5 != 0))
  return ins

def sbusSuite (h : JITHandle) : IO Bool := do
  IO.println "-- S.BUS accumulator (frameAccumulatorHW): controls"
  let mut ok := true
  let ch := (Array.range 16).map fun i => (i * 131 + 9) % 2048
  let goodFrame := SBUS.buildFrame { channels := ch, ch17 := false, ch18 := true, frameLost := false, failsafe := false }
  let (st0, at0) := sbusFrameStim 1 goodFrame 2
  let exp0 := sbusRef false st0
  ok := (← traceControls "sbus idx" (col exp0 0)) && ok
  ok := (← strobeControls "sbus footerOk" (col exp0 2)) && ok
  ok := (← check "ideal model: footerOk high exactly once, in the cycle presenting byte 24"
    ((((col exp0 2).toList.filter (· != 0)).length == 1) && ((col exp0 2)[at0[24]!]! == 1))) && ok
  IO.println "-- S.BUS: random start / valid / byte streams vs the model, per cycle"
  for seed in [1, 2, 3, 4] do
    let ins := sbusRandom 3000 seed
    let act ← runVec h 4 (toVec ins)
    let exp := sbusRef false ins
    let errs := (List.range 4).foldl (fun acc i => acc ++ traceErrors s!"out{i}" (col exp i) (col act i)) #[]
    IO.println s!"  · seed {seed}: 3000 cycles, footerOk strobes {(col act 2).filter (· != 0) |>.size}, idx wraps exercised"
    ok := (← check s!"seed {seed}: idx / headerOk / footerOk / ch0 equal the model every cycle" errs.isEmpty) && ok
    for e in errs do IO.println s!"    {e}"
  IO.println "-- S.BUS: good frames (idle gaps with junk), values vs buildFrame / unpackChannels"
  let mut goodOk := true
  let mut nFr := 0
  for seed in [0:24] do
    let chs := (Array.range 16).map fun i => (lcg (seed * 16 + i) / 4294967296) % 2048
    let chs := if seed == 0 then Array.replicate 16 0 else if seed == 1 then Array.replicate 16 2047 else chs
    let fr := SBUS.buildFrame { channels := chs, ch17 := seed % 2 == 0, ch18 := seed % 3 == 0,
                                frameLost := seed % 5 == 0, failsafe := seed % 7 == 0 }
    let (st, atp) := sbusFrameStim seed fr (seed % 4)
    let act ← runVec h 4 (toVec st)
    let ftr := col act 2
    let strobes := (List.range ftr.size).filter fun i => ftr[i]! != 0
    nFr := nFr + 1
    let okFtr := strobes == [atp[24]!]
    let okCh0 := (act[atp[2]! + 1]!)[3]! == (SBUS.unpackChannels (fr.extract 1 23))[0]!
      && (act[act.size - 1]!)[3]! == chs[0]!
    let okHdr := (act[atp[0]!]!)[1]! == 0 && (act[atp[0]! + 1]!)[1]! == 1 && (act[act.size - 1]!)[1]! == 1
    let okIdx := (act[act.size - 1]!)[0]! == 25
    let none_before := (List.range atp[24]!).all fun i => ftr[i]! == 0
    if !(okFtr && okCh0 && okHdr && okIdx && none_before) then
      goodOk := false
      IO.println s!"    ✗ frame {seed}: footer strobes at {strobes} (byte 24 at {atp[24]!}) ch0={okCh0} hdr={okHdr} idx={okIdx}"
  ok := (← check s!"{nFr} frames: footerOk once at byte 24, never before; ch0 = channel 0 once byte 2 is in and held; headerOk rises after byte 0; idx = 25 at the end"
    goodOk) && ok
  IO.println "-- S.BUS: bad frames never strobe"
  let mut badOk := true
  let mut nBad := 0
  let variants : Array (String × Array UInt8) := #[
    ("bad header 0x0E", goodFrame.set! 0 0x0E),
    ("bad header 0x00", goodFrame.set! 0 0x00),
    ("bad header 0x8F", goodFrame.set! 0 0x8F),
    ("bad footer 0x01", goodFrame.set! 24 0x01),
    ("bad footer 0x80", goodFrame.set! 24 0x80),
    ("bad footer 0xFF", goodFrame.set! 24 0xFF),
    ("short frame (24 bytes)", goodFrame.pop),
    ("short frame (1 byte)", goodFrame.extract 0 1),
    ("empty", #[]),
    ("header in the wrong slot (0x0F at byte 1, junk at byte 0)", (goodFrame.set! 0 0x55).set! 1 0x0F)]
  for (name, fr) in variants do
    let (st, _) := sbusFrameStim 5 fr 1
    let act ← runVec h 4 (toVec st)
    nBad := nBad + 1
    let n := ((col act 2).filter (· != 0)).size
    if n != 0 then
      badOk := false
      IO.println s!"    ✗ {name}: {n} footerOk strobes"
  ok := (← check s!"{nBad} bad frames: footerOk stays low" badOk) && ok
  -- short frame cut off by the next frame: second frame is still recognised, exactly one strobe
  let (stA, _) := sbusFrameStim 3 (goodFrame.extract 0 17) 0
  let (stB, atB) := sbusFrameStim 4 goodFrame 1
  let stAB := stA ++ stB
  let act ← runVec h 4 (toVec stAB)
  let strobes := (List.range stAB.size).filter fun i => (act[i]!)[2]! != 0
  ok := (← check "truncated frame (17 bytes) followed by a good one: one footerOk, at the good frame's byte 24"
    (strobes == [stA.size + atB[24]!])) && ok
  IO.println "-- S.BUS: good frame without a new start (index wrap, stale header latch)"
  let (stC, atC) := sbusFrameStim 7 (goodFrame ++ goodFrame) 0
  let act ← runVec h 4 (toVec stC)
  let strobes := (List.range stC.size).filter fun i => (act[i]!)[2]! != 0
  IO.println s!"  · back-to-back 50 bytes with one start: footerOk at cycles {strobes} (byte 24 at {atC[24]!}, second frame's byte 24 at {atC[49]!}; 5-bit index wraps at 32)"
  ok := (← check "without `start` between frames only the first frame is recognised (documented: a start per frame is required)"
    (strobes == [atC[24]!])) && ok
  IO.println "-- S.BUS: live negative controls"
  let ins := sbusRandom 3000 21
  let act ← runVec h 4 (toVec ins)
  ok := (← check "model without the header requirement for footerOk flags the run"
    (!(traceErrors "footerOk" (col (sbusRef true ins) 2) (col act 2)).isEmpty)) && ok
  ok := (← check "model told `valid` is always high flags the run"
    (!(traceErrors "idx" (col (sbusRef false (ins.map fun (s, b, _) => (s, b, 1))) 0) (col act 0)).isEmpty)) && ok
  pure ok

/-! ## MIL-STD-1553 -/

/-- Per-cycle model of the Manchester encoder: line before the cycle's update. -/
def manRef (flip : Bool) (ins : Array (Nat × Nat × Nat)) : Array Nat := Id.run do
  let mut ph := false
  let mut out := #[]
  for (bit, en, st) in ins do
    let l := if ph then bit != 0 else bit == 0
    out := out.push (b2n (if flip then !l else l))
    ph := if st != 0 then false else if en != 0 then !ph else ph
  return out

def manRandom (n seed : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut x := seed
  let mut ins := #[]
  for _ in [0:n] do
    let (x1, a) := rnd x
    x := x1
    ins := ins.push (a % 2, (a / 2) % 3 % 2, b2n ((a / 11) % 13 == 0))
  return ins

/-- Word transmission: start cycle, then for each bit `en` cycles twice (two half-bits),
    with `gap` idle (enable low) cycles before every half-bit. -/
def manWordStim (bits : List Bool) (gap : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat × Nat) := #[(0, 1, 1)]   -- start (enable high atp the same time: start wins)
  for b in bits do
    for _ in [0:2] do
      for _ in [0:gap] do out := out.push (b2n b, 0, 0)
      out := out.push (b2n b, 1, 0)
  return out

def milSuite (par man : JITHandle) : IO Bool := do
  IO.println "-- MIL-STD-1553 odd parity (oddParityHW): all 65536 contents"
  let mut ok := true
  let mut bad := 0
  let mut badEnc := 0
  for c in [0:65536] do
    let r ← runVec par 1 #[#[c]]
    let hw := r[0]![0]! != 0
    if hw != MIL1553.oddParity c then bad := bad + 1
    if c % 251 == 0 || c < 64 || c > 65500 then
      let w : MIL1553.Word := { kind := .data, content := c }
      if hw != (MIL1553.encodeWord w).getLast! then badEnc := badEnc + 1
  ok := (← check s!"65536 contents: parity = MIL1553.oddParity ({bad} mismatches)" (bad == 0)) && ok
  ok := (← check s!"sampled contents: parity = last bit of encodeWord ({badEnc} mismatches)" (badEnc == 0)) && ok
  IO.println "-- Manchester encoder (manchesterEncoderHW): controls"
  ok := (← traceControls "manchester" (manRef false (manRandom 600 3))) && ok
  IO.println "-- Manchester: random bit / enable / start streams vs the model, per cycle"
  for seed in [1, 2, 3, 4] do
    let ins := manRandom 3000 seed
    let act ← runVec man 1 (toVec ins)
    let errs := traceErrors "line" (manRef false ins) (col act 0)
    ok := (← check s!"seed {seed}: line equals the model every cycle (3000 cycles)" errs.isEmpty) && ok
    for e in errs do IO.println s!"    {e}"
  IO.println "-- Manchester: words (command / data / status) decode back to the bits"
  let words : Array MIL1553.Word := #[
    MIL1553.commandWord 5 true 3 4, MIL1553.commandWord 31 false 0 0, MIL1553.dataWord 0x0000,
    MIL1553.dataWord 0xFFFF, MIL1553.dataWord 0xA5C3, MIL1553.statusWord 7 0x0800,
    MIL1553.dataWord 0x0001, MIL1553.dataWord 0x8000]
  let mut wordOk := true
  for w in words do
    let bits := MIL1553.encodeWord w
    for gap in [0, 1, 3] do
      let ins := manWordStim bits gap
      let act ← runVec man 1 (toVec ins)
      -- the half-bit levels are the output in the cycles with enable high (excluding the start cycle)
      let lv := (List.range ins.size).filterMap fun i =>
        if i > 0 && (ins[i]!).2.1 != 0 then some (act[i]!)[0]! else none
      let decoded := (List.range bits.length).map fun k => (lv[2 * k]! == 0, lv[2 * k + 1]!)
      let decOk := lv.length == 40 && (List.range bits.length).all fun k =>
        let a := lv[2 * k]!
        let b := lv[2 * k + 1]!
        a != b && ((b != 0) == bits[k]!)
      -- gaps hold the level: in a gap cycle the line equals the next half-bit's level
      let holdOk := (List.range ins.size).all fun i =>
        i == 0 || (ins[i]!).2.1 != 0 || (act[i]!)[0]! == (act[i + 1]?.map (·[0]!)).getD (act[i]!)[0]!
      let modelOk := col act 0 == manRef false ins
      if !(decOk && holdOk && modelOk) then
        wordOk := false
        IO.println s!"    ✗ {repr w.kind} 0x{String.ofList (Nat.toDigits 16 w.content)} gap={gap}: decode={decOk} hold={holdOk} model={modelOk} ({decoded.length} cells)"
  ok := (← check s!"{words.size * 3} word transmissions: 40 half-bits, bit cell = (!bit, bit), mid-bit transition in every cell, gaps hold the level"
    wordOk) && ok
  IO.println "-- Manchester: start mid-bit resets the phase"
  let ins : Array (Nat × Nat × Nat) := #[(1, 1, 1), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 1, 0), (1, 1, 0)]
  let act ← runVec man 1 (toVec ins)
  let expWave : List Nat := [0, 0, 0, 1, 1, 1]
  let wrongWave : List Nat := [0, 1, 1, 1, 1, 1]   -- accepted by the former OR; differs from the model
  ok := (← check "model gives the unique waveform 0,0,0,1,1,1 for the sequence"
    ((manRef false ins).toList == expWave)) && ok
  ok := (← check "bit/enable/start sequence gives 0,0,0,1,1,1 (phase cleared by start, start beats enable)"
    ((col act 0).toList == expWave)) && ok
  ok := (← check "control: the waveform 0,1,1,1,1,1 is rejected (neither the model nor the expected waveform)"
    (wrongWave != expWave && wrongWave != (manRef false ins).toList)) && ok
  IO.println s!"  · observed {(col act 0).toList}, model {(manRef false ins).toList}"
  IO.println "-- MIL1553: live negative control"
  let ins := manRandom 3000 17
  let act ← runVec man 1 (toVec ins)
  ok := (← check "model with the opposite bi-phase convention flags the run"
    (!(traceErrors "line" (manRef true ins) (col act 0)).isEmpty)) && ok
  pure ok

def main : IO Unit := do
  IO.println "=== Bus framing blocks (LIN, CRSF, S.BUS, MIL-STD-1553) — JIT co-sim ==="
  (← IO.getStdout).flush
  let lc ← linChkTop.Sim.load
  let lp ← linPidTop.Sim.load
  let cr ← crsfTop.Sim.load
  let sb ← sbusTop.Sim.load
  let mp ← milParTop.Sim.load
  let mm ← milManTop.Sim.load
  let mut ok := true
  ok := (← linSuite lc.handle lp.handle) && ok
  ok := (← crsfSuite cr.handle) && ok
  ok := (← sbusSuite sb.handle) && ok
  ok := (← milSuite mp.handle mm.handle) && ok
  for h in [lc.handle, lp.handle, cr.handle, sb.handle, mp.handle, mm.handle] do JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Bus.BusFramingHWJITTest
