/-
  Cycle-accurate JIT co-sim of `rlpHeaderHW` (generic `HeaderStreamHWJITHarness`).
  Ports after `#sim`: inputs start = 0, lenIn = 1, isList = 2; outputs
  headerByte = 0, headerValid = 1, headerLen = 2, done = 3.

  Pure reference: `RLP.encodeLength len (0x80 | 0xc0)` (the HW emits the prefix
  only; length 1 as a string gives 0x81, which `encode` would shortcut away).
  Protocol checked on every cycle: after a start at cycle s the K header bytes are
  valid on cycles s+1 .. s+K (nothing valid on the start cycle itself), `done`
  pulses once at s+K+1 and nowhere else, a new start is accepted from s+K+1
  (back-to-back), lenIn / isList are junk on every cycle without a start, 0, 1, 55,
  56, 255, 256, 2047 as string and list, three gap schedules.  `headerLen` equals K
  on every valid byte.  NOT checked here: starts inside the busy window (probe
  `rlp-hw-busy-start-probe`).
-/
import IP.Crypto.Codec.RLP
import IP.Crypto.RLPHW
import Tests.IP.Crypto.HeaderStreamHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.RLPHW
open Sparkle.Tests.IP.Crypto.HeaderStreamHW

namespace Sparkle.Tests.IP.Crypto.RLPHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def rlpTop (start : Signal defaultDomain Bool) (lenIn : Signal defaultDomain (BitVec 11))
    (isList : Signal defaultDomain Bool) : HeaderOut defaultDomain :=
  rlpHeaderHW start lenIn isList

#sim rlpTop

def mkDut (h : JITHandle) : Dut where
  handle := h
  set := fun st l b => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat l)
    JIT.setInput h 2 (if b then 1 else 0)
  read := do
    let byte := (← JIT.getOutput h 0).toNat
    let valid := (← JIT.getOutput h 1) != 0
    let done := (← JIT.getOutput h 3) != 0
    pure { valid, byte, done }

def shape : Shape where
  name := "rlpHeaderHW"
  byteOff := fun j => j + 1
  doneOff := fun k => k + 1
  busyEnd := fun k => k

def ref : Ref := fun l b =>
  (Sparkle.IP.Crypto.RLP.encodeLength l (if b then 0xc0 else 0x80)).map (·.toNat)

def items : Array (Nat × Bool) :=
  #[(0, false), (1, false), (55, false), (56, false), (255, false), (256, false), (2047, false),
    (0, true), (55, true), (56, true), (255, true), (256, true), (2047, true), (7, false), (300, true)]

def n (evs : Array Ev) : Nat := evs.back!.cycle + 12

def main : IO Unit := do
  IO.println "=== rlpHeaderHW — cycle-accurate JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← rlpTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for gaps in [#[0], #[1, 3, 0, 5], #[9]] do
    let evs := sched shape ref items gaps
    ok := (← runCase (mkDut h) shape ref s!"gaps={gaps.toList}" evs (n evs)) && ok
  -- headerLen = K on every valid byte
  let evs := sched shape ref items #[2]
  let tr ← run (mkDut h) evs (n evs)
  let mut lenOk := true
  JIT.reset h
  for c in [0:n evs] do
    match evs.find? (·.cycle == c) with
    | some e =>
      JIT.setInput h 0 1; JIT.setInput h 1 (UInt64.ofNat e.len); JIT.setInput h 2 (if e.isList then 1 else 0)
    | none => JIT.setInput h 0 0
    JIT.eval h
    if (← JIT.getOutput h 1) != 0 then
      let k := (← JIT.getOutput h 2).toNat
      let e := (evs.filter (·.cycle < c)).back!
      if k != (ref e.len e.isList).size then lenOk := false
    JIT.tick h
  ok := (← check "headerLen equals the header length on every valid byte" lenOk) && ok
  discard (pure tr)
  IO.println "-- negative controls"
  ok := (← syntheticControls shape ref (sched shape ref items #[1]) (n (sched shape ref items #[1]))) && ok
  ok := (← liveControls (mkDut h) shape ref evs (n evs)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a header is being emitted must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== rlpHeaderHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← rlpTop.Sim.load
  let h := sim.handle
  let mut ok := true
  -- K = 3 header (len 300 list): busy cycles s .. s+3; second start inside at +1, +2, +3
  for off in [1, 2, 3] do
    let evs : Array Ev := #[{ cycle := 4, len := 300, isList := true }, { cycle := 4 + off, len := 5, isList := false },
                            { cycle := 20, len := 56, isList := false }]
    ok := (← runCase (mkDut h) shape ref s!"second start at +{off}" evs 40) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.RLPHWJITTest
