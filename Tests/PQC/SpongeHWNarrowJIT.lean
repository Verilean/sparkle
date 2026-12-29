/-
  JIT co-simulation of `IP.PQC.SpongeHWNarrow.spongeHWNarrow` (sponge on the narrow core; same cases as SpongeHWJIT) against the pure sponge
  `IP.PQC.Shake256.sponge` (which passes the official Keccak-256 / SHAKE256
  known answers, Tests/PQC/HashKat.lean).

  Inputs (port order): start, ds, outLen, inValid, inByte, inLast, outReady.
  Outputs: inReady, outValid, outByte, done, busy.

  Cases: Keccak-256 (ds 0x01, 32 B out) at input lengths around every block
  boundary and the leanSPHINCS sizes (62, 66, 82, 120, 382, 842 B); SHAKE256
  (ds 0x1F) of a 74-byte input read to 52, 800 and 20,480 bytes; the same
  with input and output stalls (valid/ready low every third cycle); and
  several hashes back to back without a reset, so the state must be cleared
  by `start`. Each case also checks that `done` pulses exactly once, on the
  last output byte, and that the engine is idle afterwards.
-/
import IP.PQC.SpongeHWNarrow
import IP.PQC.Shake256
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT

namespace Sparkle.Tests.PQC.SpongeHWNarrowJIT

set_option maxRecDepth 200000

def spongeHWNarrowTop (start : Signal defaultDomain Bool) (ds : Signal defaultDomain (BitVec 8))
    (outLen : Signal defaultDomain (BitVec 16)) (inValid : Signal defaultDomain Bool)
    (inByte : Signal defaultDomain (BitVec 8)) (inLast : Signal defaultDomain Bool)
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.SpongeHWNarrow.SpongeOut defaultDomain :=
  Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow start ds outLen inValid inByte inLast outReady

#sim spongeHWNarrowTop

def ramp (n : Nat) (seed : Nat := 0) : Array UInt8 :=
  (Array.range n).map fun i => UInt8.ofNat ((i * 7 + seed * 13 + 1) % 256)

/-- One hash through the engine (no reset before it). Returns (output bytes, cycles, done count, idle after). -/
def runHash (h : JITHandle) (ds : UInt8) (msg : Array UInt8) (outLen : Nat) (stall : Bool) :
    IO (Array UInt8 × Nat × Nat × Bool) := do
  let set (i : UInt32) (v : Nat) := JIT.setInput h i (UInt64.ofNat v)
  -- start pulse
  set 0 1; set 1 ds.toNat; set 2 outLen; set 3 0; set 4 0; set 5 0; set 6 0
  JIT.eval h; JIT.tick h
  set 0 0
  let mut i := 0
  let mut out : Array UInt8 := #[]
  let mut cyc := 1
  let mut dones := 0
  let limit := 40 * (msg.size + outLen) + 200000
  while cyc < limit do
    let quiet := stall && cyc % 3 == 0
    if i < msg.size then
      set 3 (if quiet then 0 else 1); set 4 msg[i]!.toNat; set 5 (if i + 1 == msg.size then 1 else 0)
    else
      set 3 0
    set 6 (if quiet then 0 else 1)
    JIT.eval h
    let inReady := (← JIT.getOutput h 0) != 0
    let outValid := (← JIT.getOutput h 1) != 0
    let outByte := (← JIT.getOutput h 2).toNat
    let done := (← JIT.getOutput h 3) != 0
    if i < msg.size && inReady && !quiet then i := i + 1
    if outValid && !quiet then out := out.push (UInt8.ofNat outByte)
    if done then dones := dones + 1
    JIT.tick h
    cyc := cyc + 1
    if done then
      JIT.eval h
      let busy := (← JIT.getOutput h 4) != 0
      return (out, cyc, dones, !busy)
  return (out, cyc, dones, false)

def main : IO UInt32 := do
  IO.println "=== spongeHW (JIT) vs the pure sponge ==="
  let sim ← spongeHWNarrowTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let kecLens := [1, 7, 8, 9, 62, 66, 82, 112, 120, 134, 135, 136, 137, 143, 271, 272, 273, 382, 842]
  let cases : List (String × UInt8 × Array UInt8 × Nat × Bool) :=
    (kecLens.map fun n => (s!"keccak256 {n} B", (0x01 : UInt8), ramp n, 32, false)) ++
    [ ("shake256 74 B -> 52 B", 0x1F, ramp 74 1, 52, false),
      ("shake256 74 B -> 800 B", 0x1F, ramp 74 2, 800, false),
      ("shake256 74 B -> 20480 B", 0x1F, ramp 74 3, 20480, false),
      ("keccak256 137 B, stalls", 0x01, ramp 137 4, 32, true),
      ("keccak256 842 B, stalls", 0x01, ramp 842 5, 32, true),
      ("shake256 74 B -> 300 B, stalls", 0x1F, ramp 74 6, 300, true) ]
  let mut ok := true
  -- all cases run back to back on one engine, no reset between them
  for (name, ds, msg, outLen, stall) in cases do
    let (got, cyc, dones, idle) ← runHash h ds msg outLen stall
    let want := Sparkle.IP.PQC.Shake256.sponge ds msg outLen
    let good := got == want && dones == 1 && idle
    IO.println s!"  {if good then "✓" else "✗"} {name}: {cyc} cycles, {got.size}/{outLen} bytes, done x{dones}, idle {idle}{if got == want then "" else " (bytes differ)"}"
    ok := ok && good
  -- control: a wrong domain byte must not match
  let (bad, _, _, _) ← runHash h 0x06 (ramp 74 1) 52 false
  let ctl := bad != Sparkle.IP.PQC.Shake256.sponge 0x1F (ramp 74 1) 52
  IO.println s!"  {if ctl then "✓" else "✗"} control: domain byte 0x06 does not reproduce the SHAKE256 output"
  ok := ok && ctl
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.SpongeHWNarrowJIT
