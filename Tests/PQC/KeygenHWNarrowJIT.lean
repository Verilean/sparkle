/-
  JIT co-simulation of `IP.PQC.KeygenHWNarrow.keygenHWNarrow` against the pure reference `keygen S b`
  (IP/PQC/LeanSphincs.lean) for the test seed S = 0x80..0x9f (Tests/PQC/LeanSphincsRef.lean).

  Inputs (port order): start, bIn, loadEn, loadData, rdLevel, rdIdx, rdByte.
  Outputs: busy, done, stage, pLo, pMid, pHi, rootLo, rootMid, rootHi, rdData.

  Each run loads S (32 bytes), pulses `start` with b, waits for `done`, then compares pk = P || root,
  every kept node of every level, the surrogates, P, prf and root (read back through the read port)
  with the reference. Cycles per run are printed.
-/
import IP.PQC.KeygenHWNarrow
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.KeygenHWNarrowJIT

set_option maxRecDepth 800000

def keygenHWNarrowTop (start : Signal defaultDomain Bool) (bIn : Signal defaultDomain (BitVec 4))
    (loadEn : Signal defaultDomain Bool) (loadData : Signal defaultDomain (BitVec 8))
    (rdLevel : Signal defaultDomain (BitVec 5)) (rdIdx : Signal defaultDomain (BitVec 10))
    (rdByte : Signal defaultDomain (BitVec 5)) :
    Sparkle.IP.PQC.KeygenHWNarrow.KeygenOut defaultDomain :=
  Sparkle.IP.PQC.KeygenHWNarrow.keygenHWNarrow start bIn loadEn loadData rdLevel rdIdx rdByte

#sim keygenHWNarrowTop

def wordBytes (hi mid lo : UInt64) : Bytes :=
  (List.range 4).map (fun i => (hi >>> (8 * (3 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (mid >>> (8 * (7 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (lo >>> (8 * (7 - i)).toUInt64).toUInt8)

def hexOf (b : Bytes) : String :=
  String.join (b.map fun x => (if x.toNat < 16 then "0" else "") ++ (Nat.toDigits 16 x.toNat |> String.ofList))

def load (h : JITHandle) (data : Bytes) : IO Unit := do
  for b in data do
    JIT.setInput h 0 0; JIT.setInput h 2 1; JIT.setInput h 3 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 2 0

def startRun (h : JITHandle) (b : Nat) : IO Unit := do
  JIT.setInput h 1 b.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

structure RunResult where
  P : Bytes
  root : Bytes
  cycles : Nat
  finished : Bool

/-- Pulse start and run to `done` (at most `limit` cycles). -/
def run (h : JITHandle) (b : Nat) (limit : Nat) : IO RunResult := do
  startRun h b
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 1) != 0 then
      let P := wordBytes (← JIT.getOutput h 5) (← JIT.getOutput h 4) (← JIT.getOutput h 3)
      let root := wordBytes (← JIT.getOutput h 8) (← JIT.getOutput h 7) (← JIT.getOutput h 6)
      let busy := (← JIT.getOutput h 0) != 0
      JIT.tick h
      return { P, root, cycles := cyc, finished := !busy }
    JIT.tick h
    cyc := cyc + 1
  return { P := [], root := [], cycles := cyc, finished := false }

/-- Read `n` bytes of the entry (level, idx) through the read port (idle only). -/
def readEntry (h : JITHandle) (level idx n : Nat) : IO Bytes := do
  let mut r : Bytes := []
  for i in [0:n] do
    JIT.setInput h 4 level.toUInt64; JIT.setInput h 5 idx.toUInt64; JIT.setInput h 6 i.toUInt64
    for _ in [0:4] do
      JIT.eval h; JIT.tick h
    JIT.eval h
    r := r ++ [(← JIT.getOutput h 9).toUInt8]
  return r

/-- Compare everything the unit keeps against the reference `keygen S b`; returns (all ok, summary). -/
def checkAll (h : JITHandle) (S : Bytes) (b : Nat) (r : RunResult) : IO (Bool × String) := do
  let (pk, sk) := keygen S b
  let pkHw := r.P ++ r.root
  let mut nodesOk := true
  let mut nNodes := 0
  for (lvl, z) in sk.kept.zipIdx do
    for (node, i) in lvl.zipIdx do
      let got ← readEntry h z i 20
      nNodes := nNodes + 1
      if got != node then nodesOk := false
  let mut surOk := true
  for (s, j) in sk.surrogates.zipIdx do
    if (← readEntry h 11 j 20) != s then surOk := false
  let pRd ← readEntry h 12 0 20
  let prfRd ← readEntry h 13 0 32
  let rootRd ← readEntry h 14 0 20
  let pkOk := r.finished && pkHw == pk
  let allOk := pkOk && nodesOk && surOk && pRd == sk.P && prfRd == sk.prf && rootRd == sk.root &&
    r.P == sk.P && r.root == sk.root
  let msg := s!"pk={hexOf pkHw} (ref {hexOf pk}) pk:{pkOk} kept nodes:{nNodes} {nodesOk} surrogates:{sk.surrogates.length} {surOk} P:{pRd == sk.P} prf:{prfRd == sk.prf} root:{rootRd == sk.root}"
  return (allOk, msg)

/-- What an idle unit shows: the pk outputs and kept P, root, node (0,0), node (b,0). -/
def snapshot (h : JITHandle) (b : Nat) : IO (Bytes × Bytes × Bytes × Bytes × Bytes × Bytes) := do
  JIT.eval h
  let P := wordBytes (← JIT.getOutput h 5) (← JIT.getOutput h 4) (← JIT.getOutput h 3)
  let root := wordBytes (← JIT.getOutput h 8) (← JIT.getOutput h 7) (← JIT.getOutput h 6)
  return (P, root, ← readEntry h 12 0 20, ← readEntry h 14 0 20, ← readEntry h 0 0 20, ← readEntry h b 0 20)

def main : IO UInt32 := do
  IO.println "=== keygenHW (JIT) vs the reference keygen S b ==="
  let sim ← keygenHWNarrowTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let S' := S.set 7 (S.getD 7 0 ^^^ 0x10)
  let mut ok := true
  load h S
  for b in [1, 2] do
    let r ← run h b 100000000
    let (good, msg) ← checkAll h S b r
    IO.println s!"  {if good then "✓" else "✗"} b={b}: {r.cycles} cycles{if r.finished then "" else " (NOT FINISHED)"}; {msg}"
    ok := ok && good
  -- control: one flipped bit of S gives the reference's (different) pk
  load h S'
  let b := 2
  let r ← run h b 100000000
  let (good, msg) ← checkAll h S' b r
  IO.println s!"  {if good then "✓" else "✗"} control: one bit of S flipped, b={b}: {r.cycles} cycles; {msg}"
  ok := ok && good
  let differs := (keygen S' b).1 != (keygen S b).1
  IO.println s!"  {if differs then "✓" else "✗"} control: the reference pk of the flipped S differs from the unflipped one"
  ok := ok && differs
  let hwDiffers := r.P ++ r.root != (keygen S b).1
  IO.println s!"  {if hwDiffers then "✓" else "✗"} control: the hardware pk of the flipped S differs from the reference pk of S"
  ok := ok && hwDiffers
  -- local control (output holding): after a completed run, loading S without start changes nothing
  -- visible (pk outputs, kept P / root / node); the next start gives the reference pk of the new S
  let S2 := S.set 20 (S.getD 20 0 ^^^ 0x55)
  let before ← snapshot h 2
  load h [0x5a]
  let after1 ← snapshot h 2
  let ok1 := before == after1
  IO.println s!"  {if ok1 then "✓" else "✗"} control (a): 1 byte of a new S loaded, no start: pk outputs and kept P/root/node unchanged"
  load h S2
  let after2 ← snapshot h 2
  let ok2 := before == after2
  IO.println s!"  {if ok2 then "✓" else "✗"} control (b): 32 bytes of the new S loaded, no start: pk outputs and kept P/root/node unchanged"
  let r ← run h 2 100000000
  let (good, msg) ← checkAll h S2 2 r
  let ok3 := good && r.cycles == 485685 && (keygen S2 2).1 != (keygen S' 2).1
  IO.println s!"  {if ok3 then "✓" else "✗"} control (c): start after the loads, new S, b=2: {r.cycles} cycles (expected 485685); {msg}"
  ok := ok && ok1 && ok2 && ok3
  -- reset in the middle of a run, then a clean run
  load h S
  startRun h 2
  for _ in [0:20000] do
    JIT.eval h; JIT.tick h
  let busyBefore := (← JIT.getOutput h 0) != 0
  JIT.reset h
  JIT.eval h
  let busyAfter := (← JIT.getOutput h 0) != 0
  load h S
  let r ← run h 2 100000000
  let (good, msg) ← checkAll h S 2 r
  let rstOk := busyBefore && !busyAfter && good
  IO.println s!"  {if rstOk then "✓" else "✗"} reset mid-run (busy {busyBefore} -> {busyAfter}), then a clean run b=2: {r.cycles} cycles; {msg}"
  ok := ok && rstOk
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.KeygenHWNarrowJIT
