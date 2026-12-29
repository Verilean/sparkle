/-
  JIT co-simulation of `IP.PQC.WotsHWNarrow.wotsHWNarrow` against the pure reference `wotsPk`
  (IP/PQC/LeanSphincs.lean) for P, S from `keygen` of the test seed (Tests/PQC/LeanSphincsRef.lean).

  Inputs (port order): start, loadEn, loadData, layer, tree, leaf.
  Outputs: busy, done, stage, pkLo, pkMid, pkHi.

  Each run loads P || S (52 bytes), sets layer / tree / leaf, pulses `start`, waits for `done` and
  compares the 20-byte pk with the reference. Runs share one engine (back to back, no reset
  between them) except the reset test. Cycles per wotsPk are printed.
-/
import IP.PQC.WotsHWNarrow
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.WotsHWNarrowJIT

set_option maxRecDepth 200000

def wotsHWNarrowTop (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (layer : Signal defaultDomain (BitVec 8))
    (tree : Signal defaultDomain (BitVec 64)) (leaf : Signal defaultDomain (BitVec 32)) :
    Sparkle.IP.PQC.WotsHWNarrow.WotsOut defaultDomain :=
  Sparkle.IP.PQC.WotsHWNarrow.wotsHWNarrow start loadEn loadData layer tree leaf

#sim wotsHWNarrowTop

/-- `keygen`'s P for the test seed (the same derivation as `keygen`). -/
def testP (seed : Bytes) : Bytes :=
  (shake256 (TAG ++ List.replicate 8 0 ++ be 1 Profile.standard.b ++ adrs 0 0 KEYS ++ seed) (N + 32)).take N

def pkBytes (hi mid lo : UInt64) : Bytes :=
  (List.range 4).map (fun i => (hi >>> (8 * (3 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (mid >>> (8 * (7 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (lo >>> (8 * (7 - i)).toUInt64).toUInt8)

structure RunResult where
  pk : Bytes
  cycles : Nat
  finished : Bool

def load (h : JITHandle) (data : Bytes) : IO Unit := do
  for b in data do
    JIT.setInput h 0 0; JIT.setInput h 1 1; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 1 0

def startRun (h : JITHandle) (layer tree leaf : Nat) : IO Unit := do
  JIT.setInput h 3 layer.toUInt64; JIT.setInput h 4 tree.toUInt64; JIT.setInput h 5 leaf.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

/-- Pulse start and run to `done` (at most `limit` cycles). -/
def run (h : JITHandle) (layer tree leaf : Nat) (limit : Nat) : IO RunResult := do
  startRun h layer tree leaf
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 1) != 0 then
      let hi ← JIT.getOutput h 5
      let mid ← JIT.getOutput h 4
      let lo ← JIT.getOutput h 3
      let busy := (← JIT.getOutput h 0) != 0
      JIT.tick h
      return { pk := pkBytes hi mid lo, cycles := cyc, finished := !busy }
    JIT.tick h
    cyc := cyc + 1
  return { pk := [], cycles := cyc, finished := false }

def hexOf (b : Bytes) : String :=
  String.join (b.map fun x => (if x.toNat < 16 then "0" else "") ++ (Nat.toDigits 16 x.toNat |> String.ofList))

def main : IO UInt32 := do
  IO.println "=== wotsHW (JIT) vs the reference wotsPk ==="
  let sim ← wotsHWNarrowTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let P := testP S
  let S' := S.set 7 (S.getD 7 0 ^^^ 0x10)
  let cases : List (String × Bytes × Bytes × Nat × Nat × Nat) :=
    [ ("(0,0,0)", P, S, 0, 0, 0), ("(0,3,17)", P, S, 0, 3, 17), ("(1,5,31)", P, S, 1, 5, 31),
      ("(2,0,0)", P, S, 2, 0, 0), ("(2,0,1023)", P, S, 2, 0, 1023),
      ("(0,3,17) again, back to back", P, S, 0, 3, 17),
      ("control: one bit of S flipped, (2,0,0)", P, S', 2, 0, 0) ]
  let mut ok := true
  let mut first := true
  for (name, P, S, layer, tree, leaf) in cases do
    if first then load h (P ++ S); first := false
    else if name.startsWith "control" then load h (P ++ S)
    let want := wotsPk P S layer tree leaf
    let r ← run h layer tree leaf 400000
    let good := r.finished && r.pk == want
    IO.println s!"  {if good then "✓" else "✗"} {name}: pk={hexOf r.pk} (ref {hexOf want}), {r.cycles} cycles{if r.finished then "" else " (NOT FINISHED)"}"
    ok := ok && good
  -- the control must differ from the unflipped pk
  let ctrlDiffers := wotsPk P S' 2 0 0 != wotsPk P S 2 0 0
  IO.println s!"  {if ctrlDiffers then "✓" else "✗"} control: the reference pk of the flipped S differs from the unflipped one"
  ok := ok && ctrlDiffers
  -- reset in the middle of a run, then a clean run
  let rstOk ← do
    load h (P ++ S)
    startRun h 2 0 5
    for _ in [0:3000] do
      JIT.eval h; JIT.tick h
    let busyBefore := (← JIT.getOutput h 0) != 0
    JIT.reset h
    JIT.eval h
    let busyAfter := (← JIT.getOutput h 0) != 0
    load h (P ++ S)
    let r ← run h 2 0 5 400000
    let good := busyBefore && !busyAfter && r.finished && r.pk == wotsPk P S 2 0 5
    IO.println s!"  {if good then "✓" else "✗"} reset mid-run (busy {busyBefore} -> {busyAfter}), then a clean run (2,0,5): {r.cycles} cycles"
    pure good
  ok := ok && rstOk
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.WotsHWNarrowJIT
