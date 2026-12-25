/-
  JIT co-simulation of `IP.PQC.WotsSignHW.wotsSignHW` against the pure reference `wotsSign` /
  `chain` (IP/PQC/LeanSphincs.lean), on the test seed of Tests/PQC/LeanSphincsRef.lean only.

  Inputs (port order): start, loadEn, loadData, loadDigEn, layer, tree, leaf, rdAddr.
  Outputs: busy, done, stage, counter, rdOk, rdData.

  What is compared: the 4-byte counter and the 800-byte chain values of one WOTS signature.
    - REAL cases: several positions (layer, tree, leaf) with a 20-byte message; the counter and the
      40 digits come from the reference `wotsCounter` (the encoding unit is not in this unit), and
      the expected bytes are the reference `wotsSign`.
    - FORCED cases: digit vectors that need not sum to T (all 0, all 15, ramps, alternating 0/15);
      the expected bytes are the reference `chain` of each secret to its digit. These reach the digit
      extremes 0 and 15 in every chain position.
  Acceptance predicate `accepts`: counter and all 800 body bytes equal the expected ones.
  Meta-controls: the predicate must reject mutated copies of a correct signature (first, middle and
  last byte, wrong counter, short, long, two values swapped) and must accept the unmutated one.
  Negative controls on the hardware: one digit changed, one bit of S flipped, another leaf, and the
  read port: rdOk low and rdData 0 while busy, after a reset mid-run, and right after a new start.
  Cycles per run are printed (simulation counts).
-/
import IP.PQC.WotsSignHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.WotsSignHWJIT

set_option maxRecDepth 200000

def wotsSignTopPriv (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (loadDigEn : Signal defaultDomain Bool)
    (layer : Signal defaultDomain (BitVec 8)) (tree : Signal defaultDomain (BitVec 64))
    (leaf : Signal defaultDomain (BitVec 32)) (rdAddr : Signal defaultDomain (BitVec 10)) :
    Sparkle.IP.PQC.WotsSignHW.WotsSignOut defaultDomain :=
  Sparkle.IP.PQC.WotsSignHW.wotsSignHW start loadEn loadData loadDigEn layer tree leaf rdAddr

#sim wotsSignTopPriv

def testP (seed : Bytes) : Bytes :=
  (shake256 (TAG ++ List.replicate 8 0 ++ be 1 Profile.standard.b ++ adrs 0 0 KEYS ++ seed) (N + 32)).take N

/-- The accepted signature body: the counter and exactly 800 body bytes equal the expected ones. -/
def accepts (wantCounter : Nat) (wantBody : Bytes) (gotCounter : Nat) (gotBody : Bytes) : Bool :=
  gotBody.length == 800 && wantBody.length == 800 && gotCounter == wantCounter && gotBody == wantBody

/-- Expected body for given digits (the reference `chain` of each secret). -/
def refBody (P S : Bytes) (layer tree leaf : Nat) (x : List Nat) : Bytes :=
  ((wotsSecrets P S layer tree leaf).zipIdx.map fun (s, i) => chain P layer tree leaf i s 0 (x.getD i 0)).flatten

def loadBytes (h : JITHandle) (port : UInt32) (data : Bytes) : IO Unit := do
  for b in data do
    JIT.setInput h 0 0; JIT.setInput h 1 0; JIT.setInput h 3 0
    JIT.setInput h port 1; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 1 0; JIT.setInput h 3 0

def loadPS (h : JITHandle) (P S : Bytes) : IO Unit := loadBytes h 1 (P ++ S)

def digitBytes (x : List Nat) : Bytes :=
  (List.range 20).map fun k => (16 * x.getD (2 * k) 0 + x.getD (2 * k + 1) 0).toUInt8

def loadDigits (h : JITHandle) (x : List Nat) (c : Nat) : IO Unit :=
  loadBytes h 3 (digitBytes x ++ be 4 c)

def startRun (h : JITHandle) (layer tree leaf : Nat) : IO Unit := do
  JIT.setInput h 4 layer.toUInt64; JIT.setInput h 5 tree.toUInt64; JIT.setInput h 6 leaf.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

def readByte (h : JITHandle) (a : Nat) : IO UInt64 := do
  JIT.setInput h 7 a.toUInt64
  JIT.eval h; JIT.tick h; JIT.eval h
  JIT.getOutput h 5

/-- Run to `done`; returns (finished, cycles). -/
def runToDone (h : JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 1) != 0 then
      JIT.tick h
      return (true, cyc)
    JIT.tick h
    cyc := cyc + 1
  return (false, cyc)

def readBody (h : JITHandle) : IO Bytes := do
  let mut out : Bytes := []
  for a in [0:800] do
    out := out ++ [(← readByte h a).toUInt8]
  return out

structure Result where
  counter : Nat
  body : Bytes
  cycles : Nat
  finished : Bool
  rdOk : Bool

def fullRun (h : JITHandle) (P S : Bytes) (layer tree leaf : Nat) (x : List Nat) (c : Nat) : IO Result := do
  loadPS h P S
  loadDigits h x c
  startRun h layer tree leaf
  let (fin, cyc) ← runToDone h 400000
  JIT.eval h
  let ctr := (← JIT.getOutput h 3).toNat
  let ok := (← JIT.getOutput h 4) != 0
  let body ← readBody h
  return { counter := ctr, body, cycles := cyc, finished := fin, rdOk := ok }

def mark (b : Bool) : String := if b then "✓" else "✗"

def main : IO UInt32 := do
  IO.println "=== wotsSignHW (JIT) vs the reference wotsSign / chain ==="
  let sim ← wotsSignTopPriv.Sim.load
  let h := sim.handle
  JIT.reset h
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let P := testP S
  let mut ok := true
  let mut nDig0 := 0
  let mut nDig15 := 0
  -- ---- real cases: position, message, counter and digits from the reference
  let msg (k : Nat) : Bytes := (List.range 20).map fun i => (i * 7 + k * 31 + 5).toUInt8
  let real : List (String × Nat × Nat × Nat × Nat) :=
    [("(0,0,0)", 0, 0, 0, 1), ("(0,3,17)", 0, 3, 17, 2), ("(1,5,31)", 1, 5, 31, 3),
     ("(2,0,0)", 2, 0, 0, 4), ("(2,0,1023)", 2, 0, 1023, 5)]
  for (name, layer, tree, leaf, k) in real do
    let M := msg k
    match wotsCounter P layer tree leaf M 100000 0, wotsSign P S layer tree leaf M with
    | some (c, x), some sigRef =>
      let r ← fullRun h P S layer tree leaf x c
      let good := r.finished && r.rdOk && accepts c (sigRef.drop 4) r.counter r.body && sigRef.take 4 == be 4 r.counter
      nDig0 := nDig0 + (x.filter (· == 0)).length
      nDig15 := nDig15 + (x.filter (· == 15)).length
      IO.println s!"  {mark good} real {name} counter={c} digit sum={x.sum}: {r.cycles} cycles, {x.foldl (· + ·) 0} chain steps"
      ok := ok && good
    | _, _ => IO.println s!"  ✗ real {name}: reference found no counter"; ok := false
  -- ---- forced digit vectors (no digit-sum constraint in this unit)
  let forced : List (String × List Nat) :=
    [("all 0", List.replicate 40 0), ("all 15", List.replicate 40 15),
     ("ramp i mod 16", (List.range 40).map (· % 16)), ("alternating 0/15", (List.range 40).map fun i => if i % 2 == 0 then 0 else 15),
     ("one 15 at 39, rest 0", (List.range 40).map fun i => if i == 39 then 15 else 0),
     ("one 15 at 0, rest 0", (List.range 40).map fun i => if i == 0 then 15 else 0)]
  for (name, x) in forced do
    let r ← fullRun h P S 2 0 9 x 77
    let want := refBody P S 2 0 9 x
    let good := r.finished && r.rdOk && accepts 77 want r.counter r.body
    nDig0 := nDig0 + (x.filter (· == 0)).length
    nDig15 := nDig15 + (x.filter (· == 15)).length
    IO.println s!"  {mark good} forced {name}: {r.cycles} cycles, {x.foldl (· + ·) 0} chain steps"
    ok := ok && good
  let covered := nDig0 > 0 && nDig15 > 0
  IO.println s!"  {mark covered} coverage: digit 0 used {nDig0} times, digit 15 used {nDig15} times"
  ok := ok && covered
  -- ---- meta-controls: the acceptance predicate itself
  let x0 := (List.range 40).map (· % 16)
  let good0 := refBody P S 2 0 9 x0
  let flip (b : Bytes) (i : Nat) : Bytes := b.set i (b.getD i 0 ^^^ 1)
  let swapped := (good0.drop 20).take 20 ++ good0.take 20 ++ good0.drop 40
  let metas : List (String × Bool) :=
    [("accepts the unmutated signature", accepts 77 good0 77 good0),
     ("rejects first byte flipped", !accepts 77 good0 77 (flip good0 0)),
     ("rejects middle byte flipped", !accepts 77 good0 77 (flip good0 400)),
     ("rejects last byte flipped", !accepts 77 good0 77 (flip good0 799)),
     ("rejects wrong counter", !accepts 77 good0 78 good0),
     ("rejects short body", !accepts 77 good0 77 (good0.take 799)),
     ("rejects long body", !accepts 77 good0 77 (good0 ++ [0])),
     ("rejects two values swapped", !accepts 77 good0 77 swapped),
     ("mutated copies differ from the original", swapped != good0)]
  for (n, g) in metas do
    IO.println s!"  {mark g} meta: predicate {n}"
    ok := ok && g
  -- ---- negative controls on the hardware
  let base ← fullRun h P S 2 0 9 x0 77
  let baseOk := accepts 77 good0 base.counter base.body
  -- one digit changed (ramp digit 5 -> 6)
  let x1 := x0.set 5 6
  let r1 ← fullRun h P S 2 0 9 x1 77
  let c1 := !accepts 77 good0 r1.counter r1.body && accepts 77 (refBody P S 2 0 9 x1) r1.counter r1.body
  IO.println s!"  {mark (baseOk && c1)} control: one digit changed -> output differs from the original and matches the reference for the changed digits"
  ok := ok && baseOk && c1
  -- one bit of S flipped
  let S' := S.set 7 (S.getD 7 0 ^^^ 0x10)
  let r2 ← fullRun h P S' 2 0 9 x0 77
  let c2 := !accepts 77 good0 r2.counter r2.body && accepts 77 (refBody P S' 2 0 9 x0) r2.counter r2.body
  IO.println s!"  {mark c2} control: one bit of S flipped -> output differs and matches the reference for the flipped S"
  ok := ok && c2
  -- another leaf
  let r3 ← fullRun h P S 2 0 10 x0 77
  let c3 := !accepts 77 good0 r3.counter r3.body && accepts 77 (refBody P S 2 0 10 x0) r3.counter r3.body
  IO.println s!"  {mark c3} control: leaf 9 -> 10 changes the output and matches the reference"
  ok := ok && c3
  -- read gating: while busy, rdOk low and rdData 0, even where the memory holds secrets
  loadPS h P S; loadDigits h x0 77; startRun h 2 0 9
  let mut busyReads := true
  let mut sawNonzeroCandidate := false
  for i in [0:3000] do
    JIT.eval h; JIT.tick h
    if i % 500 == 499 then
      let rd ← readByte h (i % 800)
      let okb ← JIT.getOutput h 4
      busyReads := busyReads && rd == 0 && okb == 0
      sawNonzeroCandidate := sawNonzeroCandidate || good0.getD (i % 800) 0 != 0
  let busyNow := (← JIT.getOutput h 0) != 0
  IO.println s!"  {mark (busyReads && busyNow)} control: rdOk low and rdData 0 on 6 reads in the middle of a run (still busy: {busyNow})"
  ok := ok && busyReads && busyNow
  -- reset mid-run: rdOk low, reads 0 afterwards, then a clean run is correct
  JIT.reset h; JIT.eval h
  let busyAfter := (← JIT.getOutput h 0) != 0
  let mut zeros := true
  for a in [0, 1, 19, 20, 399, 799] do
    zeros := zeros && (← readByte h a) == 0
  let okAfter := (← JIT.getOutput h 4) != 0
  let r4 ← fullRun h P S 2 0 9 x0 77
  let c4 := !busyAfter && zeros && !okAfter && accepts 77 good0 r4.counter r4.body
  IO.println s!"  {mark c4} control: reset mid-run -> idle, rdOk low, reads 0, then a clean run matches"
  ok := ok && c4
  -- a new start clears rdOk and the read data
  loadPS h P S; loadDigits h x0 77; startRun h 2 0 9
  JIT.eval h
  let okStart := (← JIT.getOutput h 4) != 0
  let rdStart ← readByte h 0
  let (fin5, _) ← runToDone h 400000
  JIT.eval h
  let okEnd := (← JIT.getOutput h 4) != 0
  let c5 := !okStart && rdStart == 0 && fin5 && okEnd
  IO.println s!"  {mark c5} control: rdOk is low right after start and high after done"
  ok := ok && c5
  IO.println s!"  note: the memory is not zeroed by reset or by the next start in this unit; rdData is gated (notes/pqc/signer-plan.md)"
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.WotsSignHWJIT
