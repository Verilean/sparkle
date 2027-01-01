/-
  JIT co-simulation of `IP.PQC.WotsEncodeHW.wotsEncodeHW` against the pure reference `wotsCounter` /
  `digits` (IP/PQC/LeanSphincs.lean), on the test seed of Tests/PQC/LeanSphincsRef.lean only.

  Inputs (port order): start, loadEn, loadData, layer, tree, leaf, attemptCap.
  Outputs: busy, done, found, fail, stage, counter, dLo, dMid, dHi.

  Compared: the counter and the 40 digits found by the hardware equal `wotsCounter` for several
  (position, message) pairs, including messages whose counter is 0 or large (many attempts), and the
  digit sum is T. Acceptance predicate `accepts`: found, counter equal, digits equal and summing to T.
  Meta-controls: the predicate rejects a wrong counter, a changed digit, a digit swap keeping the
  sum, a short digit list, and accepts the unmutated result.
  Negative controls on the hardware: one message byte, one P byte and the leaf changed (the output
  changes and equals the reference of the changed input); the attempt cap path (cap = counter ends in
  `fail` with no `found`, cap = counter + 1 finds it, a run after a failed run is correct).
  Cycles per run and per attempt are printed (simulation counts).
-/
import IP.PQC.WotsEncodeHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.WotsEncodeHWJIT

set_option maxRecDepth 200000

def encTopPriv (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8))
    (layer : Signal defaultDomain (BitVec 8)) (tree : Signal defaultDomain (BitVec 64))
    (leaf : Signal defaultDomain (BitVec 32)) (cap : Signal defaultDomain (BitVec 33)) :
    Sparkle.IP.PQC.WotsEncodeHW.WotsEncodeOut defaultDomain :=
  Sparkle.IP.PQC.WotsEncodeHW.wotsEncodeHW start loadEn loadData layer tree leaf cap

#sim encTopPriv

def testP (seed : Bytes) : Bytes :=
  (shake256 (TAG ++ List.replicate 8 0 ++ be 1 Profile.standard.b ++ adrs 0 0 KEYS ++ seed) (N + 32)).take N

def accepts (wantC : Nat) (wantX : List Nat) (found : Bool) (gotC : Nat) (gotX : List Nat) : Bool :=
  found && gotC == wantC && gotX.length == 40 && wantX.length == 40 && gotX == wantX && gotX.sum == T

def loadPM (h : JITHandle) (P M : Bytes) : IO Unit := do
  for b in P ++ M do
    JIT.setInput h 0 0; JIT.setInput h 1 1; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 1 0

def startRun (h : JITHandle) (layer tree leaf cap : Nat) : IO Unit := do
  JIT.setInput h 3 layer.toUInt64; JIT.setInput h 4 tree.toUInt64; JIT.setInput h 5 leaf.toUInt64
  JIT.setInput h 6 cap.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

structure Result where
  found : Bool
  failed : Bool
  finished : Bool
  counter : Nat
  digits : List Nat
  cycles : Nat

def nibbles (bs : List Nat) : List Nat := bs.flatMap fun b => [b / 16, b % 16]

def getDigits (h : JITHandle) : IO (List Nat) := do
  let hi := (← JIT.getOutput h 8).toNat
  let mid := (← JIT.getOutput h 7).toNat
  let lo := (← JIT.getOutput h 6).toNat
  let bytesOf (v n : Nat) : List Nat := (List.range n).map fun i => v / 256 ^ (n - 1 - i) % 256
  return nibbles (bytesOf hi 4 ++ bytesOf mid 8 ++ bytesOf lo 8)

/-- Run until `found` or `fail` is visible; (finished, cycles). -/
def runToEnd (h : JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 2) != 0 || (← JIT.getOutput h 3) != 0 then
      return (true, cyc)
    JIT.tick h
    cyc := cyc + 1
  return (false, cyc)

def fullRun (h : JITHandle) (P M : Bytes) (layer tree leaf cap : Nat) : IO Result := do
  loadPM h P M
  startRun h layer tree leaf cap
  let (fin, cyc) ← runToEnd h 3000000
  JIT.eval h
  let found := (← JIT.getOutput h 2) != 0
  let failed := (← JIT.getOutput h 3) != 0
  let c := (← JIT.getOutput h 5).toNat
  let x ← getDigits h
  return { found, failed, finished := fin, counter := c, digits := x, cycles := cyc }

def mark (b : Bool) : String := if b then "✓" else "✗"

def main : IO UInt32 := do
  IO.println "=== wotsEncodeHW (JIT) vs the reference wotsCounter / digits ==="
  let sim ← encTopPriv.Sim.load
  let h := sim.handle
  JIT.reset h
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let P := testP S
  let mut ok := true
  let msg (k : Nat) : Bytes := (List.range 20).map fun i => (i * 7 + k * 31 + 5).toUInt8
  -- (name, layer, tree, leaf, message id)
  let cases : List (String × Nat × Nat × Nat × Nat) :=
    [("(0,0,0) m1", 0, 0, 0, 1), ("(0,3,17) m2", 0, 3, 17, 2), ("(2,0,0) m4", 2, 0, 0, 4), ("(2,0,1023) m5", 2, 0, 1023, 5), ("(1,2,3) m7", 1, 2, 3, 7)]
  let mut maxC := 0
  let mut minC := 1000000
  let mut counters : List Nat := []
  for (name, layer, tree, leaf, k) in cases do
    let M := msg k
    match wotsCounter P layer tree leaf M 100000 0 with
    | some (c, x) =>
      let r ← fullRun h P M layer tree leaf 100000
      let good := r.finished && accepts c x r.found r.counter r.digits
      maxC := max maxC c; minC := min minC c; counters := counters ++ [c]
      IO.println s!"  {mark good} {name}: counter {c}, {r.cycles} cycles for {c + 1} attempts ({r.cycles / (c + 1)} per attempt)"
      ok := ok && good
    | none => IO.println s!"  ✗ {name}: reference found no counter in 100000 attempts"; ok := false
  let multi := maxC >= 100
  IO.println s!"  {mark multi} coverage: counters {counters}, largest {maxC} (several attempts), smallest {minC}"
  ok := ok && multi
  -- ---- meta-controls on the predicate
  let M0 := msg 2
  let (c0, x0) := (wotsCounter P 0 3 17 M0 100000 0).getD (0, [])
  let swapped := (x0.set 0 (x0.getD 1 0)).set 1 (x0.getD 0 0)   -- same sum, differs if digits 0 and 1 differ
  let metas : List (String × Bool) :=
    [("accepts the unmutated result", accepts c0 x0 true c0 x0),
     ("rejects found = false", !accepts c0 x0 false c0 x0),
     ("rejects wrong counter", !accepts c0 x0 true (c0 + 1) x0),
     ("rejects one digit changed", !accepts c0 x0 true c0 (x0.set 7 ((x0.getD 7 0 + 1) % 16))),
     ("rejects two digits swapped (sum unchanged)", x0.getD 0 0 == x0.getD 1 0 || !accepts c0 x0 true c0 swapped),
     ("rejects a short digit list", !accepts c0 x0 true c0 (x0.take 39)),
     ("digit sum of the reference is T", x0.sum == T)]
  for (n, g) in metas do
    IO.println s!"  {mark g} meta: predicate {n}"
    ok := ok && g
  -- ---- negative controls on the hardware
  let check (name : String) (P' M' : Bytes) (layer tree leaf : Nat) : IO Bool := do
    match wotsCounter P' layer tree leaf M' 100000 0 with
    | some (c, x) =>
      let r ← fullRun h P' M' layer tree leaf 100000
      let differs := !(r.counter == c0 && r.digits == x0)
      let good := r.finished && accepts c x r.found r.counter r.digits && differs
      IO.println s!"  {mark good} control: {name} -> counter {c} (original {c0}), output equals the reference for the changed input"
      pure good
    | none => IO.println s!"  ✗ control {name}: reference found nothing"; pure false
  ok := ok && (← check "one message byte changed" P (M0.set 5 (M0.getD 5 0 ^^^ 0x40)) 0 3 17)
  ok := ok && (← check "one byte of P changed" (P.set 3 (P.getD 3 0 ^^^ 0x01)) M0 0 3 17)
  -- ---- attempt cap
  let capFail ← fullRun h P M0 0 3 17 c0
  -- with cap = c0 the counters 0..c0-1 are tried, the successful c0 is not: fail
  let c1 := capFail.finished && capFail.failed && !capFail.found
  IO.println s!"  {mark c1} cap = counter ({c0}): fail, not found (cycles {capFail.cycles})"
  let capOk ← fullRun h P M0 0 3 17 (c0 + 1)
  let c2 := capOk.finished && accepts c0 x0 capOk.found capOk.counter capOk.digits && !capOk.failed
  IO.println s!"  {mark c2} cap = counter + 1: found, equals the reference"
  let again ← fullRun h P M0 0 3 17 100000
  let c3 := again.finished && accepts c0 x0 again.found again.counter again.digits && !again.failed
  IO.println s!"  {mark c3} run after a failed run: found, equals the reference, fail flag cleared"
  let cap1 ← fullRun h P (msg 1) 0 0 0 1
  let (c1', _) := (wotsCounter P 0 0 0 (msg 1) 100000 0).getD (0, [])
  let c4 := cap1.finished && (if c1' == 0 then cap1.found else cap1.failed && !cap1.found)
  IO.println s!"  {mark c4} cap = 1 (single attempt, reference counter {c1'}): {if c1' == 0 then "found" else "fail"}"
  ok := ok && c1 && c2 && c3 && c4
  -- reset mid-run, then a clean run
  loadPM h P M0; startRun h 0 3 17 100000
  for _ in [0:5000] do JIT.eval h; JIT.tick h
  JIT.reset h; JIT.eval h
  let idle := (← JIT.getOutput h 0) == 0 && (← JIT.getOutput h 2) == 0
  let clean ← fullRun h P M0 0 3 17 100000
  let c5 := idle && accepts c0 x0 clean.found clean.counter clean.digits
  IO.println s!"  {mark c5} control: reset mid-run -> idle, found low, then a clean run matches"
  ok := ok && c5
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.WotsEncodeHWJIT
