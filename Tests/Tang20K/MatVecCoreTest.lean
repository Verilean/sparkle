/-
  JIT simulation of the Tang Nano 20K matrix–vector core against the spec
  `matvecList` (notes/tang20k/bitlinear-plan.md §5).

  Ports after `#sim`: inputs wAddr 0, wData 1, wEn 2, xAddr 3, xData 4,
  xEn 5, start 6, yAddr 7; outputs busy 0, done 1, yData 2, cycles 3.

  For each case: write the 1024 weight bytes and the 64 x bytes, pulse
  `start`, wait for `done` (bounded), read y[0..63], compare every value with
  the spec, and check the cycle count.  This is simulation of the core only;
  it says nothing about the UART layer or the board.
-/
import IP.Tang20K.MatVecSpec
import IP.Tang20K.MatVecCore
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Tang20K.MatVec

namespace Sparkle.Tests.Tang20K.MatVecCoreTest

def coreTop (wAddr : Signal defaultDomain (BitVec 10)) (wData : Signal defaultDomain (BitVec 8))
    (wEn : Signal defaultDomain Bool) (xAddr : Signal defaultDomain (BitVec 6))
    (xData : Signal defaultDomain (BitVec 8)) (xEn : Signal defaultDomain Bool)
    (start : Signal defaultDomain Bool) (yAddr : Signal defaultDomain (BitVec 6)) :
    CoreOut defaultDomain :=
  matVecCore wAddr wData wEn xAddr xData xEn start yAddr

#sim coreTop

#synthesizeVerilog coreTop

/-- The expected run length from `start` seen to `done` read high (plan §3). -/
def expectedCycles : Nat := 4097

def maxWait : Nat := 10000

/-- Pack 64 rows of 64 codes into the 1024 weight bytes. -/
def packW (W : List (List Nat)) : List Nat :=
  W.flatMap fun row =>
    (List.range 16).map fun q =>
      (List.range 4).foldl (fun b r => b ||| ((row.getD (4 * q + r) 0 % 4) <<< (2 * r))) 0

/-- Deterministic pseudo-random numbers (LCG), for seeded cases. -/
def lcg (seed n : Nat) : List Nat :=
  (List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let s := (acc.2 * 1103515245 + 12345) % 2147483648
    (acc.1 ++ [s / 65536], s)) ([], seed) |>.1

def matOf (f : Nat → Nat → Nat) : List (List Nat) :=
  (List.range 64).map fun i => (List.range 64).map fun j => f i j

def signed16 (v : Nat) : Int := if v ≥ 32768 then (v : Int) - 65536 else v

def main : IO Unit := do
  IO.println "=== Tang20K matvec core vs spec (JIT) ==="
  let sim ← coreTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let si (idx : Nat) (v : Nat) : IO Unit := JIT.setInput h idx.toUInt32 (UInt64.ofNat v)
  let mut ok := true
  -- a run: load W (if given) and x, start, wait, read y
  let run (W : Option (List (List Nat))) (x : List Int) : IO (Option (Nat × List Int)) := do
    if let some W := W then
      for (b, a) in (packW W).zip (List.range 1024) do
        si 0 a; si 1 b; si 2 1; JIT.evalTick h
      si 2 0
    for (v, a) in x.zip (List.range 64) do
      si 3 a; si 4 (Int.toNat (v % 256)); si 5 1; JIT.evalTick h
    si 5 0
    si 6 1; JIT.evalTick h; si 6 0
    let mut cyc := 1
    let mut seen := false
    while cyc < maxWait do
      JIT.eval h
      if (← JIT.getOutput h 1) != 0 then seen := true; break
      JIT.evalTick h; cyc := cyc + 1
    if !seen then return none
    let cycles := (← JIT.getOutput h 3).toNat
    let mut ys := []
    for a in List.range 64 do
      si 7 a; JIT.eval h
      ys := ys ++ [signed16 (← JIT.getOutput h 2).toNat]
    return some (cycles, ys)
  let check (label : String) (W : List (List Nat)) (x : List Int) (load : Bool := true) : IO Bool := do
    let some (cycles, ys) ← run (if load then some W else none) x
      | IO.println s!"  ✗ {label}: no done within {maxWait} cycles"; return false
    let exp := matvecList W x
    let good := ys == exp && cycles == expectedCycles
    IO.println s!"  {if good then "✓" else "✗"} {label}: cycles {cycles}, y[0..3] = {ys.take 4}"
    unless good do
      IO.println s!"      expected cycles {expectedCycles}, y[0..3] = {exp.take 4}"
      let bad := (ys.zip exp).zip (List.range 64) |>.filter (fun ((a, b), _) => a != b) |>.take 4
      IO.println s!"      first mismatches (got, exp, i): {bad}"
    return good
  let all (v : Int) : List Int := List.replicate 64 v
  ok := (← check "zero matrix" (matOf fun _ _ => 1) (all 77)) && ok
  ok := (← check "all +1, x = -128 (-8192)" (matOf fun _ _ => 2) (all (-128))) && ok
  ok := (← check "all -1, x = -128 (+8192)" (matOf fun _ _ => 0) (all (-128))) && ok
  ok := (← check "all +1, x = 127 (8128)" (matOf fun _ _ => 2) (all 127)) && ok
  ok := (← check "code 3 everywhere (0)" (matOf fun _ _ => 3) (all 100)) && ok
  ok := (← check "identity, x = j - 32" (matOf fun i j => if i == j then 2 else 1)
    ((List.range 64).map fun (j : Nat) => (j : Int) - 32)) && ok
  ok := (← check "alternating signs per row" (matOf fun i j => if (i + j) % 2 == 0 then 2 else 0)
    ((List.range 64).map fun j => if j % 3 == 0 then -128 else 127)) && ok
  for seed in [1, 2, 3] do
    let codes := lcg seed 4096
    let W := matOf fun i j => codes.getD (64 * i + j) 0 % 4
    let x := (lcg (seed + 100) 64).map fun v => (v % 256 : Nat) - (128 : Int)
    ok := (← check s!"seeded random {seed}" W x) && ok
    -- the same inputs again, without reloading the weights
    ok := (← check s!"seeded random {seed}, repeated run" W x (load := false)) && ok
  -- weight change between runs
  let x := (List.range 64).map fun (j : Nat) => (j : Int) * 2 - 64
  ok := (← check "before weight change" (matOf fun _ j => if j < 32 then 2 else 0) x) && ok
  ok := (← check "after weight change" (matOf fun i _ => if i < 32 then 0 else 2) x) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.Tang20K.MatVecCoreTest
