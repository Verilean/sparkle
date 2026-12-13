import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped
import Sparkle.Gaa.GenExamples

/-!
  GAA unit A: the circuits made by `gaa_circuit` run through the JIT (`#sim`) and are
  compared, cycle by cycle, with the `cycle` iterate computed in Lean from the same rule
  systems.  The output of the circuit at step `t` must be `sys.out.denote (state t) (input t)`.
-/

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

namespace Tests.Gaa.GenJitTest

#sim counterSig
#sim gcdSig
#sim pairSig
#sim mfSig

/-- The input valuation `vals` (one number per input, in order). -/
def mkIn (Δ : List Nat) (vals : List Nat) : In Δ := fun j => BitVec.ofNat _ (vals.getD j.val 0)

/-- A state kept as a table (iterating `cycle` on closures would re-evaluate every earlier
cycle on every read: exponential in the number of cycles). -/
abbrev Tbl := List (Σ w : Nat, BitVec w)

def ofTbl {Γ : List Nat} (tbl : Tbl) : St Γ := fun i =>
  if h : (tbl.getD i.val ⟨0, 0#0⟩).1 = Γ.get i then h ▸ (tbl.getD i.val ⟨0, 0#0⟩).2
  else BitVec.ofNat _ 0

def toTbl {Γ : List Nat} (s : St Γ) : Tbl :=
  (List.finRange Γ.length).map fun i => ⟨Γ.get i, s i⟩

/-- Reference: outputs of the `cycle` iterate, and the number of cycles in which at least two
rules fire. -/
def refRun {Γ Δ : List Nat} {w : Nat} (sys : Sys Γ Δ w) (ins : List (List Nat)) :
    List (BitVec w) × Nat :=
  let (_, outs, multi) := ins.foldl
    (fun (acc : Tbl × List (BitVec w) × Nat) vals =>
      let (tbl, outs, multi) := acc
      let s : St Γ := ofTbl tbl
      let x := mkIn Δ vals
      (toTbl (cycle sys.sched s x), outs ++ [sys.out.denote s x],
        if (fired sys.sched s x).length ≥ 2 then multi + 1 else multi))
    (toTbl sys.init, [], 0)
  (outs, multi)

/-- A small deterministic generator of varied stimuli. -/
def lcg (n : Nat) : Nat := (n * 1103515245 + 12345) % 2147483648

def rands (seed : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => let s := lcg seed; (s / 65536) :: rands s k

def cycles : Nat := 64

def counterIns : List (List Nat) :=
  (rands 7 cycles).map fun r => [r % 2, (r / 2) % 2]

def gcdIns : List (List Nat) :=
  ((List.range cycles).zip (rands 11 cycles)).map fun (t, r) =>
    let load := if t = 0 ∨ t = 20 ∨ t = 41 then 1 else 0
    [load, 1 + r % 255, 1 + (r / 256) % 255]

def mfIns : List (List Nat) :=
  (rands 17 cycles).map fun r => [r % 2, (r / 2) % 2]

def pairIns : List (List Nat) :=
  (rands 13 cycles).map fun r => [r % 2, (r / 2) % 2, (r / 4) % 2, (r / 8) % 256]

private def check (name : String) (ok : IO.Ref Bool) (t : Nat) (got want : Nat) : IO Unit := do
  if got != want then
    IO.println s!"  ✗ {name} cycle {t}: got {got}, expected {want}"
    ok.set false

def runCounter (ok : IO.Ref Bool) : IO Unit := do
  let (want, _) := refRun counterSys counterIns
  let sim ← counterSig.Sim.load
  let mut t := 0
  for (vals, w) in counterIns.zip want do
    let inp : counterSig.Sim.SimInput :=
      { _gen_inc := BitVec.ofNat 1 (vals.getD 0 0), _gen_dec := BitVec.ofNat 1 (vals.getD 1 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "counter" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  counter: {cycles} cycles compared"

def runGcd (ok : IO.Ref Bool) : IO Unit := do
  let (want, _) := refRun gcdSys gcdIns
  IO.println s!"  gcd ref done ({want.length})"
  (← IO.getStdout).flush
  let sim ← gcdSig.Sim.load
  IO.println "  gcd loaded"
  (← IO.getStdout).flush
  let mut t := 0
  for (vals, w) in gcdIns.zip want do
    let inp : gcdSig.Sim.SimInput :=
      { _gen_load := BitVec.ofNat 1 (vals.getD 0 0), _gen_ia := BitVec.ofNat 8 (vals.getD 1 0)
        _gen_ib := BitVec.ofNat 8 (vals.getD 2 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "gcd" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  gcd: {cycles} cycles compared"

def runPair (ok : IO.Ref Bool) : IO Unit := do
  let (want, multi) := refRun pairSys pairIns
  let sim ← pairSig.Sim.load
  let mut t := 0
  for (vals, w) in pairIns.zip want do
    let inp : pairSig.Sim.SimInput :=
      { _gen_ea := BitVec.ofNat 1 (vals.getD 0 0), _gen_eb := BitVec.ofNat 1 (vals.getD 1 0)
        _gen_ec := BitVec.ofNat 1 (vals.getD 2 0), _gen_d := BitVec.ofNat 8 (vals.getD 3 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "pair" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  pair: {cycles} cycles compared, {multi} cycles with two rules firing"
  if multi < 4 then
    IO.println "  ✗ pair: fewer than 4 cycles with two firing rules"
    ok.set false

def runMf (ok : IO.Ref Bool) : IO Unit := do
  let (want, multi) := refRun mfSys mfIns
  let sim ← mfSig.Sim.load
  let mut t := 0
  for (vals, w) in mfIns.zip want do
    let inp : mfSig.Sim.SimInput :=
      { _gen_ea := BitVec.ofNat 1 (vals.getD 0 0), _gen_eb := BitVec.ofNat 1 (vals.getD 1 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "mf" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  mf: {cycles} cycles compared, {multi} cycles with two rules firing"
  if multi < 4 then
    IO.println "  ✗ mf: fewer than 4 cycles with two firing rules"
    ok.set false

def main : IO UInt32 := do
  IO.println "=== GAA generated circuits: JIT vs cycle iterate ==="
  let ok ← IO.mkRef true
  runCounter ok
  runGcd ok
  runPair ok
  runMf ok
  if ← ok.get then
    IO.println "ALL PASS"
    return 0
  else
    IO.println "FAILED"
    return 1

end Tests.Gaa.GenJitTest
