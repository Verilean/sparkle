import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped
import Sparkle.Gaa.GenPExamples
import Tests.Gaa.GenJitTest

/-!
  GAA unit D (part 2): the circuits made by `gaa_circuitP` run through the JIT (`#sim`) and compared,
  cycle by cycle, with the `cycleP` iterate of the same rule system.  Output at step `t` must be
  `sys.out.denote (state t) (input t)`.

  The port-1 effects are checked in hardware by counting, in the reference run, the cycles where
  * two rules fire (`fwd`: the forwarded guard `x@1 == k` holds; `ow`: W0 then W1 on one register),
  * and the end state of `cycleP` differs from the stage (a) `cycle` of the same rules with the
    ports erased (the same rules would give another result without ports).
-/

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.GenPExamples
open Tests.Gaa.GenJitTest (mkIn ofTbl toTbl Tbl lcg rands cycles)

namespace Tests.Gaa.GenPJitTest

#sim fwdSig
#sim owSig

def nats {Γ : List Nat} (s : St Γ) : List Nat :=
  (List.finRange Γ.length).map fun i => (s i).toNat

/-- Reference run: inputs from `mk step state`, outputs, cycles with two rules firing, cycles where
the ported end state differs from the stage (a) `cycle` of the erased rules. -/
def refRunP {Γ Δ : List Nat} {w : Nat} (sys : SysP Γ Δ w) (n : Nat)
    (mk : Nat → St Γ → List Nat) : List (List Nat) × List (BitVec w) × Nat × Nat :=
  let (_, ins, outs, multi, diff) := (List.range n).foldl
    (fun (acc : Tbl × List (List Nat) × List (BitVec w) × Nat × Nat) t =>
      let (tbl, ins, outs, multi, diff) := acc
      let s : St Γ := Tests.Gaa.GenJitTest.ofTbl tbl
      let vals := mk t s
      let x := mkIn Δ vals
      let s' := cycleP sys.sched s x
      (toTbl s', ins ++ [vals], outs ++ [sys.out.denote s x],
        if (firedP sys.sched s x).length ≥ 2 then multi + 1 else multi,
        if nats s' != nats (cycle (sys.sched.map RuleP.erase) s x) then diff + 1 else diff))
    (toTbl sys.init, [], [], 0, 0)
  (ins, outs, multi, diff)

/-- `fwd`: half of the cycles offer `k = x + 1` (the forwarded guard holds), the others a random `k`. -/
def fwdMk (t : Nat) (s : St fwdΓ) : List Nat :=
  let r := (rands 23 cycles).getD t 0
  if r % 2 == 0 then [((s ⟨0, by decide⟩).toNat + 1) % 16] else [(r / 2) % 16]

def owMk (t : Nat) (_ : St owΓ) : List Nat :=
  let r := (rands 29 cycles).getD t 0
  [r % 2, (r / 2) % 2]

private def check (name : String) (ok : IO.Ref Bool) (t : Nat) (got want : Nat) : IO Unit := do
  if got != want then
    IO.println s!"  ✗ {name} cycle {t}: got {got}, expected {want}"
    ok.set false

def runFwd (ok : IO.Ref Bool) : IO Unit := do
  let (ins, want, multi, diff) := refRunP fwdSys cycles fwdMk
  let sim ← fwdSig.Sim.load
  let mut t := 0
  for (vals, w) in ins.zip want do
    let inp : fwdSig.Sim.SimInput := { _gen_k := BitVec.ofNat 4 (vals.getD 0 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "fwd" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  fwd: {cycles} cycles compared, {multi} cycles with the forwarded guard firing (two rules), {diff} cycles differing from the erased stage (a) cycle"
  if multi < 8 || diff < 8 then
    IO.println "  ✗ fwd: fewer than 8 forwarded-guard cycles"
    ok.set false

def runOw (ok : IO.Ref Bool) : IO Unit := do
  let (ins, want, multi, diff) := refRunP owSys cycles owMk
  let sim ← owSig.Sim.load
  let mut t := 0
  for (vals, w) in ins.zip want do
    let inp : owSig.Sim.SimInput :=
      { _gen_ea := BitVec.ofNat 1 (vals.getD 0 0), _gen_eb := BitVec.ofNat 1 (vals.getD 1 0) }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    check "ow" ok t o.out.toNat w.toNat
    t := t + 1
  sim.destroy
  IO.println s!"  ow: {cycles} cycles compared, {multi} cycles with W0 and W1 on one register, {diff} cycles differing from the erased stage (a) cycle"
  if multi < 8 || diff < 8 then
    IO.println "  ✗ ow: fewer than 8 two-write cycles"
    ok.set false

def main : IO UInt32 := do
  IO.println "=== GAA ported circuits: JIT vs cycleP iterate ==="
  let ok ← IO.mkRef true
  runFwd ok
  runOw ok
  if ← ok.get then
    IO.println "ALL PASS"
    return 0
  else
    IO.println "FAILED"
    return 1

end Tests.Gaa.GenPJitTest
