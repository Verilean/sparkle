import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped
import Sparkle.Gaa.MethodsPipeGen
import Sparkle.Gaa.MethodsRulesPipe
import Tests.Gaa.MethodsTest

/-!
  GAA unit E: the generated pipeline circuits (`pipeSig`: flattened methods with ports; `pipeSig0`:
  the same rules with every port at 0) run through the JIT and compared, cycle by cycle, with the
  `cycleP` iterate of the same schedule (`sys.out.denote (state t) (input t)`), and the controls of
  `notes/gaa/methods-design.md` §6.5 read off the circuit's own outputs:
  * sustained input and output: one `out_ok` per cycle after the warm-up (ported), half that with
    every port at 0;
  * back-pressure: `outReady` low, `in_ok` goes low once both FIFOs are full (8 items);
  * the data leaving is `g` of the data that entered, in order.
-/

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Methods Sparkle.Gaa.Methods.Pipe
open Sparkle.Gaa.Methods.Surface (pipeRules)
open Tests.Gaa.MethodsTest (Run run sustained noReady releaseAt12 randIn conserved g')

namespace Tests.Gaa.MethodsJitTest

#sim pipeSig
#sim pipeSig0
#sim pipeRules

/-- The reference observations `outE.denote (state t) (input t)` of `sc` on a script, as numbers. -/
def refOuts (sc : List (RuleP ΓP ΔP)) (n : Nat) (inp : Nat → Bool × Nat × Bool) : List Nat :=
  ((List.range n).foldl (fun (acc : Tests.Gaa.MethodsTest.Tbl × List Nat) t =>
    let (iv, d, rdy) := inp t
    let x := Tests.Gaa.MethodsTest.mkIn iv d rdy
    let s := Tests.Gaa.MethodsTest.ofTbl acc.1
    (Tests.Gaa.MethodsTest.toTbl (cycleP sc s x), acc.2 ++ [(outE.denote s x).toNat]))
    (Tests.Gaa.MethodsTest.empty12, [])).2

/-- Bit `k` of the observation word. -/
def bit (o : Nat) (k : Nat) : Bool := (o / 2 ^ k) % 2 == 1

/-- Run `pipeSig` (ported) or `pipeSig0` on a script; the observations per cycle. -/
def jitOuts (ported : Bool) (n : Nat) (inp : Nat → Bool × Nat × Bool) : IO (List Nat) := do
  let mut outs : List Nat := []
  if ported then
    let sim ← pipeSig.Sim.load
    for t in List.range n do
      let (iv, d, rdy) := inp t
      let i : pipeSig.Sim.SimInput :=
        { _gen_inValid := if iv then 1#1 else 0#1, _gen_inData := BitVec.ofNat 32 d,
          _gen_outReady := if rdy then 1#1 else 0#1 }
      Sparkle.Core.Sim.Sim.step sim i
      let o ← Sparkle.Core.Sim.Sim.read sim
      outs := outs ++ [o.out.toNat]
    sim.destroy
  else
    let sim ← pipeSig0.Sim.load
    for t in List.range n do
      let (iv, d, rdy) := inp t
      let i : pipeSig0.Sim.SimInput :=
        { _gen_inValid := if iv then 1#1 else 0#1, _gen_inData := BitVec.ofNat 32 d,
          _gen_outReady := if rdy then 1#1 else 0#1 }
      Sparkle.Core.Sim.Sim.step sim i
      let o ← Sparkle.Core.Sim.Sim.read sim
      outs := outs ++ [o.out.toNat]
    sim.destroy
  return outs

/-- Run the circuit of the surface version (`rules do` with instances, shared subterms) on a script. -/
def jitOutsSurface (n : Nat) (inp : Nat → Bool × Nat × Bool) : IO (List Nat) := do
  let mut outs : List Nat := []
  let sim ← pipeRules.Sim.load
  for t in List.range n do
    let (iv, d, rdy) := inp t
    let i : pipeRules.Sim.SimInput :=
      { _gen_inValid := if iv then 1#1 else 0#1, _gen_inData := BitVec.ofNat 32 d,
        _gen_outReady := if rdy then 1#1 else 0#1 }
    Sparkle.Core.Sim.Sim.step sim i
    let o ← Sparkle.Core.Sim.Sim.read sim
    outs := outs ++ [o.out.toNat]
  sim.destroy
  return outs

private def check (name : String) (ok : IO.Ref Bool) (c : Bool) : IO Unit := do
  if !c then
    IO.println s!"  ✗ {name}"
    ok.set false
  else IO.println s!"  ok {name}"

def scripts : List (String × Nat × (Nat → Bool × Nat × Bool)) :=
  [("sustained", 40, sustained), ("noReady", 40, noReady), ("releaseAt12", 40, releaseAt12),
   ("random", 128, randIn)]

def runScripts (ok : IO.Ref Bool) : IO Unit := do
  for (ported, sc, nm) in [(true, sched, "ported"), (false, sched0, "all-port-0")] do
    for (name, n, inp) in scripts do
      let want := refOuts sc n inp
      let got ← jitOuts ported n inp
      check s!"{nm} {name}: {n} cycles, circuit = cycleP iterate" ok (got == want)

def runSurface (ok : IO.Ref Bool) : IO Unit := do
  for (name, n, inp) in scripts do
    let want := refOuts sched n inp
    let got ← jitOutsSurface n inp
    check s!"surface pipeRules {name}: {n} cycles, circuit = cycleP iterate" ok (got == want)
    check s!"surface pipeRules {name}: same observations as the hand-flattened pipeSig" ok
      (got == (← jitOuts true n inp))

def main : IO UInt32 := do
  IO.println "=== GAA methods pipeline: JIT vs cycleP iterate, and the controls ==="
  let ok ← IO.mkRef true
  runScripts ok
  runSurface ok
  -- throughput: out_ok (bit 33) per cycle, from the circuits
  let outs ← jitOuts true 24 sustained
  let outs0 ← jitOuts false 24 sustained
  let outOk := fun (l : List Nat) => (l.map fun o => bit o 33)
  IO.println s!"  ported out_ok: {(outOk outs).map fun b => if b then 1 else 0}"
  IO.println s!"  all-port-0 out_ok: {(outOk outs0).map fun b => if b then 1 else 0}"
  check "ported: no out_ok in the warm-up (cycles 0, 1), one per cycle from cycle 2"  ok
    (outOk outs == [false, false] ++ List.replicate 22 true)
  check "all-port-0: at most one out_ok every second cycle (11 of 24)" ok
    (decide (((outOk outs0).filter id).length ≤ 11))
  check "ported moves at least twice as much as all-port-0 (22 vs 11)" ok
    (decide (2 * ((outOk outs0).filter id).length ≤ ((outOk outs).filter id).length))
  -- the items leaving are g of the items entering, in order: out_data (bits 32..1) at out_ok cycles
  let data := ((outs.filter fun o => bit o 33).map fun o => (o / 2) % 4294967296)
  check "ported: out_data at out_ok = g of the data that entered (data t+1 entered at cycle t)" ok
    (data == (List.range 22).map fun t => g' (t + 1))
  -- back-pressure: outReady low
  let bp ← jitOuts true 24 noReady
  IO.println s!"  back-pressure in_ok: {(bp.map fun o => if bit o 34 then 1 else 0)}"
  check "back-pressure: in_ok high for 8 cycles (4 + 4 items), then low" ok
    ((bp.map fun o => bit o 34) == List.replicate 8 true ++ List.replicate 16 false)
  check "back-pressure: no out_ok while outReady is low" ok ((bp.map fun o => bit o 33).all (!·))
  -- empty output: valid (bit 0) is low before the first item arrives
  check "empty f2: out_valid low in cycles 0..1, high at cycle 2" ok
    ((outs.take 3).map (fun o => bit o 0) == [false, false, true])
  if ← ok.get then
    IO.println "ALL PASS"
    return 0
  else
    IO.println "FAILED"
    return 1

end Tests.Gaa.MethodsJitTest
