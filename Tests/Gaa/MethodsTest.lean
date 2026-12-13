/-
  GAA unit E: controls of the two-stage pipeline (`notes/gaa/methods-design.md` §6.2, §6.5) on the
  flattened rules, at the `cycleP` level, and `#print axioms`-style assertions of the main theorems.

  `#guard` is compiled evaluation, `example … := by decide +kernel` is kernel checked (short runs).
  The state is carried as a table of numbers between cycles (a `St` is a function).
-/
import Sparkle.Gaa.MethodsPipeCircuit
import Sparkle.Gaa.AxiomCheck

set_option linter.unusedVariables false

namespace Tests.Gaa.MethodsTest
open Sparkle.Gaa Sparkle.Gaa.Methods Sparkle.Gaa.Methods.Pipe

abbrev Tbl := List Nat

def toTbl (s : St ΓP) : Tbl := (List.finRange ΓP.length).map fun i => (s i).toNat
def ofTbl (t : Tbl) : St ΓP := fun i => BitVec.ofNat _ (t.getD i.val 0)

def mkIn (iv : Bool) (d : Nat) (rdy : Bool) : In ΔP := Fifo.mkIn iv d rdy

/-- One cycle of a schedule on a table. -/
def step (sc : List (RuleP ΓP ΔP)) (t : Tbl) (x : In ΔP) : Tbl := toTbl (cycleP sc (ofTbl t) x)

/-- Which of the three rules fire (0 output, 1 stage1, 2 input), by the registers they write. -/
def fires3 (sc : List (RuleP ΓP ΔP)) (t : Tbl) (x : In ΔP) : List Bool :=
  let fl := firedP sc (ofTbl t) x
  [fl.any fun r => (r.writes ⟨6, by decide⟩).isSome,
   fl.any fun r => (r.writes ⟨8, by decide⟩).isSome,
   fl.any fun r => (r.writes ⟨2, by decide⟩).isSome]

def empty12 : Tbl := List.replicate 12 0
def empty6 : List Nat := List.replicate 6 0

/-- Table of two FIFOs: `[head, count, d0, d1, d2, d3]` each. -/
def tb (f1 f2 : List Nat) : Tbl := f1 ++ f2

/-- Queue contents of a table. -/
def qOf (t : Tbl) : List Nat × List Nat :=
  ((q1 (ofTbl t)).map (·.toNat), (q2 (ofTbl t)).map (·.toNat))

def g' (n : Nat) : Nat := (gFun (BitVec.ofNat 32 n)).toNat

/-! ### Shared FIFO: `[output, stage1, input]` with both FIFOs full: all three rules fire -/

def full1 : List Nat := [0, 4, 1, 2, 3, 4]
def full2 : List Nat := [0, 4, 5, 6, 7, 8]

#guard fires3 sched (tb full1 full2) (mkIn true 9 true) = [true, true, true]
#guard qOf (step sched (tb full1 full2) (mkIn true 9 true)) =
  ([2, 3, 4, 9], [6, 7, 8, g' 1])
example : fires3 sched (tb full1 full2) (mkIn true 9 true) = [true, true, true] := by decide +kernel
-- without `outReady`, `f2` stays full: `stage1` is held, `input` still fires only if `f1` has room (it has not)
#guard fires3 sched (tb full1 full2) (mkIn true 9 false) = [false, false, false]
-- `f2` not full, `f1` full, no output: `stage1` frees a slot of `f1` for `input`
#guard fires3 sched (tb full1 [0, 2, 5, 6, 0, 0]) (mkIn true 9 false) = [false, true, true]

/-! ### One instance used by two rules: `produce` (`f.enq`) and `consume` (`f.deq`), schedule `[consume, produce]` -/

-- the one-instance design of `MethodsFifo.lean`; the flattened rules are those of `Fifo.lean`
-- (`FifoT.sched_flatten`), and both fire in one cycle when the FIFO is full
def fullFifo : St Fifo.Γ := Fifo.Regs.toSt ⟨0#2, 4#3, 1#32, 2#32, 3#32, 4#32⟩
#guard (firedP (FifoT.schedC.map flattenOk) fullFifo (Fifo.mkIn true 9 true)).length = 2
#guard (Fifo.queue (cycleP (FifoT.schedC.map flattenOk) fullFifo (Fifo.mkIn true 9 true))).map (·.toNat) =
  [2, 3, 4, 9]
-- with `deqReady` low the `enq` is refused (full), and nothing fires
#guard (firedP (FifoT.schedC.map flattenOk) fullFifo (Fifo.mkIn true 9 false)).length = 0

/-! ### Start view: `stage1` forwards the head `f1.first` as it is at the start of the rule -/

-- `f1` = [10, 11]: `stage1` forwards `g 10` while `deq` advances to `11`
#guard qOf (step sched (tb [0, 2, 10, 11, 0, 0] empty6) (mkIn false 0 false)) = ([11], [g' 10])
-- `f1` = [10], `input` offers 77 at the same time: `f2` gets `g 10`, `f1` gets 77 (not `g 77`)
#guard qOf (step sched (tb [0, 1, 10, 0, 0, 0] empty6) (mkIn true 77 false)) = ([77], [g' 10])

/-! ### Empty `return`: `valid` is false, and the data is whatever the expression gives -/

#guard validOf (outE.denote Pipe.init (Fifo.mkIn false 0 false)) = false
#guard inOkOf (outE.denote Pipe.init (Fifo.mkIn false 0 false)) = false
#guard outOkOf (outE.denote Pipe.init (Fifo.mkIn false 0 true)) = false
#guard validOf (outE.denote (ofTbl (tb empty6 [0, 1, 55, 0, 0, 0])) (Fifo.mkIn false 0 false)) = true
#guard (dataOf (outE.denote (ofTbl (tb empty6 [0, 1, 55, 0, 0, 0])) (Fifo.mkIn false 0 false))).toNat = 55
-- `outReady` with `valid` gives `out_ok`
#guard outOkOf (outE.denote (ofTbl (tb empty6 [0, 1, 55, 0, 0, 0])) (Fifo.mkIn false 0 true)) = true

/-! ### Runs: throughput and back-pressure -/

structure Run where
  tbl : Tbl
  inOk : List Bool
  outOk : List Bool
  outs : List Nat
  ins : List Nat

/-- Run `n` cycles with the inputs of `inp t`; `inOk`/`outOk` from the returned observations. -/
def run (sc : List (RuleP ΓP ΔP)) (n : Nat) (inp : Nat → Bool × Nat × Bool) : Run :=
  (List.range n).foldl (fun r t =>
    let (iv, d, rdy) := inp t
    let x := mkIn iv d rdy
    let s := ofTbl r.tbl
    let o := outE.denote s x
    let fired := firedP sc s x
    let inFired := fired.any fun r => (r.writes ⟨2, by decide⟩).isSome
    let outFired := fired.any fun r => (r.writes ⟨6, by decide⟩).isSome
    { tbl := toTbl (cycleP sc s x)
      inOk := r.inOk ++ [inFired]
      outOk := r.outOk ++ [outFired]
      outs := if outFired then r.outs ++ [(dataOf o).toNat] else r.outs
      ins := if inFired then r.ins ++ [d] else r.ins }) ⟨empty12, [], [], [], []⟩

def sustained (t : Nat) : Bool × Nat × Bool := (true, t + 1, true)

-- 1 item per cycle after warm-up: item entered at cycle `t` leaves at cycle `t + 2`
#guard (run sched 16 sustained).inOk = List.replicate 16 true
#guard (run sched 16 sustained).outOk = [false, false] ++ List.replicate 14 true
#guard (run sched 16 sustained).outs = (List.range 14).map fun t => g' (t + 1)
#guard (run sched 16 sustained).ins = (List.range 16).map (· + 1)
-- the in-order output is `g` of the inputs in order (conservation on the run)
#guard (run sched 16 sustained).outs =
  ((run sched 16 sustained).ins.take 14).map g'

-- the same pipeline with every port at 0: both ports of a FIFO conflict, so it moves far less
#guard ((run sched0 16 sustained).outOk.filter id).length = 7
#guard (run sched0 16 sustained).outOk = [false, false] ++ (List.range 14).map (fun t => t % 2 == 0)
#guard ((run sched 16 sustained).outOk.filter id).length = 14
example : (run sched 6 sustained).outOk = [false, false, true, true, true, true] := by decide +kernel

-- why: with every port at 0 `output` and `stage1` both write `count2`, so only `output` fires
#guard fires3 sched0 (tb full1 full2) (mkIn true 9 true) = [true, false, false]

-- back-pressure: `outReady` low. Both FIFOs fill (8 items), then `in_ok` stays low
def noReady (t : Nat) : Bool × Nat × Bool := (true, t + 1, false)
#guard (run sched 20 noReady).inOk = List.replicate 8 true ++ List.replicate 12 false
#guard (run sched 20 noReady).outOk = List.replicate 20 false
#guard qOf (run sched 20 noReady).tbl = ([5, 6, 7, 8], [g' 1, g' 2, g' 3, g' 4])
-- releasing `outReady` after the fill: `in_ok` comes back one cycle after the first `out_ok`
def releaseAt12 (t : Nat) : Bool × Nat × Bool := (true, t + 1, decide (t ≥ 12))
#guard (run sched 20 releaseAt12).outOk = List.replicate 12 false ++ List.replicate 8 true
#guard (run sched 20 releaseAt12).inOk = List.replicate 8 true ++ List.replicate 4 false ++ List.replicate 8 true

-- conservation on the runs (the theorem holds on every trace, this is the sample)
def conserved (r : Run) : Bool :=
  let (a, b) := qOf r.tbl
  r.ins.map g' = r.outs ++ b ++ a.map g'
#guard conserved (run sched 16 sustained)
#guard conserved (run sched 20 noReady)
#guard conserved (run sched 20 releaseAt12)
-- a pseudo-random run: the invariant `count ≤ 4` and conservation at every prefix
def lcg (n : Nat) : Nat := (n * 1103515245 + 12345) % 2147483648
def rnd (t : Nat) : Nat := (List.range (t + 3)).foldl (fun a _ => lcg a) 7
def randIn (t : Nat) : Bool × Nat × Bool := (rnd t / 7 % 3 != 0, rnd t / 11 % 1000, rnd t / 13 % 3 != 0)
#guard (List.range 60).all fun n => conserved (run sched n randIn)
#guard (List.range 60).all fun n =>
  let (a, b) := qOf (run sched n randIn).tbl
  a.length ≤ 4 && b.length ≤ 4

/-! ### The theorems, with the axioms they depend on -/

#gaa_assert_axioms Pipe.flatten_sched Pipe.flatten_out Pipe.cycleP_sched Pipe.firedP_sched
  Pipe.events_fired Pipe.stage1_ready Pipe.input_ready Pipe.inv_cycle Pipe.conservation Pipe.bounds
  Pipe.circuit_events Pipe.circuit_stage1 Pipe.circuit_conservation Pipe.circuit_bounds
  Pipe.rS_check_L1 Pipe.rI_check_L2

end Tests.Gaa.MethodsTest
