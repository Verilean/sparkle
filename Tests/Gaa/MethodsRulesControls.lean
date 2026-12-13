import Sparkle.Gaa.MethodsRulesPipe
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit E, part 2: semantic controls of the methods of the frozen design (§2, §5) on designs written
  in the surface syntax (`#guard` = compiled evaluation of the flattened schedule `X.sched`), and the
  axiom assertions on every generated and main theorem of the surface FIFO and pipeline.
-/

namespace Tests.Gaa.MethodsRulesControls
open Sparkle.Gaa.RulesDo Sparkle.Gaa.Methods.Surface

/-- A state from the register values (design register order). -/
def stOf {Γ : List Nat} (vs : List Nat) : Sparkle.Gaa.St Γ := fun i => BitVec.ofNat _ (vs.getD i.val 0)

/-- An input valuation from the values. -/
def inOf {Δ : List Nat} (vs : List Nat) : Sparkle.Gaa.In Δ := fun j => BitVec.ofNat _ (vs.getD j.val 0)

-- ### an unused argument contributes no footprint; a used one does

rules module K do
  method k1 (a : BitVec 8) : BitVec 8 := 1#8
  method idm (a : BitVec 8) : BitVec 8 := a

rules ua1 (go : Bool) do
  inst k : K
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule w => x <~ 5
  rule r => y <~ k.k1 x
  return y

rules ua2 (go : Bool) do
  inst k : K
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule w => x <~ 5
  rule r => y <~ k.idm x
  return y

-- ua1: both rules fire, `y = 1`; ua2: `r` reads `x@0` after `w` wrote it: only `w` fires
#guard (Sparkle.Gaa.firedP ua1.sched ua1.init (inOf [])).length = 2
#guard (Sparkle.Gaa.cycleP ua1.sched ua1.init (inOf []) ⟨1, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.firedP ua2.sched ua2.init (inOf [])).length = 1

-- ### a value call in an unused argument vanishes with it; in an untaken `mux` branch it stays

rules module K32 do
  method k1 (a : BitVec 32) : BitVec 8 := 1#8

rules ub1 (c : Bool) do
  inst f : Fifo
  inst k : K32
  reg y : BitVec 8 := 0#8
  rule r => y <~ k.k1 f.first
  return y

rules ub2 (c : Bool) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule r => y <~ mux c f.first 0#32
  return y

-- `f` is empty: in ub1 the call of `f.first` disappears with the unused argument (fires); in ub2 the
-- untaken branch keeps its guard (does not fire, also with `c` low); with an item in `f`, ub2 fires
#guard (Sparkle.Gaa.firedP ub1.sched ub1.init (inOf [0])).length = 1
#guard (Sparkle.Gaa.firedP ub2.sched ub2.init (inOf [0])).length = 0
#guard (Sparkle.Gaa.firedP ub2.sched (stOf [0, 1, 7]) (inOf [0])).length = 1

-- ### two instances are independent: both `enq` in one cycle

rules two (go : Bool) (d : BitVec 32) (e : BitVec 32) do
  inst f : Fifo
  inst g : Fifo
  rule a when go => f.enq d; g.enq e
  return f.first

#guard (Sparkle.Gaa.firedP two.sched two.init (inOf [1, 11, 22])).length = 1
-- count of `f` (register 1) and of `g` (register 7) are 1, the data at slot 0 (registers 2, 8)
#guard (Sparkle.Gaa.cycleP two.sched two.init (inOf [1, 11, 22]) ⟨1, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.cycleP two.sched two.init (inOf [1, 11, 22]) ⟨7, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.cycleP two.sched two.init (inOf [1, 11, 22]) ⟨2, by decide⟩).toNat = 11
#guard (Sparkle.Gaa.cycleP two.sched two.init (inOf [1, 11, 22]) ⟨8, by decide⟩).toNat = 22

-- ### a false callee guard holds every register of the caller and the callee (atomicity)

rules fa (d : BitVec 32) do
  inst f : Fifo
  reg x : BitVec 8 := 0#8
  rule a => x <~ x + 1; f.enq d
  return f.first

-- room: `x` and `f` change together; `f` full (count = 4): nothing changes
#guard (Sparkle.Gaa.firedP fa.sched fa.init (inOf [9])).length = 1
#guard (Sparkle.Gaa.cycleP fa.sched fa.init (inOf [9]) ⟨6, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.cycleP fa.sched fa.init (inOf [9]) ⟨1, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.firedP fa.sched (stOf [0, 4, 1, 2, 3, 4, 0]) (inOf [9])).length = 0
#guard (Sparkle.Gaa.cycleP fa.sched (stOf [0, 4, 1, 2, 3, 4, 0]) (inOf [9]) ⟨6, by decide⟩).toNat = 0
#guard (Sparkle.Gaa.cycleP fa.sched (stOf [0, 4, 1, 2, 3, 4, 0]) (inOf [9]) ⟨1, by decide⟩).toNat = 4

-- ### a value call in the same rule as an action call reads the start view

rules pk (go : Bool) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule r => y <~ f.first; f.deq
  return y

-- `f` = [7, 8] (head 0, count 2): `y` takes the old head 7, `f` advances to [8]
#guard (Sparkle.Gaa.cycleP pk.sched (stOf [0, 2, 7, 8]) (inOf [0]) ⟨6, by decide⟩).toNat = 7
#guard (Sparkle.Gaa.cycleP pk.sched (stOf [0, 2, 7, 8]) (inOf [0]) ⟨1, by decide⟩).toNat = 1
#guard (Sparkle.Gaa.cycleP pk.sched (stOf [0, 2, 7, 8]) (inOf [0]) ⟨0, by decide⟩).toNat = 1

-- ### sharing of one instance between rules: `[consume, produce]` fire together when full

rules sh (c : Bool) (p : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule consume when c => f.deq
  rule produce when p => f.enq d
  return f.first

#guard (Sparkle.Gaa.firedP sh.sched (stOf [0, 4, 2, 3, 4, 5]) (inOf [1, 1, 9])).length = 2
#guard (Sparkle.Gaa.cycleP sh.sched (stOf [0, 4, 2, 3, 4, 5]) (inOf [1, 1, 9]) ⟨1, by decide⟩).toNat = 4
#guard (Sparkle.Gaa.cycleP sh.sched (stOf [0, 4, 2, 3, 4, 5]) (inOf [1, 1, 9]) ⟨2, by decide⟩).toNat = 9
#guard (Sparkle.Gaa.firedP sh.sched (stOf [0, 4, 2, 3, 4, 5]) (inOf [0, 1, 9])).length = 0

-- ### `return` on an empty FIFO: `valid` is low, on a non-empty one high

rules rv (go : Bool) do
  inst f : Fifo
  rule r when go => f.deq
  return f.first.valid

#guard (rv.out.denote rv.init (inOf [0])).toNat = 0
#guard (rv.out.denote (stOf [0, 1, 7]) (inOf [0])).toNat = 1

-- ### the surface pipeline: all three rules fire in one cycle with both FIFOs full

#guard (Sparkle.Gaa.firedP pipeRules.sched (stOf [0, 4, 2, 3, 4, 5, 0, 4, 6, 7, 8, 9]) (inOf [1, 77, 1])).length = 3
#guard (Sparkle.Gaa.firedP pipeRules.sched (stOf [0, 4, 2, 3, 4, 5, 0, 4, 6, 7, 8, 9]) (inOf [1, 77, 0])).length = 0

/-! ### Axioms of the generated and main theorems -/

#gaa_assert_axioms Fifo_eq Fifo_inits
#gaa_assert_axioms pipeRules.flatten_rule.output pipeRules.flatten_rule.stage1 pipeRules.flatten_rule.input
#gaa_assert_axioms pipeRules.refusalFree pipeRules.flatten_sched pipeRules.flatten_out pipeRules.disjoint
#gaa_assert_axioms pipeRules.eq_toSignal pipeRules.T4
#gaa_assert_axioms pipeRules_insts pipeRules_design pipeRules_ΓΔ pipeRules_init pipeRules_output
  pipeRules_outC pipeRules_input pipeRules_stage1 pipeRules_schedC pipeRules_sched pipeRules_out
  pipeRules_sys pipeRules_T4 pipeRules_events pipeRules_conservation pipeRules_stage1_ready pipeRules_bounds
#gaa_assert_axioms ua1.flatten_sched ua1.flatten_out ua1.eq_toSignal ua1.T4
#gaa_assert_axioms ua2.flatten_sched ub1.flatten_sched ub2.flatten_sched two.flatten_sched fa.flatten_sched
  pk.flatten_sched sh.flatten_sched rv.flatten_sched rv.flatten_out
#gaa_assert_axioms two.eq_toSignal two.T4 fa.eq_toSignal fa.T4 sh.eq_toSignal sh.T4 pk.eq_toSignal pk.T4

end Tests.Gaa.MethodsRulesControls
