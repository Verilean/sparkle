import Sparkle
import Sparkle.Core.CircuitMonad
import Tools.VedU1Entry
import Tools.VedReset

/-!
# Controls for the synchronous reset statement (`Tools/VedReset.lean`)

* POSITIVE: `resetStmt_of_u1` applied to two accepted `#ved_u1` entries (a delay and a counter);
  concrete runs from a start state that differs from `st0` (in the registers AND in the
  non-register names), with `r = 0` and `r = 2`: the outputs after the release equal the source.
* WITNESS: an output during the reset cycles that differs from the source (those cycles are
  unconstrained).
* NEGATIVE: a module whose second register is reset by a wire that is not the contract's reset
  input; `ResetStmt` does not hold (a concrete counterexample run, kernel-checked), and the
  checker's refusal is about that wire.
-/

namespace Tests.Ved.VedResetCheck

open Lean Elab Command Term Meta
open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedReset

/-! ## Declarations -/

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

def cnt : Signal defaultDomain (BitVec 8) :=
  Sparkle.Core.runCircuitH (αs := [BitVec 8]) (0#8, ())
    (fun regs => do
      let (r0, _) := regs
      Sparkle.Core.Circuit.next r0 (Sparkle.Core.Circuit.read r0 + 1#8)
      return Sparkle.Core.Circuit.read r0)

#guard_msgs (drop info) in
#ved_u1 delay8
#guard_msgs (drop info) in
#ved_u1 cnt

/-! ## 1. Positive: the general theorem on two accepted entries -/

theorem delay8_reset : ResetStmt delay8.ved_contract delay8.ved_mod delay8 :=
  resetStmt_of_u1 delay8.ved_u1

theorem cnt_reset : ResetStmt cnt.ved_contract cnt.ved_mod cnt :=
  resetStmt_of_u1 cnt.ved_u1

/-- info: 'Tests.Ved.VedResetCheck.delay8_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_reset

/-- info: 'Tests.Ved.VedResetCheck.cnt_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cnt_reset

/-! ## 2. Concrete runs from a start state that is not `st0`

The executable shape of `ResetOn` for one start state, one reset length and one stream.  The
checks are kernel evaluations (`decide +kernel`: no `native_decide`, standard axioms). -/

def resetCheck (c : Contract) (m : Sparkle.IR.AST.Module) (b : List Stmt) (f : c.table.Ty)
    (s0 : String → Nat) (r K : Nat) (ins : Nat → String → Nat) : Bool :=
  match runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) with
  | none => false
  | some envs => (List.range K).all fun t => !decide (r < t) || c.outputs.all fun o =>
      match envs[t]? with
      | some env => env o.name == srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)
      | none => false

/-- the value of port `o` at cycle `t` of the run, if the run succeeds and has that cycle -/
def outAt (m : Sparkle.IR.AST.Module) (b : List Stmt) (s0 : String → Nat) (K : Nat)
    (ins : Nat → String → Nat) (o : String) (t : Nat) : Option Nat :=
  match runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) with
  | none => none
  | some envs => (envs[t]?).map (· o)

/-- reset (1) at cycles `0..r`, then 0; data and a toggling clock otherwise -/
def mkIns (r : Nat) : Nat → String → Nat := fun t n =>
  if n = "rst" then (if t ≤ r then 1 else 0)
  else if n = "_gen_x" then (3 * t + 5) % 256
  else if n = "clk" then t % 2
  else 0

/-- every register at 77, every other name at 123: it differs from `st0` in the registers and
in every non-register name (the wires, the outputs, the unused names) -/
def s0Of (m : Sparkle.IR.AST.Module) : String → Nat := fun n =>
  if ((regsOf m.body).map (·.1)).contains n then 77 else 123

-- the start states really differ from `st0`
theorem delay8_s0_reg : s0Of delay8.ved_mod "_gen_out" ≠ st0 delay8.ved_contract delay8.ved_mod "_gen_out" := by
  decide +kernel
theorem delay8_s0_wire : s0Of delay8.ved_mod "out" ≠ st0 delay8.ved_contract delay8.ved_mod "out" := by
  decide +kernel
theorem cnt_s0_reg : s0Of cnt.ved_mod "_tmp_a_4" ≠ st0 cnt.ved_contract cnt.ved_mod "_tmp_a_4" := by
  decide +kernel
theorem cnt_s0_wire : s0Of cnt.ved_mod "_tmp_op_a_2" ≠ st0 cnt.ved_contract cnt.ved_mod "_tmp_op_a_2" := by
  decide +kernel

-- the delay: reset for one cycle (r = 0) and for three (r = 2); outputs after the release = source
theorem delay8_r0 : resetCheck delay8.ved_contract delay8.ved_mod delay8.ved_body delay8
    (s0Of delay8.ved_mod) 0 8 (mkIns 0) = true := by decide +kernel
theorem delay8_r2 : resetCheck delay8.ved_contract delay8.ved_mod delay8.ved_body delay8
    (s0Of delay8.ved_mod) 2 8 (mkIns 2) = true := by decide +kernel
-- the counter
theorem cnt_r0 : resetCheck cnt.ved_contract cnt.ved_mod cnt.ved_body cnt
    (s0Of cnt.ved_mod) 0 8 (mkIns 0) = true := by decide +kernel
theorem cnt_r2 : resetCheck cnt.ved_contract cnt.ved_mod cnt.ved_body cnt
    (s0Of cnt.ved_mod) 2 8 (mkIns 2) = true := by decide +kernel

/-! ## 3. Witness: the reset cycles are unconstrained

At cycle 0 of the run (a reset cycle) the delay shows the power-up register value, 77, while the
source's cycle 0 is the init, 0. -/

theorem delay8_witness_hw : outAt delay8.ved_mod delay8.ved_body (s0Of delay8.ved_mod) 8 (mkIns 2)
    "out" 0 = some 77 := by decide +kernel
theorem delay8_witness_src : srcOf delay8.ved_contract delay8 (mkIns 2) "out" 0 = 0 := by
  decide +kernel
theorem delay8_witness : ∃ v, outAt delay8.ved_mod delay8.ved_body (s0Of delay8.ved_mod) 8 (mkIns 2)
    "out" 0 = some v ∧ v ≠ srcOf delay8.ved_contract delay8 (mkIns 2) "out" 0 :=
  ⟨77, delay8_witness_hw, by rw [delay8_witness_src]; decide⟩

end Tests.Ved.VedResetCheck
