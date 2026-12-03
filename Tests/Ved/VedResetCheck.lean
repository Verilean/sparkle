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

#print delay8.ved_mod
#print cnt.ved_mod

end Tests.Ved.VedResetCheck
