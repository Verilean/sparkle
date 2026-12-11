-- Tutorial example 10: after a reset, from any power-up state.
--
-- `delay8.ved_u1` (Ex1, Ex7) holds the reset at 0 and starts from the recorded initial state.
-- `Tools.VedReset.resetStmt_of_u1` turns it, with no extra hypothesis, into a statement about a
-- run that starts from ANY register values (within their widths), holds the reset for the cycles
-- 0..r and then releases it: every output after the release equals the declaration on the input
-- stream shifted by r + 1. This file applies it to delay8 and computes one such run.
-- Every number quoted in docs/tutorial/md/Ch07c_VerifiedSynthesis.md §7c.11 is pinned here.
--
-- Run from the repository root:
--   lake build Tools.VedU1Entry Tools.VedReset
--   lake env lean docs/research/examples/tutorial/Ex10_Reset.lean ; echo "exit $?"
--
-- As in Ex7, the checks on the entry constants are `by decide +kernel` (the kernel evaluates
-- them; no `native_decide`, no extra axiom).
import Tools.VedU1Entry
import Tools.VedReset

open Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IR.Semantics Tools.VedU1Contract Tools.VedReset

set_option maxRecDepth 100000

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

#ved_u1 delay8

/-! ## The theorem -/

/-- From any power-up state, after a reset of any length: `delay8`'s module follows `delay8`. -/
theorem delay8_reset : ResetStmt delay8.ved_contract delay8.ved_mod delay8 :=
  resetStmt_of_u1 delay8.ved_u1

/-- info: 'delay8_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_reset

/-! ## One run: power-up value 200, reset held at cycle 0 (r = 0) -/

/-- An input stream from columns (as in Ex7): every name not listed is 0 at every time. -/
def mkIns (cols : List (String × List Nat)) : Nat → String → Nat :=
  fun t n => ((cols.lookup n).getD []).getD t 0

/-- `_gen_x` = 5, 9, 9, 3, 7 at t = 0..4; `rst` = 1 at t = 0 and 0 afterwards. -/
def insR : Nat → String → Nat := mkIns [("_gen_x", [5, 9, 9, 3, 7]), ("rst", [1])]

/-- The power-up state: the register `_gen_out` holds 200 (not its initial value 0). -/
def s200 : String → Nat := fun n => if n = "_gen_out" then 200 else 0

-- The IR side, cycle by cycle: `out` at t = 0..4. At t = 0 the register still shows the
-- power-up value 200; the reset at t = 0 loads the initial value 0, seen at t = 1; from then on
-- the register follows `_gen_x` one cycle late.
example : (runModule (declWidth delay8.ved_mod) delay8.ved_mod.body
      (seedFwd delay8.ved_mod 5 insR) 5 s200 (fun _ _ => 0)).map (·.map (· "out")) =
    some [200, 0, 9, 9, 3] := by decide +kernel

-- The declaration on the stream shifted by r + 1 = 1 (`_gen_x` = 9, 9, 3, 7): 0, 9, 9, 3.
-- These are the IR outputs at t = 1..4, as `delay8_reset` says. The output at t = 0 (a reset
-- cycle) is not specified by the theorem: here it is the power-up value.
example : (List.range 4).map (srcOf delay8.ved_contract delay8 (fun u => insR (u + 1)) "out") =
    [0, 9, 9, 3] := by decide +kernel
