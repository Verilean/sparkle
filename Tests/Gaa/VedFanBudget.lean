import Tools.DeepElab

/-!
  Controls for `ved_fan_budget n t` (Tools/DeepElab.lean), the local heartbeat budget the Bool fan-out closer
  `ved_bv_close4` runs under in `#verify_elab_deep` (option `sparkle.deepFanOut`).

  * fits: a cheap tactic runs normally under a small local budget;
  * cap: a tactic that needs more than the local budget stops with the tactic's own error, not the ambient heartbeat
    error, and leaves the goal unchanged;
  * fallback: inside `first | … | …` the exhausted alternative fails like any tactic failure and the next one runs
    (this is how the trace closers fall through to `ved_bv_close`);
  * ambient: the local budget is never above what is left of the ambient one (read from the context inside the
    tactic); with no ambient limit the local request is used as given.

  `n` counts thousands of raw heartbeats (one unit of the `maxHeartbeats` option).  The heavy tactic is `decide` on
  `slow 24 = slow 24`: it needs more than 1 and at most a few dozen units (whnf caches the recursive calls).
-/

namespace Sparkle.Gaa.VedFanBudgetTest

def slow : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => slow n + slow (n + 1)

-- fits
example : (2 : Nat) + 2 = 4 := by ved_fan_budget 1000 rfl

-- cap
/-- error: ved_fan_budget: local heartbeat budget exhausted -/
#guard_msgs in
example : slow 24 = slow 24 := by ved_fan_budget 1 decide

-- fallback
example : slow 24 = slow 24 := by first | ved_fan_budget 1 decide | exact rfl

-- ambient: inside `ved_fan_budget`, the effective limit is read from the context.  With the default ambient budget
-- (200000 units = 2e8 raw), a local request of 1000000 units (1e9 raw) is cut to at most the ambient remainder; with
-- no ambient limit (`maxHeartbeats 0`) the local request is used as given.
open Lean Elab Tactic in
example : True := by
  ved_fan_budget 1000000 (run_tac do
    let c ← readThe Core.Context
    unless c.maxHeartbeats ≤ 200000 * 1000 do throwError "local budget above the ambient one: {c.maxHeartbeats}")
  trivial

open Lean Elab Tactic in
set_option maxHeartbeats 0 in
example : True := by
  ved_fan_budget 1000000 (run_tac do
    let c ← readThe Core.Context
    unless c.maxHeartbeats == 1000000 * 1000 do throwError "unexpected local budget: {c.maxHeartbeats}")
  trivial

end Sparkle.Gaa.VedFanBudgetTest
