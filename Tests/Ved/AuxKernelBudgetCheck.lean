import Tools.VedU1ScriptSeqGen

/-!
# Check: the kernel budget of `ved_seq_aux` (`Tools.VedU1ScriptSeq.withAuxKernelBudget`)

The auxiliary theorems of `ved_seq_aux` are kernel-checked synchronously under
`auxKernelBudget` of the caller's `maxHeartbeats`: the caller's limit capped at `auxKernelCap`,
never raised.  Records:
* the budget function on a low, a normal and an unlimited (`0`) caller limit;
* the options seen inside `withAuxKernelBudget` under those caller limits (`Elab.async` off);
* the context's `maxRecDepth`, raised in the context only, is kept (`withOptions` alone resets it
  to the option's value);
* a theorem whose kernel check needs more than a low caller budget is refused synchronously, so
  the caller's `try` falls back, and the same theorem is accepted under the normal budget.
-/

namespace Tests.Ved.AuxKernelBudgetCheck

open Lean Meta Tools.VedU1ScriptSeq

#guard auxKernelBudget 0 == auxKernelCap
#guard auxKernelBudget 50 == 50
#guard auxKernelBudget 200000 == auxKernelCap
#guard auxKernelBudget auxKernelCap == auxKernelCap

/-- what an auxiliary theorem's check runs under: (maxHeartbeats option, Elab.async, maxRecDepth) -/
def probe : MetaM (Nat × Bool × Nat) := withAuxKernelBudget do
  let o ← getOptions
  return (maxHeartbeats.get o, o.getBool `Elab.async true, (← readThe Core.Context).maxRecDepth)

/-- info: (50, false, 512) -/
#guard_msgs in
set_option maxHeartbeats 50 in
run_meta logInfo m!"{← probe}"

/-- info: (20000, false, 512) -/
#guard_msgs in
run_meta logInfo m!"{← probe}"

/-- info: (20000, false, 512) -/
#guard_msgs in
set_option maxHeartbeats 0 in
run_meta logInfo m!"{← probe}"

/-- info: (20000, false, 4321) -/
#guard_msgs in
run_meta do
  let r ← withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := 4321 }) probe
  logInfo m!"{r}"

/-- a value the kernel must compute to check `heavy = 1999000` -/
def heavy : Nat := (List.range 2000).foldl (· + ·) 0

/-- add `heavy = 1999000` as an auxiliary theorem (proof `rfl`, checked by the kernel only);
on an error, fall back -/
def attempt : MetaM String := do
  let T ← mkEq (mkConst ``heavy) (mkNatLit 1999000)
  let v ← mkEqRefl (mkConst ``heavy)
  try
    discard <| withAuxKernelBudget (mkAuxTheorem T v)
    return "aux"
  catch e =>
    return s!"fallback: {← e.toMessageData.toString}"

/-- info: aux -/
#guard_msgs in
run_meta logInfo m!"{← attempt}"

/--
info: fallback: (kernel) deterministic timeout
-/
#guard_msgs in
set_option maxHeartbeats 50 in
run_meta logInfo m!"{← attempt}"

end Tests.Ved.AuxKernelBudgetCheck
