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

/-- what an auxiliary theorem's check runs under: maxHeartbeats option, Elab.async, context maxRecDepth -/
def probe : MetaM String := withAuxKernelBudget do
  let o ← getOptions
  return s!"maxHeartbeats {maxHeartbeats.get o}, async {o.getBool `Elab.async true}, \
    maxRecDepth {(← readThe Core.Context).maxRecDepth}"

/-- run `x` with the caller's `maxHeartbeats` OPTION set to `n` (the elaborator's own budget,
`Core.Context.maxHeartbeats`, is left as it is: a low caller limit is a limit on the kernel) -/
def callerLimit (n : Nat) (x : MetaM α) : MetaM α := withOptions (·.set `maxHeartbeats n) x

/-- info: maxHeartbeats 50, async false, maxRecDepth 512 -/
#guard_msgs in
run_meta logInfo (← callerLimit 50 probe)

/-- info: maxHeartbeats 20000, async false, maxRecDepth 512 -/
#guard_msgs in
run_meta logInfo (← probe)

/-- info: maxHeartbeats 20000, async false, maxRecDepth 512 -/
#guard_msgs in
run_meta logInfo (← callerLimit 0 probe)

/-- info: maxHeartbeats 20000, async false, maxRecDepth 4321 -/
#guard_msgs in
run_meta logInfo (← withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := 4321 }) probe)

/-- a value the kernel must compute to check `heavy = 1999000` -/
def heavy : Nat := (List.range 2000).foldl (· + ·) 0

/-- add `heavy = 1999000` as an auxiliary theorem (proof `rfl`: only the kernel computes `heavy`);
on an error, fall back and say which error it was.  `cache := false`: each call runs the kernel (the cache would
return the theorem added by an earlier call) -/
def attempt : MetaM String := do
  let T ← mkEq (mkConst ``heavy) (mkNatLit 1999000)
  let v ← mkEqRefl (mkConst ``heavy)
  try
    discard <| withAuxKernelBudget (mkAuxTheorem T v (cache := false))
    return "aux theorem added"
  catch e =>
    let s ← e.toMessageData.toString
    return if (s.splitOn "deterministic timeout").length > 1 then "fallback after a kernel timeout"
      else s!"fallback after another error: {s}"

/-- info: aux theorem added -/
#guard_msgs in
run_meta logInfo (← attempt)

/-- info: fallback after a kernel timeout -/
#guard_msgs in
run_meta logInfo (← callerLimit 50 attempt)

end Tests.Ved.AuxKernelBudgetCheck
