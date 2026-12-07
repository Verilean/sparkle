/-
  `ListArgEval`: list arguments reduced once before inlining.

  Checked at build time:
    - a list argument built by a recursive function is reduced to a literal
      spine, definitionally equal to the original application;
    - when the step budget runs out, the original expression comes back and
      the Meta state is the one from before the call;
    - when the reduction fails (a recursion limit), the original expression
      comes back and the Meta state is restored;
    - a failed parameter analysis is not cached: a call under a low limit,
      then a call under normal limits, still finds the list parameter
      (the first version cached the failure as "no list parameter");
    - the parameter cache is cleared by `resetParamCache`.
-/
import Sparkle.Compiler.ListArgEval

namespace Sparkle.Tests.Compiler.ListArgEval

open Lean Meta Sparkle.Compiler.ListArgEval

def incAll : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

def sumAll : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumAll xs

/-- `sumAll (incAll (incAll [1, 2, 3]))`. -/
def sample : MetaM Expr := do
  let lit ← mkListLit (mkConst ``Nat) [mkNatLit 1, mkNatLit 2, mkNatLit 3]
  return mkApp (mkConst ``sumAll)
    (mkApp (mkConst ``incAll) (mkApp (mkConst ``incAll) lit))

/-- Number of cells of a literal spine. -/
partial def spineLen (e : Expr) : Nat :=
  if e.isAppOfArity ``List.cons 3 then spineLen e.appArg! + 1 else 0

/-- Run `x` with `maxRecDepth := 1`; `none` when it throws. -/
def lowDepth (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx
    (some <$> withTheReader Core.Context (fun c => { c with maxRecDepth := 1 }) x)
    (fun _ => pure none)

/-- A fingerprint of the Meta state a restored call must leave unchanged. -/
def stateKey : MetaM (Nat × Nat × Nat) := do
  return ((← getMCtx).decls.toList.length, (← getMCtx).eAssignment.toList.length,
    (← Core.getMessageLog).toList.length)

-- Reduced to a literal spine, definitionally equal.
run_meta do
  resetParamCache
  let e ← sample
  let r ← evalListArgs e
  unless r.isAppOf ``sumAll && isSpine r.appArg! do
    throwError "not reduced to a spine: {r}"
  unless (← isDefEq r e) do throwError "not definitionally equal: {r}"
  unless spineLen r.appArg! == 3 do
    throwError "wrong spine length: {r}"

-- Out of budget: the original expression, the Meta state from before.
run_meta do
  let e ← sample
  let k0 ← stateKey
  let r ← evalListArgs e (budget := 1)
  unless r == e do throwError "budget exhausted, but the expression changed: {r}"
  unless (← stateKey) == k0 do throwError "Meta state not restored after the budget ran out"

-- Failure (recursion limit) while reducing: the original expression, the
-- Meta state restored.  The parameter analysis is done first under normal
-- limits so that the failure happens inside the reduction.
run_meta do
  resetParamCache
  let e ← sample
  let ps ← listParams ``sumAll
  unless ps == #[true] do throwError "sumAll: expected one list parameter, got {ps}"
  let k0 ← stateKey
  match ← lowDepth (evalListArgs e) with
  | some r => unless r == e do throwError "failed reduction changed the expression: {r}"
  | none => throwError "evalListArgs let a recursion-limit exception escape"
  unless (← stateKey) == k0 do throwError "Meta state not restored after a failed reduction"

-- A failed parameter analysis is not cached (control for the first version,
-- which cached the failure as `#[]` and so disabled the reduction for the
-- rest of the run).
run_meta do
  resetParamCache
  let low ← lowDepth (listParams ``sumAll)
  -- The control is meaningful only if the low-limit analysis did fail.
  unless low == some #[] || low == none do
    throwError "maxRecDepth 1 did not make the analysis fail ({low}); the control needs a failure"
  let ps ← listParams ``sumAll
  unless ps == #[true] do
    throwError "after a failed analysis, the normal analysis found {ps} (failure was cached)"
  let r ← evalListArgs (← sample)
  unless isSpine r.appArg! do throwError "reduction disabled after a failed analysis: {r}"

-- `resetParamCache` clears the cache.
run_meta do
  let _ ← listParams ``incAll
  unless (← listParamCache.get).contains ``incAll do throwError "incAll not cached"
  resetParamCache
  if (← listParamCache.get).contains ``incAll then throwError "resetParamCache left incAll cached"

end Sparkle.Tests.Compiler.ListArgEval
