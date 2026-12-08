/-
  `ListArgEval`: list arguments reduced once before inlining.

  Checked at build time:
    - a list argument built by a recursive function is reduced to a literal
      spine, definitionally equal to the original application;
    - when the step budget runs out, the original expression comes back and
      the Meta state is the one from before the call;
    - when the reduction fails (a recursion limit), the original expression
      comes back and the Meta state is restored;
    - a failed parameter analysis does not disable later calls;
    - nothing is shared between calls: two environments that declare the
      same name with different types, used alternately, each get the answer
      for their own declaration (the first versions kept a process-wide cache
      keyed by name).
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

/-- `incAll (incAll [1, 2, 3])`. -/
def listArg : MetaM Expr := do
  let lit ← mkListLit (mkConst ``Nat) [mkNatLit 1, mkNatLit 2, mkNatLit 3]
  return mkApp (mkConst ``incAll) (mkApp (mkConst ``incAll) lit)

/-- `sumAll (incAll (incAll [1, 2, 3]))`. -/
def sample : MetaM Expr := return mkApp (mkConst ``sumAll) (← listArg)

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
  let e ← sample
  let r ← evalListArgs e
  unless r.isAppOf ``sumAll && isSpine r.appArg! do
    throwError "not reduced to a spine: {r}"
  unless (← isDefEq r e) do throwError "not definitionally equal: {r}"
  unless spineLen r.appArg! == 3 do throwError "wrong spine length: {r}"

-- Out of budget: the original expression, the Meta state from before.
run_meta do
  let e ← sample
  let k0 ← stateKey
  let r ← evalListArgs e (budget := 1)
  unless r == e do throwError "budget exhausted, but the expression changed: {r}"
  unless (← stateKey) == k0 do throwError "Meta state not restored after the budget ran out"

-- Failure (recursion limit): the original expression, the Meta state
-- restored, and no exception escapes.
run_meta do
  let e ← sample
  let k0 ← stateKey
  match ← lowDepth (evalListArgs e) with
  | some r => unless r == e do throwError "failed reduction changed the expression: {r}"
  | none => throwError "evalListArgs let a recursion-limit exception escape"
  unless (← stateKey) == k0 do throwError "Meta state not restored after a failed reduction"

-- A failed parameter analysis does not disable later calls.
run_meta do
  let low ← lowDepth (analyseParams ``sumAll)
  unless low == some none || low == none do
    throwError "maxRecDepth 1 did not make the analysis fail ({low}); the control needs a failure"
  unless (← analyseParams ``sumAll) == some #[true] do throwError "normal analysis of sumAll"
  let r ← evalListArgs (← sample)
  unless isSpine r.appArg! do throwError "reduction disabled after a failed analysis: {r}"

-- Two environments, the same name `ctlC` with different types, used
-- alternately (A, B, A, B): A's `ctlC` takes a list, B's a `Nat`.  Each call
-- must see its own declaration.  With a cache keyed by name and shared
-- between calls, B would treat its `Nat` argument as a list (after A), or
-- the second A call would not reduce (after B).
run_meta do
  let natTy := mkConst ``Nat
  let listTy ← mkAppM ``List #[natTy]
  let declare (argTy : Expr) : MetaM Environment := withoutModifyingEnv do
    let ty ← mkArrow argTy natTy
    addDecl (.axiomDecl { name := `ctlC, levelParams := [], type := ty, isUnsafe := false })
    getEnv
  let envA ← declare listTy
  let envB ← declare natTy
  let callA := mkApp (mkConst `ctlC) (← listArg)
  let callB := mkApp (mkConst `ctlC) (← mkAppM ``HAdd.hAdd #[mkNatLit 1, mkNatLit 2])
  let rA1 ← withEnv envA (evalListArgs callA)
  unless isSpine rA1.appArg! do throwError "env A (first): list argument not reduced: {rA1}"
  let rB ← withEnv envB (evalListArgs callB)
  unless rB == callB do throwError "env B: Nat argument treated as a list: {rB}"
  let rA2 ← withEnv envA (evalListArgs callA)
  unless isSpine rA2.appArg! do throwError "env A (after B): list argument not reduced: {rA2}"
  let rB2 ← withEnv envB (evalListArgs callB)
  unless rB2 == callB do throwError "env B (after A again): Nat argument treated as a list: {rB2}"

end Sparkle.Tests.Compiler.ListArgEval
