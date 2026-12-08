/-
  List arguments, reduced once

  A circuit built by recursion over a `List (Signal ..)` — a row of
  processing elements fed by the previous row, a reduction over all
  outputs — reaches the translator as a recursive call whose list
  argument is an unevaluated term such as `meshRows 0 as (replicate n 0)`.
  The translator inlines the call one step at a time, and each step
  asked Lean's `whnf` for the next `cons` cell of that term.  `whnf`
  reduces call-by-name and keeps no cache for terms with free variables,
  so the tail it returned was again an unevaluated term holding the
  previous rows' unevaluated tails: every step redid the work of all
  earlier steps, and an N x N mesh took minutes at 16 x 16.

  `evalListArgs` runs before a definition is inlined.  For each argument
  in a `List` parameter position it reduces the argument call-by-value to
  a literal spine `[x₀, x₁, …]`: before unfolding a function it first
  reduces that function's own `List` arguments, and it memoizes every
  list it reduced within one call.  List elements are left as they are;
  only the spine is reduced.  The result is definitionally equal to the
  argument (it is obtained by `whnf` steps only), so the translator sees
  the same elements and emits the same circuit.

  Anything it cannot reduce to a constructor — a list depending on a
  free variable, an opaque function, a well-founded definition — is left
  in place, and the translator handles it as before.
-/

import Lean

namespace Sparkle.Compiler.ListArgEval

open Lean Meta

/-- `true` when `e` is `[]` or `x :: t` with `t` again a literal spine. -/
partial def isSpine (e : Expr) : Bool :=
  if e.isAppOfArity ``List.nil 1 then true
  else if e.isAppOfArity ``List.cons 3 then isSpine e.appArg!
  else false

/-- `true` when `ty` is `List α` (up to reducible unfolding). -/
def isListType (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isAppOf ``List

/-- Which parameter positions of `c` have a `List` type, in the current
    environment.  A failed analysis (e.g. a recursion or heartbeat limit hit
    while reducing the type) is reported as `none`. -/
def analyseParams (c : Name) : MetaM (Option (Array Bool)) := do
  let some info := (← getEnv).find? c | return some #[]
  -- `tryCatchRuntimeEx`: a recursion or heartbeat limit is a runtime
  -- exception, which plain `try`/`catch` does not catch.
  tryCatchRuntimeEx
    (some <$> forallTelescopeReducing info.type fun xs _ =>
      xs.mapM fun x => do isListType (← inferType x))
    (fun _ => return none)

/-- Step budget per `evalListArgs` call; when it runs out the argument is
    left unevaluated (the translator then reduces it as before). -/
def stepBudget : Nat := 200000

/-- State of one `evalListArgs` call.  Everything cached here lives only for
    that call, in that call's environment: nothing is shared with other
    calls, other commands or other environments. -/
structure EvalState where
  /-- reduced lists, by the term they were reduced from -/
  lists : Std.HashMap Expr Expr := {}
  /-- `List` parameter positions, by constant (successful analyses only) -/
  params : Std.HashMap Name (Array Bool) := {}
  /-- steps left -/
  budget : Nat

abbrev EvalM := StateRefT EvalState MetaM

private def tick : EvalM Bool := do
  let st ← get
  if st.budget == 0 then return false
  set { st with budget := st.budget - 1 }
  return true

/-- `analyseParams`, cached for this call; a failure is not cached. -/
def listParams (c : Name) : EvalM (Array Bool) := do
  if let some r := (← get).params.get? c then return r
  match ← analyseParams c with
  | some r =>
    modify fun st => { st with params := st.params.insert c r }
    return r
  | none => return #[]

mutual
/-- Reduce the list `e` to a literal spine, call-by-value.  Returns a
    term definitionally equal to `e`; a tail that does not reduce to a
    constructor is returned unevaluated. -/
partial def evalList (e : Expr) : EvalM Expr := do
  if isSpine e then return e
  if let some r := (← get).lists.get? e then return r
  unless ← tick do return e
  let r ← evalListCore e
  modify fun st => { st with lists := st.lists.insert e r }
  return r

partial def evalListCore (e : Expr) : EvalM Expr := do
  let e1 ← whnfCore e
  let f := e1.getAppFn
  match f with
  | .const ``List.nil _ => return e1
  | .const ``List.cons _ =>
    if e1.getAppNumArgs != 3 then return e1
    let args := e1.getAppArgs
    return mkApp3 f args[0]! args[1]! (← evalList args[2]!)
  | .const c _ =>
    -- Call by value: reduce the function's own list arguments first,
    -- so its body matches on (and recurses over) literal spines.
    let args ← evalArgs c e1.getAppArgs
    let e2 := mkAppN f args
    match ← unfoldDefinition? e2 with
    | some e3 => evalList e3
    | none =>
      let e3 ← whnf e2
      if e3 == e2 then return e2 else evalList e3
  | _ =>
    let e3 ← whnf e1
    if e3 == e1 then return e1 else evalList e3

/-- Reduce the arguments of `c` that sit in a `List` parameter position. -/
partial def evalArgs (c : Name) (args : Array Expr) : EvalM (Array Expr) := do
  let ps ← listParams c
  let mut out := args
  for i in [0:min ps.size args.size] do
    if ps[i]! && !args[i]!.hasLooseBVars then
      out := out.set! i (← evalList args[i]!)
  return out
end

/-- Reduce the `List` arguments of the application `e` (head a constant)
    to literal spines.  Returns `e` itself when nothing changed, when the
    head is not a constant, or when the reduction fails or runs out of
    `budget` steps; in the last two cases the Meta state is restored to
    what it was before the call. -/
def evalListArgs (e : Expr) (budget : Nat := stepBudget) : MetaM Expr := do
  let .const c _ := e.getAppFn | return e
  let s ← saveState
  tryCatchRuntimeEx
    (do
      let (r, st) ← (go c).run { budget }
      if st.budget == 0 then
        s.restore
        return e
      return r)
    (fun _ => do
      s.restore
      return e)
where
  go (c : Name) : EvalM Expr := do
    let ps ← listParams c
    let args := e.getAppArgs
    -- Fast path: no list parameter, or every list argument already a spine.
    let mut todo := false
    for i in [0:min ps.size args.size] do
      if ps[i]! && !isSpine args[i]! then todo := true
    unless todo do return e
    return mkAppN e.getAppFn (← evalArgs c args)

end Sparkle.Compiler.ListArgEval
