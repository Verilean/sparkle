/-
  Experimental C-like front end, part 2: the typed AST and the checker
  (types, literal typing, scope, definite initialization, the final `return`).
  Rules: notes/seq/c-like-frontend-design.md §1–§3.
-/
import Sparkle.CLike.Parse

namespace Sparkle.CLike

/-- Value operators of the typed AST. -/
inductive VOp where
  | add | sub | mul | and | or | xor
  deriving Repr, BEq, Inhabited

/-- Comparisons of the typed AST (unsigned). -/
inductive ROp where
  | lt | le | gt | ge | eq | ne
  deriving Repr, BEq, Inhabited

/-- A typed value expression; every node carries its width. -/
inductive TExpr where
  | lit (w n : Nat)
  | var (w : Nat) (x : String)
  | cast (w : Nat) (e : TExpr)                 -- to width `w`
  | bin (op : VOp) (w : Nat) (a b : TExpr)
  | shl (w : Nat) (e : TExpr) (k : Nat)
  | shr (w : Nat) (e : TExpr) (k : Nat)
  | bnot (w : Nat) (e : TExpr)
  deriving Repr, BEq, Inhabited

def TExpr.width : TExpr → Nat
  | .lit w _ | .var w _ | .cast w _ | .bin _ w _ _ | .shl w _ _ | .shr w _ _ | .bnot w _ => w

inductive TCond where
  | rel (op : ROp) (w : Nat) (a b : TExpr)
  | and (a b : TCond)
  | or (a b : TCond)
  | not (a : TCond)
  deriving Repr, BEq, Inhabited

inductive TStmt where
  | set (x : String) (w : Nat) (e : TExpr)     -- declaration or assignment
  | ite (c : TCond) (t e : List TStmt)
  | while (c : TCond) (body : List TStmt)
  deriving Repr, Inhabited

structure TFunc where
  name : String
  retW : Nat
  params : List (String × Nat)
  /-- every variable (parameters first), with its width: one register each -/
  vars : List (String × Nat)
  body : List TStmt
  ret : TExpr
  deriving Repr, Inhabited

def tyName (w : Nat) : String := s!"uint{w}_t"

/-- A `while` body of exactly one declaration or assignment shares the test's cycle. -/
def TStmt.isSingleSet : List TStmt → Bool
  | [.set _ _ _] => true
  | _ => false

/-! ### Checker -/

structure Ctx where
  /-- names visible here, innermost last -/
  scope : List (String × Nat)
  /-- every name declared so far in the function -/
  declared : List (String × Nat)

abbrev CheckM := StateT Ctx (Except String)

def lookupVar (x : String) : CheckM Nat := do
  match (← get).scope.lookup x with
  | some w => return w
  | none =>
    if ((← get).declared.lookup x).isSome then
      throw s!"`{x}` is used outside the block that declares it"
    else throw s!"`{x}` is not declared (a declaration's initializer cannot read the variable it declares)"

def liftE {α} (x : Except String α) : CheckM α := match x with
  | .ok a => pure a
  | .error m => throw m

def litAt (w n : Nat) : Except String TExpr :=
  if n < 2 ^ w then .ok (.lit w n)
  else .error s!"literal {n} does not fit in {tyName w}"

def vop? : BinOp → Option VOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .and => some .and | .or => some .or | .xor => some .xor
  | _ => none

def rop? : BinOp → Option ROp
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- Type a value expression bottom up.  A literal gets the type of the typed operand next to it;
a literal with no typed operand next to it is refused here (see `checkAt` for the whole right-hand
side of an assignment and the `return` expression). -/
partial def infer : Raw → CheckM TExpr
  | .lit n => throw s!"literal {n} has no type here: put it next to a typed operand, or assign it directly"
  | .var x => return .var (← lookupVar x) x
  | .cast w e => do
    if let .lit n := e then
      throw s!"a cast of a literal (`({tyName w}){n}`) is not supported; the literal takes its type from where it is used"
    return .cast w (← infer e)
  | .bnot e => do
    if let .lit _ := e then throw "`~` of a literal is not supported"
    let t ← infer e
    return .bnot t.width t
  | .lnot _ => throw "a condition (`!`) is used as a value"
  | .bin op a b => do
    if op == .shl || op == .shr then
      let .lit k := b | throw s!"the shift amount of `{op.show}` must be a literal"
      if let .lit _ := a then throw s!"`{op.show}` of a literal is not supported"
      let t ← infer a
      unless k < t.width do throw s!"shift amount {k} is not below the width {t.width}"
      return if op == .shl then .shl t.width t k else .shr t.width t k
    let some v := vop? op | throw s!"a condition (`{op.show}`) is used as a value"
    match a, b with
    | .lit n, .lit m => throw s!"`{n} {op.show} {m}`: both operands are literals, so the expression has no type"
    | .lit n, _ => do
      let tb ← infer b
      return .bin v tb.width (← litAt tb.width n) tb
    | _, .lit m => do
      let ta ← infer a
      return .bin v ta.width ta (← litAt ta.width m)
    | _, _ => do
      let ta ← infer a
      let tb ← infer b
      unless ta.width == tb.width do
        throw s!"`{op.show}` on {tyName ta.width} and {tyName tb.width}: there are no implicit conversions, add a cast"
      return .bin v ta.width ta tb

/-- The whole right-hand side / `return` expression, against the target width. -/
def checkAt (w : Nat) (what : String) : Raw → CheckM TExpr
  | .lit n => liftE (litAt w n)
  | e => do
    let t ← infer e
    unless t.width == w do
      throw s!"{what} has type {tyName w} but the expression has type {tyName t.width}; add a cast"
    return t

partial def checkCond : Raw → CheckM TCond
  | .bin .land a b => return .and (← checkCond a) (← checkCond b)
  | .bin .lor a b => return .or (← checkCond a) (← checkCond b)
  | .lnot a => return .not (← checkCond a)
  | .bin op a b => do
    let some r := rop? op | throw s!"a value (`{op.show}`) is used as a condition; compare it, e.g. `!= 0`"
    match a, b with
    | .lit n, .lit m => throw s!"`{n} {op.show} {m}` compares two literals"
    | .lit n, _ => do
      let tb ← infer b
      return .rel r tb.width (← liftE (litAt tb.width n)) tb
    | _, .lit m => do
      let ta ← infer a
      return .rel r ta.width ta (← liftE (litAt ta.width m))
    | _, _ => do
      let ta ← infer a
      let tb ← infer b
      unless ta.width == tb.width do
        throw s!"`{op.show}` on {tyName ta.width} and {tyName tb.width}: add a cast"
      return .rel r ta.width ta tb
  | _ => throw "a value is used as a condition; compare it, e.g. `!= 0`"

/-- Run `m` in a nested block: names declared inside are not visible after it. -/
def inBlock {α} (m : CheckM α) : CheckM α := do
  let saved := (← get).scope
  let r ← m
  modify fun c => { c with scope := saved }
  return r

mutual
partial def checkStmts : List PStmt → CheckM (List TStmt)
  | [] => return []
  | s :: ss => return (← checkStmt s) :: (← checkStmts ss)

partial def checkStmt : PStmt → CheckM TStmt
  | .decl w x e => do
    if ((← get).declared.lookup x).isSome then
      throw s!"`{x}` is declared twice (each name is declared once per function)"
    -- the initializer is checked before `x` exists
    let t ← checkAt w s!"the declaration of `{x}`" e
    modify fun c => { scope := c.scope ++ [(x, w)], declared := c.declared ++ [(x, w)] }
    return .set x w t
  | .assign x e => do
    let w ← lookupVar x
    return .set x w (← checkAt w s!"`{x}`" e)
  | .ite c t e => do
    let tc ← checkCond c
    let tt ← inBlock (checkStmts t)
    let te ← inBlock (checkStmts e)
    return .ite tc tt te
  | .while c body => do
    if body.isEmpty then throw "a `while` with an empty body is not supported"
    let tc ← checkCond c
    return .while tc (← inBlock (checkStmts body))
  | .ret _ => throw "`return` is only allowed as the last statement of the function"
end

def check (f : PFunc) : Except String TFunc := do
  let mut seen : List String := []
  for (x, _) in f.params do
    if seen.contains x then throw s!"parameter `{x}` is declared twice"
    seen := seen ++ [x]
  let (stmts, last) ← match f.body.reverse with
    | .ret e :: rest => pure (rest.reverse, e)
    | _ => throw "the function must end with `return …;`"
  let act : CheckM (List TStmt × TExpr) := do
    let b ← checkStmts stmts
    let r ← checkAt f.retW "the return value" last
    return (b, r)
  let ((body, ret), ctx) ← act.run { scope := f.params, declared := f.params }
  return { name := f.name, retW := f.retW, params := f.params, vars := ctx.declared, body, ret }

/-- Parse and check. -/
def compile (src : String) : Except String TFunc := do
  check (← parse src)

end Sparkle.CLike
