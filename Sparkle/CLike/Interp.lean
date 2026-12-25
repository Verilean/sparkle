/-
  Experimental C-like front end, part 3: the reference interpreter.

  Written on the typed AST with `Nat` values reduced modulo 2^w, independently of
  the lowering (no `Signal`, no `BitVec`).  It returns the value and the body
  cost `C` of notes/seq/c-like-frontend-design.md §4/§5.2, computed from the
  cost table over the statements actually executed.

  It is a small-step machine run for at most `fuel` events, so it is total.
  Events: a declaration or assignment, an `if` test, each evaluation of a
  `while` test, the final `return`.
-/
import Sparkle.CLike.Check

namespace Sparkle.CLike

inductive Outcome where
  | done (value : Nat) (cycles : Nat)
  | outOfFuel
  | badArgs (msg : String)
  deriving Repr, BEq, Inhabited

abbrev Env := List (String × Nat)

def Env.get (env : Env) (x : String) : Nat := (env.lookup x).getD 0

def Env.set (env : Env) (x : String) (v : Nat) : Env :=
  if (env.lookup x).isSome then env.map fun (y, u) => if y == x then (y, v) else (y, u)
  else env ++ [(x, v)]

def evalE (env : Env) : TExpr → Nat
  | .lit w n => n % 2 ^ w
  | .var w x => env.get x % 2 ^ w
  | .cast w e => evalE env e % 2 ^ w
  | .bin op w a b =>
    let x := evalE env a
    let y := evalE env b
    let r := match op with
      | .add => x + y
      | .sub => x + 2 ^ w - y
      | .mul => x * y
      | .and => x &&& y
      | .or => x ||| y
      | .xor => x ^^^ y
    r % 2 ^ w
  | .shl w e k => (evalE env e * 2 ^ k) % 2 ^ w
  | .shr _ e k => evalE env e / 2 ^ k
  | .bnot w e => 2 ^ w - 1 - evalE env e

def evalC (env : Env) : TCond → Bool
  | .rel op _ a b =>
    let x := evalE env a
    let y := evalE env b
    match op with
    | .lt => x < y | .le => x ≤ y | .gt => x > y | .ge => x ≥ y | .eq => x == y | .ne => x != y
  | .and a b => evalC env a && evalC env b
  | .or a b => evalC env a || evalC env b
  | .not a => !evalC env a

/-- Work items of the machine. -/
inductive Item where
  | stmt (s : TStmt)
  /-- a statement that runs in the cycle of the `while` test before it (cost 0) -/
  | fused (s : TStmt)
  | test (c : TCond) (body : List TStmt)
  | ret (e : TExpr)

structure Mach where
  env : Env
  todo : List Item
  cycles : Nat

/-- A `while` test (one event). -/
def testStep (m : Mach) (c : TCond) (body : List TStmt) (rest : List Item) : Mach :=
  if evalC m.env c then
    -- a body of one statement shares the test's cycle: that statement is `fused` (cost 0)
    let items := if TStmt.isSingleSet body then body.map .fused else body.map .stmt
    { m with todo := items ++ .test c body :: rest, cycles := m.cycles + 1 }
  else { m with todo := rest, cycles := m.cycles + 1 }

/-- One event.  `.inl` = finished with a value, `.inr` = the next machine. -/
def step (m : Mach) : Nat ⊕ Mach :=
  match m.todo with
  | [] => .inl 0   -- not reached: `run` always ends the list with `ret`
  | .ret e :: _ => .inl (evalE m.env e)
  | .stmt (.set x _ e) :: rest =>
    .inr { env := m.env.set x (evalE m.env e), todo := rest, cycles := m.cycles + 1 }
  | .fused (.set x _ e) :: rest =>
    .inr { env := m.env.set x (evalE m.env e), todo := rest, cycles := m.cycles }
  | .fused s :: rest => .inr { m with todo := .stmt s :: rest }   -- not reached (`isSingleSet`)
  | .stmt (.ite c t e) :: rest =>
    let br := if evalC m.env c then t else e
    .inr { m with todo := br.map .stmt ++ rest, cycles := m.cycles + 1 }
  | .stmt (.while c body) :: rest => .inr (testStep m c body rest)
  | .test c body :: rest => .inr (testStep m c body rest)

/-- At most `fuel` events; each `step` is one event. -/
def loop : Nat → Mach → Outcome
  | 0, _ => .outOfFuel
  | f + 1, m =>
    match step m with
    | .inl v => .done v m.cycles
    | .inr m' => loop f m'

/-- Run `f` on `args` with at most `fuel` events.  Arguments are checked first (arity, range):
`badArgs` takes precedence over `outOfFuel`. -/
def run (f : TFunc) (args : List Nat) (fuel : Nat) : Outcome :=
  if args.length != f.params.length then
    .badArgs s!"{f.name} takes {f.params.length} argument(s), got {args.length}"
  else
    match (f.params.zip args).find? (fun ((_, w), v) => v ≥ 2 ^ w) with
    | some ((x, w), v) => .badArgs s!"argument `{x}` = {v} does not fit in {tyName w}"
    | none =>
      let env : Env := f.params.zip args |>.map fun ((x, _), v) => (x, v)
      loop fuel { env, todo := f.body.map .stmt ++ [.ret f.ret], cycles := 0 }

end Sparkle.CLike
