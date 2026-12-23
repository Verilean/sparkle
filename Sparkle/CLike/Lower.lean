/-
  Experimental C-like front end, part 4: lowering to `circuit seq do` and the
  command `c_like_def NAME "source"`.

  One declaration or assignment is one `step`; `if` is a sequence `if`;
  `while` is a sequence `while`; the `return` is the Publish step.  The
  program waits for `start`, copies the inputs (Capture), runs the body,
  publishes, and returns to Idle (notes/seq/c-like-frontend-design.md §5).

  The command defines
  * `NAME : Signal Bool → (Signal (BitVec Nᵢ))* → Signal (BitVec (1 + N))`,
    the packed output `done ++ result`;
  * `NAME.result`, `NAME.done`: its two parts;
  * `NAME.src` (the source text) and `NAME.ast` (the checked program), for the
    reference interpreter.
  No theorem relates the lowering to the interpreter in this unit.
-/
import Lean
import Sparkle.CLike.Interp
import Sparkle.Core.CircuitSeq

namespace Sparkle.CLike

open Lean Elab Command
-- names inside the quotations below are resolved here
open Sparkle.Core.Domain Sparkle.Core.Signal

/-- The register of variable `x`. -/
def regId (x : String) : Ident := mkIdent (Name.mkSimple ("c_" ++ x))
/-- The input signal of parameter `x`. -/
def inId (x : String) : Ident := mkIdent (Name.mkSimple ("in_" ++ x))

def natLit (n : Nat) : TSyntax `term := Syntax.mkNumLit (toString n)

def bvLit (w n : Nat) : CommandElabM (TSyntax `term) :=
  `(BitVec.ofNat $(natLit w) $(natLit n))

def sigTy (w : Nat) : CommandElabM (TSyntax `term) :=
  `(Signal defaultDomain (BitVec $(natLit w)))

partial def lowerE : TExpr → CommandElabM (TSyntax `term)
  | .lit w n => do `((Signal.pure $(← bvLit w n) : $(← sigTy w)))
  | .var w x => do `(($(regId x) : $(← sigTy w)))
  | .cast w e => do
    `(Signal.map (fun v => BitVec.setWidth $(natLit w) v) $(← lowerE e))
  | .bin op _ a b => do
    let a ← lowerE a
    let b ← lowerE b
    match op with
    | .add => `(($a + $b))
    | .sub => `(($a - $b))
    | .mul => `(($a * $b))
    | .and => `(($a &&& $b))
    | .or => `(($a ||| $b))
    | .xor => `(($a ^^^ $b))
  | .shl w e k => do `(($(← lowerE e) <<< $(← bvLit w k)))
  | .shr w e k => do `(($(← lowerE e) >>> $(← bvLit w k)))
  | .bnot _ e => do `((~~~ $(← lowerE e)))

partial def lowerC : TCond → CommandElabM (TSyntax `term)
  | .rel op _ a b => do
    let a ← lowerE a
    let b ← lowerE b
    match op with
    | .lt => `(Signal.ult $a $b)
    | .gt => `(Signal.ult $b $a)
    | .le => `((~~~ (Signal.ult $b $a)))
    | .ge => `((~~~ (Signal.ult $a $b)))
    | .eq => `(Signal.beq $a $b)
    | .ne => `((~~~ (Signal.beq $a $b)))
  | .and a b => do `(($(← lowerC a) &&& $(← lowerC b)))
  | .or a b => do `(($(← lowerC a) ||| $(← lowerC b)))
  | .not a => do `((~~~ $(← lowerC a)))

/-- Right-hand side of an assignment: a whole literal is written as a constant. -/
def lowerRhs : TExpr → CommandElabM (TSyntax `term)
  | .lit w n => bvLit w n
  | e => lowerE e

mutual
partial def lowerStmts (ss : List TStmt) : CommandElabM (Array (TSyntax `seqStmt)) := do
  let mut out := #[]
  for s in ss do out := out.push (← lowerStmt s)
  return out

partial def lowerStmt : TStmt → CommandElabM (TSyntax `seqStmt)
  | .set x _ e => do
    let r := regId x
    `(seqStmt| step $r:ident <~ $(← lowerRhs e))
  | .ite c t e => do
    let ts ← lowerStmts t
    let es ← lowerStmts e
    `(seqStmt| if $(← lowerC c) then $ts* else $es*)
  | .while c body => do
    let bs ← lowerStmts body
    `(seqStmt| while $(← lowerC c) do $bs*)
end

/-- The `circuit seq do` term of a checked program. -/
def lowerFunc (f : TFunc) (start : Ident) : CommandElabM (TSyntax `term) := do
  let rRes := mkIdent `r_result
  let rDone := mkIdent `r_done
  let mut items : Array (TSyntax `seqTop) := #[]
  for (x, w) in f.vars do
    items := items.push (← `(seqTop| let $(regId x):ident ← Signal.reg $(← bvLit w 0)))
  items := items.push (← `(seqTop| let $rRes:ident ← Signal.reg $(← bvLit f.retW (2 ^ f.retW - 1))))
  items := items.push (← `(seqTop| let $rDone:ident ← Signal.reg $(← bvLit 1 0)))
  items := items.push (← `(seqTop| waitUntil $start))
  -- Capture: every input into its register, `done` cleared
  let mut cap : Array (TSyntax `cdoStmt) := #[]
  for (x, _) in f.params do
    cap := cap.push (← `(cdoStmt| $(regId x):ident <~ $(inId x)))
  cap := cap.push (← `(cdoStmt| $rDone:ident <~ $(← bvLit 1 0)))
  items := items.push (← `(seqTop| step $cap*))
  for s in ← lowerStmts f.body do
    items := items.push (← `(seqTop| $s:seqStmt))
  -- Publish
  items := items.push (← `(seqTop| step
      $rRes:ident <~ $(← lowerRhs f.ret)
      $rDone:ident <~ $(← bvLit 1 1)))
  items := items.push (← `(seqTop| return ($rDone : Signal defaultDomain (BitVec 1)) ++
      ($rRes : $(← sigTy f.retW))))
  `(circuit seq do $items*)

syntax (name := cLikeDef) "c_like_def " ident str : command

@[command_elab cLikeDef] def elabCLikeDef : CommandElab := fun stx => do
  let name := stx[1]
  let src := stx[2]
  let some srcStr := src.isStrLit? | throwErrorAt src "c_like_def: expected a string literal"
  let f ← match compile srcStr with
    | .ok f => pure f
    | .error msg => throwErrorAt src "c_like_def: {msg}"
  let nm : Ident := ⟨name⟩
  let start := mkIdent `start
  let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) :=
    #[← `(bracketedBinder| ($start : Signal defaultDomain Bool))]
  let mut args : Array (TSyntax `term) := #[start]
  for (x, w) in f.params do
    binders := binders.push (← `(bracketedBinder| ($(inId x) : $(← sigTy w))))
    args := args.push (inId x)
  let body ← lowerFunc f start
  let outW ← `(1 + $(natLit f.retW))
  let srcN := mkIdent (nm.getId ++ `src)
  let astN := mkIdent (nm.getId ++ `ast)
  let resN := mkIdent (nm.getId ++ `result)
  let doneN := mkIdent (nm.getId ++ `done)
  elabCommand (← `(command|
    open Sparkle.Core.Domain Sparkle.Core.Signal in
    def $nm $binders* : Signal defaultDomain (BitVec $outW) := $body))
  elabCommand (← `(command|
    def $srcN : String := $(quote srcStr)))
  elabCommand (← `(command|
    /-- The checked program (the source is checked again when this is evaluated). -/
    def $astN : Sparkle.CLike.TFunc :=
      match Sparkle.CLike.compile $srcN with
      | .ok f => f
      | .error _ => default))
  elabCommand (← `(command|
    open Sparkle.Core.Domain Sparkle.Core.Signal in
    def $resN $binders* : Signal defaultDomain (BitVec $(natLit f.retW)) :=
      Signal.map (fun v => BitVec.setWidth $(natLit f.retW) v) ($nm $args*)))
  elabCommand (← `(command|
    open Sparkle.Core.Domain Sparkle.Core.Signal in
    def $doneN $binders* : Signal defaultDomain Bool :=
      Signal.map (fun v => v.getLsbD $(natLit f.retW)) ($nm $args*)))

end Sparkle.CLike
