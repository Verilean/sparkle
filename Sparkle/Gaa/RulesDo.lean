import Sparkle.Gaa.GenPCmd
import Sparkle.Gaa.MethodsSurface
import Lean

/-!
  GAA unit B: the `rules do` surface syntax.

  ```
  rules NAME (x y : Bool) (d : BitVec 8) do
    reg r : BitVec 8 := 0#8
    let t := <expr>                         -- combinational sharing (substituted)
    rule up when <guard> => r <~ <expr>; s <~@1 <expr>
    schedule [up, down]                     -- optional: omitted = the order of the `rule`s above
    return <expr>
  ```

  The command reads the items, checks them (refusals below), translates every expression into the
  typed core and emits ordinary definitions

  * `NAME.Γ`, `NAME.Δ`, `NAME.init`, `NAME.rule.<r>` (a `Rule`/`RuleP` each), `NAME.out`,
    `NAME.sys : Sys Γ Δ w` (or `SysP` when some rule uses port 1), `NAME.ruleNames`;
  * then `gaa_circuit NAME (x y …) := NAME.sys` (or `gaa_circuitP`), which emits the `circuit do`
    definition `NAME`, `NAME.eq_toSignal` and `NAME.T4`.

  The user never writes `E` terms.  A `let` is substituted: the core has no `let`, so a shared
  value appears in the `E` term (the `Sys` value stays a tree) at every use; the emitted circuit
  computes a subterm that occurs twice once, in one `let` of the `circuit do` (`gaa.shareLets`).

  Reads and writes: `r` is `r@0`; `r@1` reads at port 1; `r <~ e` writes at port 0, `r <~@1 e`
  at port 1.  A conditional `if c then r <~ a` without `else` holds `r` (read at the port of the
  write) in the untaken branch: `mux c a r`.  All right-hand sides read the cycle-start state
  (as in the core), also after a `<~` earlier in the same rule.
-/

namespace Sparkle.Gaa.RulesDo

open Lean Elab Command Term Meta Sparkle.Gaa.Gen

/-! ### Syntax (item keywords `reg`, `rule`, `when`, `schedule` are non-reserved; the command keyword `rules` and the
signed comparisons are `scoped`: `open Sparkle.Gaa.RulesDo`) -/

/-- Signed comparisons `<ₛ`, `≤ₛ`, `>ₛ`, `≥ₛ` (only meaningful inside `rules do`; as plain terms
they are `BitVec.slt`/`BitVec.sle`). -/
scoped syntax:50 term:51 " <ₛ " term:51 : term
scoped syntax:50 term:51 " ≤ₛ " term:51 : term
scoped syntax:50 term:51 " >ₛ " term:51 : term
scoped syntax:50 term:51 " ≥ₛ " term:51 : term

scoped macro_rules
  | `($a <ₛ $b) => `(BitVec.slt $a $b)
  | `($a ≤ₛ $b) => `(BitVec.sle $a $b)
  | `($a >ₛ $b) => `(BitVec.slt $b $a)
  | `($a ≥ₛ $b) => `(BitVec.sle $b $a)

declare_syntax_cat gaaStmt (behavior := both)
declare_syntax_cat gaaItem (behavior := both)
declare_syntax_cat gaaBinder
declare_syntax_cat gaaTy

/-- `r <~ e`: write at port 0. -/
syntax (name := stWrite) ident " <~ " (colGt term) (";")? : gaaStmt
/-- `r <~@1 e`: write at port 0 or 1. -/
syntax (name := stWriteP) ident " <~@" num (colGt term) (";")? : gaaStmt
/-- rule-local `let`. -/
syntax (name := stLet) "let " ident " := " (colGt term) (";")? : gaaStmt
/-- `if c then … (else …)?`. -/
syntax (name := stIf) "if " (colGt term) " then" withPosition((colGe gaaStmt)*)
  (" else" withPosition((colGe gaaStmt)*))? : gaaStmt

syntax (name := itReg) &"reg " ident " : " (colGt term) " := " (colGt term) : gaaItem
syntax (name := itLet) "let " ident " := " (colGt term) : gaaItem
syntax (name := itRule) &"rule " ident (&"when " (colGt term))? " => "
  withPosition((colGe gaaStmt)*) : gaaItem
syntax (name := itSched) &"schedule " "[" ident,* "]" : gaaItem
syntax (name := itRet) "return " (colGt term) : gaaItem

/-- `f.m e …`: a top-level call of an action method of the instance `f`. -/
syntax (name := stCall) ident (colGt term:max)* (";")? : gaaStmt

syntax (name := tyBool) &"Bool" : gaaTy
syntax (name := tyBv) &"BitVec " num : gaaTy

/-- `inst f : TEMPLATE`: an instance of a module template (in a `rules` design), or a nested template
(refused inside a `rules module`). -/
syntax (name := itInst) &"inst " ident " : " ident : gaaItem
/-- `method m (p : T) when g => r <~ e; …`: an action method of a template. -/
syntax (name := itMethA) &"method " ident gaaBinder* (&"when " (colGt term))? " => "
  withPosition((colGe gaaStmt)*) : gaaItem
/-- `method m : BitVec n when g := e`: a value method of a template. -/
syntax (name := itMethV) &"method " ident gaaBinder* " : " gaaTy (&"when " (colGt term))? " := "
  (colGt term) : gaaItem

syntax (name := binder) "(" ident+ " : " term ")" : gaaBinder

/-- `rules NAME (inputs : types)* do items`. -/
scoped syntax (name := rulesCmd) "rules " ident gaaBinder* " do"
  withPosition((colGe gaaItem)*) : command

/-- `rules module NAME do items`: a module template (registers, methods). -/
scoped syntax (name := rulesModCmd) "rules " "module " ident " do"
  withPosition((colGe gaaItem)*) : command

/-! ### The checked core expression tree -/

/-- An expression of the core grammar with widths; `reg w i p` reads register `i` at port `p`.
`bin`: `w` is the operand width (the comparisons have width 1). -/
inductive Ex where
  | const (w v : Nat)
  | reg (w i p : Nat)
  | inp (w j : Nat)
  | un (op : String) (w : Nat) (a : Ex)
  | bin (op : String) (w : Nat) (a b : Ex)
  | mux (w : Nat) (c t e : Ex)
  | cat (w1 w2 : Nat) (a b : Ex)
  | slice (w : Nat) (a : Ex) (hi lo : Nat)
  /-- `f.m args`: a value call (instance, method index in the template's `meths`, result width). -/
  | vcall (inst meth w : Nat) (args : List Ex)
  /-- `f.m.valid args`: the guard of a value method as a value (only in `return`). -/
  | vvalid (inst meth : Nat) (args : List Ex)
  deriving Inhabited, BEq

def cmpOps : List String := ["eq", "lt", "le", "slt", "sle"]

def Ex.width : Ex → Nat
  | .const w _ => w
  | .reg w _ _ => w
  | .inp w _ => w
  | .un _ w _ => w
  | .bin op w _ _ => if cmpOps.contains op then 1 else w
  | .mux w _ _ _ => w
  | .cat w1 w2 _ _ => w1 + w2
  | .slice _ _ hi lo => hi - lo + 1
  | .vcall _ _ w _ => w
  | .vvalid .. => 1

partial def Ex.hasP1 : Ex → Bool
  | .const .. => false
  | .reg _ _ p => p == 1
  | .inp .. => false
  | .un _ _ a => a.hasP1
  | .bin _ _ a b => a.hasP1 || b.hasP1
  | .mux _ c t e => c.hasP1 || t.hasP1 || e.hasP1
  | .cat _ _ a b => a.hasP1 || b.hasP1
  | .slice _ a _ _ => a.hasP1
  | .vcall _ _ _ args => args.any fun a => a.hasP1
  | .vvalid _ _ args => args.any fun a => a.hasP1

/-- Does the term contain a `f.m.valid`? -/
partial def Ex.hasValid : Ex → Bool
  | .const .. => false
  | .reg .. => false
  | .inp .. => false
  | .un _ _ a => a.hasValid
  | .bin _ _ a b => a.hasValid || b.hasValid
  | .mux _ c t e => c.hasValid || t.hasValid || e.hasValid
  | .cat _ _ a b => a.hasValid || b.hasValid
  | .slice _ a _ _ => a.hasValid
  | .vcall _ _ _ args => args.any fun a => a.hasValid
  | .vvalid .. => true

/-- Does the term read input (parameter) `j`? -/
partial def Ex.usesInp (j : Nat) : Ex → Bool
  | .const .. => false
  | .reg .. => false
  | .inp _ j' => j == j'
  | .un _ _ a => a.usesInp j
  | .bin _ _ a b => a.usesInp j || b.usesInp j
  | .mux _ c t e => c.usesInp j || t.usesInp j || e.usesInp j
  | .cat _ _ a b => a.usesInp j || b.usesInp j
  | .slice _ a _ _ => a.usesInp j
  | .vcall _ _ _ args => args.any fun a => a.usesInp j
  | .vvalid _ _ args => args.any fun a => a.usesInp j

/-- A method of a module template, as the elaborator keeps it (bodies over the template registers
and the parameters). -/
structure MethInfo where
  name : Name
  isAction : Bool
  params : Array (Name × Nat) := #[]
  /-- result width (value methods) -/
  w : Nat := 0
  guard : Ex := .const 1 1
  body : Ex := .const 1 0
  /-- action methods: register, port, right-hand side -/
  writes : Array (Nat × Nat × Ex) := #[]
  /-- methods of the template called in the body (refused) -/
  calls : List String := []
  deriving Inhabited

/-- A module template: the surface information kept in the environment for `inst`. -/
structure TplInfo where
  /-- the name of the constant `NAME : Template` -/
  id : Name
  /-- the name string of the template (`Template.name`) -/
  tname : String
  regs : Array (Name × Nat) := #[]
  inits : Array Nat := #[]
  meths : Array MethInfo := #[]
  nested : List String := []
  deriving Inhabited

/-- An instance in a design: its name, template and first register in the design. -/
structure InstInfo where
  name : Name
  tpl : TplInfo
  off : Nat
  deriving Inhabited

/-- A top-level action call of a rule: instance, method index, arguments. -/
structure CallS where
  inst : Nat
  meth : Nat
  args : Array Ex
  src : Syntax
  deriving Inhabited

/-- Names in scope: registers and inputs (name, width) and the `let`s (innermost first). -/
structure Ctx where
  regs : Array (Name × Nat) := #[]
  inps : Array (Name × Nat) := #[]
  lets : List (Name × Ex) := []
  insts : Array InstInfo := #[]
  /-- inside `return`: `f.m.valid` is meaningful -/
  inReturn : Bool := false
  /-- the methods of the template being declared (a call of one of them is refused) -/
  tplMeths : Array Name := #[]
  tplName : String := ""
  /-- calls written in a template method body -/
  callLog : Option (IO.Ref (Array String)) := none
  /-- the action calls of the rule being read -/
  callsRef : Option (IO.Ref (Array CallS)) := none

/-- Source text of a syntax tree on one line (for messages), without surrounding trivia. -/
def txt (s : Syntax) : String :=
  let raw := match s.getSubstring? (withLeading := false) (withTrailing := false) with
    | some ss => ss.toString
    | none => s.reprint.getD "?"
  " ".intercalate (((raw.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ ""))

partial def isBareLit (s : Term) : Bool :=
  match s with
  | `(($e)) => isBareLit e
  | _ => s.raw.isNatLit?.isSome

def litEx (stx : Syntax) (w v : Nat) : CommandElabM Ex := do
  if v ≥ 2 ^ w then
    throwErrorAt stx "rules do: the literal `{txt stx}` does not fit in {w} bit(s)"
  return .const w v

def names (c : Ctx) : String :=
  ", ".intercalate ((c.lets.map (·.1.toString)) ++ (c.regs.map (·.1.toString)).toList ++
    (c.inps.map (·.1.toString)).toList)

/-! ### Templates in the environment, and the core's own checks -/

initialize tplExt : SimplePersistentEnvExtension TplInfo (NameMap TplInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m i => m.insert i.id i
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m i => m.insert i.id i) m) {}
  }

def findTpl? (env : Environment) (id : Name) : Option TplInfo := (tplExt.getState env).find? id

def strLit (s : String) : TSyntax `term := Syntax.mkStrLit s

/-- `[n₁, n₂, …]` as a term. -/
def natListTerm (ns : List Nat) : CommandElabM (TSyntax `term) := do
  let els : Array (TSyntax `term) := ns.toArray.map fun n => Syntax.mkNumLit (toString n)
  `([$els,*])

/-- Evaluate a term of type `Option String` (the message of a core check). -/
private unsafe def evalMsgImpl (e : Expr) : Lean.Meta.MetaM (Option String) :=
  Lean.Meta.evalExpr (Option String) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)) e

@[implemented_by evalMsgImpl]
private opaque evalMsgExpr (e : Expr) : Lean.Meta.MetaM (Option String)

def evalMsg (t : TSyntax `term) : CommandElabM (Option String) := liftTermElabM do
  let ty := mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)
  let e ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  evalMsgExpr (← instantiateMVars e)

/-- The skeleton (`Inst.sk`) of an instance: names, signatures, calls. -/
def skInst (I : InstInfo) : CommandElabM (TSyntax `term) := do
  let vms ← (I.tpl.meths.filter (!·.isAction)).mapM fun m => do
    `(($(strLit m.name.toString), $(← natListTerm (m.params.toList.map (·.2))), $(Syntax.mkNumLit (toString m.w)),
        [$(m.calls.toArray.map strLit),*]))
  let ams ← (I.tpl.meths.filter (·.isAction)).mapM fun m => do
    `(($(strLit m.name.toString), $(← natListTerm (m.params.toList.map (·.2))),
        [$(m.calls.toArray.map strLit),*]))
  `(Sparkle.Gaa.Methods.Inst.sk $(strLit I.name.toString) [$vms,*] [$ams,*] [])

/-- The refusal of the core's `resolveCall` for a written call (instance, method, argument widths,
where it stands: `stmt`, `branch` or `expr`), as its message. -/
def resolveRefusal (c : Ctx) (inst meth : String) (ws : List Nat) (k : Name) : CommandElabM (Option String) := do
  let insts ← c.insts.mapM skInst
  let ctxK := mkIdent (`Sparkle.Gaa.Methods.CallCtx ++ k)
  evalMsg (← `(Sparkle.Gaa.Methods.resolveMsg [$insts,*]
    ⟨$(strLit inst), $(strLit meth), $(← natListTerm ws), $ctxK⟩))

/-- Instance and the rest of the name (`f.m` → instance `f`, `[m]`). -/
def lookupInst (c : Ctx) (nm : Name) : Option (Nat × Array String) :=
  match nm.components.map (·.toString) with
  | f :: rest => (c.insts.findIdx? (·.name.toString == f)).map fun i => (i, rest.toArray)
  | [] => none

def refuseAt (ref : Syntax) (msg : Option String) : CommandElabM α :=
  throwErrorAt ref "rules do: {msg.getD "unresolved call"}"

/-- The term of a resolved value call. -/
def mkCallEx (c : Ctx) (ii mi : Nat) (isValid : Bool) (xs : Array Ex) : Ex :=
  if isValid then .vvalid ii mi xs.toList
  else .vcall ii mi (c.insts[ii]!.tpl.meths[mi]!.w) xs.toList

mutual

/-- Translate an expression; `exp` is the width a bare numeral takes (from context). -/
partial def elabEx (c : Ctx) (stx : Term) (exp : Option Nat) : CommandElabM Ex := do
  let sameW (a b : Ex) : CommandElabM Unit := do
    unless a.width == b.width do
      throwErrorAt stx "rules do: width mismatch in `{txt stx}`: {a.width} bit(s) against {b.width}"
  -- operands of one operator: a bare numeral takes the width of the other operand
  let pair (a b : Term) (e : Option Nat) : CommandElabM (Ex × Ex) := do
    if isBareLit a && !isBareLit b then
      let y ← elabEx c b e
      let x ← elabEx c a (some y.width)
      return (x, y)
    else
      let x ← elabEx c a e
      let y ← elabEx c b (some x.width)
      return (x, y)
  let arith (op : String) (a b : Term) : CommandElabM Ex := do
    let (x, y) ← pair a b exp
    sameW x y
    return .bin op x.width x y
  let cmp (op : String) (a b : Term) (swap : Bool := false) : CommandElabM Ex := do
    let (x, y) ← pair a b none
    sameW x y
    return if swap then .bin op x.width y x else .bin op x.width x y
  let one (e : Term) : CommandElabM Ex := do
    let x ← elabEx c e (some 1)
    unless x.width == 1 do
      throwErrorAt e "rules do: `{txt e}` has {x.width} bit(s), a 1-bit condition is needed"
    return x
  match stx with
  | `(($e)) => elabEx c e exp
  | `($n:num) =>
    match exp with
    | some w => litEx stx w n.getNat
    | none =>
      throwErrorAt stx "rules do: cannot infer the width of the literal `{txt stx}`; write `{txt stx}#w`"
  | `($n:num#$w:num) => litEx stx w.getNat n.getNat
  | `(@$_:ident) => throwErrorAt stx "rules do: `{txt stx}` is not in the rule expression grammar: explicit application"
  | `($x:ident@$p:num) =>
    let nm := x.getId
    if c.inps.any (·.1 == nm) then
      throwErrorAt stx "rules do: port annotation on input `{nm}`: inputs have no ports"
    else if c.lets.any (·.1 == nm) then
      throwErrorAt stx "rules do: port annotation on `{nm}`: only registers have ports (`{nm}` is a let-bound value)"
    else match c.regs.findIdx? (·.1 == nm) with
      | some i =>
        unless p.getNat == 0 || p.getNat == 1 do
          throwErrorAt stx "rules do: `{txt stx}`: a register has ports 0 and 1"
        return .reg c.regs[i]!.2 i p.getNat
      | none => throwErrorAt x "rules do: unknown register `{nm}`"
  | `($x:ident) =>
    let nm := x.getId
    unless nm.isAtomic do
      -- a register of an instance (read directly: refused later by the core), or a call `f.m`
      match c.regs.findIdx? (·.1 == nm) with
      | some i => return .reg c.regs[i]!.2 i 0
      | none =>
        match lookupInst c nm with
        | some (ii, rest) =>
          let (ii, mi, isValid, xs) ← elabCall c stx ii rest #[] `expr
          return mkCallEx c ii mi isValid xs
        | none =>
          throwErrorAt x "rules do: `{txt stx}` is not in the rule expression grammar: `{nm}` is a qualified name or a projection, an arbitrary Lean term"
    match c.lets.find? (·.1 == nm) with
    | some (_, e) => return e
    | none =>
      match c.regs.findIdx? (·.1 == nm) with
      | some i => return .reg c.regs[i]!.2 i 0
      | none =>
        match c.inps.findIdx? (·.1 == nm) with
        | some j => return .inp c.inps[j]!.2 j
        | none =>
          if nm == `true then return .const 1 1
          else if nm == `false then return .const 1 0
          else if c.tplMeths.contains nm then
            if let some r := c.callLog then r.modify (·.push nm.toString)
            return .const (exp.getD 1) 0
          else throwErrorAt x "rules do: unknown register, input or let `{nm}` (in scope: {names c})"
  | `($a + $b) => arith "add" a b
  | `($a - $b) => arith "sub" a b
  | `($a * $b) => arith "mul" a b
  | `($a &&& $b) => arith "and" a b
  | `($a ||| $b) => arith "or" a b
  | `($a ^^^ $b) => arith "xor" a b
  | `($a <<< $b) => arith "shl" a b
  | `($a >>> $b) => arith "shr" a b
  | `(-$a) => do let x ← elabEx c a exp; return .un "neg" x.width x
  | `(~~~$a) => do let x ← elabEx c a exp; return .un "not" x.width x
  | `($a == $b) => cmp "eq" a b
  | `($a != $b) => return .un "not" 1 (← cmp "eq" a b)
  | `($a ≠ $b) => return .un "not" 1 (← cmp "eq" a b)
  | `($a < $b) => cmp "lt" a b
  | `($a ≤ $b) => cmp "le" a b
  | `($a > $b) => cmp "lt" a b (swap := true)
  | `($a ≥ $b) => cmp "le" a b (swap := true)
  | `($a <ₛ $b) => cmp "slt" a b
  | `($a ≤ₛ $b) => cmp "sle" a b
  | `($a >ₛ $b) => cmp "slt" a b (swap := true)
  | `($a ≥ₛ $b) => cmp "sle" a b (swap := true)
  | `($a ++ $b) =>
    let x ← elabEx c a none
    let y ← elabEx c b none
    return .cat x.width y.width x y
  | `($a[$hi : $lo]) =>
    let x ← elabEx c a none
    let some h := hi.raw.isNatLit? | throwErrorAt hi "rules do: slice bounds must be numerals: `{txt stx}`"
    let some l := lo.raw.isNatLit? | throwErrorAt lo "rules do: slice bounds must be numerals: `{txt stx}`"
    unless l ≤ h && h < x.width do
      throwErrorAt stx "rules do: slice `{txt stx}` out of range for a {x.width}-bit value"
    return .slice x.width x h l
  | `(if $cnd then $a else $b) =>
    let k ← one cnd
    let (x, y) ← pair a b exp
    sameW x y
    return .mux x.width k x y
  | `($f:ident $args*) =>
    if let some (ii, rest) := lookupInst c f.getId then
      let (ii, mi, isValid, xs) ← elabCall c stx ii rest (args.map (⟨·.raw⟩ : _ → Term)) `expr
      return mkCallEx c ii mi isValid xs
    else if c.tplMeths.contains f.getId then
      if let some r := c.callLog then r.modify (·.push f.getId.toString)
      return .const (exp.getD 1) 0
    else if f.getId == `mux && args.size == 3 then
      let k ← one ⟨args[0]!⟩
      let (x, y) ← pair ⟨args[1]!⟩ ⟨args[2]!⟩ exp
      sameW x y
      return .mux x.width k x y
    else
      throwErrorAt stx "rules do: `{txt stx}` is not in the rule expression grammar: `{f.getId}` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed)"
  | _ =>
    throwErrorAt stx "rules do: `{txt stx}` is not in the rule expression grammar (allowed: constants, register and input reads `r`, `r@1`, `+ - * &&& ||| ^^^ <<< >>> ~~~`, unary `-`, `== != < ≤ > ≥`, `<ₛ ≤ₛ >ₛ ≥ₛ`, `++`, `x[hi : lo]`, `mux c a b`, `if c then a else b`)"

/-- Resolve and read a call `f.m args` (a value call, or an action call at a statement): the core's
`resolveCall` decides, on the names and the widths of the elaborated arguments; its message is the error.
Returns instance index, method index, whether it is the `.valid` form, and the arguments. -/
partial def elabCall (c : Ctx) (stx : Syntax) (ii : Nat) (rest : Array String) (args : Array Term)
    (k : Name) : CommandElabM (Nat × Nat × Bool × Array Ex) := do
  let I := c.insts[ii]!
  let isValid := rest.size == 2 && rest[1]! == "valid"
  let mname := if isValid then rest[0]! else ".".intercalate rest.toList
  let some mi := I.tpl.meths.findIdx? (·.name.toString == mname)
    | refuseAt stx (← resolveRefusal c I.name.toString mname [] k)
  let m := I.tpl.meths[mi]!
  let mut xs : Array Ex := #[]
  if args.size == m.params.size then
    for j in [:args.size] do
      xs := xs.push (← elabEx c args[j]! (some m.params[j]!.2))
  else
    xs := args.map fun _ => Ex.const 0 0
  if let some msg ← resolveRefusal c I.name.toString mname (xs.toList.map (·.width)) k then
    refuseAt stx (some msg)
  return (ii, mi, isValid, xs)

end

/-! ### Rules -/

/-- One write of a rule: register index, port, value, and the source of the write. -/
structure Asg where
  reg : Nat
  port : Nat
  val : Ex
  src : Syntax
  deriving Inhabited

structure RuleInfo where
  name : Name
  guard : Ex
  writes : Array Asg
  src : Syntax
  deriving Inhabited

/-- Process the statements of a block (rule body or branch) on top of the writes `asgs` of the path. -/
partial def elabBlock (c : Ctx) (rname : Name) (asgs : Array Asg) (stmts : Array Syntax)
    (inBranch : Bool := false) : CommandElabM (Array Asg) := do
  let mut c := c
  let mut asgs := asgs
  for s in stmts do
    let k := s.getKind
    if k == ``stWrite || k == ``stWriteP then
      let x := s[0]
      let nm := x.getId
      let (port, rhs) ← if k == ``stWrite then pure (0, s[2]) else do
        let p := s[2].isNatLit?.getD 9
        unless p == 0 || p == 1 do
          throwErrorAt s[2] "rules do: a register has ports 0 and 1, not `{txt s[2]}`"
        pure (p, s[3])
      let some i := c.regs.findIdx? (·.1 == nm) | do
        if c.inps.any (·.1 == nm) then
          throwErrorAt x "rules do: write to input `{nm}`: only registers can be written"
        else if c.lets.any (·.1 == nm) then
          throwErrorAt x "rules do: `{nm}` is a let-bound value, not a register"
        else
          throwErrorAt x "rules do: unknown register `{nm}` (registers: {", ".intercalate (c.regs.map (·.1.toString)).toList})"
      if asgs.any (·.reg == i) then
        throwErrorAt s "rules do: register `{nm}` is written twice in rule `{rname}`"
      let w := c.regs[i]!.2
      let e ← elabEx c ⟨rhs⟩ (some w)
      unless e.width == w do
        throwErrorAt rhs "rules do: width mismatch writing `{nm}`: the register has {w} bit(s), `{txt rhs}` has {e.width}"
      asgs := asgs.push ⟨i, port, e, s⟩
    else if k == ``stCall then
      let nm := s[0].getId
      let args : Array Term := s[1].getArgs.map (⟨·⟩)
      let kk := if inBranch then `branch else `stmt
      match lookupInst c nm with
      | some (ii, rest) =>
        let (ii, mi, isValid, xs) ← elabCall c s ii rest args kk
        let m := c.insts[ii]!.tpl.meths[mi]!
        if !m.isAction || isValid then
          throwErrorAt s "rules do: `{txt s}`: `{m.name}` is a value method, it can only be used inside an expression"
        let some r := c.callsRef | throwErrorAt s "rules do: internal: no call list"
        r.modify (·.push ⟨ii, mi, xs, s⟩)
      | none =>
        if c.tplMeths.contains nm then
          if let some r := c.callLog then r.modify (·.push nm.toString)
        else
          let comps := nm.components.map (·.toString)
          refuseAt s (← resolveRefusal c (comps.headD "") (".".intercalate comps.tail) [] kk)
    else if k == ``stLet then
      let nm := s[1].getId
      checkLetName c nm s[1]
      let e ← elabEx c ⟨s[3]⟩ none
      c := { c with lets := (nm, e) :: c.lets }
    else if k == ``stIf then
      let cnd ← elabEx c ⟨s[1]⟩ (some 1)
      unless cnd.width == 1 do
        throwErrorAt s[1] "rules do: `{txt s[1]}` has {cnd.width} bit(s), a 1-bit condition is needed"
      let n0 := asgs.size
      let aT ← elabBlock c rname asgs s[3].getArgs (inBranch := true)
      let aE ← if s[4].getNumArgs == 0 then pure asgs else elabBlock c rname asgs s[4][1].getArgs (inBranch := true)
      let newT := aT.extract n0 aT.size
      let newE := aE.extract n0 aE.size
      let mut merged := #[]
      let hold (a : Asg) : Ex := .reg (c.regs[a.reg]!.2) a.reg a.port
      for a in newT do
        match newE.find? (·.reg == a.reg) with
        | some b =>
          unless a.port == b.port do
            throwErrorAt s "rules do: register `{c.regs[a.reg]!.1}` is written at port {a.port} in one branch and port {b.port} in the other"
          merged := merged.push { a with val := .mux a.val.width cnd a.val b.val }
        | none => merged := merged.push { a with val := .mux a.val.width cnd a.val (hold a) }
      for b in newE do
        unless newT.any (·.reg == b.reg) do
          merged := merged.push { b with val := .mux b.val.width cnd (hold b) b.val }
      asgs := asgs ++ merged
    else
      throwErrorAt s "rules do: unsupported statement `{txt s}`"
  return asgs
where
  checkLetName (c : Ctx) (nm : Name) (ref : Syntax) : CommandElabM Unit := do
    if c.regs.any (·.1 == nm) then
      throwErrorAt ref "rules do: `let {nm}` shadows the register `{nm}`"
    if c.inps.any (·.1 == nm) then
      throwErrorAt ref "rules do: `let {nm}` shadows the input `{nm}`"
    if c.lets.any (·.1 == nm) then
      throwErrorAt ref "rules do: `let {nm}` rebinds the let `{nm}`"

/-! ### Emission of the core terms -/

/-- The term families: `E` (stage a), `EP` (ported), `EC` (ported, with value calls). -/
inductive Fam | e | ep | ec
  deriving BEq

def exCtor (fam : Fam) (n : String) : Ident :=
  mkIdent ((match fam with
    | .e => `Sparkle.Gaa.E | .ep => `Sparkle.Gaa.EP | .ec => `Sparkle.Gaa.Methods.EC) ++ Name.mkSimple n)

def nat (n : Nat) : TSyntax `term := Syntax.mkNumLit (toString n)

/-- Position of the method `mi` of `meths` among the value (`isAct = false`) or action methods. -/
def kindIdx (meths : Array MethInfo) (mi : Nat) : Nat :=
  ((meths.extract 0 mi).filter (·.isAction == meths[mi]!.isAction)).size

/-- Index in the design's callee table (`Design.vcs` / `Design.acs`) of method `mi` of instance `ii`. -/
def calleeIdx (insts : Array InstInfo) (ii mi : Nat) : Nat :=
  let isAct := insts[ii]!.tpl.meths[mi]!.isAction
  ((insts.extract 0 ii).foldl (fun n I => n + (I.tpl.meths.filter (·.isAction == isAct)).size) 0) +
    kindIdx insts[ii]!.tpl.meths mi

/-- The argument function of a call: `fun j => match j with | ⟨0, _⟩ => a₀ | …`. -/
def argFun (as : List (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  if as.isEmpty then `(fun j => Fin.elim0 j) else
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (i, a) in (List.range as.length).zip as do
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | ⟨$(nat i), _⟩ => $a))
  `(fun j => match j with $alts:matchAlt*)

/-- Term of the core (`E`, `EP` or `EC`) for `ex` over `Γ Δ`; `cc` = (design, instances) for value calls. -/
partial def emitF (fam : Fam) (cc : Option (Ident × Array InstInfo)) (Γ Δ : TSyntax `term) :
    Ex → CommandElabM (TSyntax `term)
  | .const w v => `(@$(exCtor fam "const") $Γ $Δ $(nat w) $(nat v))
  | .reg _ i p => do
    let fin ← `((⟨$(nat i), by decide⟩ : Fin ($Γ).length))
    if fam != .e then
      let pt := mkIdent (if p == 1 then `Sparkle.Gaa.Port.p1 else `Sparkle.Gaa.Port.p0)
      `(@$(exCtor fam "regAt") $Γ $Δ $pt $fin)
    else `(@Sparkle.Gaa.E.reg $Γ $Δ $fin)
  | .inp _ j => do
    let fin ← `((⟨$(nat j), by decide⟩ : Fin ($Δ).length))
    `(@$(exCtor fam "inp") $Γ $Δ $fin)
  | .un op w a => do `(@$(exCtor fam op) $Γ $Δ $(nat w) $(← emitF fam cc Γ Δ a))
  | .bin op w a b => do
    `(@$(exCtor fam op) $Γ $Δ $(nat w) $(← emitF fam cc Γ Δ a) $(← emitF fam cc Γ Δ b))
  | .mux w c t e => do
    `(@$(exCtor fam "mux") $Γ $Δ $(nat w) $(← emitF fam cc Γ Δ c) $(← emitF fam cc Γ Δ t) $(← emitF fam cc Γ Δ e))
  | .cat w1 w2 a b => do
    `(@$(exCtor fam "cat") $Γ $Δ $(nat w1) $(nat w2) $(← emitF fam cc Γ Δ a) $(← emitF fam cc Γ Δ b))
  | .slice w a hi lo => do
    `(@$(exCtor fam "slice") $Γ $Δ $(nat w) $(← emitF fam cc Γ Δ a) $(nat hi) $(nat lo))
  | .vcall ii mi _ args => do
    let some (design, insts) := cc | throwError "rules do: internal: a value call outside a design"
    let ce ← `(($design).vcs.get ⟨$(nat (calleeIdx insts ii mi)), by decide⟩)
    let as ← args.mapM (emitF fam cc Γ Δ)
    `(@Sparkle.Gaa.Methods.EC.vcall $Γ $Δ $ce $(← argFun as))
  | .vvalid ii mi args => do
    let some (design, insts) := cc | throwError "rules do: internal: a value call outside a design"
    let ce ← `(($design).vcs.get ⟨$(nat (calleeIdx insts ii mi)), by decide⟩)
    let as ← args.mapM (emitF fam cc Γ Δ)
    `(@Sparkle.Gaa.Methods.EC.vvalid $Γ $Δ $ce $(← argFun as))

/-- Term of the core (`E`, or `EP` when `isP`) for `ex` over `Γ Δ`. -/
def emit (isP : Bool) (Γ Δ : TSyntax `term) (ex : Ex) : CommandElabM (TSyntax `term) :=
  emitF (if isP then .ep else .e) none Γ Δ ex

/-- Width of a declared type: `Bool` or `BitVec n`. -/
def tyWidth (ty : Syntax) : CommandElabM Nat := do
  match (⟨ty⟩ : Term) with
  | `(Bool) => return 1
  | `(BitVec $n:num) => return n.getNat
  | _ => throwErrorAt ty "rules do: unsupported type `{txt ty}`; allowed: `Bool`, `BitVec n`"

/-! ### The command -/

structure RulesState where
  ctx : Ctx := {}
  inits : Array Nat := #[]
  rls : Array RuleInfo := #[]
  sched : Option (Syntax × Array Syntax) := none
  ret : Option (Syntax × Ex) := none

private def mkNameId (n : Name) : Ident := mkIdent n

register_option gaa.shareLets : Bool := {
  defValue := true
  descr := "rules do: emit a subterm used twice (a `let` of the rules, substituted into the core tree) as one `let` of the generated `circuit do`"
}

/-- The circuit of `sysId` and its theorems: `gaa_circuit f (xs) := sysId` (`gaa_circuitP` for a `SysP`),
through the generators' shared `emitCircuitDecls` (kernel-checked `f.eq_toSignal`, `f.T4`), with the
sharing of repeated subterms switched on (option `gaa.shareLets`, default true). -/
def emitCircuit (isP : Bool) (f : Ident) (xs : Array Ident) (sysId : Ident) : CommandElabM Unit := do
  let share := gaa.shareLets.get (← getOptions)
  emitCircuitDecls "rules do" isP f xs sysId fun sys xs =>
    if isP then genSysP sys xs share else genSys sys xs share

def elabRules (stx : Syntax) : CommandElabM Unit := do
  let fid := stx[1]
  let f := fid.getId
  unless f.isAtomic do
    throwErrorAt fid "rules do: the name `{f}` must be a plain identifier"
  let mut st : RulesState := {}
  -- inputs from the binder list
  let mut xs : Array Ident := #[]
  for b in stx[2].getArgs do
    let w ← tyWidth b[3]
    for x in b[1].getArgs do
      let nm := x.getId
      if st.ctx.inps.any (·.1 == nm) then
        throwErrorAt x "rules do: duplicate input `{nm}`"
      if nm == f then
        throwErrorAt x "rules do: the input `{nm}` has the name of the system"
      let s := nm.toString
      if s.startsWith "gaa_" || s.startsWith "_cdo" || [`Signal, `BitVec, `Bool, `Sparkle].contains nm then
        throwErrorAt x "rules do: the input name `{nm}` is reserved (it would capture a name of the generated circuit)"
      st := { st with ctx := { st.ctx with inps := st.ctx.inps.push (nm, w) } }
      xs := xs.push ⟨x⟩
  for it in stx[4].getArgs do
    let k := it.getKind
    if k == ``itReg then
      let nm := it[1].getId
      if st.ctx.regs.any (·.1 == nm) || st.ctx.inps.any (·.1 == nm) then
        throwErrorAt it[1] "rules do: duplicate declaration of `{nm}`"
      let w ← tyWidth it[3]
      let e ← elabEx {} ⟨it[5]⟩ (some w)
      let .const ew v := e | throwErrorAt it[5] "rules do: the initial value of `{nm}` must be a literal"
      unless ew == w do
        throwErrorAt it[5] "rules do: width mismatch in the initial value of `{nm}`: {w} bit(s) against {ew}"
      st := { st with ctx := { st.ctx with regs := st.ctx.regs.push (nm, w) }, inits := st.inits.push v }
    else if k == ``itLet then
      let nm := it[1].getId
      if st.ctx.regs.any (·.1 == nm) then
        throwErrorAt it[1] "rules do: `let {nm}` shadows the register `{nm}`"
      if st.ctx.inps.any (·.1 == nm) then
        throwErrorAt it[1] "rules do: `let {nm}` shadows the input `{nm}`"
      if st.ctx.lets.any (·.1 == nm) then
        throwErrorAt it[1] "rules do: `let {nm}` rebinds the let `{nm}`"
      let e ← elabEx st.ctx ⟨it[3]⟩ none
      st := { st with ctx := { st.ctx with lets := (nm, e) :: st.ctx.lets } }
    else if k == ``itRule then
      let nm := it[1].getId
      unless nm.isAtomic do
        throwErrorAt it[1] "rules do: the rule name `{nm}` must be a plain identifier"
      if st.rls.any (·.name == nm) then
        throwErrorAt it[1] "rules do: duplicate rule name `{nm}`"
      let g ← if it[2].getNumArgs == 0 then pure (Ex.const 1 1) else do
        let g ← elabEx st.ctx ⟨it[2][1]⟩ (some 1)
        unless g.width == 1 do
          throwErrorAt it[2][1] "rules do: the guard `{txt it[2][1]}` has {g.width} bit(s), a 1-bit guard is needed"
        pure g
      let asgs ← elabBlock st.ctx nm #[] it[4].getArgs
      if g == .const 1 0 then
        logWarningAt it[1] m!"rules do: rule `{nm}` never fires: its guard is the literal `false`"
      st := { st with rls := st.rls.push ⟨nm, g, asgs, it[1]⟩ }
    else if k == ``itSched then
      if st.sched.isSome then throwErrorAt it "rules do: more than one `schedule`"
      st := { st with sched := some (it, it[2].getSepArgs) }
    else if k == ``itRet then
      if st.ret.isSome then throwErrorAt it "rules do: more than one `return`"
      let e ← elabEx st.ctx ⟨it[1]⟩ none
      if e.hasP1 then
        throwErrorAt it[1] "rules do: a port-1 read in `return` is refused: `{txt it[1]}` is observed at the cycle start, only port-0 reads (`r` or `r@0`) are allowed"
      st := { st with ret := some (it, e) }
    else
      throwErrorAt it "rules do: unsupported item `{txt it}`"
  -- the schedule: complete, no duplicates, no unknown names
  -- (omitted: the declaration order, which is complete and duplicate-free by construction)
  let mut order : Array Nat := #[]
  if st.sched.isNone then order := (Array.range st.rls.size)
  let (schedStx, schedIds) := st.sched.getD (fid, #[])
  for id in schedIds do
    let nm := id.getId
    let some r := st.rls.findIdx? (·.name == nm)
      | throwErrorAt id "rules do: unknown rule `{nm}` in the schedule"
    if order.contains r then
      throwErrorAt id "rules do: duplicate schedule entry `{nm}`"
    order := order.push r
  let missing : List Name :=
    ((List.range st.rls.size).filter (fun i => !order.contains i)).map (fun i => st.rls[i]!.name)
  unless st.sched.isNone || missing.isEmpty do
    throwErrorAt schedStx "rules do: the schedule is missing the rule(s) {", ".intercalate (missing.map toString)}"
  let some (_, retEx) := st.ret | throwErrorAt fid "rules do: missing `return`"
  -- port-1 use anywhere in a rule: the ported system
  let isP := st.rls.any fun r =>
    r.guard.hasP1 || r.writes.any fun a => a.port == 1 || a.val.hasP1
  let Γn := mkNameId (f ++ `Γ)
  let Δn := mkNameId (f ++ `Δ)
  let regW := st.ctx.regs.map (·.2)
  let inW := st.ctx.inps.map (·.2)
  let wordL (ws : Array Nat) : CommandElabM (TSyntax `term) := do
    let els := ws.map nat
    `([$els,*])
  elabCommand (← `(command| abbrev $Γn : List Nat := $(← wordL regW)))
  elabCommand (← `(command| abbrev $Δn : List Nat := $(← wordL inW)))
  -- initial state
  let initN := mkNameId (f ++ `init)
  let allSame := st.inits.all (· == st.inits[0]!)
  if allSame || st.inits.isEmpty then
    let v := nat (st.inits[0]?.getD 0)
    elabCommand (← `(command| def $initN : Sparkle.Gaa.St $Γn := fun _ => BitVec.ofNat _ $v))
  else
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for i in [:st.inits.size] do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | ⟨$(nat i), _⟩ => BitVec.ofNat _ $(nat st.inits[i]!)))
    elabCommand (← `(command| def $initN : Sparkle.Gaa.St $Γn := fun i => match i with $alts:matchAlt*))
  -- rules
  let mut ruleIds : Array Ident := #[]
  for r in st.rls do
    let rid := mkNameId (f ++ `rule ++ r.name)
    ruleIds := ruleIds.push rid
    let g ← emit isP Γn Δn r.guard
    let mut ws : Array (TSyntax `term) := #[]
    for a in r.writes do
      let fin ← `((⟨$(nat a.reg), by decide⟩ : Fin ($Γn).length))
      let e ← emit isP Γn Δn a.val
      if isP then
        let pt := mkIdent (if a.port == 1 then `Sparkle.Gaa.Port.p1 else `Sparkle.Gaa.Port.p0)
        ws := ws.push (← `(⟨$fin, $pt, $e⟩))
      else
        ws := ws.push (← `(⟨$fin, $e⟩))
    if isP then
      elabCommand (← `(command| def $rid : Sparkle.Gaa.RuleP $Γn $Δn :=
        Sparkle.Gaa.RuleP.ofList $g [$ws,*]))
    else
      elabCommand (← `(command| def $rid : Sparkle.Gaa.Rule $Γn $Δn :=
        Sparkle.Gaa.Rule.ofList $g [$ws,*]))
  -- output and system
  let outN := mkNameId (f ++ `out)
  let sysN := mkNameId (f ++ `sys)
  let ow := nat retEx.width
  elabCommand (← `(command| def $outN : Sparkle.Gaa.E $Γn $Δn $ow := $(← emit false Γn Δn retEx)))
  let sched := order.map fun i => ruleIds[i]!
  if isP then
    elabCommand (← `(command| def $sysN : Sparkle.Gaa.Gen.SysP $Γn $Δn $ow :=
      ⟨$initN, [$sched,*], $outN⟩))
  else
    elabCommand (← `(command| def $sysN : Sparkle.Gaa.Gen.Sys $Γn $Δn $ow :=
      ⟨$initN, [$sched,*], $outN⟩))
  let namesN := mkNameId (f ++ `ruleNames)
  let nmStrs : Array (TSyntax `term) := order.map fun i => Syntax.mkStrLit (toString st.rls[i]!.name)
  elabCommand (← `(command| def $namesN : List String := [$nmStrs,*]))
  emitCircuit isP (mkIdent f) xs sysN

@[command_elab rulesCmd] def elabRulesCmd : CommandElab := fun stx => elabRules stx

end Sparkle.Gaa.RulesDo
