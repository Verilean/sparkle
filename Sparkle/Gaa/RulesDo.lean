import Sparkle.Gaa.GenPCmd
import Lean

/-!
  GAA unit B: the `rules do` surface syntax.

  ```
  rules NAME (x y : Bool) (d : BitVec 8) do
    reg r : BitVec 8 := 0#8
    let t := <expr>                         -- combinational sharing (substituted)
    rule up when <guard> => r <~ <expr>; s <~@1 <expr>
    schedule [up, down]
    return <expr>
  ```

  The command reads the items, checks them (refusals below), translates every expression into the
  typed core and emits ordinary definitions

  * `NAME.Γ`, `NAME.Δ`, `NAME.init`, `NAME.rule.<r>` (a `Rule`/`RuleP` each), `NAME.out`,
    `NAME.sys : Sys Γ Δ w` (or `SysP` when some rule uses port 1), `NAME.ruleNames`;
  * then `gaa_circuit NAME (x y …) := NAME.sys` (or `gaa_circuitP`), which emits the `circuit do`
    definition `NAME`, `NAME.eq_toSignal` and `NAME.T4`.

  The user never writes `E` terms.  A `let` is substituted: the core has no `let`, so a shared
  value appears in the `E` term (and in the emitted circuit) at every use.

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

syntax (name := binder) "(" ident+ " : " term ")" : gaaBinder

/-- `rules NAME (inputs : types)* do items`. -/
scoped syntax (name := rulesCmd) "rules " ident gaaBinder* " do"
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

def Ex.hasP1 : Ex → Bool
  | .const .. => false
  | .reg _ _ p => p == 1
  | .inp .. => false
  | .un _ _ a => a.hasP1
  | .bin _ _ a b => a.hasP1 || b.hasP1
  | .mux _ c t e => c.hasP1 || t.hasP1 || e.hasP1
  | .cat _ _ a b => a.hasP1 || b.hasP1
  | .slice _ a _ _ => a.hasP1

/-- Names in scope: registers and inputs (name, width) and the `let`s (innermost first). -/
structure Ctx where
  regs : Array (Name × Nat) := #[]
  inps : Array (Name × Nat) := #[]
  lets : List (Name × Ex) := []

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
    if f.getId == `mux && args.size == 3 then
      let k ← one ⟨args[0]!⟩
      let (x, y) ← pair ⟨args[1]!⟩ ⟨args[2]!⟩ exp
      sameW x y
      return .mux x.width k x y
    else
      throwErrorAt stx "rules do: `{txt stx}` is not in the rule expression grammar: `{f.getId}` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed)"
  | _ =>
    throwErrorAt stx "rules do: `{txt stx}` is not in the rule expression grammar (allowed: constants, register and input reads `r`, `r@1`, `+ - * &&& ||| ^^^ <<< >>> ~~~`, unary `-`, `== != < ≤ > ≥`, `<ₛ ≤ₛ >ₛ ≥ₛ`, `++`, `x[hi : lo]`, `mux c a b`, `if c then a else b`)"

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
partial def elabBlock (c : Ctx) (rname : Name) (asgs : Array Asg) (stmts : Array Syntax) :
    CommandElabM (Array Asg) := do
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
      let aT ← elabBlock c rname asgs s[3].getArgs
      let aE ← if s[4].getNumArgs == 0 then pure asgs else elabBlock c rname asgs s[4][1].getArgs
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

def exCtor (isP : Bool) (n : String) : Ident :=
  mkIdent ((if isP then `Sparkle.Gaa.EP else `Sparkle.Gaa.E) ++ Name.mkSimple n)

def nat (n : Nat) : TSyntax `term := Syntax.mkNumLit (toString n)

/-- Term of the core (`E`, or `EP` when `isP`) for `ex` over `Γ Δ`. -/
partial def emit (isP : Bool) (Γ Δ : Ident) : Ex → CommandElabM (TSyntax `term)
  | .const w v => `(@$(exCtor isP "const") $Γ $Δ $(nat w) $(nat v))
  | .reg _ i p => do
    let fin ← `((⟨$(nat i), by decide⟩ : Fin ($Γ).length))
    if isP then
      let pt := mkIdent (if p == 1 then `Sparkle.Gaa.Port.p1 else `Sparkle.Gaa.Port.p0)
      `(@Sparkle.Gaa.EP.regAt $Γ $Δ $pt $fin)
    else `(@Sparkle.Gaa.E.reg $Γ $Δ $fin)
  | .inp _ j => do
    let fin ← `((⟨$(nat j), by decide⟩ : Fin ($Δ).length))
    `(@$(exCtor isP "inp") $Γ $Δ $fin)
  | .un op w a => do `(@$(exCtor isP op) $Γ $Δ $(nat w) $(← emit isP Γ Δ a))
  | .bin op w a b => do
    `(@$(exCtor isP op) $Γ $Δ $(nat w) $(← emit isP Γ Δ a) $(← emit isP Γ Δ b))
  | .mux w c t e => do
    `(@$(exCtor isP "mux") $Γ $Δ $(nat w) $(← emit isP Γ Δ c) $(← emit isP Γ Δ t) $(← emit isP Γ Δ e))
  | .cat w1 w2 a b => do
    `(@$(exCtor isP "cat") $Γ $Δ $(nat w1) $(nat w2) $(← emit isP Γ Δ a) $(← emit isP Γ Δ b))
  | .slice w a hi lo => do
    `(@$(exCtor isP "slice") $Γ $Δ $(nat w) $(← emit isP Γ Δ a) $(nat hi) $(nat lo))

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

/-- The circuit of `sysId` and its theorems; the same output as `gaa_circuit f (xs) := sysId`
(`gaa_circuitP` for a `SysP`): `def f`, `f.eq_toSignal`, `f.T4`.  The only difference is how
`f.eq_toSignal : f xs = sys.toSignal (inputs xs)` is proved: the term `Eq.refl` is handed to the
kernel (`addDecl`) without first running the elaborator's `isDefEq` on it, which is super-linear in
the number of rules (12 rules: 21 s, 16 rules: 315 s in the elaborator; see
`notes/gaa/syntax-report.md`). -/
def emitCircuit (isP : Bool) (f : Ident) (xs : Array Ident) (sysId : Ident) : CommandElabM Unit := do
  let (body, tys, outTy) ← liftTermElabM do
    let sys ← elabTerm sysId none
    synthesizeSyntheticMVarsNoPostponing
    let sys ← instantiateMVars sys
    let ty ← whnfD (← inferType sys)
    let args := ty.getAppArgs
    let Δ ← listOf args[1]!
    let w ← natOf args[2]!
    let tys ← Δ.mapM fun d => do
      let n ← natOf d
      if n == 1 then `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) else tyS n
    return (← (if isP then genSysP sys xs else genSys sys xs), tys, ← tyS w)
  let binders ← (xs.zip tys.toArray).mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
  let ins ← xs.foldrM (fun x acc => `(($x, $acc))) (← `(()))
  elabCommand (← `(command| def $f $binders* : $outTy := $body))
  let eqN := mkIdent (f.getId ++ `eq_toSignal)
  let t4N := mkIdent (f.getId ++ `T4)
  let toSig := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.toSignal else `Sparkle.Gaa.Gen.Sys.toSignal)
  let t4 := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.T4 else `Sparkle.Gaa.Gen.Sys.T4)
  let t4Of := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.T4_of_eq else `Sparkle.Gaa.Gen.Sys.T4_of_eq)
  -- statement elaborated as a type, proof `Eq.refl` checked by the kernel only
  let fullEq := (← getCurrNamespace) ++ eqN.getId
  runTermElabM fun _ => do
    let ty ← Term.elabType (← `(∀ $binders*, $f $xs* = $toSig $sysId (Sparkle.Gaa.Gen.InsT.get _ $ins)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let val ← forallTelescope ty fun fvs eq => do
      let some (_, lhs, _) := eq.eq? | throwError "rules do: internal: not an equation {eq}"
      mkLambdaFVars fvs (← mkEqRefl lhs)
    addDecl <| .thmDecl { name := fullEq, levelParams := [], type := ty, value := val }
  elabCommand (← `(command|
    theorem $t4N $binders* : $t4 $sysId (Sparkle.Gaa.Gen.InsT.get _ $ins) ($f $xs*) :=
      $t4Of _ _ ($eqN $xs*)))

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
  let some (schedStx, schedIds) := st.sched
    | throwErrorAt fid "rules do: missing `schedule [...]`"
  let mut order : Array Nat := #[]
  for id in schedIds do
    let nm := id.getId
    let some r := st.rls.findIdx? (·.name == nm)
      | throwErrorAt id "rules do: unknown rule `{nm}` in the schedule"
    if order.contains r then
      throwErrorAt id "rules do: duplicate schedule entry `{nm}`"
    order := order.push r
  let missing : List Name :=
    ((List.range st.rls.size).filter (fun i => !order.contains i)).map (fun i => st.rls[i]!.name)
  unless missing.isEmpty do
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
