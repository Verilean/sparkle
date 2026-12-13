import Sparkle.Gaa.GenT4
import Sparkle.Gaa.GenP
import Sparkle.Core.CircuitDo
import Lean

/-!
  GAA unit A: the generator command.

  `gaa_circuit f (x y …) := sys` reads the rule system `sys : Sys Γ Δ w` (a
  closed term; its rules, guards and write expressions are evaluated with `whnf`) and
  emits

  * `def f (x y … : Signal defaultDomain (BitVec _)) : Signal defaultDomain (BitVec w)`,
    a plain `Signal` function in the form the elaborator accepts: lets for the will-fire
    signals, one `Signal.loop` over nested `bundle2 (Signal.register …)`, and one
    expression per register / guard / output;
  * `theorem f.eq_toSignal : f x y = sys.toSignal (inputs x y) := rfl`, checked by the
    kernel: the emitted text is the unfolding of `Sys.toSignal`;
  * `theorem f.T4 : (sys.toSignal …)` facts transferred through `f.eq_toSignal` from the
    general theorem of `Sparkle.Gaa.GenT4`.

  Nothing per design is proved by hand.
-/

namespace Sparkle.Gaa.Gen

open Lean Elab Command Term Meta

def natOf (e : Expr) : MetaM Nat := do
  let e ← whnfD e
  match e with
  | .lit (.natVal n) => return n
  | _ => match (← Meta.evalNat e) with
    | some n => return n
    | none => throwError "gaa_circuit: expected a numeral, got {e}"

partial def listOf (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD e
  match e.getAppFn, e.getAppArgs with
  | .const ``List.nil _, _ => return []
  | .const ``List.cons _, #[_, h, t] => return h :: (← listOf t)
  | _, _ => throwError "gaa_circuit: expected a literal list, got {e}"

def tyS (w : Nat) : MetaM (TSyntax `term) :=
  `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain (BitVec $(quote w)))

def one1 : MetaM (TSyntax `term) := do
  `((Sparkle.Core.Signal.Signal.pure (BitVec.ofNat 1 1) : $(← tyS 1)))

def zero1 : MetaM (TSyntax `term) := do
  `((Sparkle.Core.Signal.Signal.pure (BitVec.ofNat 1 0) : $(← tyS 1)))

/-- Names of the generated local variables. -/
def regId (i : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_r{i}")
def wfId (k : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_wf{k}")

/-- The 1-bit signal of a Bool signal. -/
def bv1T (b : TSyntax `term) : MetaM (TSyntax `term) := do
  `((Sparkle.Core.Signal.Signal.mux $b $(← one1) $(← zero1) : $(← tyS 1)))

/-- Constructor and arguments of an expression of type `E Γ Δ w` (after `whnf`); refuses anything
that is not a fully applied `E` constructor, before any argument is indexed. -/
def eCtor (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← whnfD e
  let .const c _ := e.getAppFn | throwError "gaa_circuit: not an E constructor: {e}"
  let some (.ctorInfo ci) := (← getEnv).find? c
    | throwError "gaa_circuit: not an E constructor: {e}"
  unless (ci.induct == ``E || ci.induct == ``EP) && e.getAppNumArgs == ci.numParams + ci.numFields do
    throwError "gaa_circuit: not a fully applied E constructor: {e}"
  return (c, e.getAppArgs)

/-- How a register read is emitted: the port constructor name for an `EP.regAt` (`none` for `E.reg`),
the register index. -/
abbrev RdF := Option Name → Nat → MetaM (TSyntax `term)

/-- Reads of stage (a) expressions: the register's own signal. -/
def rdE : RdF := fun _ k => pure (regId k)

/-- Syntax of the signal of expression `e` (an `E` or an `EP`; the reads go through `rd`);
`inp j` is the j-th port name. -/
partial def genE (ports : Array (TSyntax `term)) (rd : RdF) (e : Expr) : MetaM (TSyntax `term) := do
  let (c, a) ← eCtor e
  let sub (k : Nat) := genE ports rd a[k]!
  let w ← (if c.getString! == "reg" || c.getString! == "regAt" || c.getString! == "inp" then pure 0 else natOf a[2]!)
  let ty ← tyS w
  let bin (k : Nat) : MetaM (TSyntax `term × TSyntax `term) := return (← sub k, ← sub (k + 1))
  match c.getString! with
  | "const" =>
    let v ← natOf a[3]!
    `((Sparkle.Core.Signal.Signal.pure (BitVec.ofNat $(quote w) $(quote v)) : $ty))
  | "reg" =>
    let i ← whnfD a[2]!
    let k ← match i.getAppArgs with
      | #[_, v, _] => natOf v
      | _ => throwError "gaa_circuit: bad Fin {i}"
    rd none k
  | "regAt" =>
    let p ← whnfD a[2]!
    let i ← whnfD a[3]!
    let k ← match i.getAppArgs with
      | #[_, v, _] => natOf v
      | _ => throwError "gaa_circuit: bad Fin {i}"
    rd p.constName? k
  | "inp" =>
    let i ← whnfD a[2]!
    let k ← match i.getAppArgs with
      | #[_, v, _] => natOf v
      | _ => throwError "gaa_circuit: bad Fin {i}"
    unless k < ports.size do throwError "gaa_circuit: input index {k} out of range"
    return ports[k]!
  | "add" => let (x, y) ← bin 3; `(($x + $y : $ty))
  | "sub" => let (x, y) ← bin 3; `(($x - $y : $ty))
  | "mul" => let (x, y) ← bin 3; `(($x * $y : $ty))
  | "and" => let (x, y) ← bin 3; `(($x &&& $y : $ty))
  | "or" => let (x, y) ← bin 3; `(($x ||| $y : $ty))
  | "xor" => let (x, y) ← bin 3; `(($x ^^^ $y : $ty))
  | "shl" =>
    let (x, y) ← bin 3
    `((((· <<< ·) : BitVec $(quote w) → BitVec $(quote w) → BitVec $(quote w)) <$> $x <*> $y : $ty))
  | "shr" =>
    let (x, y) ← bin 3
    `((((· >>> ·) : BitVec $(quote w) → BitVec $(quote w) → BitVec $(quote w)) <$> $x <*> $y : $ty))
  | "not" => let x ← sub 3; `(((fun (v : BitVec $(quote w)) => ~~~v) <$> $x : $ty))
  | "neg" => let x ← sub 3; `(((fun (v : BitVec $(quote w)) => -v) <$> $x : $ty))
  | "mux" =>
    let c ← sub 3
    let t ← sub 4
    let f ← sub 5
    `((Sparkle.Core.Signal.Signal.mux
        (Sparkle.Core.Signal.Signal.beq $c $(← one1)) $t $f : $ty))
  | "eq" => let (x, y) ← bin 3; bv1T (← `(Sparkle.Core.Signal.Signal.beq $x $y))
  | "lt" => let (x, y) ← bin 3; bv1T (← `((BitVec.ult · ·) <$> $x <*> $y))
  | "le" => let (x, y) ← bin 3; bv1T (← `((BitVec.ule · ·) <$> $x <*> $y))
  | "slt" => let (x, y) ← bin 3; bv1T (← `((BitVec.slt · ·) <$> $x <*> $y))
  | "sle" => let (x, y) ← bin 3; bv1T (← `((BitVec.sle · ·) <$> $x <*> $y))
  | "cat" =>
    let (x, y) ← bin 4
    `(($x ++ $y : $(← tyS ((← natOf a[2]!) + (← natOf a[3]!)))))
  | "slice" =>
    let x ← sub 3
    let hi ← natOf a[4]!
    let lo ← natOf a[5]!
    `(((fun (v : BitVec $(quote w)) => v.extractLsb' $(quote lo) ($(quote hi) - $(quote lo) + 1))
        <$> $x : $(← tyS (hi - lo + 1))))
  | _ => throwError "gaa_circuit: unsupported expression constructor {c}"

/-- Guard syntax, mirroring `E.sigB`. -/
partial def genB (ports : Array (TSyntax `term)) (rd : RdF) (e : Expr) : MetaM (TSyntax `term) := do
  let (c, a) ← eCtor e
  -- a function, not a value: a value `genE ports rd a[3]!` is a partial application whose argument
  -- `a[3]!` is evaluated when `bin` is built, i.e. for every constructor (panic on `E.inp`).
  let bin (_ : Unit) : MetaM (TSyntax `term × TSyntax `term) := do
    return (← genE ports rd a[3]!, ← genE ports rd a[4]!)
  match c.getString! with
  | "eq" => let (x, y) ← bin (); `(Sparkle.Core.Signal.Signal.beq $x $y)
  | "lt" => let (x, y) ← bin (); `((BitVec.ult · ·) <$> $x <*> $y)
  | "le" => let (x, y) ← bin (); `((BitVec.ule · ·) <$> $x <*> $y)
  | "slt" => let (x, y) ← bin (); `((BitVec.slt · ·) <$> $x <*> $y)
  | "sle" => let (x, y) ← bin (); `((BitVec.sle · ·) <$> $x <*> $y)
  | "and" => `($(← genB ports rd a[3]!) &&& $(← genB ports rd a[4]!))
  | "or" => `($(← genB ports rd a[3]!) ||| $(← genB ports rd a[4]!))
  | "not" => `(~~~$(← genB ports rd a[3]!))
  | _ => `(Sparkle.Core.Signal.Signal.beq $(← genE ports rd e) $(← one1))

/-- Fin literal `⟨i, _⟩ : Fin Γ.length`. -/
def finLit (Γ : Expr) (i : Nat) : MetaM Expr := do
  let len ← mkAppM ``List.length #[Γ]
  let pf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, len])
  return mkApp3 (mkConst ``Fin.mk) len (mkNatLit i) pf

def isTrue (e : Expr) : MetaM Bool := do
  match (← whnfD e).constName? with
  | some ``Bool.true => return true
  | some ``Bool.false => return false
  | _ => throwError "gaa_circuit: could not evaluate {e} to a Bool"

/-- Syntax of the circuit of the rule system `sys` over input ports `ports`. -/
def genSys (sys : Expr) (portNames : Array Ident) : MetaM (TSyntax `term) := do
  let s ← whnfD sys
  unless s.isAppOfArity ``Sys.mk 6 do
    throwError "gaa_circuit: the rule system is not a `Sys.mk` literal after whnf: {s}"
  let a := s.getAppArgs
  let Δw ← (← listOf a[1]!).mapM natOf
  let mut ports : Array (TSyntax `term) := #[]
  for k in [:portNames.size] do
    let nm := portNames[k]!
    ports := ports.push (← if Δw[k]! == 1 then bv1T (← `($nm:ident)) else `($nm:ident))
  let ΓE := a[0]!
  let ΔE := a[1]!
  let Γ ← listOf ΓE
  let wsReg ← Γ.mapM natOf
  let n := Γ.length
  let rules ← listOf a[4]!
  let rulesW ← rules.mapM whnfD
  for r in rulesW do
    unless r.isAppOfArity ``Rule.mk 4 do
      throwError "gaa_circuit: a rule is not a `Rule.mk` literal after whnf: {r}"
  -- will-fire lets
  let mut wfs : Array (TSyntax `term) := #[]
  for k in [:rules.length] do
    let guard := rulesW[k]!.getAppArgs[2]!
    let mut w ← genB ports rdE guard
    for q in [:k] do
      let c ← isTrue (← mkAppM ``compatible #[rules[q]!, rules[k]!])
      unless c do
        w ← `($w &&& ~~~$(wfId q):ident)
    wfs := wfs.push w
  -- next-state expressions
  let mut nxt : Array (TSyntax `term) := #[]
  for i in [:n] do
    let mut rest ← `($(regId i):ident)
    for k' in [:rules.length] do
      let k := rules.length - 1 - k'
      let wr ← whnfD (mkApp rulesW[k]!.getAppArgs[3]! (← finLit ΓE i))
      if wr.isAppOfArity ``Option.some 2 then
        let e := wr.getAppArgs[1]!
        rest ← `(Sparkle.Core.Signal.Signal.mux $(wfId k):ident $(← genE ports rdE e) $rest)
    nxt := nxt.push rest
  -- initial values
  let mut inits : Array (TSyntax `term) := #[]
  for i in [:n] do
    let v ← natOf (← mkAppM ``BitVec.toNat #[mkApp a[3]! (← finLit ΓE i)])
    inits := inits.push (← `(BitVec.ofNat $(quote wsReg[i]!) $(quote v)))
  -- `circuit do` statements
  let hId (i : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_h{i}")
  let mut stmts : Array (TSyntax `cdoStmt) := #[]
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| let $(hId i):ident ← Signal.reg $(inits[i]!)))
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| let $(regId i):ident := ($(hId i):ident : $(← tyS wsReg[i]!))))
  for k in [:rules.length] do
    stmts := stmts.push (← `(cdoStmt| let $(wfId k):ident := ($(wfs[k]!) : Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool)))
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| $(hId i):ident <~ $(nxt[i]!)))
  stmts := stmts.push (← `(cdoStmt| return $(← genE ports rdE a[5]!)))
  `(circuit do $stmts*)

/-- `gaa_circuit f (x y …) := sys` -/
syntax (name := gaaCircuit) "gaa_circuit " ident " (" ident* ")" " := " term : command

@[command_elab gaaCircuit] def elabGaaCircuit : CommandElab := fun stx => do
  match stx with
  | `(gaa_circuit $f:ident ($xs:ident*) := $sysStx) =>
    let (body, tys, outTy) ← liftTermElabM do
      let sys ← elabTerm sysStx none
      synthesizeSyntheticMVarsNoPostponing
      let sys ← instantiateMVars sys
      let ty ← whnfD (← inferType sys)
      unless ty.isAppOfArity ``Sys 3 do
        throwError "gaa_circuit: expected a term of type `Sys Γ Δ w`, got a term of type {ty}"
      let args := ty.getAppArgs
      let Δ ← listOf args[1]!
      let w ← natOf args[2]!
      unless Δ.length == xs.size do
        throwError "gaa_circuit: the rule system has {Δ.length} inputs, {xs.size} names given"
      let tys ← Δ.mapM fun d => do
        let n ← natOf d
        if n == 1 then `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) else tyS n
      return (← genSys sys xs, tys, ← tyS w)
    let binders ← (xs.zip tys.toArray).mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
    let ins ← xs.foldrM (fun x acc => `(($x, $acc))) (← `(()))
    let fi := f.getId
    elabCommand (← `(command|
      def $f $binders* : $outTy := $body))
    let eqN := mkIdent (fi ++ `eq_toSignal)
    elabCommand (← `(command|
      theorem $eqN $binders* :
          $f $xs* = Sparkle.Gaa.Gen.Sys.toSignal $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins) := rfl))
    let t4N := mkIdent (fi ++ `T4)
    elabCommand (← `(command|
      theorem $t4N $binders* :
          Sparkle.Gaa.Gen.Sys.T4 $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins) ($f $xs*) :=
        Sparkle.Gaa.Gen.Sys.T4_of_eq _ _ ($eqN $xs*)))
  | _ => throwUnsupportedSyntax

end Sparkle.Gaa.Gen
