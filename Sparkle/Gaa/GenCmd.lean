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
  * `theorem f.eq_toSignal : f x y = sys.toSignal (inputs x y)`, `Eq.refl` checked by the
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

/-- Sharing of repeated subterms (used by `rules do`, whose `let`s are substituted into the core tree):
a subterm that occurs at least twice in the emitted text becomes one `let gaa_s{n}` of the `circuit do`
and its uses are the identifier.  Two runs of the same generation: `counting` counts the occurrences
(the children of a repeated node are not visited again), then the emitting run hoists the `let`s into
`pending`, which the caller drains in front of the statement that needs them.  `ctx` is the rule being
emitted (a node with a port-1 read is only shared inside its own rule, the read is a per-rule view). -/
structure Share where
  counting : IO.Ref Bool
  counts : IO.Ref (Std.HashMap (Bool × Nat × Expr) Nat)
  names : IO.Ref (Std.HashMap (Bool × Nat × Expr) Ident)
  pending : IO.Ref (Array (TSyntax `cdoStmt))
  fresh : IO.Ref Nat
  ctx : IO.Ref Nat
  p1 : IO.Ref (Std.HashMap Expr Bool)

def Share.new : IO Share := do
  return { counting := ← IO.mkRef true, counts := ← IO.mkRef {}, names := ← IO.mkRef {},
           pending := ← IO.mkRef #[], fresh := ← IO.mkRef 0, ctx := ← IO.mkRef 0, p1 := ← IO.mkRef {} }

/-- End of the counting run: forget everything but the counts. -/
def Share.startEmit (sh : Share) : IO Unit := do
  sh.counting.set false
  sh.names.set {}
  sh.pending.set #[]
  sh.fresh.set 0
  sh.ctx.set 0

/-- The `let`s hoisted since the last drain, in dependency order. -/
def Share.drain (sh : Option Share) : IO (Array (TSyntax `cdoStmt)) := do
  match sh with
  | none => return #[]
  | some sh => sh.pending.modifyGet fun p => (p, #[])

/-- Does the expression read a register at port 1? -/
partial def hasP1 (sh : Share) (e : Expr) : MetaM Bool := do
  if let some b := (← sh.p1.get)[e]? then return b
  let (c, a) ← eCtor e
  let kids : List Nat := match c.getString! with
    | "const" | "reg" | "regAt" | "inp" => []
    | "not" | "neg" | "slice" => [3]
    | "mux" => [3, 4, 5]
    | "cat" => [4, 5]
    | _ => [3, 4]
  let r ← if c.getString! == "regAt" then
      pure ((← whnfD a[2]!).constName? == some ``Port.p1)
    else kids.anyM fun k => hasP1 sh a[k]!
  sh.p1.modify (·.insert e r)
  return r

/-- Width of the signal of a node (the comparisons have 1 bit). -/
def nodeWidth (c : Name) (a : Array Expr) : MetaM Nat := do
  match c.getString! with
  | "eq" | "lt" | "le" | "slt" | "sle" => return 1
  | "cat" => return (← natOf a[2]!) + (← natOf a[3]!)
  | "slice" => return (← natOf a[4]!) - (← natOf a[5]!) + 1
  | _ => natOf a[2]!

/-- Run `gen` for the node `e` (`isB`: the Bool-signal form) through the sharing table. -/
def shared (sh : Option Share) (isB : Bool) (e : Expr) (gen : MetaM (TSyntax `term)) :
    MetaM (TSyntax `term) := do
  let some sh := sh | gen
  let (c, a) ← eCtor e
  if ["const", "reg", "regAt", "inp"].contains c.getString! then return ← gen
  let cx ← sh.ctx.get
  let key := (isB, (if (← hasP1 sh e) then cx + 1 else 0), e)
  if (← sh.counting.get) then
    let n := (← sh.counts.get).getD key 0
    sh.counts.modify (·.insert key (n + 1))
    if n ≥ 1 then return ← `(_) else gen
  else
    if (← sh.counts.get).getD key 0 < 2 then return ← gen
    if let some id := (← sh.names.get)[key]? then return id
    let t ← gen
    let id := mkIdent (Name.mkSimple s!"gaa_s{← sh.fresh.modifyGet fun n => (n, n + 1)}")
    let ty ← if isB then `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool)
      else tyS (← nodeWidth c a)
    let st ← `(cdoStmt| let $id:ident := ($t : $ty))
    sh.pending.modify (·.push st)
    sh.names.modify (·.insert key id)
    return id

/-- Syntax of the signal of expression `e` (an `E` or an `EP`; the reads go through `rd`);
`inp j` is the j-th port name.  With `sh`, repeated subterms are shared (see `Share`). -/
partial def genE (ports : Array (TSyntax `term)) (rd : RdF) (e : Expr) (sh : Option Share := none) :
    MetaM (TSyntax `term) := shared sh false e do
  let (c, a) ← eCtor e
  let sub (k : Nat) := genE ports rd a[k]! sh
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
partial def genB (ports : Array (TSyntax `term)) (rd : RdF) (e : Expr) (sh : Option Share := none) :
    MetaM (TSyntax `term) := shared sh true e do
  let (c, a) ← eCtor e
  -- a function, not a value: a value `genE ports rd a[3]!` is a partial application whose argument
  -- `a[3]!` is evaluated when `bin` is built, i.e. for every constructor (panic on `E.inp`).
  let bin (_ : Unit) : MetaM (TSyntax `term × TSyntax `term) := do
    return (← genE ports rd a[3]! sh, ← genE ports rd a[4]! sh)
  match c.getString! with
  | "eq" => let (x, y) ← bin (); `(Sparkle.Core.Signal.Signal.beq $x $y)
  | "lt" => let (x, y) ← bin (); `((BitVec.ult · ·) <$> $x <*> $y)
  | "le" => let (x, y) ← bin (); `((BitVec.ule · ·) <$> $x <*> $y)
  | "slt" => let (x, y) ← bin (); `((BitVec.slt · ·) <$> $x <*> $y)
  | "sle" => let (x, y) ← bin (); `((BitVec.sle · ·) <$> $x <*> $y)
  | "and" => `($(← genB ports rd a[3]! sh) &&& $(← genB ports rd a[4]! sh))
  | "or" => `($(← genB ports rd a[3]! sh) ||| $(← genB ports rd a[4]! sh))
  | "not" => `(~~~$(← genB ports rd a[3]! sh))
  | _ => `(Sparkle.Core.Signal.Signal.beq $(← genE ports rd e sh) $(← one1))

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

/-- One generation run of the circuit text of the rule system `sys` over input ports `portNames`
(`sh`: sharing state, see `Share`). -/
def genSysRun (sys : Expr) (portNames : Array Ident) (sh : Option Share) : MetaM (TSyntax `term) := do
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
  let Γ ← listOf ΓE
  let wsReg ← Γ.mapM natOf
  let n := Γ.length
  let rules ← listOf a[4]!
  let rulesW ← rules.mapM whnfD
  for r in rulesW do
    unless r.isAppOfArity ``Rule.mk 4 do
      throwError "gaa_circuit: a rule is not a `Rule.mk` literal after whnf: {r}"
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
  -- will-fire lets
  for k in [:rules.length] do
    let guard := rulesW[k]!.getAppArgs[2]!
    let mut w ← genB ports rdE guard sh
    for q in [:k] do
      let c ← isTrue (← mkAppM ``compatible #[rules[q]!, rules[k]!])
      unless c do
        w ← `($w &&& ~~~$(wfId q):ident)
    stmts := stmts ++ (← Share.drain sh)
    stmts := stmts.push (← `(cdoStmt| let $(wfId k):ident := ($w : Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool)))
  -- next-state expressions
  let mut nxt : Array (TSyntax `term) := #[]
  for i in [:n] do
    let mut rest ← `($(regId i):ident)
    for k' in [:rules.length] do
      let k := rules.length - 1 - k'
      let wr ← whnfD (mkApp rulesW[k]!.getAppArgs[3]! (← finLit ΓE i))
      if wr.isAppOfArity ``Option.some 2 then
        let e := wr.getAppArgs[1]!
        rest ← `(Sparkle.Core.Signal.Signal.mux $(wfId k):ident $(← genE ports rdE e sh) $rest)
    nxt := nxt.push rest
  let ret ← genE ports rdE a[5]! sh
  stmts := stmts ++ (← Share.drain sh)
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| $(hId i):ident <~ $(nxt[i]!)))
  stmts := stmts.push (← `(cdoStmt| return $ret))
  `(circuit do $stmts*)

/-- Syntax of the circuit of the rule system `sys` over input ports `portNames`.  With `share`,
repeated subterms become `let gaa_s{n}` (see `Share`); without, the text is the plain tree. -/
def genSys (sys : Expr) (portNames : Array Ident) (share : Bool := false) : MetaM (TSyntax `term) := do
  if share then
    let sh ← Share.new
    let _ ← genSysRun sys portNames (some sh)
    sh.startEmit
    genSysRun sys portNames (some sh)
  else genSysRun sys portNames none

/-- The `def`, `f.eq_toSignal` and `f.T4` of a generated circuit (shared by `gaa_circuit`,
`gaa_circuitP` and `rules do`).  `genBody sys xs` is the circuit text of the system `sys`.

`f.eq_toSignal : f xs = sys.toSignal (inputs xs)` is added with `addDecl` as `Eq.refl (f xs)`: the
kernel checks that the emitted text is the unfolding of `toSignal`, the elaborator's `isDefEq` is not
run on it (it is super-linear in the number of rules: 12 rules 21 s, 16 rules 315 s, see
`notes/gaa/syntax-report.md`).  The statement is the one `theorem … := rfl` had, elaborated as a type
from the same text. -/
def emitCircuitDecls (cmd : String) (isP : Bool) (f : Ident) (xs : Array Ident) (sysStx : Term)
    (genBody : Expr → Array Ident → MetaM (TSyntax `term)) : CommandElabM Unit := do
  let (body, tys, outTy) ← liftTermElabM do
    let sys ← elabTerm sysStx none
    synthesizeSyntheticMVarsNoPostponing
    let sys ← instantiateMVars sys
    let ty ← whnfD (← inferType sys)
    unless ty.isAppOfArity (if isP then ``SysP else ``Sys) 3 do
      throwError "{cmd}: expected a term of type `{if isP then "SysP" else "Sys"} Γ Δ w`, got a term of type {ty}"
    let args := ty.getAppArgs
    let Δ ← listOf args[1]!
    let w ← natOf args[2]!
    unless Δ.length == xs.size do
      throwError "{cmd}: the rule system has {Δ.length} inputs, {xs.size} names given"
    let tys ← Δ.mapM fun d => do
      let n ← natOf d
      if n == 1 then `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) else tyS n
    return (← genBody sys xs, tys, ← tyS w)
  let binders ← (xs.zip tys.toArray).mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
  let ins ← xs.foldrM (fun x acc => `(($x, $acc))) (← `(()))
  elabCommand (← `(command| def $f $binders* : $outTy := $body))
  let eqN := mkIdent (f.getId ++ `eq_toSignal)
  let t4N := mkIdent (f.getId ++ `T4)
  let toSig := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.toSignal else `Sparkle.Gaa.Gen.Sys.toSignal)
  let t4 := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.T4 else `Sparkle.Gaa.Gen.Sys.T4)
  let t4Of := mkIdent (if isP then `Sparkle.Gaa.Gen.SysP.T4_of_eq else `Sparkle.Gaa.Gen.Sys.T4_of_eq)
  let fullEq := (← getCurrNamespace) ++ eqN.getId
  runTermElabM fun _ => do
    let ty ← Term.elabType (← `(∀ $binders*, $f $xs* = $toSig $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let val ← forallTelescope ty fun fvs eq => do
      let some (_, lhs, _) := eq.eq? | throwError "{cmd}: internal: not an equation {eq}"
      mkLambdaFVars fvs (← mkEqRefl lhs)
    addDecl <| .thmDecl { name := fullEq, levelParams := [], type := ty, value := val }
  elabCommand (← `(command|
    theorem $t4N $binders* : $t4 $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins) ($f $xs*) :=
      $t4Of _ _ ($eqN $xs*)))

/-- `gaa_circuit f (x y …) := sys` -/
syntax (name := gaaCircuit) "gaa_circuit " ident " (" ident* ")" " := " term : command

@[command_elab gaaCircuit] def elabGaaCircuit : CommandElab := fun stx => do
  match stx with
  | `(gaa_circuit $f:ident ($xs:ident*) := $sysStx) =>
    emitCircuitDecls "gaa_circuit" false f xs sysStx fun sys xs => genSys sys xs
  | _ => throwUnsupportedSyntax

end Sparkle.Gaa.Gen
