import Sparkle.Gaa.GenPT4
import Sparkle.Gaa.GenCmd

/-!
  GAA unit D (part 2): the generator command for port-annotated rule systems.

  `gaa_circuitP f (x y …) := sys` reads `sys : SysP Γ Δ w` (rules, guards, writes with ports,
  initial values) with `whnf` and emits a `circuit do` definition `f`, plus

  * `f.eq_toSignal : f x y = sys.toSignal (inputs x y)`, proved by `rfl` (the emitted text is the
    unfolding of `SysP.toSignal`);
  * `f.T4 : SysP.T4 sys (inputs x y) (f x y)`, from the general `SysP.T4_toSignal`.

  The expression emitter is `genE`/`genB` of `GenCmd.lean`, shared with `gaa_circuit` (the ported
  reads go through the `rd` callback).  Emitted shape, per rule `k` in schedule order:
  the port-1 views `gaa_v{k}_{i}` that rule `k` reads (bypass chain over the earlier port-0 writers),
  the written values `gaa_val{k}_{i}` (in the view of `k`), the fire signal `gaa_wf{k}`;
  then per register the next-value chain `w1 ?? w0 ?? register`.
-/

namespace Sparkle.Gaa.Gen

open Lean Elab Command Term Meta

private def vId (k i : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_v{k}_{i}")
private def valId (k i : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_val{k}_{i}")

/-- The write of rule `r` (a `RuleP.mk` literal) to register `i`: its port and expression. -/
private def writeOf (rW : Expr) (ΓE : Expr) (i : Nat) : MetaM (Option (Bool × Expr)) := do
  let wr ← whnfD (mkApp rW.getAppArgs[3]! (← finLit ΓE i))
  if wr.isAppOfArity ``Option.some 2 then
    let pr ← whnfD wr.getAppArgs[1]!
    unless pr.isAppOfArity ``Prod.mk 4 do
      throwError "gaa_circuitP: a write is not a (port, expression) pair: {pr}"
    let p ← whnfD pr.getAppArgs[2]!
    let isP1 ← match p.constName? with
      | some ``Port.p1 => pure true
      | some ``Port.p0 => pure false
      | _ => throwError "gaa_circuitP: bad port {p}"
    return some (isP1, pr.getAppArgs[3]!)
  else return none

/-- Syntax of the circuit of the ported rule system `sys` over input ports `portNames`. -/
def genSysP (sys : Expr) (portNames : Array Ident) : MetaM (TSyntax `term) := do
  let s ← whnfD sys
  unless s.isAppOfArity ``SysP.mk 6 do
    throwError "gaa_circuitP: the rule system is not a `SysP.mk` literal after whnf: {s}"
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
    unless r.isAppOfArity ``RuleP.mk 4 do
      throwError "gaa_circuitP: a rule is not a `RuleP.mk` literal after whnf: {r}"
  let nr := rules.length
  -- static data: writes[k][i] = (isP1, expr), conflicts
  let mut wrt : Array (Array (Option (Bool × Expr))) := #[]
  for k in [:nr] do
    let mut row := #[]
    for i in [:n] do
      row := row.push (← writeOf rulesW[k]! ΓE i)
    wrt := wrt.push row
  let ty (i : Nat) := tyS wsReg[i]!
  let sigBool := `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool)
  -- bypass chain of register `i` over rules `[0, m)` at port `p1?`, starting from `base`
  let chainOver (m : Nat) (p1 : Bool) (i : Nat) (base : TSyntax `term) : MetaM (TSyntax `term) := do
    let mut rest := base
    for q in [:m] do
      match wrt[q]![i]! with
      | some (isP1, _) =>
        if isP1 == p1 then
          rest ← `(Sparkle.Core.Signal.Signal.mux $(wfId q):ident $(valId q i):ident $rest)
      | none => pure ()
    return rest
  let mut stmts : Array (TSyntax `cdoStmt) := #[]
  -- inits
  let mut inits : Array (TSyntax `term) := #[]
  for i in [:n] do
    let v ← natOf (← mkAppM ``BitVec.toNat #[mkApp a[3]! (← finLit ΓE i)])
    inits := inits.push (← `(BitVec.ofNat $(quote wsReg[i]!) $(quote v)))
  let hId (i : Nat) : Ident := mkIdent (Name.mkSimple s!"gaa_h{i}")
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| let $(hId i):ident ← Signal.reg $(inits[i]!)))
  for i in [:n] do
    stmts := stmts.push (← `(cdoStmt| let $(regId i):ident := ($(hId i):ident : $(← ty i))))
  -- per rule: views, values, fire
  for k in [:nr] do
    let used ← IO.mkRef (#[] : Array Nat)
    let rd : RdF := fun p i => do
      if p.map (·.toString) == some "Sparkle.Gaa.Port.p1" then
        used.modify fun u => if u.contains i then u else u.push i
        return vId k i
      else return regId i
    -- expressions of rule k (reads recorded in `used`)
    let guard := rulesW[k]!.getAppArgs[2]!
    let g ← genB ports rd guard
    let mut vals : Array (Option (TSyntax `term)) := #[]
    for i in [:n] do
      match wrt[k]![i]! with
      | some (_, e) => vals := vals.push (some (← genE ports rd e))
      | none => vals := vals.push none
    for i in (← used.get).qsort (· < ·) do
      let ch ← chainOver k false i (← `($(regId i):ident))
      stmts := stmts.push (← `(cdoStmt| let $(vId k i):ident := ($ch : $(← ty i))))
    for i in [:n] do
      if let some v := vals[i]! then
        stmts := stmts.push (← `(cdoStmt| let $(valId k i):ident := ($v : $(← ty i))))
    let mut w := g
    for q in [:k] do
      let c ← isTrue (← mkAppM ``conflictP #[rules[q]!, rules[k]!])
      if c then w ← `($w &&& ~~~$(wfId q):ident)
    stmts := stmts.push (← `(cdoStmt| let $(wfId k):ident := ($w : $(← sigBool))))
  -- next values
  for i in [:n] do
    let c0 ← chainOver nr false i (← `($(regId i):ident))
    let c1 ← chainOver nr true i c0
    stmts := stmts.push (← `(cdoStmt| $(hId i):ident <~ $c1))
  stmts := stmts.push (← `(cdoStmt| return $(← genE ports rdE a[5]!)))
  `(circuit do $stmts*)

/-- `gaa_circuitP f (x y …) := sys` -/
syntax (name := gaaCircuitP) "gaa_circuitP " ident " (" ident* ")" " := " term : command

@[command_elab gaaCircuitP] def elabGaaCircuitP : CommandElab := fun stx => do
  match stx with
  | `(gaa_circuitP $f:ident ($xs:ident*) := $sysStx) =>
    let (body, tys, outTy) ← liftTermElabM do
      let sys ← elabTerm sysStx none
      synthesizeSyntheticMVarsNoPostponing
      let sys ← instantiateMVars sys
      let ty ← whnfD (← inferType sys)
      unless ty.isAppOfArity ``SysP 3 do
        throwError "gaa_circuitP: expected a term of type `SysP Γ Δ w`, got a term of type {ty}"
      let args := ty.getAppArgs
      let Δ ← listOf args[1]!
      let w ← natOf args[2]!
      unless Δ.length == xs.size do
        throwError "gaa_circuitP: the rule system has {Δ.length} inputs, {xs.size} names given"
      let tys ← Δ.mapM fun d => do
        let n ← natOf d
        if n == 1 then `(Sparkle.Core.Signal.Signal Sparkle.Core.Domain.defaultDomain Bool) else tyS n
      return (← genSysP sys xs, tys, ← tyS w)
    let binders ← (xs.zip tys.toArray).mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
    let ins ← xs.foldrM (fun x acc => `(($x, $acc))) (← `(()))
    let fi := f.getId
    elabCommand (← `(command|
      def $f $binders* : $outTy := $body))
    let eqN := mkIdent (fi ++ `eq_toSignal)
    elabCommand (← `(command|
      theorem $eqN $binders* :
          $f $xs* = Sparkle.Gaa.Gen.SysP.toSignal $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins) := rfl))
    let t4N := mkIdent (fi ++ `T4)
    elabCommand (← `(command|
      theorem $t4N $binders* :
          Sparkle.Gaa.Gen.SysP.T4 $sysStx (Sparkle.Gaa.Gen.InsT.get _ $ins) ($f $xs*) :=
        Sparkle.Gaa.Gen.SysP.T4_of_eq _ _ ($eqN $xs*)))
  | _ => throwUnsupportedSyntax

end Sparkle.Gaa.Gen
