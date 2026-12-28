/-
  IP.PQC.Proof.CdoRead — read the ELABORATED definition of a generated `circuit do` unit (no text copy):
  the same commands as in IP/PQC/Proof/SpArbiterTop.lean (section 1 there), for any unit and any wrapper record
  (notes/pqc/shared-sponge.md, section 15).

  * `#cdo_regs f S`        : `S : List Type` = the register types of `f` (the same term).
  * `#cdo_body f body inits`: `body`, `inits` = the loop body and the initial register values of `f` (the same terms).
  * `#cdo_widen_into f dst Wrap x1 .. xn`: `dst` = the body of `f` with its final `return r` replaced by
    `return (Wrap.mk dom x1 .. xn r)`, the `xi` read BY NAME from the `let`s in scope at the return (a generator change
    that renames or removes one of them makes the command fail). Register writes are untouched (the same `Expr`s).
  * `kernel_rfl`: close `a = b` by `Eq.refl a`, checked by the kernel only (as in SpArbiterTop.lean).
  Every declaration is added with `addDecl` (kernel-checked).
-/
import Lean
import Sparkle

namespace Sparkle.IP.PQC.Proof.CdoRead

open Lean Elab Command Meta

/-- Close `a = b` with `Eq.refl a` without the elaborator's own defeq check; the kernel checks the declaration. -/
elab "kernel_rfl'" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let t ← whnfR (← g.getType)
  let some (α, a, _) := t.eq? | throwError "kernel_rfl': not an equality"
  let u ← getLevel α
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) α a)
  return []

private def bidx (names : List Name) (n : Name) : Option Nat :=
  names.findIdx? (fun m => m.eraseMacroScopes == n)

private partial def widenRet (wrap : Name) (fields : Array Name) (names : List Name) (r : Expr) : Except String Expr := do
  match r with
  | .letE n t v b nd => return .letE n t v (← widenRet wrap fields (n :: names) b) nd
  | .mdata m b => return .mdata m (← widenRet wrap fields names b)
  | _ =>
    let some d := bidx names `dom | throw "no binder `dom`"
    let mut args : Array Expr := #[.bvar d]
    for f in fields do
      let some i := bidx names f | throw s!"no binder `{f}` in scope at the return"
      args := args.push (.bvar i)
    return mkAppN (mkConst (wrap ++ `mk)) (args.push r)

private partial def widenBody (out wrap : Name) (fields : Array Name) (names : List Name) (e : Expr) :
    Except String Expr := do
  if e.isAppOf ``Sparkle.Core.Circuit.next then return e
  if e.isAppOfArity out 1 then return mkApp (mkConst wrap) e.appArg!
  if e.isAppOf ``Sparkle.Core.Circuit.pure' then
    let args := e.getAppArgs
    let n := args.size
    let α ← widenBody out wrap fields names args[n - 2]!
    let r ← widenRet wrap fields names args[n - 1]!
    return mkAppN e.getAppFn ((args.set! (n - 2) α).set! (n - 1) r)
  match e with
  | .app f a => return e.updateApp! (← widenBody out wrap fields names f) (← widenBody out wrap fields names a)
  | .lam n t b _ => return e.updateLambdaE! (← widenBody out wrap fields names t) (← widenBody out wrap fields (n :: names) b)
  | .forallE n t b _ => return e.updateForallE! (← widenBody out wrap fields names t) (← widenBody out wrap fields (n :: names) b)
  | .letE n t v b nd =>
    return .letE n (← widenBody out wrap fields names t) (← widenBody out wrap fields names v)
      (← widenBody out wrap fields (n :: names) b) nd
  | .mdata _ b => return e.updateMData! (← widenBody out wrap fields names b)
  | .proj _ _ b => return e.updateProj! (← widenBody out wrap fields names b)
  | _ => return e

private partial def underLams (f : List Name → Expr → Except String Expr) (names : List Name) (e : Expr) :
    Except String Expr := do
  match e with
  | .lam n t b bi => return .lam n t (← underLams f (n :: names) b) bi
  | _ => f names e

private def addAbbrev (nm : Name) (lps : List Name) (v : Expr) : MetaM Unit := do
  let ty ← inferType v
  addDecl (.defnDecl { name := nm, levelParams := lps, type := ty, value := v, hints := .abbrev, safety := .safe })

elab "#cdo_widen_into " src:ident ppSpace dst:ident ppSpace wrap:ident fs:(ppSpace ident)* : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let w ← realizeGlobalConstNoOverload wrap
  let ci ← getConstInfoDefn n
  let out ← forallTelescope ci.type fun _ o => pure o.getAppFn.constName!
  let fields := fs.map (·.getId)
  let r := underLams (fun names e => do
      let e := e.consumeMData
      unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throw "the definition is not `runCircuitH inits body`"
      widenBody out w fields names e.getAppArgs[7]!) [] ci.value
  let v ← match r with
    | .ok v => pure v
    | .error s => throwError "#cdo_widen_into: {s}"
  addAbbrev ((← getCurrNamespace) ++ dst.getId) ci.levelParams v

elab "#cdo_body' " src:ident ppSpace b:ident ppSpace i:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let ci ← getConstInfoDefn n
  for (nm, k) in [(b.getId, 7), (i.getId, 6)] do
    let r := underLams (fun _ e => do
        let e := e.consumeMData
        unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throw "not `runCircuitH inits body`"
        return e.getAppArgs[k]!) [] ci.value
    let v ← match r with
      | .ok v => pure v
      | .error s => throwError "#cdo_body': {s}"
    addAbbrev ((← getCurrNamespace) ++ nm) ci.levelParams v

elab "#cdo_regs' " src:ident ppSpace s:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let ci ← getConstInfoDefn n
  let mut e := ci.value
  while e.isLambda do e := e.bindingBody!
  e := e.consumeMData
  unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throwError "#cdo_regs': not `runCircuitH inits body`"
  let v := e.getAppArgs[1]!
  if v.hasLooseBVars then throwError "#cdo_regs': the register types depend on the parameters"
  let nm := (← getCurrNamespace) ++ s.getId
  addDecl (.defnDecl { name := nm, levelParams := [], type := mkApp (mkConst ``List [Level.one]) (mkSort Level.one), value := v,
                       hints := .abbrev, safety := .safe })
  setReducibleAttribute nm

end Sparkle.IP.PQC.Proof.CdoRead
