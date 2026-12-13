import Sparkle.Gaa.RulesDo
import Sparkle.Gaa.RulesDoConflicts
import Sparkle.Gaa.AxiomCheck
import Sparkle.Compiler.Elab

/-!
  GAA unit B, round 2: a `let` of `rules do` is one `let` of the generated `circuit do`.

  The core `Sys`/`SysP` value stays a tree (`al_subst` in `RulesDoControls.lean`: the `let` is
  substituted into the `E` term).  The generator then emits a subterm that occurs twice in the
  circuit text once, as `let gaa_s{n}`.  `set_option gaa.shareLets false` gives the unshared text.

  Checks, before (`shareLets false`) and after: (1) the number of times the operator of the shared
  value occurs in the returned IR module and in the synthesised SystemVerilog (`#synthesizeVerilog`:
  synthesis, IR optimizer, `toVerilog`): one in both, the synthesiser merges equal subterms itself;
  (2) the number of applications of the operator in the Lean definition of the circuit: this is what
  the `let` changes (`circuit do` wraps every `let` around each register update and the output, so the
  shared form has one copy per statement, the unshared form one per use per statement);
  (3) the link `X.eq_toSignal`, an `Eq.refl` the kernel checks (a `let` is zeta-reduced there), and
  `shOn = shOff` by `rfl`.
-/

namespace Tests.Gaa.RulesDoShare

open Lean Elab Command Meta Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

partial def countHead (c : Name) (e : Expr) : Nat :=
  match e with
  | Expr.app .. => (if e.getAppFn.isConstOf c then 1 else 0) + e.getAppArgs.foldl (fun n a => n + countHead c a) 0
  | Expr.lam _ t b _ | Expr.forallE _ t b _ => countHead c t + countHead c b
  | Expr.letE _ t v b _ => countHead c t + countHead c v + countHead c b
  | Expr.mdata _ e | Expr.proj _ _ e => countHead c e
  | _ => 0

/-- `#gaa_count c "op" head`: the number of times `op` occurs in the SystemVerilog of the circuit `c`
(synthesis, IR optimizer, `toVerilog`; also of the module before the optimizer: the returned IR), and
the number of applications of the Lean constant `head` in the definition of `c`. -/
elab "#gaa_count " id:ident s:str head:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo declName
  liftTermElabM do
    let (module, _) ← Sparkle.Compiler.Elab.synthesizeCombinational declName
    let cnt (v : String) := (v.splitOn s.getString).length - 1
    let raw := Sparkle.Backend.Verilog.toVerilog module
    let v := Sparkle.Backend.Verilog.toVerilog (Sparkle.IR.Optimize.optimizeModule module)
    logInfo m!"{id.getId}: IR: `{s.getString}` {cnt raw} time(s) in the returned module, {cnt v} in the Verilog; definition: `{head.getId}` applied {countHead head.getId info.value!} time(s)"

/-! ### `Sys`: `t = a * b` is used in two writes of one rule and in the guard of another -/

set_option gaa.shareLets false in
rules shOff (a b : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  let t := a * b
  rule x when go => r <~ t + 1; s <~ t - 1
  rule y when t == 7 => s <~ 0
  return r ++ s

rules shOn (a b : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  let t := a * b
  rule x when go => r <~ t + 1; s <~ t - 1
  rule y when t == 7 => s <~ 0
  return r ++ s

/-- The core value is the same tree, the circuits are equal. -/
theorem sh_sys : shOn.sys = shOff.sys := rfl
theorem sh_circuit : shOn = shOff := rfl

/-- info: shOff: IR: ` * ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HMul.hMul` applied 5 time(s) -/
#guard_msgs in
#gaa_count shOff " * " HMul.hMul

/-- info: shOn: IR: ` * ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HMul.hMul` applied 3 time(s) -/
#guard_msgs in
#gaa_count shOn " * " HMul.hMul

#gaa_assert_axioms shOn.eq_toSignal shOn.T4 shOff.eq_toSignal shOff.T4 sh_circuit

/-! ### `SysP`: the value reads a port-1 view, used twice in the rule that reads it -/

set_option gaa.shareLets false in
rules shpOff (a : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  rule w when go => r <~ r + 1
  rule v =>
    let u := r@1 * a
    s <~@1 u + u
  return r ++ s

rules shpOn (a : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  rule w when go => r <~ r + 1
  rule v =>
    let u := r@1 * a
    s <~@1 u + u
  return r ++ s

theorem shp_sys : shpOn.sys = shpOff.sys := rfl
theorem shp_circuit : shpOn = shpOff := rfl

/-- info: shpOff: IR: ` * ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HMul.hMul` applied 6 time(s) -/
#guard_msgs in
#gaa_count shpOff " * " HMul.hMul

/-- info: shpOn: IR: ` * ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HMul.hMul` applied 3 time(s) -/
#guard_msgs in
#gaa_count shpOn " * " HMul.hMul

#gaa_assert_axioms shpOn.eq_toSignal shpOn.T4 shpOff.eq_toSignal shpOff.T4 shp_circuit


/-! ### other operators -/

set_option gaa.shareLets false in
rules sh2Off (a b : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  let t := (a <<< b) ^^^ (~~~a)
  rule x when go => r <~ t + 1; s <~ t - 1
  rule y when t == 7 => s <~ 0
  return r ++ s

rules sh2On (a b : BitVec 8) (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  let t := (a <<< b) ^^^ (~~~a)
  rule x when go => r <~ t + 1; s <~ t - 1
  rule y when t == 7 => s <~ 0
  return r ++ s

/-- info: sh2Off: IR: ` << ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HShiftLeft.hShiftLeft` applied 5 time(s) -/
#guard_msgs in
#gaa_count sh2Off " << " HShiftLeft.hShiftLeft
/-- info: sh2On: IR: ` << ` 1 time(s) in the returned module, 1 in the Verilog; definition: `HShiftLeft.hShiftLeft` applied 3 time(s) -/
#guard_msgs in
#gaa_count sh2On " << " HShiftLeft.hShiftLeft

end Tests.Gaa.RulesDoShare
