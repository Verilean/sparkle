/-
  `@[synth_attr ...]`: synthesis attributes on a hardware definition.

  The argument is a term of type `SynthAttr` or `List SynthAttr`
  (`Sparkle.IR.SynthAttr`), for example

    @[hardware_module, synth_attr .useDsp true] def pe ...
    @[hardware_module, synth_attr [.keepHierarchy, .maxFanout 32]] def ctrl ...

  The module synthesized from the definition carries the attributes
  (`Module.attributes`). They are printed only by vendor-specific emission
  (`#writeVerilogDesignFor vivado ...`); the default output is unchanged.
-/
import Lean
import Sparkle.IR.SynthAttr

namespace Sparkle.Compiler

open Lean Meta Elab
open Sparkle.IR.SynthAttr

/-- Attribute syntax: `synth_attr <term>`. -/
syntax (name := synth_attr) "synth_attr " term : attr

private unsafe def evalSynthAttrsUnsafe (e : Expr) : MetaM (List SynthAttr) := do
  let ty ← whnfR (← inferType e)
  if ty.isAppOf ``List then
    evalExpr (List SynthAttr) (mkApp (mkConst ``List [Level.zero]) (mkConst ``SynthAttr)) e
  else
    return [← evalExpr SynthAttr (mkConst ``SynthAttr) e]

/-- Evaluate a closed term of type `SynthAttr` or `List SynthAttr`. -/
@[implemented_by evalSynthAttrsUnsafe]
opaque evalSynthAttrs (e : Expr) : MetaM (List SynthAttr)

/-- Elaborate `stx` as a `SynthAttr` (or, for a list literal, a
    `List SynthAttr`) and evaluate it. -/
def elabSynthAttrs (stx : Syntax) : TermElabM (List SynthAttr) := do
  let elabAt (ty : Expr) : TermElabM Expr := do
    let e ← Term.elabTerm stx (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let one := mkConst ``SynthAttr
  -- A list literal is a `List SynthAttr`; anything else one `SynthAttr`.
  -- (Trying one type and then the other does not work: the first attempt
  -- logs its error instead of throwing it.)
  let e ← if stx.getKind == ``«term[_]» then
      elabAt (mkApp (mkConst ``List [Level.zero]) one)
    else elabAt one
  if e.hasSyntheticSorry then
    throwError "synth_attr: could not elaborate the attribute"
  if e.hasMVar || e.hasFVar then
    throwError "synth_attr: the attribute must be a closed term, got{indentExpr e}"
  evalSynthAttrs e

/-- `@[synth_attr a]` / `@[synth_attr [a, b]]`. -/
initialize synthAttrAttr : ParametricAttribute (List SynthAttr) ←
  registerParametricAttribute {
    name := `synth_attr
    descr := "Synthesis attributes (Sparkle.IR.SynthAttr) for the Verilog module \
      synthesized from this definition; printed only by vendor-specific emission."
    getParam := fun _ stx =>
      MetaM.run' <| Term.TermElabM.run' <| elabSynthAttrs stx[1]
  }

/-- The `@[synth_attr]` attributes of `name` (empty when it has none). -/
def synthAttrsOf (env : Environment) (name : Name) : List SynthAttr :=
  (synthAttrAttr.getParam? env name).getD []

end Sparkle.Compiler
