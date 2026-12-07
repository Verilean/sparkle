/-
  Vendor-specific Verilog commands.

    #writeVerilogDesignFor vivado top "out/top.sv"
    #synthesizeVerilogDesignFor yosys top

  Same as `#writeVerilogDesign` / `#synthesizeVerilogDesign`, with the
  synthesis attributes (`@[synth_attr]`, `Signal.synthAttr`) spelled for the
  named tool: `generic`, `vivado`, `quartus`, `yosys`, `synplify` or `gowin`.
-/
import Sparkle.Compiler.Elab

namespace Sparkle.Compiler.Elab

open Lean Elab Command
open Sparkle.IR.SynthAttr

/-- The vendor named by `id`. -/
def vendorOfIdent (id : Lean.Syntax) : CommandElabM Vendor :=
  match id.getId.toString with
  | "generic" => pure .generic
  | "vivado" => pure .vivado
  | "quartus" => pure .quartus
  | "yosys" => pure .yosys
  | "synplify" => pure .synplify
  | "gowin" => pure .gowin
  | other => throwErrorAt id
      s!"unknown synthesis tool '{other}': expected generic, vivado, quartus, yosys, synplify or gowin"

/-- `synthesizeHierarchical` for vendor-specific output. For `.generic` it is
    `synthesizeHierarchical` itself. For a tool, duplicate merging
    (`RegDedup.mergeDuplicates`) runs with `attrAware := true`, so copies
    with different attributes stay apart; every other step is the same. The
    default synthesis (and so every generic output) merges as if there were
    no attributes. -/
def synthesizeHierarchicalFor (vendor : Vendor) (declName : Lean.Name) :
    Lean.MetaM Sparkle.IR.AST.Design := do
  if vendor == .generic then return ← synthesizeHierarchical declName
  let (m, d) ← synthesizeCombinationalCore declName [] false
  let m := Sparkle.IR.ZeroWidth.dropZeroWidthModule m
  let d := Sparkle.IR.ZeroWidth.dropZeroWidthDesign d
  let (m, d) ← if (← IO.getEnv "SPARKLE_NO_REGDEDUP").isSome then pure (m, d) else
    pure (Sparkle.IR.RegDedup.mergeDuplicates m (attrAware := true),
      { d with modules := d.modules.map (Sparkle.IR.RegDedup.mergeDuplicates · (attrAware := true)) })
  return if d.modules.any (·.name == m.name) then d else d.addModule m

/-- Synthesize `id` hierarchically and write its Verilog for one tool. -/
elab "#writeVerilogDesignFor " v:ident id:ident str:str : command => do
  let vendor ← vendorOfIdent v
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let design ← synthesizeHierarchicalFor vendor declName
    runDesignDRC design
    let verilog := Sparkle.Backend.Verilog.toVerilogDesignFor vendor design
    let path := str.getString
    if let some dir := (System.FilePath.mk path).parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path verilog
    IO.println s!"Written {design.modules.length} modules to {path}"

/-- Synthesize `id` hierarchically and print its Verilog for one tool. -/
elab "#synthesizeVerilogDesignFor " v:ident id:ident : command => do
  let vendor ← vendorOfIdent v
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let design ← synthesizeHierarchicalFor vendor declName
    runDesignDRC design
    IO.println (Sparkle.Backend.Verilog.toVerilogDesignFor vendor design)

end Sparkle.Compiler.Elab
