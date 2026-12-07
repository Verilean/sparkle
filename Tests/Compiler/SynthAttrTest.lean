/-
  Synthesis attributes (`@[synth_attr]`, `Signal.synthAttr`) and
  vendor-specific Verilog.

  Checked at build time:
    - generic output carries no attribute and equals `toVerilogDesign`;
    - each vendor spells the attributes on the right declaration: the module
      line, a register, an output port, the memory array;
    - an attributed register survives the optimizer under its own name.
-/
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Compiler.SynthAttrCommands

namespace Sparkle.Tests.Compiler.SynthAttr

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.IR.SynthAttr

/-! ### Spelling table -/

#guard render .generic [.useDsp true, .keep] == ""
#guard render .vivado [.useDsp true] == "(* use_dsp = \"yes\" *) "
#guard render .vivado [.asyncReg, .dontTouch] == "(* async_reg = \"true\", dont_touch = \"true\" *) "
#guard render .yosys [.keep, .ramStyle .ultra] == "(* keep, ram_style = \"huge\" *) "
#guard render .quartus [.useDsp false, .maxFanout 16] == "(* multstyle = \"logic\", maxfan = 16 *) "
#guard render .gowin [.useDsp true, .ramStyle .block] ==
  "(* syn_dspstyle = \"dsp\", syn_ramstyle = \"block_ram\" *) "
#guard render .synplify [.fsmEncoding .oneHot] == "(* syn_encoding = \"onehot\" *) "
-- A hint the tool has no attribute for is left out.
#guard render .yosys [.useDsp true] == ""
-- `raw` is written for its own tool only, with quotes escaped.
#guard render .vivado [.raw .vivado "x" (.str "a\"b")] == "(* x = \"a\\\"b\" *) "
#guard render .quartus [.raw .vivado "x" .flag] == ""

/-! ### Fixtures -/

/-- A multiply-accumulate PE kept as its own module and mapped to DSP. -/
@[hardware_module, synth_attr .useDsp true]
def macPe {dom : DomainConfig} (a b acc : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (acc + a * b)

/-- A two-stage synchronizer: both stages are `async_reg`. -/
def sync2 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 1) :=
  let s1 := Signal.synthAttrs [.asyncReg, .dontTouch] (Signal.register 0#1 x)
  Signal.synthAttr .asyncReg (Signal.register 0#1 s1)

/-- Top: two PEs, a synchronizer and a block-RAM memory. -/
@[synth_attr [.keepHierarchy]]
def attrTop {dom : DomainConfig} (a b : Signal dom (BitVec 16)) (async : Signal dom (BitVec 1))
    (we : Signal dom Bool) (wa ra : Signal dom (BitVec 4)) : Signal dom (BitVec 16) :=
  let p0 := macPe a b (Signal.pure 0#16)
  let p1 := macPe b a p0
  let s := sync2 async
  let m := Signal.synthAttr (.ramStyle .block) (Signal.memory wa p1 we ra)
  let sel := Signal.synthAttr (.maxFanout 8) s
  Signal.mux (sel === 1#1) m p1

/-! ### Assertions -/

open Lean Elab Command in
/-- Synthesize `id` and check the text for each vendor. -/
elab "#assertSynthAttrs" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let design ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let has (txt pat : String) : Bool := (txt.splitOn pat).length > 1
    let gen := Sparkle.Backend.Verilog.toVerilogDesignFor .generic design
    unless gen == Sparkle.Backend.Verilog.toVerilogDesign design do
      throwError "generic output differs from toVerilogDesign"
    if has gen "(*" then
      throwError "generic output carries an attribute:\n{gen}"
    let viv := Sparkle.Backend.Verilog.toVerilogDesignFor .vivado design
    let need := fun (txt : String) (vendor : String) (pats : List String) => do
      for p in pats do
        unless has txt p do
          throwError "{vendor} output lacks `{p}`:\n{txt}"
    need viv "vivado"
      [ "(* use_dsp = \"yes\" *)\nmodule Sparkle_Tests_Compiler_SynthAttr_macPe"
      , "(* keep_hierarchy = \"yes\" *)\nmodule "
      , "(* async_reg = \"true\", dont_touch = \"true\" *) logic"
      , "(* ram_style = \"block\" *) logic [15:0]"
      , "max_fanout = 8 *) logic _gen_s " ]
    -- Both synchronizer stages are registers with `async_reg`.
    unless (viv.splitOn "async_reg = \"true\"").length == 3 do
      throwError "expected two async_reg registers:\n{viv}"
    let yos := Sparkle.Backend.Verilog.toVerilogDesignFor .yosys design
    need yos "yosys" ["(* keep_hierarchy *)\nmodule ", "(* keep *) logic", "(* ram_style = \"block\" *) logic [15:0]"]
    if has yos "use_dsp" then throwError "yosys output spells use_dsp:\n{yos}"
    let gw := Sparkle.Backend.Verilog.toVerilogDesignFor .gowin design
    need gw "gowin" ["(* syn_dspstyle = \"dsp\" *)\nmodule Sparkle_Tests_Compiler_SynthAttr_macPe", "syn_ramstyle = \"block_ram\"", "syn_maxfan = 8"]
    logInfo m!"{design.topModule}: attributes spelled for vivado/yosys/gowin, generic unchanged ✓"

#assertSynthAttrs attrTop

end Sparkle.Tests.Compiler.SynthAttr
