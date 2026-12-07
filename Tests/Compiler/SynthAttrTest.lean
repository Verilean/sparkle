/-
  Synthesis attributes (`@[synth_attr]`, `Signal.synthAttr`) and
  vendor-specific Verilog.

  Checked at build time:
    - generic output of the attributed design is byte-identical to the same
      design written without attributes (registers, a memory, a sub-module);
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
-- Several Quartus assignments share one `altera_attribute`, `; `-separated.
#guard render .quartus [.asyncReg, .shregExtract false] ==
  "(* altera_attribute = \"-name SYNCHRONIZER_IDENTIFICATION FORCED_IF_ASYNCHRONOUS; " ++
  "-name AUTO_SHIFT_REGISTER_RECOGNITION OFF\" *) "
#guard render .quartus [.asyncReg, .asyncReg] ==
  "(* altera_attribute = \"-name SYNCHRONIZER_IDENTIFICATION FORCED_IF_ASYNCHRONOUS\" *) "
-- A repeated name: written once, the last value wins.
#guard render .vivado [.keep, .keep] == "(* keep = \"true\" *) "
#guard render .vivado [.useDsp true, .maxFanout 4, .useDsp false] ==
  "(* use_dsp = \"no\", max_fanout = 4 *) "

/-! ### Fixtures -/

/-- A multiply-accumulate PE kept as its own module and mapped to DSP. -/
@[hardware_module, synth_attr .useDsp true]
def macPe {dom : DomainConfig} (a b acc : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (acc + a * b)

/-- Two registers in series with `async_reg` on both: the shape of a
    two-flop synchronizer. Both are in one clock domain here, so this checks
    where the attribute is written, not clock-domain-crossing behaviour. -/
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

/-! ### The same design without attributes -/

namespace Plain

@[hardware_module]
def macPe {dom : DomainConfig} (a b acc : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (acc + a * b)

def sync2 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 1) :=
  let s1 := Signal.register 0#1 x
  Signal.register 0#1 s1

def attrTop {dom : DomainConfig} (a b : Signal dom (BitVec 16)) (async : Signal dom (BitVec 1))
    (we : Signal dom Bool) (wa ra : Signal dom (BitVec 4)) : Signal dom (BitVec 16) :=
  let p0 := macPe a b (Signal.pure 0#16)
  let p1 := macPe b a p0
  let s := sync2 async
  let m := Signal.memory wa p1 we ra
  let sel := s
  Signal.mux (sel === 1#1) m p1

end Plain

/-! ### Assertions -/

open Lean Elab Command in
/-- Synthesize `id` and check the text for each vendor. -/
elab "#assertSynthAttrs" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let design ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let has (txt pat : String) : Bool := (txt.splitOn pat).length > 1
    let gen := Sparkle.Backend.Verilog.toVerilogDesignFor .generic design
    if has gen "(*" then
      throwError "generic output carries an attribute:\n{gen}"
    -- Byte-identical to the attribute-free twin (its names differ only by
    -- the `Plain` namespace segment).
    let plainName := declName.getPrefix ++ `Plain ++ Name.mkSimple declName.getString!
    let plain ← Sparkle.Compiler.Elab.synthesizeHierarchical plainName
    let plainText := ((Sparkle.Backend.Verilog.toVerilogDesign plain).replace
      "SynthAttr_Plain_" "SynthAttr_").replace "SynthAttr.Plain." "SynthAttr."
    unless gen == plainText do
      throwError "generic output differs from the attribute-free design:\n{gen}\n---\n{plainText}"
    -- Generic via the generic entry point equals the plain command's text.
    let genFor ← Sparkle.Compiler.Elab.synthesizeHierarchicalFor .generic declName
    unless Sparkle.Backend.Verilog.toVerilogDesignFor .generic genFor == gen do
      throwError "synthesizeHierarchicalFor .generic differs from synthesizeHierarchical"
    let forV (v : Vendor) := do
      let d ← Sparkle.Compiler.Elab.synthesizeHierarchicalFor v declName
      pure (Sparkle.Backend.Verilog.toVerilogDesignFor v d)
    let viv ← forV .vivado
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
    let yos ← forV .yosys
    need yos "yosys" ["(* keep_hierarchy *)\nmodule ", "(* keep *) logic", "(* ram_style = \"block\" *) logic [15:0]"]
    if has yos "use_dsp" then throwError "yosys output spells use_dsp:\n{yos}"
    let gw ← forV .gowin
    need gw "gowin" ["(* syn_dspstyle = \"dsp\" *)\nmodule Sparkle_Tests_Compiler_SynthAttr_macPe", "syn_ramstyle = \"block_ram\"", "syn_maxfan = 8"]
    logInfo m!"{design.topModule}: attributes spelled for vivado/yosys/gowin, generic unchanged ✓"

#assertSynthAttrs attrTop

/-! ### Duplicate merging keeps attributed registers and memories apart -/

section Dedup
open Sparkle.IR.AST Sparkle.IR.Type

/-- Two registers with the same clock, reset, initial value and input. -/
def twoRegs (attrs : List (String × List SynthAttr)) : Module :=
  { name := "twoRegs"
    inputs := [{ name := "clk", ty := .bit }, { name := "rst", ty := .bit },
               { name := "x", ty := .bitVector 1 }]
    outputs := [{ name := "out", ty := .bitVector 1 }]
    wires := [{ name := "a", ty := .bitVector 1 }, { name := "b", ty := .bitVector 1 }]
    body := [ .register "a" "clk" ("rst", .synchronous) (.ref "x") 0
            , .register "b" "clk" ("rst", .synchronous) (.ref "x") 0
            , .assign "out" (.op .xor [.ref "a", .ref "b"]) ]
    signalAttributes := attrs }

/-- Two memories with the same ports. -/
def twoMems (attrs : List (String × List SynthAttr)) : Module :=
  { name := "twoMems"
    inputs := [{ name := "clk", ty := .bit }, { name := "we", ty := .bit },
               { name := "wa", ty := .bitVector 2 }, { name := "wd", ty := .bitVector 8 },
               { name := "ra", ty := .bitVector 2 }]
    outputs := [{ name := "out", ty := .bitVector 8 }]
    wires := [{ name := "r1", ty := .bitVector 8 }, { name := "r2", ty := .bitVector 8 }]
    body := [ .memory "m1" 2 8 "clk" (.ref "wa") (.ref "wd") (.ref "we") (.ref "ra") "r1"
            , .memory "m2" 2 8 "clk" (.ref "wa") (.ref "wd") (.ref "we") (.ref "ra") "r2"
            , .assign "out" (.op .xor [.ref "r1", .ref "r2"]) ]
    signalAttributes := attrs }

def regCount (m : Module) : Nat :=
  m.body.countP fun | .register .. => true | _ => false
def memCount (m : Module) : Nat :=
  m.body.countP fun | .memory .. => true | _ => false

open Sparkle.IR.RegDedup

/-- Generic text of a one-module design. -/
def genericText (m : Module) : String :=
  Sparkle.Backend.Verilog.toVerilogDesignFor .generic { topModule := m.name, modules := [m] }

/-- Vivado text of a one-module design. -/
def vivadoText (m : Module) : String :=
  Sparkle.Backend.Verilog.toVerilogDesignFor .vivado { topModule := m.name, modules := [m] }

-- Default (generic) merging ignores attributes: the copies merge as without
-- attributes, and the generic text is byte-identical.
#guard regCount (mergeDuplicates (twoRegs [])) == 1
#guard memCount (mergeDuplicates (twoMems [])) == 1
#guard regCount (mergeDuplicates (twoRegs [("b", [.asyncReg, .dontTouch])])) == 1
#guard memCount (mergeDuplicates (twoMems [("r2", [.ramStyle .block])])) == 1
#guard genericText (mergeDuplicates (twoRegs [("b", [.asyncReg, .dontTouch])])) ==
  genericText (mergeDuplicates (twoRegs []))
#guard genericText (mergeDuplicates (twoMems [("r2", [.ramStyle .block])])) ==
  genericText (mergeDuplicates (twoMems []))

-- Attribute-aware merging (vendor output): an attribute on one copy keeps both,
-- with the attribute on its own copy.
#guard regCount (mergeDuplicates (twoRegs [("b", [.asyncReg, .dontTouch])]) (attrAware := true)) == 2
#guard (mergeDuplicates (twoRegs [("b", [.asyncReg])]) (attrAware := true)).signalAttributes ==
  [("b", [.asyncReg])]
#guard memCount (mergeDuplicates (twoMems [("r2", [.ramStyle .block])]) (attrAware := true)) == 2
-- the same attributes on both: they merge, and the attributes stay on the survivor
#guard regCount (mergeDuplicates (twoRegs [("a", [.asyncReg]), ("b", [.asyncReg])])
  (attrAware := true)) == 1
#guard (mergeDuplicates (twoRegs [("a", [.asyncReg]), ("b", [.asyncReg])])
  (attrAware := true)).signalAttributes == [("a", [.asyncReg])]

-- Vendor text: two memories, the attribute on the kept array (once, not on a wire).
#guard
  let txt := vivadoText (mergeDuplicates (twoMems [("r2", [.ramStyle .block])]) (attrAware := true))
  (txt.splitOn "logic [7:0] m1 [0:3];").length == 2 &&
  (txt.splitOn "(* ram_style = \"block\" *) logic [7:0] m2 [0:3];").length == 2 &&
  (txt.splitOn "ram_style").length == 2
-- Vendor text: two registers, the attributes on `b` only.
#guard
  let txt := vivadoText (mergeDuplicates (twoRegs [("b", [.asyncReg, .dontTouch])]) (attrAware := true))
  (txt.splitOn "(* async_reg = \"true\", dont_touch = \"true\" *) logic b").length == 2 &&
  (txt.splitOn "async_reg").length == 2 &&
  (txt.splitOn "b <= ").length == 2 && (txt.splitOn "a <= ").length == 2

end Dedup

end Sparkle.Tests.Compiler.SynthAttr
