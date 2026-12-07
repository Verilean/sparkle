/-
  Synthesis attributes

  Tool-specific hints such as Vivado's `(* use_dsp = "yes" *)`. An attribute is
  stored in the IR in a tool-neutral form and spelled for one synthesis tool
  only when Verilog is written for that tool (`Vendor`). Generic output — what
  every existing command writes — never prints an attribute, so it is the same
  text whether a design carries attributes or not.

  The spellings follow each tool's synthesis guide. A hint that a tool has no
  attribute for (or whose value depends on the device family, such as a
  Quartus block-RAM type) is left out for that tool; `raw` writes any
  attribute for one tool verbatim.

  Attributes are hints to the vendor tool. Sparkle writes them on the right
  declaration; whether and how the tool honours them (DSP mapping, RAM type,
  placement of synchronizer stages) is the tool's decision and is not checked
  here.
-/

namespace Sparkle.IR.SynthAttr

/-- The synthesis tool the Verilog is written for. -/
inductive Vendor where
  /-- No attributes at all (the default output). -/
  | generic
  /-- AMD/Xilinx Vivado. -/
  | vivado
  /-- Intel/Altera Quartus. -/
  | quartus
  /-- Yosys (open-source flows: nextpnr, OpenLane, ...). -/
  | yosys
  /-- Synplify Pro (Lattice Radiant/Diamond, Microchip Libero). -/
  | synplify
  /-- GowinSynthesis (Gowin EDA). -/
  | gowin
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Where a memory (or a register array) is placed. -/
inductive RamStyle where
  /-- Dedicated block RAM. -/
  | block
  /-- LUT (distributed) RAM. -/
  | distributed
  /-- Flip-flops. -/
  | registers
  /-- UltraRAM (Vivado, UltraScale+); `huge` in Yosys. -/
  | ultra
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Where a read-only memory is placed. -/
inductive RomStyle where
  | block
  | distributed
  deriving Repr, BEq, Inhabited, DecidableEq

/-- State encoding of a finite-state machine register. -/
inductive FsmEncoding where
  /-- Let the tool choose. -/
  | auto
  | oneHot
  | sequential
  | gray
  | johnson
  /-- Keep the encoding as written; no FSM extraction. -/
  | none
  deriving Repr, BEq, Inhabited, DecidableEq

/-- The value printed after `=`, or nothing for a bare flag (`(* keep *)`). -/
inductive AttrValue where
  | str (s : String)
  | nat (n : Nat)
  | flag
  deriving Repr, BEq, Inhabited, DecidableEq

/-- A synthesis attribute, tool-neutral. -/
inductive SynthAttr where
  /-- Map multipliers (and the adders next to them) to DSP blocks (`true`) or
      keep them in logic (`false`). -/
  | useDsp (on : Bool)
  /-- Memory placement. -/
  | ramStyle (style : RamStyle)
  /-- ROM placement. -/
  | romStyle (style : RomStyle)
  /-- Keep this signal: no optimization may remove or absorb it. -/
  | keep
  /-- Keep this signal or module and the logic driving it unchanged. -/
  | dontTouch
  /-- Do not flatten this module into its parent. -/
  | keepHierarchy
  /-- Register is a clock-domain-crossing synchronizer stage: place the
      stages together and do not merge or retime them. -/
  | asyncReg
  /-- Make the signal visible to the on-chip logic analyzer. -/
  | markDebug
  /-- Replicate the driver when it has more than `n` loads. -/
  | maxFanout (n : Nat)
  /-- Allow (`true`) or forbid (`false`) packing register chains into shift-
      register LUTs (SRL). -/
  | shregExtract (on : Bool)
  /-- FSM state encoding for this state register. -/
  | fsmEncoding (enc : FsmEncoding)
  /-- Any other attribute, written verbatim for one tool only. -/
  | raw (vendor : Vendor) (name : String) (value : AttrValue)
  deriving Repr, BEq, Inhabited, DecidableEq

private def yesNo (b : Bool) : AttrValue := .str (if b then "yes" else "no")

/-- How `attr` is spelled for `vendor`: zero or more `(name, value)` pairs. -/
def SynthAttr.spell (vendor : Vendor) (attr : SynthAttr) : List (String × AttrValue) :=
  match vendor, attr with
  | .generic, _ => []
  | v, .raw v' name value => if v == v' then [(name, value)] else []
  -- use_dsp
  | .vivado,   .useDsp on => [("use_dsp", yesNo on)]
  | .quartus,  .useDsp on => [("multstyle", .str (if on then "dsp" else "logic"))]
  | .synplify, .useDsp on => [("syn_multstyle", .str (if on then "dsp" else "logic"))]
  | .gowin,    .useDsp on => [("syn_dspstyle", .str (if on then "dsp" else "logic"))]
  -- ram_style
  | .vivado, .ramStyle s => [("ram_style", .str (match s with
      | .block => "block" | .distributed => "distributed"
      | .registers => "registers" | .ultra => "ultra"))]
  | .yosys, .ramStyle s => [("ram_style", .str (match s with
      | .block => "block" | .distributed => "distributed"
      | .registers => "registers" | .ultra => "huge"))]
  | .quartus, .ramStyle .distributed => [("ramstyle", .str "MLAB")]
  | .quartus, .ramStyle .registers => [("ramstyle", .str "logic")]
  | .synplify, .ramStyle .block => [("syn_ramstyle", .str "block_ram")]
  | .synplify, .ramStyle .distributed => [("syn_ramstyle", .str "distributed")]
  | .synplify, .ramStyle .registers => [("syn_ramstyle", .str "registers")]
  | .gowin, .ramStyle .block => [("syn_ramstyle", .str "block_ram")]
  | .gowin, .ramStyle .distributed => [("syn_ramstyle", .str "distributed_ram")]
  | .gowin, .ramStyle .registers => [("syn_ramstyle", .str "registers")]
  -- rom_style
  | .vivado, .romStyle s => [("rom_style", .str (match s with
      | .block => "block" | .distributed => "distributed"))]
  | .yosys, .romStyle s => [("rom_style", .str (match s with
      | .block => "block" | .distributed => "logic"))]
  | .quartus, .romStyle .distributed => [("romstyle", .str "logic")]
  | .synplify, .romStyle s => [("syn_romstyle", .str (match s with
      | .block => "block_rom" | .distributed => "logic"))]
  | .gowin, .romStyle s => [("syn_romstyle", .str (match s with
      | .block => "block_rom" | .distributed => "distributed_rom"))]
  -- keep
  | .vivado, .keep => [("keep", .str "true")]
  | .quartus, .keep => [("keep", .flag)]
  | .yosys, .keep => [("keep", .flag)]
  | .synplify, .keep => [("syn_keep", .nat 1)]
  | .gowin, .keep => [("syn_keep", .nat 1)]
  -- dont_touch
  | .vivado, .dontTouch => [("dont_touch", .str "true")]
  | .quartus, .dontTouch => [("preserve", .flag)]
  | .yosys, .dontTouch => [("keep", .flag)]
  | .synplify, .dontTouch => [("syn_preserve", .nat 1)]
  | .gowin, .dontTouch => [("syn_preserve", .nat 1)]
  -- keep_hierarchy
  | .vivado, .keepHierarchy => [("keep_hierarchy", .str "yes")]
  | .yosys, .keepHierarchy => [("keep_hierarchy", .flag)]
  | .synplify, .keepHierarchy => [("syn_hier", .str "hard")]
  -- async_reg
  | .vivado, .asyncReg => [("async_reg", .str "true")]
  | .quartus, .asyncReg =>
      [("altera_attribute", .str "-name SYNCHRONIZER_IDENTIFICATION FORCED_IF_ASYNCHRONOUS")]
  -- mark_debug
  | .vivado, .markDebug => [("mark_debug", .str "true")]
  -- max_fanout
  | .vivado, .maxFanout n => [("max_fanout", .nat n)]
  | .quartus, .maxFanout n => [("maxfan", .nat n)]
  | .synplify, .maxFanout n => [("syn_maxfan", .nat n)]
  | .gowin, .maxFanout n => [("syn_maxfan", .nat n)]
  -- shreg_extract
  | .vivado, .shregExtract on => [("shreg_extract", yesNo on)]
  | .synplify, .shregExtract false => [("syn_srlstyle", .str "registers")]
  | .gowin, .shregExtract false => [("syn_srlstyle", .str "registers")]
  | .quartus, .shregExtract false =>
      [("altera_attribute", .str "-name AUTO_SHIFT_REGISTER_RECOGNITION OFF")]
  -- fsm_encoding
  | .vivado, .fsmEncoding e => [("fsm_encoding", .str (match e with
      | .auto => "auto" | .oneHot => "one_hot" | .sequential => "sequential"
      | .gray => "gray" | .johnson => "johnson" | .none => "none"))]
  | .quartus, .fsmEncoding e => [("syn_encoding", .str (match e with
      | .auto => "default" | .oneHot => "one-hot" | .sequential => "sequential"
      | .gray => "gray" | .johnson => "johnson" | .none => "user"))]
  | .yosys, .fsmEncoding .auto => [("fsm_encoding", .str "auto")]
  | .yosys, .fsmEncoding .oneHot => [("fsm_encoding", .str "one-hot")]
  | .yosys, .fsmEncoding .sequential => [("fsm_encoding", .str "binary")]
  | .yosys, .fsmEncoding .none => [("fsm_encoding", .str "none")]
  | .synplify, .fsmEncoding e => (match e with
      | .auto => [] | .oneHot => [("syn_encoding", .str "onehot")]
      | .sequential => [("syn_encoding", .str "sequential")]
      | .gray => [("syn_encoding", .str "gray")]
      | .johnson => []
      | .none => [("syn_encoding", .str "original")])
  | .gowin, .fsmEncoding e => (match e with
      | .auto => [] | .oneHot => [("syn_encoding", .str "onehot")]
      | .sequential => [("syn_encoding", .str "sequential")]
      | .gray => [("syn_encoding", .str "gray")]
      | .johnson => []
      | .none => [("syn_encoding", .str "original")])
  | _, _ => []

/-- Escape a string for a Verilog string literal. -/
private def escape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else acc.push c) ""

private def renderPair : String × AttrValue → String
  | (n, .str s) => s!"{n} = \"{escape s}\""
  | (n, .nat k) => s!"{n} = {k}"
  | (n, .flag) => n

/-- Combine the spelled pairs of one declaration:
    - Quartus `altera_attribute` assignments are joined into one value,
      separated by `; ` (Quartus reads several `-name` assignments from one
      `altera_attribute` string; two `altera_attribute` entries on one
      declaration are not combined by the tool);
    - any other name given twice keeps its first position and takes the
      LAST value (`[.useDsp true, .useDsp false]` is `use_dsp = "no"`);
    - an identical repeat is written once. -/
def combine (pairs : List (String × AttrValue)) : List (String × AttrValue) :=
  pairs.foldl (init := []) fun acc (n, v) =>
    match acc.find? (·.1 == n) with
    | none => acc ++ [(n, v)]
    | some (_, old) =>
      let v' := match n, old, v with
        | "altera_attribute", .str a, .str b =>
          if (a.splitOn "; ").contains b then AttrValue.str a else .str (a ++ "; " ++ b)
        | _, _, _ => v
      acc.map fun p => if p.1 == n then (n, v') else p

/-- The attribute instance `(* a = "x", b *) ` for `vendor`, or `""` when
    nothing is spelled for it (always `""` for `.generic`). -/
def render (vendor : Vendor) (attrs : List SynthAttr) : String :=
  match combine (attrs.flatMap (SynthAttr.spell vendor)) with
  | [] => ""
  | pairs => "(* " ++ String.intercalate ", " (pairs.map renderPair) ++ " *) "

end Sparkle.IR.SynthAttr
