# Synthesis attributes

Synthesis tools read hints from Verilog attributes, for example Vivado's
`(* use_dsp = "yes" *)`. Sparkle keeps these hints in the IR in a tool-neutral
form and writes them only when you ask for Verilog for a particular tool. The
default output (`#writeVerilogDesign`, `#synthesizeVerilog`, ...) never contains
an attribute, so adding hints does not change it.

## Writing hints

On a definition (the module it becomes):

```lean
@[hardware_module, synth_attr .useDsp true]
def pe (a b acc : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (acc + a * b)

@[synth_attr [.keepHierarchy, .maxFanout 32]]
def top ... := ...
```

On a signal (`Signal.synthAttr` returns the signal unchanged, so simulation and
proofs are not affected):

```lean
let s1   := Signal.synthAttrs [.asyncReg, .dontTouch] (Signal.register 0#1 x)
let s2   := Signal.synthAttr .asyncReg (Signal.register 0#1 s1)
let rdat := Signal.synthAttr (.ramStyle .block) (Signal.memory wa wd we ra)
```

A signal hint goes on the declaration of the register, wire or port that
carries the signal; on a memory's read data it goes on the memory array. A
signal with a hint keeps its name through the optimizer, so the hint always has
a declaration to sit on.

## Writing Verilog for one tool

```lean
#writeVerilogDesignFor vivado top "build/top.sv"
#synthesizeVerilogDesignFor yosys top
```

Tools: `generic` (no attributes), `vivado`, `quartus`, `yosys`, `synplify`
(Lattice Radiant/Diamond, Microchip Libero), `gowin`. From Lean code:
`Sparkle.Backend.Verilog.toVerilogDesignFor .vivado
(← Sparkle.Compiler.Elab.synthesizeHierarchicalFor .vivado ``top)`.

## Hints and their spelling

| Sparkle | Vivado | Quartus | Yosys | Synplify | Gowin |
|---|---|---|---|---|---|
| `.useDsp b` | `use_dsp` | `multstyle` | — | `syn_multstyle` | `syn_dspstyle` |
| `.ramStyle s` | `ram_style` | `ramstyle` (distributed, registers) | `ram_style` | `syn_ramstyle` | `syn_ramstyle` |
| `.romStyle s` | `rom_style` | `romstyle` (distributed) | `rom_style` | `syn_romstyle` | `syn_romstyle` |
| `.keep` | `keep` | `keep` | `keep` | `syn_keep` | `syn_keep` |
| `.dontTouch` | `dont_touch` | `preserve` | `keep` | `syn_preserve` | `syn_preserve` |
| `.keepHierarchy` | `keep_hierarchy` | — | `keep_hierarchy` | `syn_hier` | — |
| `.asyncReg` | `async_reg` | `altera_attribute` (synchronizer) | — | — | — |
| `.markDebug` | `mark_debug` | — | — | — | — |
| `.maxFanout n` | `max_fanout` | `maxfan` | — | `syn_maxfan` | `syn_maxfan` |
| `.shregExtract b` | `shreg_extract` | `altera_attribute` (off only) | — | `syn_srlstyle` (off only) | `syn_srlstyle` (off only) |
| `.fsmEncoding e` | `fsm_encoding` | `syn_encoding` | `fsm_encoding` | `syn_encoding` | `syn_encoding` |
| `.raw tool name value` | written verbatim for that tool only | | | | |

A dash means the tool has no attribute for the hint; nothing is written for
it. Quartus block-RAM types depend on the device family (`M9K`, `M20K`, ...),
so `.ramStyle .block` is not written for Quartus; use
`.raw .quartus "ramstyle" (.str "M20K")`. The exact strings are in
`Sparkle/IR/SynthAttr.lean` (`SynthAttr.spell`).

Attributes are hints to the vendor tool: Sparkle writes them on the right
declaration, and the tool decides whether and how to honour them (DSP mapping,
RAM type, keeping synchronizer stages together). Sparkle does not check the
result.

Several hints on one declaration are combined: a name given twice is written
once with the last value (`[.useDsp true, .useDsp false]` gives
`use_dsp = "no"`), and Quartus `altera_attribute` assignments are joined into
one value separated by `; `.

Duplicate merging: Sparkle merges registers and memories that provably hold
the same value. The default synthesis, and so every generic output, merges as
if there were no attributes: generic output is byte-identical to the design
without attributes. Vendor output (`#writeVerilogDesignFor`,
`synthesizeHierarchicalFor`) merges attribute-aware: two copies with different
attributes are kept apart; copies with the same attributes are merged and keep
them. The elaborator also shares
the translation of identical Lean expressions, so two attributed copies of the
same expression can end up as one register carrying both sets of attributes;
give the copies different inputs if they must stay separate.

The hints do not check placement: a hint on a declaration the tool does not
accept it on (for example `fsm_encoding` on a non-state register) is written
anyway, and the tool decides.
