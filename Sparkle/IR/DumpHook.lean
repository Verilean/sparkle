/-
  Optional dump of the optimized SystemVerilog of every design that reaches
  the optimizer, for before/after comparison of generated output.

  Enabled by the environment variable `SPARKLE_IR_DUMP_DIR`; nothing happens
  when it is unset.  One file per module:
      <dir>/<module>__<hash of the unoptimized module>.sv
  Naming by the hash of the module's INPUT keeps two different modules that
  share a name apart, and makes the same input land in the same file in two
  builds (so a diff of the directories compares like with like).
-/
import Sparkle.IR.AST
import Sparkle.IR.Optimize
import Sparkle.Backend.Verilog

namespace Sparkle.IR.DumpHook

open Sparkle.IR.AST

def dumpDesignIfEnabled (d : Design) (observableWires : Option (List String) := none) :
    IO Unit := do
  let some dir ← IO.getEnv "SPARKLE_IR_DUMP_DIR" | return
  IO.FS.createDirAll dir
  for m in d.modules do
    let key := hash (toString (repr m))
    let o := Sparkle.IR.Optimize.optimizeModule m observableWires
    let sv := Sparkle.Backend.Verilog.emitModule o
    IO.FS.writeFile s!"{dir}/{m.name}__{key}.sv" sv

end Sparkle.IR.DumpHook
