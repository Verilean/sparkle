import Sparkle
open Sparkle.IR.SynthAttr

@[synth_attr .keepHierarchy] def p1 : Nat := 1
@[synth_attr SynthAttr.keepHierarchy] def p2 : Nat := 2
@[synth_attr .useDsp true] def p3 : Nat := 3
@[synth_attr [.maxFanout 4]] def p4 : Nat := 4
@[synth_attr [SynthAttr.keepHierarchy, .maxFanout 4]] def p5 : Nat := 5
@[synth_attr ([.keepHierarchy] : List SynthAttr)] def p6 : Nat := 6

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in [`p1, `p2, `p3, `p4, `p5, `p6] do
    logInfo m!"{n}: {repr (Sparkle.Compiler.synthAttrsOf env n)}"
