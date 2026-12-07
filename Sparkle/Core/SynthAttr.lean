/-
  Synthesis attributes on a signal.

  `Signal.synthAttr a s` is `s`: simulation and proofs see the same signal.
  Synthesis records `a` on the wire (or port, register, memory) that carries
  `s`, keeps that wire through the optimizer, and prints the attribute in
  vendor-specific output only:

    let prod := Signal.synthAttr (.useDsp true) (a * b)
    let sync1 := Signal.synthAttrs [.asyncReg, .dontTouch] (Signal.register 0#1 x)

  On a memory's read data, the attribute goes on the memory array
  (`ram_style` and friends).
-/
import Sparkle.Core.Signal
import Sparkle.IR.SynthAttr

namespace Sparkle.Core.Signal

open Sparkle.Core.Domain
open Sparkle.IR.SynthAttr

universe u

/-- `s` with the synthesis attribute `attr` on its wire. -/
def Signal.synthAttr {dom : DomainConfig} {α : Type u} (_attr : SynthAttr)
    (s : Signal dom α) : Signal dom α := s

/-- `s` with the synthesis attributes `attrs` on its wire. -/
def Signal.synthAttrs {dom : DomainConfig} {α : Type u} (_attrs : List SynthAttr)
    (s : Signal dom α) : Signal dom α := s

end Sparkle.Core.Signal
