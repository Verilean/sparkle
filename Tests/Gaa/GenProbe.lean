import Sparkle.Gaa.GenCmd
import Sparkle.Gaa.Examples
import Sparkle.Compiler.Elab

namespace Tests.Gaa.GenProbe
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Examples

def counterSys : Sys counterΓ counterΔ 8 := ⟨counterInit, counterSched, cntE⟩

gaa_circuit counterG (inc dec) := counterSys

#print counterG
#synthesizeVerilog counterG
end Tests.Gaa.GenProbe
