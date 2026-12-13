import Sparkle.Gaa.GenCmd
import Sparkle.Gaa.Examples
import Sparkle.Compiler.Elab

namespace Tests.Gaa.GenProbe
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Examples

def gcdSys : Sys gcdΓ gcdΔ 16 := ⟨gcdInit, gcdSched, gcdOut⟩
def pairSys : Sys pairΓ pairΔ 16 := ⟨pairInit, pairSched, pairOut⟩

gaa_circuit gcdG (load ia ib) := gcdSys
gaa_circuit pairG (ea eb ec d) := pairSys

#synthesizeVerilog gcdG
#synthesizeVerilog pairG
end Tests.Gaa.GenProbe
