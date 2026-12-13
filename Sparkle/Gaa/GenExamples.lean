import Sparkle.Gaa.Examples
import Sparkle.Gaa.GenCmd

/-!
  GAA unit A: the three example rule systems as `Sys` values, and their circuits,
  all produced by `gaa_circuit` (no hand-written circuit).  Each `X.T4` is the general
  theorem `Sys.T4_toSignal` instantiated (generated, one line).
-/

namespace Sparkle.Gaa.GenExamples

open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Examples

def counterSys : Sys counterΓ counterΔ 8 := ⟨counterInit, counterSched, cntE⟩
def gcdSys : Sys gcdΓ gcdΔ 16 := ⟨gcdInit, gcdSched, gcdOut⟩
def pairSys : Sys pairΓ pairΔ 16 := ⟨pairInit, pairSched, pairOut⟩
def mfSys : Sys mfΓ mfΔ 8 := ⟨mfInit, mfSched, mfOut⟩

gaa_circuit counterSig (inc dec) := counterSys
gaa_circuit gcdSig (load ia ib) := gcdSys
gaa_circuit pairSig (ea eb ec d) := pairSys
gaa_circuit mfSig (ea eb) := mfSys

end Sparkle.Gaa.GenExamples
