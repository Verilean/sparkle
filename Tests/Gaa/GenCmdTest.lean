import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  Controls for `gaa_circuit`: a normal input elaborates with no message at all (the earlier
  `index out of bounds` panic came from `genB` indexing `a[3]!` eagerly for every `E`
  constructor; the operands are now built only in the arms that need them), and malformed
  inputs are refused with an explicit error.
-/

namespace Tests.Gaa.GenCmdTest

open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples

/-! ## Normal input: no output, no panic -/

#guard_msgs in
gaa_circuit okMf (ea eb) := mfSys

#guard_msgs in
gaa_circuit okCounter (inc dec) := counterSys

#gaa_assert_axioms okMf.eq_toSignal okMf.T4 okCounter.eq_toSignal okCounter.T4

/-! ## Malformed inputs -/

-- wrong type: not a `Sys`
/-- error: gaa_circuit: expected a term of type `Sys Γ Δ w`, got a term of type Nat -/
#guard_msgs in
gaa_circuit bad1 (x) := (5 : Nat)

-- stuck term of type `Sys`: not a `Sys.mk` literal after whnf
opaque stuckSys : Sys counterΓ counterΔ 8 := counterSys

/-- error: gaa_circuit: the rule system is not a `Sys.mk` literal after whnf: stuckSys -/
#guard_msgs in
gaa_circuit bad2 (inc dec) := stuckSys

-- wrong arity: the system has two inputs, one name given
/-- error: gaa_circuit: the rule system has 2 inputs, 1 names given -/
#guard_msgs in
gaa_circuit bad3 (inc) := counterSys

-- a stuck return expression: not an `E` constructor
opaque stuckE : E counterΓ counterΔ 8 := cntE

def badOut : Sys counterΓ counterΔ 8 := ⟨counterInit, counterSched, stuckE⟩

/-- error: gaa_circuit: not an E constructor: stuckE -/
#guard_msgs in
gaa_circuit bad4 (inc dec) := badOut

end Tests.Gaa.GenCmdTest
