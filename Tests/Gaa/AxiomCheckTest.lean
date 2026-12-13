import Sparkle.Gaa.AxiomCheck

/-!
  Controls for `#gaa_assert_axioms`: a clean theorem is accepted; a theorem that depends on
  a declared test axiom (directly or through another theorem) is refused.  `sorryAx` and
  `Lean.ofReduceBool` are refused the same way (not in the allowlist).
-/

namespace Tests.Gaa.AxiomCheckTest

open Sparkle.Gaa

theorem clean : ∀ n : Nat, n + 0 = n := fun n => rfl

theorem classical_ok (p : Prop) : p ∨ ¬p := Classical.em p

/-- info: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.clean ok, axioms: [] -/
#guard_msgs in
#gaa_assert_axioms clean

/--
info: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.classical_ok ok, axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#gaa_assert_axioms classical_ok

axiom testAxiom : (0 : Nat) = 1

theorem usesAxiom : (0 : Nat) = 1 := testAxiom

/-- A theorem that only reaches the axiom through another theorem is refused too. -/
theorem indirect : (1 : Nat) = 0 := (usesAxiom).symm

/--
error: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.usesAxiom depends on axioms outside the allowlist: [Tests.Gaa.AxiomCheckTest.testAxiom]
-/
#guard_msgs in
#gaa_assert_axioms usesAxiom

/--
error: gaa_assert_axioms: Tests.Gaa.AxiomCheckTest.indirect depends on axioms outside the allowlist: [Tests.Gaa.AxiomCheckTest.testAxiom]
-/
#guard_msgs in
#gaa_assert_axioms indirect

end Tests.Gaa.AxiomCheckTest
