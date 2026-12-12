import SparkleProof.Single

/-!
# Produce: two small circuits proved through the public entry

Only `SparkleProof.Single` is imported (no `Tools.*`, no `Tests.*`).  Each `#ved_u1`
synthesises once and registers `<name>.ved_u1` only after the kernel and the strict audit
accept.  Every `#guard_msgs` below is part of the check: the statement type, the theorem's
existence and the axiom closure are pinned, so a change in any of them fails the build.
-/

open Sparkle.Core.Domain Sparkle.Core.Signal Tools.VedU1Contract

namespace ProofConsumer

/-- A one-cycle delay: an 8-bit register that starts at 0. -/
def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

-- the run prints the module as an info message; an error or a warning would fail the guard
#guard_msgs (drop info) in
#ved_u1 delay8

/-- info: ProofConsumer.delay8.ved_u1 : U1Stmt delay8.ved_contract delay8.ved_mod delay8 -/
#guard_msgs in
#check delay8.ved_u1

-- The expected statement, written out: the generated theorem must have exactly this type.
example : U1Stmt delay8.ved_contract delay8.ved_mod delay8 := delay8.ved_u1

/-- info: 'ProofConsumer.delay8.ved_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8.ved_u1

/-- info: VED STRICT OK ProofConsumer.delay8.ved_u1: [Classical.choice, Quot.sound, propext] -/
#guard_msgs in
#ved_strict_audit delay8.ved_u1

/-- A register with an enable input (two inputs, one output). -/
def enReg8 (en : Signal defaultDomain Bool) (x : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  Signal.registerWithEnable 0#8 en x

-- the run prints the module as an info message; an error or a warning would fail the guard
#guard_msgs (drop info) in
#ved_u1 enReg8

/-- info: ProofConsumer.enReg8.ved_u1 : U1Stmt enReg8.ved_contract enReg8.ved_mod enReg8 -/
#guard_msgs in
#check enReg8.ved_u1

/-- info: 'ProofConsumer.enReg8.ved_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enReg8.ved_u1

end ProofConsumer
