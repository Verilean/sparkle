import ProofConsumer.Produce

/-!
# Consume: a property of the returned IR module, derived from the generated theorem

This module is a different module from `Produce`; it only imports it.  It does not
re-prove `delay8` by `rfl`: the statement is about `delay8.ved_mod`, the module the
synthesiser returned, and the proof goes through the public extraction lemma
`SparkleProof.u1_output_at` (no `.2.2.2.2`).
-/

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IR.Semantics Tools.VedU1Contract
open SparkleProof

namespace ProofConsumer

/-- On every admissible input stream, the output of `delay8`'s module at time `t+1` is the
input at time `t`.  `InputsOk` = data inputs fit their width and the reset is held at 0. -/
theorem delay8_ir (ins : Nat → String → Nat)
    (hok : InputsOk delay8.ved_contract delay8.ved_mod ins) (K t : Nat) (ht : t + 1 < K) :
    ∃ envs, runModule (declWidth delay8.ved_mod) delay8.ved_mod.body
        (seedFwd delay8.ved_mod K ins) K (st0 delay8.ved_contract delay8.ved_mod)
        (fun _ _ => 0) = some envs ∧
      ∃ env, envs[t + 1]? = some env ∧ env "out" = ins t "_gen_x" := by
  have hwo : Sparkle.IR.Reorder.woCheck [] delay8.ved_mod.body = true := by decide
  have hmem : (⟨"out", .bitVector 8⟩ : Sparkle.IR.AST.Port) ∈ delay8.ved_contract.outputs :=
    List.Mem.head _
  obtain ⟨envs, hrun, env, he, hv⟩ :=
    u1_output_at delay8.ved_u1 hwo ins hok K (t + 1) ht _ hmem
  refine ⟨envs, hrun, env, he, ?_⟩
  have hb : ins t "_gen_x" < 2 ^ 8 := hok.1 t _ (List.Mem.head _)
  rw [hv]
  simp only [srcOf]
  simp [delay8.ved_contract, contractOf, applyIns, delay8, Signal.register, PTy.sig, PTy.obs,
    OTy.obs, List.zip]
  omega

/-- info: 'ProofConsumer.delay8_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_ir

/-- The consumer's own theorem is not vacuous: `OrderStmt` of the enabled register, read
through `u1_order`, is available to a downstream development. -/
theorem enReg8_order : OrderStmt enReg8.ved_mod := u1_order enReg8.ved_u1

/-- info: 'ProofConsumer.enReg8_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enReg8_order

end ProofConsumer
