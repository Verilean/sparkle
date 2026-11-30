import SparkleProof.Single

/-!
# Check: the public facade `SparkleProof.{Core,Single}` agrees with the old entry

1. `SparkleProof.Single` adds no declaration: the module's constant list is empty, and
   `SparkleProof.Core` adds only names under `SparkleProof.` (so the entry, the
   statement and the audit are the `Tools.*` ones, not copies).
2. The theorem `#ved_u1` returns through the new import has the statement type
   `U1Stmt delay8.ved_contract delay8.ved_mod delay8` and the standard axiom set, both
   pinned here with `#guard_msgs`.  The entry behind it is the same implementation as the
   old `import Tools.VedU1Entry` (point 1); `docs/research/examples/Delay8.lean` uses the
   old import but does not pin the axioms with `#guard_msgs`.
3. The extraction lemmas of `SparkleProof.Core` are proved from standard axioms only, and
   a downstream proof can use them instead of `.2.2.2.2`.
-/

open Lean Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IR.Semantics Tools.VedU1Contract
open SparkleProof

/-! ## 1. The facade adds no copies -/

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SparkleProof.Single | return false
  return env.header.moduleData[idx.toNat]!.constNames.isEmpty

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SparkleProof.Core | return false
  let ns := env.header.moduleData[idx.toNat]!.constNames
  return !ns.isEmpty && ns.all (fun n => (`SparkleProof).isPrefixOf n)

/-! ## 2. Same theorem type and axioms as the old entry (cf. Delay8.lean) -/

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

#ved_u1 delay8

/-- info: delay8.ved_u1 : U1Stmt delay8.ved_contract delay8.ved_mod delay8 -/
#guard_msgs in
#check delay8.ved_u1

/-- info: 'delay8.ved_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8.ved_u1

-- the statement is the old one, by `rfl`-checked identity of the expected type
example : Tools.VedU1Contract.U1Stmt delay8.ved_contract delay8.ved_mod delay8 := delay8.ved_u1

/-! ## 3. Extraction lemmas: standard axioms only -/

/-- info: 'SparkleProof.u1_corr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u1_corr
/-- info: 'SparkleProof.u1_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u1_shape
/-- info: 'SparkleProof.u1_width' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u1_width
/-- info: 'SparkleProof.u1_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u1_order
/-- info: 'SparkleProof.u1_outputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u1_outputs
/-- info: 'SparkleProof.u1_outputsOn_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms u1_outputsOn_body
/-- info: 'SparkleProof.u1_output_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms u1_output_agrees
/-- info: 'SparkleProof.u1_output_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms u1_output_at

/-- A downstream use: the output of `delay8`'s module at time `t+1` is the input at `t`,
with no `.2.2.2.2`. -/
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

/-- info: 'delay8_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_ir
