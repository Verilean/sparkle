import Tools.VedU1Contract
import Tools.VedStrictAudit

/-!
# SparkleProof.Core — the public contract of the U1 proof entry

A thin public module: it re-exports (by import) the statement definitions that
`#ved_u1` proves (`Tools.VedU1Contract`: `U1Stmt`, `InputsOk`, `st0`, `srcOf`,
`OrderStmt`, `OutputsStmt`, the IR semantics they unfold to) and the strict axiom
audit (`Tools.VedStrictAudit`: `#ved_strict_audit`).  It contains NO entry command and
no synthesiser: importing it does not give you `#ved_u1`.  Use `SparkleProof.Single`
for that.

What it adds are the **extraction lemmas** below.  `U1Stmt` is a five-part conjunction;
a downstream development should not select the parts with `.2.2.2.2`, because the
shape of the conjunction is not a compatibility promise.  The lemmas are the supported
way to read a generated theorem `f.ved_u1 : U1Stmt f.ved_contract f.ved_mod f`.

See `docs/reference/PublicAPI.md` for what is public.
-/

namespace SparkleProof

open Tools.VedU1Contract Sparkle.IR.AST Sparkle.IR.Semantics

variable {c : Contract} {m : Module} {f : c.table.Ty}

/-- The declaration/contract correspondence (arity, coverage of every output projection,
distinct port names, positive widths). -/
theorem U1Stmt.corr (h : U1Stmt c m f) : CorrStmt c := h.1

/-- The returned module's ports and register shape match the contract. -/
theorem U1Stmt.shape (h : U1Stmt c m f) : ShapeStmt c m := h.2.1

/-- Declared widths of every port and wire agree with the module's types. -/
theorem U1Stmt.width (h : U1Stmt c m f) : WidthStmt c m := h.2.2.1

/-- Some arrangement of the body assigns every wire before reading it (and the body is a
well-formed netlist in the sense of `OrderStmt`); the output statement is not vacuous. -/
theorem U1Stmt.order (h : U1Stmt c m f) : OrderStmt m := h.2.2.2.1

/-- The order-free output statement: every well-ordered arrangement of the module's
statements produces the declaration's outputs. -/
theorem U1Stmt.outputs (h : U1Stmt c m f) : OutputsStmt c m f := h.2.2.2.2

/-- The module's statements in their own order, when that order is already well-ordered
(`woCheck [] m.body = true`, decidable): the output statement over `m.body` itself. -/
theorem U1Stmt.outputsOn_body (h : U1Stmt c m f)
    (hwo : Sparkle.IR.Reorder.woCheck [] m.body = true) : OutputsOn c m m.body f :=
  outputs_body h.outputs hwo

/-- **Output agreement.**  On every admissible input stream (`InputsOk`: data inputs fit
their widths, reset held at 0; the clock value is not constrained) and every horizon `K`,
the run of the module body from the initial state `st0` exists, and at every cycle `t < K`
every output port carries the value of the original declaration (`srcOf`). -/
theorem U1Stmt.output_agrees (h : U1Stmt c m f)
    (hwo : Sparkle.IR.Reorder.woCheck [] m.body = true)
    (ins : Nat → String → Nat) (hok : InputsOk c m ins) (K : Nat) :
    ∃ envs, runModule (declWidth m) m.body (seedFwd m K ins) K (st0 c m)
        (fun _ _ => 0) = some envs ∧
      ∀ t, t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
        env o.name = srcOf c f ins o.name t :=
  h.outputsOn_body hwo ins hok K

/-- The same, for one cycle `t < K` and one output port `o`. -/
theorem U1Stmt.output_at (h : U1Stmt c m f)
    (hwo : Sparkle.IR.Reorder.woCheck [] m.body = true)
    (ins : Nat → String → Nat) (hok : InputsOk c m ins) (K : Nat)
    (t : Nat) (ht : t < K) (o : Port) (ho : o ∈ c.outputs) :
    ∃ envs, runModule (declWidth m) m.body (seedFwd m K ins) K (st0 c m)
        (fun _ _ => 0) = some envs ∧
      ∃ env, envs[t]? = some env ∧ env o.name = srcOf c f ins o.name t := by
  obtain ⟨envs, hrun, hall⟩ := h.output_agrees hwo ins hok K
  exact ⟨envs, hrun, hall t ht o ho⟩

end SparkleProof
