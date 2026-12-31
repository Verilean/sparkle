import Lean
import Sparkle.Compiler.Elab
import Tools.VedU1Contract
import Tools.VedU1Lemmas
import Tools.VedU1SmallReg
import Tools.VedU1RegChain
import Tools.VedU1Table
import Tools.VedU1TableGen
import Std.Data.HashMap
import Tools.VedU1Loop
import Tools.VedU1Iir
import Tools.VedU1LoopXor
import Tools.VedU1Wire
import Tools.VedU1WireShare
import Tools.VedU1MerkleWhnf
import Tools.VedU1Uns
import Tools.VedU1LemmasExt1
import Tools.VedU1ScriptSeqGen
import Tools.VedU1Heavy
import Tools.VedU1SextShared
import Tools.VedU1StructSeq
import Tools.VedStrictAudit
import Tools.VedInvocationDom

/-!
# U1 checked entry, minimal end-to-end slice (`#ved_u1 decl`)

Design: docs/VERIFY-ELAB-DEEP-U0U1-DESIGN-2026-11-08.md §10.  This file does
NOT import `Tools.DeepElab`, and nothing in `Sparkle/` is changed.

`vedU1Entry declName` (and the command `#ved_u1 declName`):

1. specialises leading implicit `DomainConfig` binders (written
   `{dom : DomainConfig}` or auto-bound) at `defaultDomain`
   (`specialiseDomain`; any other non-explicit binder is left and refused),
   reads the port table from the TYPE of that statement term
   (`readTableOfType`; `readTable` and `ved_table%` read an unspecialised
   constant as before) and REFUSES, before any synthesis, a declaration with
   more than one projection in one `Signal` (`Signal d (A × B)` is ONE packed port, so
   it stays refused at `multi-output`).  A result that is a `×`-tree of
   `Signal d _` is multi-output (`stmtOf`): the statement is the lambda
   `fun xs => bundle2 (decl xs).1 (decl xs).2` (nested by the tree), whose
   table has one projection per leaf, and the port names are derived from the
   tree by the synthesizer's rule (`portNamesOf`: `out_0`, `out_1`, nested
   `out_0_1`, …, left-first; Sparkle/Compiler/Elab.lean `splitReturnLeaves`).
   They must be EXACTLY the returned module's output names (else
   `multi-output`); widths are checked by `ShapeStmt`, every port's value by
   `OutputsStmt`.  Bodies with registers: `Signal.loop` bodies
   (`Tools/VedU1StructSeq.lean`), or ONE plain register with no loop whose
   output ports are each the register or an input directly (`bundledRegPort?`);
   other register bodies are refused at `multi-output`.  Structure results stay
   refused at `table`;
2. calls `synthesizeCombinational declName` exactly ONCE (the function
   `#synthesizeVerilog` calls; main has no inliner fuel guard) and keeps the
   returned `(m, design)`.  The guarantee is about that returned module, not
   the Verilog the command prints (`toVerilog (optimizeModule m)`);
3. registers `declName.ved_mod : Module := toExpr m` (and checks, by
   evaluating that closed term back and comparing with `m` by `DecidableEq`,
   that the term denotes the very value returned), the contract
   `declName.ved_contract := contractOf tbl <port names> clkRst declName.ved_mod`
   and the output list `declName.ved_outs`;
4. builds the expected type `U1Stmt declName.ved_contract declName.ved_mod
   stmt` as an `Expr`, where `stmt` (built by `stmtOf`) is the ORIGINAL
   constant `@declName`, or `@declName defaultDomain` when step 1 specialised
   it (then the theorem is about that specialisation, not about every domain
   of the polymorphic declaration; the OK line says "specialised at
   defaultDomain"), or, for a result that is a `×`-tree of signals, the
   bundled lambda `fun xs => bundle2 (D xs).1 (D xs).2` (nested by the tree)
   over that same `D` (`bundledStmt`: projections of the original
   declaration's value, nothing else).  `checkU1E` / `vedU1EntryOn` accept any
   `stmt`; the link to the declaration is a property of the path
   `stmtOf` → `vedU1EntryS`, not of the checker alone.  It elaborates a generated
   proof script against it (errors are never turned into `sorry`), adds the
   theorem `declName.ved_u1` to the kernel synchronously with exactly that
   type, re-reads its stored type and compares it with the expected `Expr`;
5. runs `Tools.VedStrictAudit.strictAudit` (standard 3 axioms, reachable
   closure, theorem, no mvars) on it;
6. returns / prints `m` ONLY if 3–5 succeed.  There is no fallback, no
   trace-only path and no skipped replay.

What a failure leaves and how it is reported (exactly what the code does):

* `checkU1` takes `saveState` when IT starts, i.e. AFTER `synthesizeCombinational`.
  On a failure inside `checkU1` (including heartbeat / max-recursion
  exceptions, caught with `tryCatchRuntimeEx`) it restores that TermElabM
  state: the constants it added (`ved_mod`, `ved_contract`, `ved_outs`,
  `ved_u1`, and any declaration a failed kernel step left) and its messages go back to the
  state at the checker's start.  It does NOT claim to roll back anything
  synthesis did: the environment before `synthesizeCombinational`, `IO.Ref`s /
  caches, or files are not restored.
* Reported as `VED U1 REFUSED <decl> [<stage>]: …`: every exception that
  `vedU1Entry` catches, i.e. the stages `table`, `multi-output` (both before
  synthesis), `synthesis` (`synthesizeCombinational`),
  and inside `checkU1` the stages `table`, `multi-output` (of the statement's
  constant), `artifact`, `type`, `proof`, `kernel`,
  `audit`, plus `checker` for any other exception raised inside `checkU1`
  (e.g. an `addDecl` of a registered name failing).  A runtime limit
  (heartbeats, recursion depth) while elaborating the proof is refused at
  `proof`, and one in the synchronous kernel `addDecl` at `kernel`.
  NOT in that form: interrupt exceptions (never caught by the elaborator),
  and heartbeat / max-recursion exceptions raised by `readTable`,
  or `synthesizeCombinational` before `checkU1` starts (the plain
  `try … catch` there does not catch runtime exceptions; they propagate as
  their own errors).

A register-free body that is a `kLut!` constant table (`tblDataOf?`: statements are constants,
aliases, `eq` against the one input and `mux`es, wire `p` named `Tools.VedU1TableGen.Wt t p`) does
NOT go through the flat `simp` below, which does not scale past about 32 entries (a 256-entry
table is a 1022-statement body).  The checker registers `decl.ved_tbl` (the `TblData` read from
the module) and the script uses the general lemmas of Tools/VedU1TableGen.lean: the kernel checks
the body equals the position-indexed body of that data and a small Bool over the data; evaluation
(`step_table`), `OrderOk` (`orderOk_table`) and the wire names' distinctness (`nodup_table`) are
proved once, by induction, with no scan over names; the declaration's own mux chain is compared
with `lutBV` of the table by `rfl`.  Any other body keeps the script below unchanged.

The proof script is UNTRUSTED (the kernel checks it).  This slice's script
covers register-free modules built from not/and/or/xor/add/sub/mux/slice,
two-field concatenation, `==`, constants and `kLut!` mux chains (lemmas in
Tools/VedU1Lemmas.lean; a body with `==` is closed by a kernel `decide` over the
input domain only when the data inputs total at most 16 bits; above that, inputs of
at most 6 bits are enumerated value by value and wider inputs stay symbolic, closed
by `simp` + `omega`), and modules with
exactly one register whose current value is the output (a delay), and modules with two or
more registers that are the state of `Signal.loop`s (`circuit do`, nested `circuit do` included):
`loopScriptFor` proves by induction on the cycle that register `n` of the module is the `toNat`
of the loop-state component it implements (`Tools/VedU1Loop.lean`; Tests/Ved/U1MultiLoopCheck.lean);
it is not complete for every circuit these operators can build; any other body makes the script fail,
and the entry then refuses (stage `proof`), it never accepts.  The general
proof generator is open (§10).

`checkU1` is the checker below the entry; it takes the module, the constant
used in the statement and the proof separately ONLY so that the controls in
`Tests/Ved/U1EntryCheck.lean` can inject a substituted declaration, a mutated
module, another declaration's proof, or a `native_decide` proof.  The entry
itself always passes the synthesized `m`, the declaration itself and the
generated script.
-/

namespace Tools.VedU1Entry

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU1Contract

/-! ## `ToExpr` for the IR (the closed term of the returned module) -/

deriving instance Lean.ToExpr for Sparkle.IR.Type.DimExpr
deriving instance Lean.ToExpr for Sparkle.IR.Type.HWType
deriving instance Lean.ToExpr for Sparkle.IR.Type.ResetKind
deriving instance Lean.ToExpr for Sparkle.IR.AST.Parameter
deriving instance Lean.ToExpr for Sparkle.IR.AST.Port
deriving instance Lean.ToExpr for Sparkle.IR.AST.Operator
deriving instance Lean.ToExpr for Sparkle.IR.AST.Expr
deriving instance Lean.ToExpr for Sparkle.IR.AST.Stmt
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.Vendor
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.RamStyle
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.RomStyle
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.FsmEncoding
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.AttrValue
deriving instance Lean.ToExpr for Sparkle.IR.SynthAttr.SynthAttr
deriving instance Lean.ToExpr for Sparkle.IR.AST.Module

/-! ## Lemmas the generated proofs use -/

/-- Concatenation arithmetic: a low field that fits its width. -/
theorem or_mod (a b w n : Nat) (hn : 2 ^ w = n) : a <<< w ||| b % n = a * n + b % n := by
  subst hn
  rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.shiftLeft_eq]

/-- A one-bit port read back from its stream value. -/
theorem toNat_bne (x : Nat) (h : x < 2) : x = (x != 0).toNat := by
  rcases Nat.lt_or_ge x 1 with h0 | h1
  · have : x = 0 := by omega
    subst this; rfl
  · have : x = 1 := by omega
    subst this; rfl

/-- `OutputsOn c m b f` from a one-cycle step invariant `R` (stream time `s`,
register state `st`): `R` holds initially, and from any state satisfying it one
cycle of the arrangement `b` succeeds, every listed output equals the
declaration's value at `s`, and `R` holds at `s+1`.  `outs` is the contract's
output list (`hO`). -/
theorem outputs_of_step (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty) (outs : List Port)
    (hO : c.outputs = outs)
    (R : (Nat → String → Nat) → Nat → (String → Nat) → Prop)
    (h0 : ∀ ins, InputsOk c m ins → R ins 0 (st0 c m))
    (hstep : ∀ ins, InputsOk c m ins → ∀ s st (mems : MEnv), R ins s st →
      ∃ envF nexts mems', stepModule (declWidth m) b (seedIn m ins s st) mems =
          some (envF, nexts, mems') ∧
        (∀ o ∈ outs, envF o.name = srcOf c f ins o.name s) ∧ R ins (s + 1) (applyNexts st nexts)) :
    OutputsOn c m b f := by
  subst hO
  intro ins hok K
  have key : ∀ k s (st : String → Nat) (mems : MEnv), s + k = K → R ins s st →
      ∃ envs, runModule (declWidth m) b (seedFwd m K ins) k st mems = some envs ∧
        ∀ i, i < k → ∀ o ∈ c.outputs, ∃ env, envs[i]? = some env ∧
          env o.name = srcOf c f ins o.name (s + i) := by
    intro k
    induction k with
    | zero => intro s st mems _ _; exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro s st mems hK hR
      have hseed : seedFwd m K ins k st = seedIn m ins s st := by
        have h := seedFwd_time m K ins (t := s) (by omega) st
        have hk : K - 1 - s = k := by omega
        rw [hk] at h; exact h
      obtain ⟨envF, nexts, mems', hst, hout, hR'⟩ := hstep ins hok s st mems hR
      obtain ⟨rest, hrun, hrest⟩ := ih (s + 1) (applyNexts st nexts) mems' (by omega) hR'
      refine ⟨envF :: rest, ?_, ?_⟩
      · rw [runModule_first, hseed, hst]
        show (runModule (declWidth m) b (seedFwd m K ins) k (applyNexts st nexts) mems').bind _ = _
        rw [hrun]; rfl
      · intro i hi o ho
        cases i with
        | zero => exact ⟨envF, rfl, by simpa using hout o ho⟩
        | succ i =>
          obtain ⟨env, he, hv⟩ := hrest i (by omega) o ho
          exact ⟨env, by simpa using he, by rw [hv]; congr 1; omega⟩
  obtain ⟨envs, hrun, hall⟩ := key K 0 (st0 c m) (fun _ _ => 0) (by omega) (h0 ins hok)
  exact ⟨envs, hrun, fun t ht o ho => by simpa using hall t ht o ho⟩

/-- Refutation from one concrete run: a well-ordered arrangement `b` of the
body, an input stream in range, a run of length `K` that `b` actually
produces, and a cycle `t < K` where an output port differs from the
declaration.  Used by the controls (all its
premises are closed computations, checked by `decide`/`rfl`). -/
theorem not_outputs_of_witness (c : Contract) (m : Module) (f : c.table.Ty)
    (b : List Stmt) (hb : Sparkle.IR.Reorder.isPermOf b m.body = true)
    (hwo : Sparkle.IR.Reorder.woCheck [] b = true)
    (ins : Nat → String → Nat) (hok : InputsOk c m ins) (K t : Nat) (ht : t < K)
    (o : Port) (ho : o ∈ c.outputs) (envs : List Env)
    (hrun : runModule (declWidth m) b (seedFwd m K ins) K (st0 c m) (fun _ _ => 0) = some envs)
    (env : Env) (he : envs[t]? = some env) (hne : env o.name ≠ srcOf c f ins o.name t) :
    ¬ OutputsStmt c m f := by
  intro h
  obtain ⟨envs', hrun', hall⟩ := h b (Sparkle.IR.Reorder.isPermOf_sound hb)
    (Sparkle.IR.Reorder.woCheck_sound _ _ hwo) ins hok K
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨env', he', hv⟩ := hall t ht o ho
  rw [he] at he'
  cases he'
  exact hne hv

theorem not_u1_of_not_outputs {c : Contract} {m : Module} {f : c.table.Ty}
    (h : ¬ OutputsStmt c m f) : ¬ U1Stmt c m f := fun hu => h hu.2.2.2.2

/-- The fixed `simp` set of the generated step proofs (`scriptFor`'s register paths): the
module-evaluation unfolding and the operator lemmas.  The per-declaration constants (module,
body, outputs, contract, the declaration) and the helper definitions are the `ex` list.  Only
the script uses it; the kernel checks the result. -/
syntax (name := vedCoreSimp) "ved_core_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ved_core_simp [$ex,*] $[$loc]?) =>
    `(tactic| simp [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr,
        Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalExpr.go,
        widthOf, seedIn, applyNexts, declWidth, srcOf, contractOf, applyIns, 
        Signal.register, OTy.obs, PTy.obs, PTy.sig, mask, or_mod _ _ _ _ rfl,
        Nat.shiftRight_eq_div_pow, Tools.VedU1Lemmas.evalOp_not_lit, 
        Tools.VedU1Lemmas.compl_val,
        Tools.VedU1Lemmas.evalOp_and_lit, Tools.VedU1Lemmas.evalOp_or_lit,
        Tools.VedU1Lemmas.evalOp_xor_lit, Tools.VedU1Lemmas.and_val,
        Tools.VedU1Lemmas.or_val, Tools.VedU1Lemmas.xor_val,
        Tools.VedU1Lemmas.evalOp_add_lit, Tools.VedU1Lemmas.add_val, BitVec.toNat_add,
        Tools.VedU1Lemmas.evalOp_sub_lit, Tools.VedU1Lemmas.sub_val, BitVec.toNat_sub,
        Tools.VedU1Lemmas.evalOp_mux_lit, Tools.VedU1Lemmas.mux_val,
        Tools.VedU1Lemmas.evalOp_eq_lit, Tools.VedU1Lemmas.evalOp_mul_lit, Tools.VedU1Lemmas.evalOp_shl_lit, Tools.VedU1Lemmas.evalOp_shr_lit, Tools.VedU1Lemmas.evalOp_lt_u_lit, Tools.VedU1Lemmas.evalOp_le_u_lit, Tools.VedU1Lemmas.evalOp_gt_u_lit, Tools.VedU1Lemmas.evalOp_ge_u_lit, Tools.VedU1Lemmas.evalOp_lt_s_lit, Tools.VedU1Lemmas.evalOp_le_s_lit, Tools.VedU1Lemmas.mul_val, Tools.VedU1Lemmas.add_val_sc, Tools.VedU1Lemmas.add_val_cs, Tools.VedU1Lemmas.sub_val_sc, Tools.VedU1Lemmas.sub_val_cs, Tools.VedU1Lemmas.mul_val_sc, Tools.VedU1Lemmas.mul_val_cs, Tools.VedU1Lemmas.and_val_sc, Tools.VedU1Lemmas.and_val_cs, Tools.VedU1Lemmas.or_val_sc, Tools.VedU1Lemmas.or_val_cs, Tools.VedU1Lemmas.xor_val_sc, Tools.VedU1Lemmas.xor_val_cs, Tools.VedU1Lemmas.shl_val_sc, Tools.VedU1Lemmas.shl_val_cs, Tools.VedU1Lemmas.shr_val_sc, Tools.VedU1Lemmas.shr_val_cs, Tools.VedU1Lemmas.append_def_sc, Tools.VedU1Lemmas.append_def_cs, Tools.VedU1Lemmas.evalOp_asr_lit, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.mask_emod, Tools.VedU1Lemmas.slt_eq, Tools.VedU1Lemmas.sle_eq, Tools.VedU1Lemmas.ult_eq, Tools.VedU1Lemmas.decide_lt_eq, Tools.VedU1Lemmas.decide_le_eq, Signal.slt, Signal.sle, Signal.ult, Signal.ule, Signal.ashr, Signal.lt, Signal.le, Tools.VedU1Lemmas.bool_and_val, Tools.VedU1Lemmas.bool_or_val, Tools.VedU1Lemmas.bool_xor_val, Tools.VedU1Lemmas.bool_compl_val, Tools.VedU1Lemmas.evalOp_not_raw, Tools.VedU1Lemmas.evalOp_and_raw, Tools.VedU1Lemmas.evalOp_or_raw, Tools.VedU1Lemmas.evalOp_xor_raw, Tools.VedU1Lemmas.evalOp_sub_raw, Tools.VedU1SmallReg.neg_val, Tools.VedU1SmallReg.fst_val, Tools.VedU1SmallReg.snd_val, Tools.VedU1SmallReg.evalOp_neg_raw, Tools.VedU1Lemmas.shl_val, Tools.VedU1Lemmas.shr_val, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', Tools.VedU1Lemmas.pure_val, Tools.VedU1Lemmas.append_def, Tools.VedU1Lemmas.toNat_append', Sparkle.Core.Signal.Signal.map,
        Seq.seq, Signal.beq, Signal.seq, Signal.ap, Sparkle.Core.Signal.bundle2, BitVec.toNat_append,
        BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor, Nat.mod_eq_of_lt, Functor.map, Signal.map, BitVec.toNat_not, BitVec.toNat_ofNat,
        List.lookup, Option.getD_some, Option.getD_none, -Nat.reduceAdd, $ex,*] $[$loc]?)

/-- `ved_core_simp` for the `Signal.loop` script (`loopScriptFor`), with `Signal.mux` unfolded as well.
With the rewrite rule `mux_val` alone (a `rfl` lemma on `(Signal.mux c a b).val s`) the step that reads the
loop of the declaration (`ved_core_simp ... at hvsrc`) ran into the recursion limit on a loop whose body
holds `<$>`/`<*>` and `Signal.mux` terms (`Tests.IP.Crypto.Fp2MulHWTest.synth_fp2MulC0`: the same set
without `mux_val`, and the set with the definition of `Signal.mux` unfolded, both finish).  `Signal.mux` is
unfolded when simp visits the node, before the `.val` around it, so `mux_val` is not needed here.

`-implicitDefEqProofs`: the definitional steps (the unfolding of the declaration, `srcOf`, `OTy.obs`, ...) are
recorded as proof terms.  Left implicit they leave the kernel ONE comparison of the whole goal with its normal form
(a 110 000-node term for the 384-bit `synth_fp2MulC0`), which it does by unfolding in an order that runs out of
memory (14 GiB); with the steps recorded it compares the small terms of each step. -/
syntax (name := vedLoopSimp) "ved_loop_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ved_loop_simp [$ex,*] $[$loc]?) =>
    `(tactic| simp -implicitDefEqProofs (maxSteps := 4000000) [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr,
        Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalExpr.go,
        widthOf, seedIn, applyNexts, declWidth, srcOf, contractOf, applyIns, 
        Signal.register, OTy.obs, PTy.obs, PTy.sig, mask, or_mod _ _ _ _ rfl,
        Nat.shiftRight_eq_div_pow, Tools.VedU1Lemmas.evalOp_not_lit, 
        Tools.VedU1Lemmas.compl_val,
        Tools.VedU1Lemmas.evalOp_and_lit, Tools.VedU1Lemmas.evalOp_or_lit,
        Tools.VedU1Lemmas.evalOp_xor_lit, Tools.VedU1Lemmas.and_val,
        Tools.VedU1Lemmas.or_val, Tools.VedU1Lemmas.xor_val,
        Tools.VedU1Lemmas.evalOp_add_lit, Tools.VedU1Lemmas.add_val, BitVec.toNat_add,
        Tools.VedU1Lemmas.evalOp_sub_lit, Tools.VedU1Lemmas.sub_val, BitVec.toNat_sub,
        Tools.VedU1Lemmas.evalOp_mux_lit, Signal.mux,
        Tools.VedU1Lemmas.evalOp_eq_lit, Tools.VedU1Lemmas.evalOp_mul_lit, Tools.VedU1Lemmas.evalOp_shl_lit, Tools.VedU1Lemmas.evalOp_shr_lit, Tools.VedU1Lemmas.evalOp_lt_u_lit, Tools.VedU1Lemmas.evalOp_le_u_lit, Tools.VedU1Lemmas.evalOp_gt_u_lit, Tools.VedU1Lemmas.evalOp_ge_u_lit, Tools.VedU1Lemmas.evalOp_lt_s_lit, Tools.VedU1Lemmas.evalOp_le_s_lit, Tools.VedU1Lemmas.mul_val, Tools.VedU1Lemmas.add_val_sc, Tools.VedU1Lemmas.add_val_cs, Tools.VedU1Lemmas.sub_val_sc, Tools.VedU1Lemmas.sub_val_cs, Tools.VedU1Lemmas.mul_val_sc, Tools.VedU1Lemmas.mul_val_cs, Tools.VedU1Lemmas.and_val_sc, Tools.VedU1Lemmas.and_val_cs, Tools.VedU1Lemmas.or_val_sc, Tools.VedU1Lemmas.or_val_cs, Tools.VedU1Lemmas.xor_val_sc, Tools.VedU1Lemmas.xor_val_cs, Tools.VedU1Lemmas.shl_val_sc, Tools.VedU1Lemmas.shl_val_cs, Tools.VedU1Lemmas.shr_val_sc, Tools.VedU1Lemmas.shr_val_cs, Tools.VedU1Lemmas.append_def_sc, Tools.VedU1Lemmas.append_def_cs, Tools.VedU1Lemmas.evalOp_asr_lit, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.mask_emod, Tools.VedU1Lemmas.slt_eq, Tools.VedU1Lemmas.sle_eq, Tools.VedU1Lemmas.ult_eq, Tools.VedU1Lemmas.decide_lt_eq, Tools.VedU1Lemmas.decide_le_eq, Signal.slt, Signal.sle, Signal.ult, Signal.ule, Signal.ashr, Signal.lt, Signal.le, Tools.VedU1Lemmas.bool_and_val, Tools.VedU1Lemmas.bool_or_val, Tools.VedU1Lemmas.bool_xor_val, Tools.VedU1Lemmas.bool_compl_val, Tools.VedU1Lemmas.evalOp_not_raw, Tools.VedU1Lemmas.evalOp_and_raw, Tools.VedU1Lemmas.evalOp_or_raw, Tools.VedU1Lemmas.evalOp_xor_raw, Tools.VedU1Lemmas.evalOp_sub_raw, Tools.VedU1SmallReg.neg_val, Tools.VedU1SmallReg.fst_val, Tools.VedU1SmallReg.snd_val, Tools.VedU1SmallReg.evalOp_neg_raw, Tools.VedU1Lemmas.shl_val, Tools.VedU1Lemmas.shr_val, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', Tools.VedU1Lemmas.pure_val, Tools.VedU1Lemmas.append_def, Tools.VedU1Lemmas.toNat_append', Sparkle.Core.Signal.Signal.map,
        Seq.seq, Signal.beq, Signal.seq, Signal.ap, Sparkle.Core.Signal.bundle2, BitVec.toNat_append,
        BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor, Nat.mod_eq_of_lt, Functor.map, Signal.map, BitVec.toNat_not, BitVec.toNat_ofNat,
        List.lookup, Option.getD_some, Option.getD_none, -Nat.reduceAdd, $ex,*] $[$loc]?)

/-- The `simp` of the wide path's closing tactic (`BitVec` / operator lemmas); `ex` are extra
simp lemmas. -/
syntax (name := vedWideSimp) "ved_wide_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ved_wide_simp [$ex,*] $[$loc]?) =>
    `(tactic| simp [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Tools.VedU1Lemmas.bit1_eq, Tools.VedU1Lemmas.toNat_append', BitVec.toNat_neg, BitVec.toInt_eq_toNat_cond, Sparkle.IR.Semantics.toSigned, Tools.VedU1Lemmas.or_hi_8, Tools.VedU1Lemmas.or_hi_16, Tools.VedU1Lemmas.or_hi_24, Tools.VedU1Lemmas.or_hi_32, Tools.VedU1Lemmas.or_hi_40, Tools.VedU1Lemmas.or_hi_48, Tools.VedU1Lemmas.or_hi_64, Tools.VedU1Lemmas.and_mod_r, Tools.VedU1Lemmas.and_mod_l, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.toInt_ofNat_toSigned, Tools.VedU1Lemmas.beq_ofNat, Tools.VedU1Lemmas.toNat_decide_ite, Tools.VedU1Lemmas.toNat_not_decide_ite, Tools.VedU1Lemmas.toNat_ite_true, Tools.VedU1Lemmas.ofNat_eq_iff, Tools.VedU1Lemmas.ule_decide, Tools.VedU1Lemmas.ult_decide, Tools.VedU1Lemmas.xor_one_one, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, apply_ite BitVec.toNat, -Nat.reduceAdd, $ex,*] $[$loc]?)

/-- `ved_wide_simp` for the `Signal.loop` script, with the definitional rewrite steps recorded as proof terms
(`implicitDefEqProofs := false`): the kernel checks each step where it happens instead of one comparison of the
whole goal with its normal form (`Tests.IP.Crypto.Fp2MulHWTest.synth_fp2MulC0`). -/
syntax (name := vedLoopWideSimp) "ved_loopw_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ved_loopw_simp [$ex,*] $[$loc]?) =>
    `(tactic| simp -implicitDefEqProofs (maxSteps := 4000000) [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Tools.VedU1Lemmas.bit1_eq, Tools.VedU1Lemmas.toNat_append', BitVec.toNat_neg, BitVec.toInt_eq_toNat_cond, Sparkle.IR.Semantics.toSigned, Tools.VedU1Lemmas.or_hi_8, Tools.VedU1Lemmas.or_hi_16, Tools.VedU1Lemmas.or_hi_24, Tools.VedU1Lemmas.or_hi_32, Tools.VedU1Lemmas.or_hi_40, Tools.VedU1Lemmas.or_hi_48, Tools.VedU1Lemmas.or_hi_64, Tools.VedU1Lemmas.and_mod_r, Tools.VedU1Lemmas.and_mod_l, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.toInt_ofNat_toSigned, Tools.VedU1Lemmas.beq_ofNat, Tools.VedU1Lemmas.toNat_decide_ite, Tools.VedU1Lemmas.toNat_not_decide_ite, Tools.VedU1Lemmas.toNat_ite_true, Tools.VedU1Lemmas.ofNat_eq_iff, Tools.VedU1Lemmas.ule_decide, Tools.VedU1Lemmas.ult_decide, Tools.VedU1Lemmas.xor_one_one, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, apply_ite BitVec.toNat, -Nat.reduceAdd, $ex,*] $[$loc]?)

/- `ved_budget n t`: `t` with a local heartbeat budget of `n` thousand, never above what is left of the ambient
budget (with an unlimited ambient budget, `maxHeartbeats = 0`, the local one alone); running out makes `t` fail
like any other tactic failure, so a `first | … | t` alternative falls through.  The 4th alternative of
the closers below repeats `ved_bits_facts` on goals where it already ran once (the 3rd alternative), and on a deep
`|||` chain (`synth_scale`, R281) each run is minutes of `omegaProof?` probes. -/
open Lean Elab Tactic in
elab "ved_budget " n:num t:tactic : tactic => do
  let hb ← IO.getNumHeartbeats
  let loc := n.getNat * 1000
  let r ← withTheReader Core.Context (fun c =>
      let left := c.maxHeartbeats - (hb - c.initHeartbeats)
      { c with maxHeartbeats := if c.maxHeartbeats == 0 then loc else max 1 (min left loc), initHeartbeats := hb }) do
    tryCatchRuntimeEx (do evalTactic t; pure true) fun e =>
      if e.isRuntime then pure false else throw e
  unless r do throwError "ved_budget: local heartbeat budget exhausted"

/-- The closing tactic of the wide path (`scriptFor`): `ved_wide_simp`, then `omega`, else a
case split on the remaining `if`s and `omega`.  `ex` are extra simp lemmas (the range facts of
the wide inputs). -/
syntax (name := vedWideClose) "ved_wide_close " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ved_wide_close [$ex,*]) =>
    `(tactic| ((try ved_wide_simp [$ex,*]) <;> (first | omega | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> omega) | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> (try ved_or_lit) <;> (try ved_bits_facts) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt]) <;> (try ved_or_lit) <;> omega) | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> (try ved_or_lit) <;> (try (ved_budget 60000 ved_bits_facts)) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt, Tools.VedU1SmallReg.concat_div]) <;> (try (ved_budget 60000 ved_bits_facts)) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt, Tools.VedU1SmallReg.concat_div]) <;> (try ved_or_lit) <;> omega))))

/-- `ved_wide_close` for the loop path: after the case split, the `|||` with a numeral that the
split exposed (`x >>> 1 ||| 128`) is rewritten by `ved_or_lit` before `omega`. -/
syntax (name := vedLoopClose) "ved_loop_close " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ved_loop_close [$ex,*]) =>
    `(tactic| ((try ved_loopw_simp [$ex,*]) <;> (first | (ved_budget 8000 ved_sext_shared) | (ved_budget 40000 ved_sext_split) | omega | ((repeat' (split <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.add_zero, Nat.sub_zero, eq_self, ↓reduceIte, Nat.reduceEqDiff, not_true_eq_false, ite_true, ite_false, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, not_false_eq_true, *]))) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false, Nat.zero_and, Nat.and_zero, Nat.one_and_eq_mod_two, Nat.and_one_is_mod, Nat.zero_xor, Nat.xor_zero, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, not_false_eq_true, true_iff, iff_true, false_iff, iff_false, Nat.reduceSub, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Int.bmod_def, Int.natCast_zero, Int.add_zero, Int.sub_zero] at *) <;> (try ved_or_lit) <;> (try ved_bit_simp) <;> (try (repeat' split)) <;> (try simp only [Nat.or_zero, Nat.zero_or]) <;> (try ved_bits_facts) <;> omega) | (ved_iir_guard <;> (repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceDiv] at *) <;> ved_iir_norm <;> (repeat' split) <;> omega))))

/-! ## The entry -/

open Lean Meta Elab Term

/-- The refusal every failing path throws. -/
def refuse {α} (decl : Name) (stage : String) (msg : MessageData) : MetaM α :=
  throwError m!"VED U1 REFUSED {decl} [{stage}]: {msg}"

/-- Registers of a body (output, clock, reset name). -/
def regPorts (m : Sparkle.IR.AST.Module) : List (String × String × String) :=
  (regsOf m.body).map fun r => (r.1, r.2.1, r.2.2.1)

/-- `(clock, reset)` as the module's registers use them (`none` without
registers).  `ShapeCore` then requires every register to use exactly these and
`m.inputs` to end with them; this only chooses the names to check. -/
def clkRstOf (m : Sparkle.IR.AST.Module) : Option (String × String) :=
  match regPorts m with
  | [] => none
  | (_, k, r) :: _ => some (k, r)

/-- `toExpr m` evaluated back to a `Module`. -/
unsafe def evalModuleImpl (e : Lean.Expr) : MetaM Sparkle.IR.AST.Module :=
  Meta.evalExpr Sparkle.IR.AST.Module (Lean.mkConst ``Sparkle.IR.AST.Module) e

@[implemented_by evalModuleImpl]
opaque evalModule (e : Lean.Expr) : MetaM Sparkle.IR.AST.Module

/-- Add a non-computable definition (no compilation: the kernel and the
proofs only need its value). -/
def addDefn (n : Name) (ty val : Lean.Expr) : MetaM Unit := do
  addDecl (.defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe []))
  enableRealizationsForConst n

open Lean Elab Tactic Meta in
/-- Closes an equation `a = b` by `Eq.refl a` WITHOUT checking `a ≡ b` in the elaborator: the kernel
checks the definitional equality when the theorem is added (a false equation is a `[kernel]`
refusal).  For the table equations whose two sides the elaborator would unfold through hundreds of
statements (the kernel does it much cheaper). -/
elab "ved_kernel_rfl" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    let some (α, a, _) := t.eq? | throwError "ved_kernel_rfl: not an equation"
    let u ← getLevel α
    g.assign (mkApp2 (Lean.mkConst ``Eq.refl [u]) α a)
    replaceMainGoal []

/-- Names of the constants the checker registers for one check. -/
structure Names where
  mod : Name
  contract : Name
  outs : Name
  /-- the checked well-ordered arrangement of the body (proof data only) -/
  body : Name
  thm : Name

def Names.ofBase (base : Name) : Names :=
  { mod := base ++ `ved_mod, contract := base ++ `ved_contract, outs := base ++ `ved_outs,
    body := base ++ `ved_body, thm := base ++ `ved_u1 }

/-- Definitions the declaration's body mentions that `simp` must unfold to reach the
operators: those of its own module (private helpers, `abbrev` constants) and
`Sparkle.IP` sub-modules. -/
def helperConsts (decl : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let modOf (n : Name) := env.getModuleIdxFor? n
  -- transitive: a helper's own helpers (`lqrController` uses `clampSymC`, `mulQSig`, ...)
  let mut out : Array Name := #[]
  let mut todo : Array Name := #[decl]
  let mut seen : NameSet := NameSet.empty.insert decl
  while !todo.isEmpty do
    let cur := todo.back!
    todo := todo.pop
    let some (.defnInfo di) := env.find? cur | continue
    for c in di.value.getUsedConstants do
      if seen.contains c then continue
      let some (.defnInfo _) := env.find? c | continue
      let circuitMod := match modOf c with
        | some i => [`Sparkle.Core.CircuitMonad, `Sparkle.Core.CircuitDo].contains env.header.moduleNames[i.toNat]!
        | none => false
      if modOf c == modOf decl || (`Sparkle.IP).isPrefixOf ((privateToUserName? c).getD c) || circuitMod then
        seen := seen.insert c
        out := out.push c
        todo := todo.push c
  return out

open Tools.VedU1TableGen in
deriving instance Lean.ToExpr for Form
open Tools.VedU1TableGen in
deriving instance Lean.ToExpr for TblData

open Tools.VedU1TableGen in
/-- The constant-table data read from a module whose body is a `kLut!` mux chain (any sharing of
equal constants): position `p` defines `Wt t p`, the statements are constants, aliases, `eq` against
the single input and `mux`es, and `TblData.ok` (the same Bool the kernel re-evaluates) accepts.
Only picks the script variant; the kernel re-checks everything. -/
def tblDataOf? (m : Sparkle.IR.AST.Module) (inp : String) : Option Tools.VedU1TableGen.TblData := do
  let b := m.body
  guard (b.length % 4 == 2 && b.length ≥ 6)
  let t := (b.length - 2) / 4
  let iw ← match m.inputs with | [⟨_, .bitVector n⟩] => some n | _ => none
  let w ← match m.outputs with | [⟨_, .bitVector n⟩] => some n | _ => none
  let mut pos : Std.HashMap String Nat := {}
  let mut i := 0
  for s in b do
    match s with
    | .assign l _ => guard (l == Wt t i); pos := pos.insert l i
    | _ => failure
    i := i + 1
  let mut fl : Array Form := #[]
  for s in b do
    let .assign _ e := s | failure
    let f ← match e with
      | .const v w' => if v < 0 then none else some (Form.const v.toNat w')
      | .ref n => (pos.get? n).map Form.alias
      | .op .eq [.ref a, .ref c] => if a == inp then (pos.get? c).map Form.eqIn else none
      | .op .mux [.ref c, .ref x, .ref y] => do
        let c' ← pos.get? c; let x' ← pos.get? x; let y' ← pos.get? y
        some (Form.mux c' x' y')
      | _ => none
    fl := fl.push f
  let Fl := fl.toList
  let chunks : List (List Form) := (List.range ((fl.size + 31) / 32)).map fun c => (Fl.drop (32 * c)).take 32
  let bpL := (List.range t).map fun k => match Fl.getD (3 * k + 1) (.const 0 0) with | .eqIn j => j | _ => 0
  let rtL := (List.range t).map fun k => match Fl.getD (3 * t + (t - k)) (.const 0 0) with | .mux _ r _ => r | _ => 0
  let rl := match Fl.getD (3 * t + 1) (.const 0 0) with | .mux _ _ f => f | _ => 0
  let D0 : TblData := { Fl := chunks, t, bpL, rtL, rl, tbl := [], last := 0, iw, w, inp }
  let tbl := (List.range t).map fun k => ((kv D0.Fn (rtL.getD k 0 + 1) (rtL.getD k 0))).getD 0
  let last := (kv D0.Fn (rl + 1) rl).getD 0
  let D : TblData := { D0 with tbl, last }
  guard (D.ok = true)
  pure D

/-- The generated (untrusted) proof script for `U1Stmt C M F`.  `reg?` is
the single register of the delay shape (name, width), `none` for a
register-free module. -/
def scriptFor (nm : Names) (F : Name) (nDom : Nat) (reg? : Option (String × Nat))
    (inNames : List String := []) (eqs : Bool := false) (fStx? : Option Term := none) (helpers : Array Name := #[]) (inWidths : List Nat := [])
    (tbl? : Option Name := none) (heavy : Nat := 0) (regPort : String := "out") :
    TermElabM Syntax := do
  -- the declaration's own helper definitions (private `byte16`, `abbrev` constants,
  -- sub-modules), unfolded by `simp`; untrusted, the kernel checks the result.  The
  -- last entry erases `Nat.reduceAdd`, which would turn the `m + n` result width of a
  -- concatenation into a literal and defeat the append lemmas (and keeps the list non-empty).
  let hsA : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    helpers.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):term)
  let hlp : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase, ``Lean.Parser.Tactic.simpLemma] "," :=
    Syntax.TSepArray.ofElems ((hsA.map fun x => (⟨x.raw⟩ : TSyntax _)).push
      ⟨(← `(Lean.Parser.Tactic.simpErase| -Nat.reduceAdd)).raw⟩)
  let C := mkCIdent nm.contract
  let M := mkCIdent nm.mod
  let O := mkCIdent nm.outs
  -- `f` is the statement's term (`@F defaultDomain …` when specialised),
  -- `fI` the constant itself for the simp sets
  let fI := mkCIdent F
  let mut f : Term := fI
  if nDom > 0 then
    f ← `(@$fI)
    for _ in [0:nDom] do f ← `($f Sparkle.Core.Domain.defaultDomain)
  -- multi-output: the statement term is the bundled lambda itself
  if let some fs := fStx? then f := fs
  let B := mkCIdent nm.body
  -- the input domain closes what the rewriting leaves (`==` against constants,
  -- a table's mux chain) when the data inputs total at most 16 bits (`wide` below
  -- is false): every data input generalised, the goal reverted to
  -- `∀ x₀, x₀ < 2^w₀ → … → G` and decided by the kernel
  let insI := mkIdent `ins
  let sI := mkIdent `s
  let hinI := mkIdent `hin
  let xs := (List.range inNames.length).map fun i => mkIdent (Name.mkSimple s!"x{i}")
  let hs := (List.range inNames.length).map fun i => mkIdent (Name.mkSimple s!"hx{i}")
  let mut dom : Array (TSyntax `tactic) := #[]
  if inNames.length == 1 then
    dom := dom.push (← `(tactic| generalize $insI $sI $(Syntax.mkStrLit inNames[0]!) = $(xs[0]!) at $hinI:ident ⊢))
    dom := dom.push (← `(tactic| revert $hinI:ident))
    dom := dom.push (← `(tactic| revert $(xs[0]!)))
  else if inNames.length > 1 then
    let k := inNames.length
    for i in [0:k] do
      let mut t : Term := hinI
      for _ in [0:i] do t ← `($t.2)
      if i + 1 < k then t ← `($t.1)
      dom := dom.push (← `(tactic| have $(hs[i]!):ident := $t))
    for (n, (x, h)) in inNames.zip (xs.zip hs) do
      dom := dom.push (← `(tactic| generalize $insI $sI $(Syntax.mkStrLit n) = $x at $h:ident ⊢))
    for (x, h) in (xs.zip hs).reverse do
      dom := dom.push (← `(tactic| revert $h:ident))
      dom := dom.push (← `(tactic| revert $x:ident))
  -- one input of at least 13 bits: the domain is checked in chunks of 2^12 (Tools/VedInvocationDom.lean)
  -- (decided after `wide`: a wide input never builds the 2^(w-12) chunk nodes)
  let wide := inWidths.length == inNames.length && inWidths.foldl (· + ·) 0 > 16
  let chunked := !wide && inWidths.length == 1 && inNames.length == 1 &&
    13 ≤ inWidths.head! && inWidths.head! ≤ 16
  let domClose ← if chunked then
      let K := Syntax.mkNumLit (toString (2 ^ (inWidths.head! - 12)))
      let mut t : Term ← `(Tools.VedInvocationDom.allLt_zero _)
      for _ in [0:2 ^ (inWidths.head! - 12)] do
        t ← `(Tools.VedInvocationDom.allLt_succ _ _ $t ?_)
      `(tactic| open Tools.VedInvocationDom in
        (apply Tools.VedInvocationDom.chunks 4096 $K; refine $t; all_goals decide +kernel))
    else
      -- a large body (a restoring divider over two 8-bit inputs) exceeds the default instance-search
      -- SIZE of `decide`'s `Decidable` instance; only the size is raised (the instance-search heartbeat
      -- limit stays the caller's: docs/research/examples/tutorial/Ex9_CryptoRefusals.lean); the kernel
      -- still checks the result in full
      `(tactic| open Tools.VedInvocationDom in
        (set_option synthInstance.maxSize 100000 in decide +kernel))
  let domSmall ← `(tactic| all_goals
    $dom*
    $domClose:tactic)
  -- a domain too large to enumerate (`2^(Σ widths) > 2^16`): only the narrow
  -- inputs (the `==` selectors, ≤ 6 bits) are case-split, wide data stays symbolic
  -- and the leftover `BitVec` field extraction is closed by `omega`
  let domAll : Array (TSyntax `tactic) ←
    if !wide then pure #[domSmall] else do
      let mut gen : Array (TSyntax `tactic) := #[]
      let k := inNames.length
      for i in [0:k] do
        let mut t : Term := hinI
        for _ in [0:i] do t ← `($t.2)
        if i + 1 < k then t ← `($t.1)
        gen := gen.push (← `(tactic| all_goals have $(hs[i]!):ident := $t))
      for (n, (x, h)) in inNames.zip (xs.zip hs) do
        gen := gen.push (← `(tactic| all_goals generalize $insI $sI $(Syntax.mkStrLit n) = $x at $h:ident ⊢))
      -- `x < 2^w` becomes `x = 0 ∨ … ∨ x = 2^w - 1`, then one goal per value
      let hc := mkIdent `hcase
      let rflI := mkIdent `rfl
      let mut narrow : Array (TSyntax `tactic) := #[]
      for (w, x, h) in inWidths.zip (xs.zip hs) do
        if w ≤ 6 then
          let mut dj : Term ← `($x = $(Syntax.mkNumLit (toString (2 ^ w - 1))))
          for v in (List.range (2 ^ w - 1)).reverse do
            dj ← `($x = $(Syntax.mkNumLit (toString v)) ∨ $dj)
          narrow := narrow.push (← `(tactic| all_goals (have $hc:ident : $dj := (by omega); clear $h:ident)))
          narrow := narrow.push (← `(tactic| all_goals (repeat' first | (rcases $hc:ident with $rflI:ident | $hc:ident) | subst $hc:ident)))
      -- the wide values are in range: `x % 2^w` folds back to `x`
      let mut modLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
      for (w, h) in inWidths.zip hs do
        if w > 6 then
          modLs := modLs.push (← `(Lean.Parser.Tactic.simpLemma| Nat.mod_eq_of_lt $h:ident))
          modLs := modLs.push (← `(Lean.Parser.Tactic.simpLemma| $h:ident))
      let modL : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase, ``Lean.Parser.Tactic.simpLemma] "," :=
        Syntax.TSepArray.ofElems (modLs.map fun x => (⟨x.raw⟩ : TSyntax _))
      -- `ved_sext_shared` first (`Tools/VedU1SextShared.lean`): an operation feeding a `signExtend`, the
      -- shared value decided over its own width; it fails fast on a goal without a `signExtend`; then
      -- `ved_sext_split` (several sign extensions: one case per sign bit), under a budget
      let flat : Array (TSyntax `tactic) := narrow ++ (#[← `(tactic| all_goals ((try simp [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Tools.VedU1Lemmas.bit1_eq, Tools.VedU1Lemmas.toNat_append', BitVec.toNat_neg, BitVec.toInt_eq_toNat_cond, Sparkle.IR.Semantics.toSigned, Tools.VedU1Lemmas.or_hi_8, Tools.VedU1Lemmas.or_hi_16, Tools.VedU1Lemmas.or_hi_24, Tools.VedU1Lemmas.or_hi_32, Tools.VedU1Lemmas.or_hi_40, Tools.VedU1Lemmas.or_hi_48, Tools.VedU1Lemmas.or_hi_64, Tools.VedU1Lemmas.and_mod_r, Tools.VedU1Lemmas.and_mod_l, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.toInt_ofNat_toSigned, Tools.VedU1Lemmas.beq_ofNat, Tools.VedU1Lemmas.toNat_decide_ite, Tools.VedU1Lemmas.toNat_not_decide_ite, Tools.VedU1Lemmas.toNat_ite_true, Tools.VedU1Lemmas.ofNat_eq_iff, Tools.VedU1Lemmas.ule_decide, Tools.VedU1Lemmas.ult_decide, Tools.VedU1Lemmas.xor_one_one, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, apply_ite BitVec.toNat, -Nat.reduceAdd, $modL,*]) <;> (first | (ved_budget 8000 ved_sext_shared) | (ved_budget 40000 ved_sext_split) | omega | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> omega) | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> (try ved_or_lit) <;> (try ved_bits_facts) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt]) <;> (try ved_or_lit) <;> omega) | ((repeat' split) <;> (try simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor, Nat.reduceOr, Nat.reduceAnd, Nat.reduceDiv, Tools.VedU1Lemmas.xor_one_one, not_true_eq_false] at *) <;> (try ved_or_lit) <;> (try (ved_budget 60000 ved_bits_facts)) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt, Tools.VedU1SmallReg.concat_div]) <;> (try (ved_budget 60000 ved_bits_facts)) <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt, Tools.VedU1SmallReg.concat_div]) <;> (try ved_or_lit) <;> omega))))] : Array (TSyntax `tactic))
      -- `heavy` (`Tools.VedU1Heavy`): 1 = the same script with a capped first try of the signed-arithmetic
      -- closing in place of `flat` (any failure of the try, a heartbeat cap or too many cases included, runs
      -- `flat` from the same state); 2 = the heavy closing alone, under the same cap (controls)
      if heavy != 0 then
        let s2 ← `(Lean.Parser.Tactic.tacticSeq| $(narrow.push (← `(tactic| skip)))*)
        let sH ← `(Lean.Parser.Tactic.tacticSeq| all_goals ved_heavy_norm; all_goals (try ved_gen_atoms); all_goals ved_heavy_finish ($s2))
        if heavy == 2 then pure (gen ++ #[← `(tactic| ved_heavy_try ($sH))])
        else
          let sF ← `(Lean.Parser.Tactic.tacticSeq| $flat*)
          pure (gen ++ #[← `(tactic| first | (ved_heavy_try ($sH)) | ($sF))])
      else pure (gen ++ flat)
  -- a body with `==` goes straight to the input domain (the range tactics
  -- below only fail on it, after costly case splits)
  let tail : Array (TSyntax `tactic) ←
    if eqs then pure domAll else pure (#[
      -- one goal per output (several outputs)
      ← `(tactic| all_goals
        first
        | omega
        -- a `Bool` port
        | exact toNat_bne _ (by omega)
        -- a `mux`: both arms in range
        | (split <;> simp <;> omega)
        -- a `concat`: fields in range
        | (rw [BitVec.toNat_append]; simp [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt $hinI.1, Nat.mod_eq_of_lt $hinI.2])
        | skip)] ++ domAll)
  match reg? with
  | none =>
    -- a constant table (`kLut!` mux chain): NOT unfolded by `simp`.  The kernel checks that the body
    -- is `tblBody` of the table; `step_tblBody` evaluates it once (induction over the table), and
    -- the declaration's chain is compared with `lutBV` of the same table by `rfl`
    if let some dn := tbl? then
      if inNames.length == 1 then
        let insI := mkIdent `ins
        let sI := mkIdent `s
        let Dc := mkCIdent dn
        return ← `(by
          have hD : ($Dc).ok = true := by decide +kernel
          have hbody : ($M).body = ($Dc).body := by ved_kernel_rfl
          have hB : $B = ($M).body := rfl
          have hin : ($M).inputs.map (·.name) = [($Dc).inp] := by decide +kernel
          have hout : ∀ p ∈ ($M).outputs, p.name = "out" := by decide +kernel
          have hord : OrderOk $M $B = true := by
            rw [hB, hbody]
            exact Tools.VedU1TableGen.orderOk_table $Dc hD $M hbody hin hout
          have hw : ($M).wires.map (·.name) = ($Dc).inp :: (List.range (4 * ($Dc).t + 1)).map (Tools.VedU1TableGen.Wt ($Dc).t) := by
            ved_kernel_rfl
          have hnd : (($M).wires.map (·.name)).Nodup := by
            rw [hw]; exact Tools.VedU1TableGen.nodup_table $Dc hD
          have hregs : ∀ r ∈ regsOf ($M).body, ∃ p ∈ ($M).wires, p.name = r.1 ∧ scalar p.ty = true := by
            intro r hr
            rw [hbody, Tools.VedU1TableGen.TblData.body, Tools.VedU1TableGen.regsOf_bodyN] at hr
            exact absurd hr (List.not_mem_nil)
          refine ⟨by decide +kernel, by decide +kernel, ⟨hnd, by decide +kernel, by decide +kernel, hregs⟩, ⟨$B, hord⟩, ?_⟩
          apply outputs_of_order $B hord
          apply outputs_of_step $C $M $B $f $O (by decide +kernel) (fun _ _ _ => True)
          · intro _ _; trivial
          · intro $insI hok $sI st mems _
            have hdi : ($C).dataInputs = [⟨($Dc).inp, .bitVector ($Dc).iw⟩] := by decide +kernel
            have hin1 : $insI $sI ($Dc).inp < 2 ^ declWidth $M ($Dc).inp :=
              hok.1 $sI ⟨($Dc).inp, .bitVector ($Dc).iw⟩ (by rw [hdi]; exact List.mem_singleton_self _)
            have hdw : declWidth $M ($Dc).inp = ($Dc).iw := by decide +kernel
            rw [hdw] at hin1
            rw [hB, hbody]
            obtain ⟨envF, hstep, hout'⟩ := Tools.VedU1TableGen.step_table $Dc hD (declWidth $M) mems
              (seedIn $M $insI $sI st)
            refine ⟨envF, [], mems, hstep, ?_, trivial⟩
            intro o ho
            simp only [$O:ident, List.mem_singleton] at ho
            subst ho
            rw [hout']
            have hseed : seedIn $M $insI $sI st ($Dc).inp = $insI $sI ($Dc).inp := by simp [seedIn, hin]
            rw [hseed]
            simp [srcOf, $C:ident, contractOf, applyIns, OTy.obs, PTy.obs, PTy.sig]
            have hsig : ($f ⟨fun t => BitVec.ofNat ($Dc).iw ($insI t ($Dc).inp)⟩).val $sI =
                Tools.VedU1Table.lutBV ($Dc).iw ($Dc).w (BitVec.ofNat ($Dc).iw ($insI $sI ($Dc).inp)) 0 ($Dc).tbl ($Dc).last := rfl
            have hlen : ($Dc).tbl.length = ($Dc).t := (Tools.VedU1TableGen.TblData.ok_sound $Dc hD).2.2.1
            have hti : ($Dc).t ≤ 2 ^ ($Dc).iw := (Tools.VedU1TableGen.TblData.ok_sound $Dc hD).2.2.2.1
            exact (Tools.VedU1Table.lutBV_toNat ($Dc).iw ($Dc).w ($insI $sI ($Dc).inp) hin1 _ 0 _
              (by rw [hlen]; omega)).symm.trans (congrArg BitVec.toNat hsig.symm))
    `(by
        have hord : OrderOk $M $B = true := by decide +kernel
        refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨$B, hord⟩, ?_⟩
        apply outputs_of_order $B hord
        apply outputs_of_step $C $M $B $f $O (by decide +kernel) (fun _ _ _ => True)
        · intro _ _; trivial
        · intro $insI hok $sI st mems _
          have $hinI := hok.1 $sI
          simp [$C:ident, contractOf, Contract.dataInputs, $M:ident, declWidth] at $hinI:ident
          simp [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr,
            Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalExpr.go,
            widthOf, seedIn, applyNexts, $O:ident, $M:ident, $B:ident, declWidth, srcOf, $C:ident, contractOf, applyIns, $fI:ident,
            Signal.register, OTy.obs, PTy.obs, PTy.sig, mask, or_mod _ _ _ _ rfl,
            Nat.shiftRight_eq_div_pow, Tools.VedU1Lemmas.evalOp_not_lit, $hinI:ident,
            Tools.VedU1Lemmas.compl_val,
            Tools.VedU1Lemmas.evalOp_and_lit, Tools.VedU1Lemmas.evalOp_or_lit,
            Tools.VedU1Lemmas.evalOp_xor_lit, Tools.VedU1Lemmas.and_val,
            Tools.VedU1Lemmas.or_val, Tools.VedU1Lemmas.xor_val,
            Tools.VedU1Lemmas.evalOp_add_lit, Tools.VedU1Lemmas.add_val, BitVec.toNat_add,
            Tools.VedU1Lemmas.evalOp_sub_lit, Tools.VedU1Lemmas.sub_val, BitVec.toNat_sub,
            Tools.VedU1Lemmas.evalOp_mux_lit, Tools.VedU1Lemmas.mux_val,
            Tools.VedU1Lemmas.evalOp_eq_lit, Tools.VedU1Lemmas.evalOp_mul_lit, Tools.VedU1Lemmas.evalOp_shl_lit, Tools.VedU1Lemmas.evalOp_shr_lit, Tools.VedU1Lemmas.evalOp_lt_u_lit, Tools.VedU1Lemmas.evalOp_le_u_lit, Tools.VedU1Lemmas.evalOp_gt_u_lit, Tools.VedU1Lemmas.evalOp_ge_u_lit, Tools.VedU1Lemmas.evalOp_lt_s_lit, Tools.VedU1Lemmas.evalOp_le_s_lit, Tools.VedU1Lemmas.mul_val, Tools.VedU1Lemmas.add_val_sc, Tools.VedU1Lemmas.add_val_cs, Tools.VedU1Lemmas.sub_val_sc, Tools.VedU1Lemmas.sub_val_cs, Tools.VedU1Lemmas.mul_val_sc, Tools.VedU1Lemmas.mul_val_cs, Tools.VedU1Lemmas.and_val_sc, Tools.VedU1Lemmas.and_val_cs, Tools.VedU1Lemmas.or_val_sc, Tools.VedU1Lemmas.or_val_cs, Tools.VedU1Lemmas.xor_val_sc, Tools.VedU1Lemmas.xor_val_cs, Tools.VedU1Lemmas.shl_val_sc, Tools.VedU1Lemmas.shl_val_cs, Tools.VedU1Lemmas.shr_val_sc, Tools.VedU1Lemmas.shr_val_cs, Tools.VedU1Lemmas.append_def_sc, Tools.VedU1Lemmas.append_def_cs, Tools.VedU1Lemmas.evalOp_asr_lit, Tools.VedU1Lemmas.toNat_sshiftRight', Tools.VedU1Lemmas.mask_emod, Tools.VedU1Lemmas.slt_eq, Tools.VedU1Lemmas.sle_eq, Tools.VedU1Lemmas.ult_eq, Tools.VedU1Lemmas.decide_lt_eq, Tools.VedU1Lemmas.decide_le_eq, Signal.slt, Signal.sle, Signal.ult, Signal.ule, Signal.ashr, Signal.lt, Signal.le, Tools.VedU1Lemmas.bool_and_val, Tools.VedU1Lemmas.bool_or_val, Tools.VedU1Lemmas.bool_xor_val, Tools.VedU1Lemmas.bool_compl_val, Tools.VedU1Lemmas.evalOp_not_raw, Tools.VedU1Lemmas.evalOp_and_raw, Tools.VedU1Lemmas.evalOp_or_raw, Tools.VedU1Lemmas.evalOp_xor_raw, Tools.VedU1Lemmas.evalOp_sub_raw, Tools.VedU1SmallReg.neg_val, Tools.VedU1SmallReg.fst_val, Tools.VedU1SmallReg.snd_val, Tools.VedU1SmallReg.evalOp_neg_raw, Tools.VedU1Lemmas.shl_val, Tools.VedU1Lemmas.shr_val, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', Tools.VedU1Lemmas.pure_val, Tools.VedU1Lemmas.append_def, Tools.VedU1Lemmas.toNat_append', Sparkle.Core.Signal.Signal.map,
            Seq.seq, Signal.beq, Signal.seq, Signal.ap, Sparkle.Core.Signal.bundle2, BitVec.toNat_append,
            BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor, Nat.mod_eq_of_lt, Functor.map, Signal.map, BitVec.toNat_not, BitVec.toNat_ofNat,
            List.lookup, Option.getD_some, Option.getD_none, $hlp,*]
          -- several outputs: one goal per output
          try (repeat' apply And.intro)
          $tail*
          skip)
  | some (r, w) =>
    let rS := Syntax.mkStrLit r
    let wS := Syntax.mkNumLit (toString w)
    -- the bundled-statement route (`regPort != "out"`) unfolds the product signal; a constant's script is unchanged
    let bundleLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
      if regPort == "out" then pure #[] else
      #[``Sparkle.Core.Signal.bundle2, ``Seq.seq, ``Signal.seq, ``Signal.ap, ``Functor.map, ``Signal.map,
        ``Sparkle.Core.Signal.Signal.map, ``List.lookup, ``Option.getD_some, ``Option.getD_none].mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    -- the second alternative's extra `ved_core_simp` lemmas: the module, the declaration and its helpers
    -- (without the `-Nat.reduceAdd` of `hlp`, which `ved_core_simp` erases itself), the bundle lemmas
    let coreEx : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
      #[← `(Lean.Parser.Tactic.simpLemma| $O:ident), ← `(Lean.Parser.Tactic.simpLemma| $M:ident),
        ← `(Lean.Parser.Tactic.simpLemma| $B:ident), ← `(Lean.Parser.Tactic.simpLemma| $C:ident),
        ← `(Lean.Parser.Tactic.simpLemma| $fI:ident), ← `(Lean.Parser.Tactic.simpLemma| hrst),
        ← `(Lean.Parser.Tactic.simpLemma| $hinI:ident), ← `(Lean.Parser.Tactic.simpLemma| Tools.VedU1SmallReg.regEn_succ)]
        ++ hsA ++ bundleLemmas
    `(by
        have hord : OrderOk $M $B = true := by decide +kernel
        refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨$B, hord⟩, ?_⟩
        apply outputs_of_order $B hord
        apply outputs_of_step $C $M $B $f $O (by decide +kernel)
          (fun ins s st => st $rS = srcOf $C $f ins $(Syntax.mkStrLit regPort) s)
        · intro ins hok
          simp [st0, $C:ident, contractOf, regsOf, $M:ident, srcOf, applyIns, $fI:ident,
            Signal.register, OTy.obs, PTy.obs, PTy.sig, encodeInit, mask, declWidth, Tools.VedU1SmallReg.regEn_zero, $bundleLemmas,*]
        · intro $insI hok $sI st mems hR
          have $hinI := hok.1 $sI
          have hrst := hok.2 $sI
          simp [$C:ident, contractOf, Contract.dataInputs, $M:ident, declWidth] at $hinI:ident hrst
          -- the delay of an input (`Signal.register i x`): the original script.  A register fed by
          -- combinational logic (`Signal.register i (a + b)`, GitHub #269) leaves the operator
          -- (`evalOp`) and the specification's `Signal.map`/`BitVec` terms unreduced there; the
          -- second alternative evaluates them with the register-free path's lemmas
          -- (`ved_core_simp`) and closes the next-state equation with the register-free path's
          -- closing tactics (`tail`).
          first
          | (
              simp [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr,
                Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalExpr.go,
                widthOf, seedIn, applyNexts, $O:ident, $M:ident, $B:ident, declWidth, srcOf, $C:ident, contractOf, applyIns, $fI:ident,
                Signal.register, OTy.obs, PTy.obs, PTy.sig, mask, hrst, or_mod _ _ _ _ rfl,
                Tools.VedU1SmallReg.regEn_succ, Tools.VedU1Lemmas.evalOp_mux_lit, Nat.shiftRight_eq_div_pow, $bundleLemmas,*] at hR ⊢
              have hlt : st $rS < 2 ^ $wS := by rw [hR]; exact BitVec.isLt _
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              try rw [← hR]
              simp
              try omega
              -- an enabled register: both arms of the `if`
              all_goals (try (split <;> (try simp [BitVec.toNat_ofNat]) <;> omega))
              done)
          | (
              ved_core_simp [$coreEx,*] at hR ⊢
              -- a `Bool` register holds `Bool.toNat`
              have hlt : st $rS < 2 ^ $wS := by rw [hR]; first | exact BitVec.isLt _ | exact Bool.toNat_lt _
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              try rw [← hR]
              try simp
              try (repeat' apply And.intro)
              $tail*))

/-- The generated (untrusted) proof script for a module whose registers come from ONE
`Signal.loop` over their tuple (`circuit do`): the invariant "register `n` of the module is the
`toNat` of the loop-state component it implements, at the same cycle" (`ved_loop_R`, matching the
components to `regs` by width, in order), proved by induction on the cycle
(`Tools.VedU1Loop.loop_val_unfold`: the state at `s+1` from the state at `s`; initially from
cycle 0).  The loop state is generalised to variables (`ved_loop_gen`; `Bool` components split)
and the module's step is compared with the loop's step by the wide path's closing tactics.
`regs` is the module's registers `(name, width)`. -/
def loopScriptFor (nm : Names) (F : Name) (nDom : Nat) (regs : List (String × Nat))
    (helpers : Array Name) (dbg : Nat := 0) (supp : List (List String) := []) : TermElabM Syntax := do
  let hsA0 : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    helpers.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):term)
  -- a `Circuit` (do-notation register DSL) body: its `>>=` / `pure` are `Bind.bind` / `Pure.pure` of the
  -- `Circuit` monad, and `Circuit.bind` / `Circuit.next` are defined by a `fun w => ..` (their equation
  -- lemmas have the pending-writes argument), so simp unfolds the monad only through the two projections
  let hsA : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    if helpers.contains `Sparkle.Core.Circuit.instMonad then
      pure (hsA0 ++ #[← `(Lean.Parser.Tactic.simpLemma| Bind.bind), ← `(Lean.Parser.Tactic.simpLemma| Pure.pure)])
    else pure hsA0
  let C := mkCIdent nm.contract
  let M := mkCIdent nm.mod
  let O := mkCIdent nm.outs
  let B := mkCIdent nm.body
  let fI := mkCIdent F
  let mut f : Term := fI
  if nDom > 0 then
    f ← `(@$fI)
    for _ in [0:nDom] do f ← `($f Sparkle.Core.Domain.defaultDomain)
  let k := regs.length
  let hs := (List.range k).toArray.map fun i => mkIdent (Name.mkSimple s!"hreg{i}")
  let rNames := (regs.map fun r => Syntax.mkStrLit r.1).toArray
  let rWidths := (regs.map fun r => Syntax.mkNumLit (toString r.2)).toArray
  let insI := mkIdent `ins
  let sI := mkIdent `s
  let hinI := mkIdent `hin
  let hrstI := mkIdent `hrst
  let hR := mkIdent `hR
  let vI := mkIdent `vsrc
  let hv := mkIdent `hvsrc
  let hsAll : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    hs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
  let ex1 : Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma "," :=
    Syntax.TSepArray.ofElems (hsA ++ hsAll)
  let ex2 : Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma "," :=
    Syntax.TSepArray.ofElems (hsA ++ hsAll.push (← `(Lean.Parser.Tactic.simpLemma| $hrstI:ident)))
  let exHelp : Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma "," :=
    Syntax.TSepArray.ofElems hsA
  let pats ← (hs.toList).mapM fun h => `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  let hPat : TSyntax `rcasesPat ← match pats with
    | [] => `(rcasesPat| _)
    | _ => `(rcasesPat| ⟨$[$(pats.toArray)],*⟩)
  -- `dbg = k` (controls / debugging only): print the goals after stage `k` and stop there
  let mut tacs : Array (TSyntax `tactic) := #[]
  tacs := tacs.push (← `(tactic| intro $insI hok $sI st mems $hR))
  tacs := tacs.push (← `(tactic| have $hinI := hok.1 $sI))
  tacs := tacs.push (← `(tactic| have $hrstI := hok.2 $sI))
  tacs := tacs.push (← `(tactic| simp [$C:ident, contractOf, Contract.dataInputs, $M:ident, declWidth] at $hinI:ident $hrstI:ident))
  -- the loop of the declaration, in the simp normal form of the goal
  tacs := tacs.push (← `(tactic| obtain ⟨$vI, $hv⟩ : ∃ v, v = srcOf $C $f $insI "out" $sI := ⟨_, rfl⟩))
  tacs := tacs.push (← `(tactic| ved_loop_simp [$O:ident, $M:ident, $B:ident, declWidth, srcOf, $C:ident, contractOf, applyIns, $fI:ident, $exHelp,*] at $hv:ident))
  let rSupps := (supp.map fun l => Syntax.mkStrLit (",".intercalate l)).toArray
  if supp.length == regs.length then
    tacs := tacs.push (← `(tactic| ved_loop_R2 $insI [$rNames,*] $rWidths,* ; $rSupps,*))
  else
    tacs := tacs.push (← `(tactic| ved_loop_R $insI [$rNames,*] $rWidths,*))
  tacs := tacs.push (← `(tactic| clear $hv))
  -- ONE register: the invariant is the equation itself (no conjunction to take apart)
  if hs.size == 1 then
    tacs := tacs ++ #[← `(tactic| have $(hs[0]!):ident := $hR), ← `(tactic| clear $hR)]
  else
    tacs := tacs.push (← `(tactic| obtain $hPat := $hR))
  let closing ← if dbg == 99 then `(tactic| all_goals (first | ved_loop_close [BitVec.toNat_eq, Nat.and_one_is_mod, Tools.VedU1Loop.ved_mul_lit_nat, Tools.VedU1LemmasExt1.beq_eq_bne, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Int.bmod_def, Int.natCast_zero, Int.add_zero, Int.sub_zero, Tools.VedU1LoopXor.xor_mod_256, Tools.VedU1LoopXor.xor_mod_65536, Tools.VedU1LoopXor.xor_lt_256, Tools.VedU1LoopXor.xor_lt_65536, Tools.VedU1LoopXor.bv8_lt, Tools.VedU1LoopXor.bv16_lt] | ved_bmod_close | (trace_state; fail "ved_loop_close failed here")))
    else `(tactic| all_goals (first | ved_loop_close [BitVec.toNat_eq, Nat.and_one_is_mod, Tools.VedU1Loop.ved_mul_lit_nat, Tools.VedU1LemmasExt1.beq_eq_bne, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Int.bmod_def, Int.natCast_zero, Int.add_zero, Int.sub_zero, Tools.VedU1LoopXor.xor_mod_256, Tools.VedU1LoopXor.xor_mod_65536, Tools.VedU1LoopXor.xor_lt_256, Tools.VedU1LoopXor.xor_lt_65536, Tools.VedU1LoopXor.bv8_lt, Tools.VedU1LoopXor.bv16_lt] | ved_bmod_close))
  let stages : Array (Array (TSyntax `tactic)) := #[
    #[← `(tactic| ved_loop_unfold_share ($sI + 1)),
      ← `(tactic| ved_loop_simp [$O:ident, $M:ident, $B:ident, declWidth, srcOf, $C:ident, contractOf, applyIns, $fI:ident, $ex1,*]),
      ← `(tactic| ved_loop_gen_share $sI)],
    #[← `(tactic| all_goals refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩),
      ← `(tactic| all_goals ved_loop_simp [$O:ident, $M:ident, $B:ident, declWidth, srcOf, $C:ident, contractOf, applyIns, $fI:ident, $ex2,*]),
      ← `(tactic| all_goals try (repeat' apply And.intro))],
    #[← `(tactic| all_goals (try ved_loopw_simp [BitVec.toNat_eq, Nat.and_one_is_mod, Tools.VedU1Loop.ved_mul_lit_bv]))],
    #[← `(tactic| all_goals ved_bit_simp_pk)],
    #[← `(tactic| all_goals (try ved_or_lit))],
    #[← `(tactic| ved_pack_wire_all)],
    #[← `(tactic| all_goals (try ved_bits_facts)), ← `(tactic| all_goals (try ved_mul_facts)),
      ← `(tactic| all_goals (try ved_pack_simp)),
      ← `(tactic| all_goals (try simp only [Nat.mod_mul_mod, Nat.mul_mod_mod])),
      ← `(tactic| all_goals (try simp only [Tools.VedU1Loop.ved_mul_lit_nat])),
      ← `(tactic| all_goals (try simp only [Tools.VedU1Loop.ved_mul_lit_nat] at *))],
    #[closing]]
  let stop ← `(tactic| (trace_state; fail "stopped at debug stage"))
  if dbg == 1 then tacs := tacs.push stop
  else
    for k in [0:stages.size] do
      if (dbg == 0 || dbg > k + 1) && !(dbg == 98 && (k == 5 || k == 6)) then tacs := tacs ++ stages[k]!
      if dbg == k + 2 && dbg < 99 then tacs := tacs.push stop
  let h0tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| intro $insI hok),
    ← `(tactic| ved_loop_unfold_share 0),
    ← `(tactic| simp [st0, $C:ident, contractOf, regsOf, $M:ident, encodeInit, mask, declWidth]),
    ← `(tactic| all_goals decide +kernel)]
  `(by
      have hord : OrderOk $M $B = true := by decide +kernel
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨$B, hord⟩, ?_⟩
      apply outputs_of_order $B hord
      refine outputs_of_step $C $M $B $f $O (by decide +kernel) ?R ?h0 ?hstep
      case hstep =>
        $tacs*
      case h0 =>
        $h0tacs*)

open Sparkle.IR.Reorder in
/-- A well-ordered arrangement of a body (untrusted proof data: `OrderOk`
checks it in the kernel).  Stable: repeatedly take the FIRST remaining
statement none of whose reads another remaining statement writes.  When no
such statement is left (a combinational cycle) the rest is appended in its
own order, and `OrderOk` then fails. -/
def orderBody (body : List Sparkle.IR.AST.Stmt) : List Sparkle.IR.AST.Stmt := Id.run do
  let mut rest := body
  let mut out : Array Sparkle.IR.AST.Stmt := #[]
  for _ in [0:body.length] do
    let ready := fun (s : Sparkle.IR.AST.Stmt) =>
      (stmtReads s).all (fun n => !(writesOf (rest.erase s)).contains n)
    match rest.find? ready with
    | some s => out := out.push s; rest := rest.erase s
    | none => break
  return out.toList ++ rest

/-- The shape the slice's script handles (else `proof` would fail anyway;
this only picks the script variant). -/
def regShape (m : Sparkle.IR.AST.Module) : Option (String × Nat) :=
  match regsOf m.body with
  | [(r, _, _, _)] => some (r, declWidth m r)
  | _ => none

/-- A module with exactly ONE register (the `regShape` delay) and an output port assigned the register's
wire itself (`out_k = r`), every other output assigned an input directly: that port's name.  The bundled-statement route without a loop invariant uses it:
`st r = srcOf C f ins <port> s`. -/
def bundledRegPort? (m : Sparkle.IR.AST.Module) : Option String :=
  match regsOf m.body with
  | [(r, _, _, _)] =>
    -- every output port is assigned directly the register's wire or an input: the scope of the proved shapes
    let bare := m.outputs.all fun p => m.body.any fun s => match s with
      | .assign o (.ref x) => o == p.name && (x == r || m.inputs.any (·.name == x))
      | _ => false
    if !bare then none else
    m.body.findSome? fun s => match s with
      | .assign o (.ref x) => if x == r && m.outputs.any (·.name == o) then some o else none
      | _ => none
  | _ => none

/-- The synthesizer's output port names for the leaves of a result tree
(`splitReturnLeaves`, Sparkle/Compiler/Elab.lean): a leaf is named by its
prefix, `out` at the root; the two sides of a product get the suffixes `_0`
and `_1`.  Left-first, the order of `OTy.flat` and of `m.outputs`. -/
def portNamesOf : String → OTy → List String
  | pre, .leaf _ => [pre]
  | pre, .pair a b => portNamesOf (pre ++ "_0") a ++ portNamesOf (pre ++ "_1") b

open Lean Meta in
/-- Bundle a value of type `Signal d A × (Signal d B × …)` into one `Signal d
(A × …)` by `Signal.bundle2`, following the product tree of the TYPE `ty`
(a `Signal _ _` is a leaf).  The statement is then about the stream of
every projection, each observed at its own port. -/
partial def bundleProd (ty e : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR (← instantiateMVars ty)
  match ty.getAppFnArgs with
  | (``Prod, #[a, b]) =>
    let l ← bundleProd a (← mkAppM ``Prod.fst #[e])
    let r ← bundleProd b (← mkAppM ``Prod.snd #[e])
    mkAppM ``Sparkle.Core.Signal.bundle2 #[l, r]
  | (``Sparkle.Core.Signal.Signal, _) => pure e
  | _ => throwError "{ty} is not a product of signals"

open Lean Meta in
/-- `fun xs => bundleProd (stmt xs)` for the statement `stmt` whose result
type is a product of signals (a `Prod` at the top). -/
def bundledStmt (stmt : Lean.Expr) : MetaM Lean.Expr := do
  forallTelescopeReducing (← inferType stmt) fun xs res => do
    unless (← whnfR res).isAppOf ``Prod do throwError "the result is not a product of signals"
    mkLambdaFVars xs (← bundleProd res (mkAppN stmt xs))

/-- Does an expression use `Operator.eq`? (only picks the script variant) -/
partial def exprHasEq : Sparkle.IR.AST.Expr → Bool
  | .op .eq _ => true
  | .op _ args | .concat args => args.any exprHasEq
  | .slice e _ _ | .sliceDim e _ _ => exprHasEq e
  | .index a i => exprHasEq a || exprHasEq i
  | _ => false

def bodyHasEq (body : List Sparkle.IR.AST.Stmt) : Bool :=
  body.any fun | .assign _ e => exprHasEq e | _ => false

/-- Does an expression use a signed comparison or an arithmetic shift? (only picks the script variant) -/
partial def exprHasSigned : Sparkle.IR.AST.Expr → Bool
  | .op o args => [Sparkle.IR.AST.Operator.lt_s, .le_s, .gt_s, .ge_s, .asr].contains o || args.any exprHasSigned
  | .concat args => args.any exprHasSigned
  | .slice e _ _ | .sliceDim e _ _ => exprHasSigned e
  | .index a i => exprHasSigned a || exprHasSigned i
  | _ => false

def bodyHasSigned (body : List Sparkle.IR.AST.Stmt) : Bool :=
  body.any fun | .assign _ e => exprHasSigned e | _ => false

/-- Resource budget for ELABORATING the generated script only (a finite bound,
not a check: the kernel still checks the result in full).  A table of `n`
entries is an `n`-deep `mux` chain; `simp` over it recurses once per level (the
default `maxRecDepth` 512 is exceeded from about 30 levels) and costs more than
the default heartbeats. -/
register_option ved.u1.proofRecDepth : Nat := {
  defValue := 20000
  descr := "VED U1: lower bound on maxRecDepth while elaborating the generated proof script (0 = the caller's limit only)" }
register_option ved.u1.proofHeartbeats : Nat := {
  defValue := 8000000
  descr := "VED U1: lower bound (thousands) on maxHeartbeats while elaborating the generated proof script (0 = the caller's limit only)" }

register_option ved.u1.debugStage : Nat := {
  defValue := 0
  descr := "VED U1 (debugging only): stop the generated multi-register loop script after this stage and print the goals (`loopScriptFor`'s `dbg`)" }

/-- The budget is read from the options in scope (defaults 20000 / 8000000):
the stage checks set both to 0 so that their own small context limits are the
ones that apply. -/
def withProofBudget {α} (k : TermElabM α) : TermElabM α := do
  -- The limits come from the caller's context, read before `withOptions`: `withOptions`
  -- resets `maxRecDepth` from the options, which would drop a caller's own small limit.
  let c ← readThe Core.Context
  let recDepth := max c.maxRecDepth (ved.u1.proofRecDepth.get c.options)
  let heartbeats := max c.maxHeartbeats (ved.u1.proofHeartbeats.get c.options * 1000)
  -- 384-bit registers (`2 ^ 384`) are evaluated, not left symbolic.  `withOptions` (not
  -- `{ c with options := … }`) keeps Lean 4.36's `Core.Context.optionFlags` in step.
  -- (`linter.deprecated` off: the generated scripts use lemma names that are deprecated on some Lean versions only)
  withOptions (fun o => (o.insert `exponentiation.threshold (.ofNat 4096)).setBool `linter.deprecated false) <|
  withTheReader Core.Context
    (fun c => { c with maxRecDepth := recDepth, maxHeartbeats := heartbeats }) k

/-- The same finite recursion budget for the checker's own evaluation of `toExpr m` back to a
module (`Meta.evalExpr` compiles the closed term, which recurses once per list element:
a body of several hundred statements, a 256-entry table, exceeds the default
`maxRecDepth`, and that compiler reads the OPTION, not only the context).  A bound, not a
check: what the term denotes is still compared with `m` and the kernel checks the proof. -/
def withEvalBudget {α} (k : TermElabM α) : TermElabM α := do
  let d := ved.u1.proofRecDepth.get (← getOptions)
  withOptions (fun o => if d == 0 then o else o.set `maxRecDepth (max (maxRecDepth.get o) d))
    (withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth d }) k)

/-- A proof source for `checkU1`. -/
inductive ProofSrc
  /-- the generated script (the only source the entry uses) -/
  | generated
  /-- CONTROLS ONLY: an arbitrary term (another declaration's theorem, a
  `native_decide` proof, …) -/
  | term (stx : Syntax)
  /-- A generated script built AFTER the checker has registered the module,
  contract and outputs (`Names`), from the returned module itself.  Anything
  the builder adds to the environment (auxiliary definitions) is inside the
  checker's save/restore scope and is taken back on a refusal.  Used by
  another entry (Tools/VedU1Deep.lean); the builder is untrusted like the
  script. -/
  | built (mk : Names → Sparkle.IR.AST.Module → TermElabM Syntax)

/-- the heartbeat budget (thousands) of the first-attempt script -/
def firstAttemptHeartbeats : Nat := 3000000

/-- TEST HOOK (default 0 = off): replaces `firstAttemptHeartbeats` (thousands) so a control can make
the first attempt hit its cap cheaply. -/
register_option ved.u1.firstAttemptHeartbeatsForTest : Nat := {
  defValue := 0
  descr := "VED U1 (test hook): cap (thousands) of the first-attempt script instead of the fixed one (0 = off)" }

/-- the local heartbeat cap (thousands) of the `prelude` stage of the u1 sequential first attempt (`ved_stage_cap` around
the part of the script before `intro_pre`): about twice the largest `prelude` of the first attempts that succeeded in
the pr17 measurement (397k, R147); a bound for this measured set, not for every circuit.  The fallback is unchanged. -/
def preludeCapHeartbeats : Nat := 800000

/-- TEST HOOK (default 0 = off): replaces `preludeCapHeartbeats` (thousands) -/
register_option ved.u1.preludeCapForTest : Nat := {
  defValue := 0
  descr := "VED U1 (test hook): cap (thousands) of the prelude stage of the first-attempt script instead of the fixed one (0 = off)" }

/-- The heartbeat limit of the first attempt: `cap` is the cap in heartbeats; a context value of 0
means unlimited, so the cap applies; a finite one is kept when it is below the cap. -/
def firstAttemptLimit (ctx cap : Nat) : Nat := if ctx == 0 then cap else min ctx cap

/-- A FIRST-ATTEMPT script (`Tools.VedU1ScriptSeqGen`): elaborated against `expected` with the
proof budget, and at most `firstAttemptHeartbeats` thousand heartbeats of it; any failure (exception,
timeout, logged error, open term) puts the state back (messages and environment included) and
returns `none`, so the caller runs the script it always ran. -/
def tryScriptFirst (stx : Syntax) (expected : Lean.Expr) (stamps : Option Name := none) :
    TermElabM (Option Lean.Expr) := do
  let saved ← saveState
  let errsBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  let hb0 ← IO.getNumHeartbeats
  -- `VED_STAGE_STAMPS=1` (`stamps := some decl`): per-stage lines on stderr, see `Tools.VedU1ScriptSeq.stageLine`
  if let some d := stamps then Tools.VedU1ScriptSeq.stageStart d.toString "u1_seq" "first" "prelude" hb0
  let capK := match ved.u1.firstAttemptHeartbeatsForTest.get (← getOptions) with
    | 0 => firstAttemptHeartbeats
    | n => n
  let r ← tryCatchRuntimeEx (do
      let pf ← withProofBudget do
        withTheReader Core.Context
          (fun c => { c with initHeartbeats := hb0, maxHeartbeats := firstAttemptLimit c.maxHeartbeats (capK * 1000) }) do
        withoutErrToSorry do
          let e ← elabTermEnsuringType stx expected
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
      let errs := (← Core.getMessageLog).toList.filter (·.severity == .error)
      if errs.length != errsBefore || pf.hasMVar || pf.hasFVar then
        if stamps.isSome then
          Tools.VedU1ScriptSeq.stageFail (if errs.length != errsBefore then "logged_error" else "open_term")
        pure none
      else
        if stamps.isSome then Tools.VedU1ScriptSeq.stageOk
        pure (some pf))
    fun e => do
      if stamps.isSome then Tools.VedU1ScriptSeq.stageFail (Tools.VedU1ScriptSeq.stageReason e)
      pure none
  if r.isNone then saved.restore (restoreInfo := true)
  return r

/-- Is `e` already a `VED U1 REFUSED …` error? -/
def isRefusal (e : Exception) : MetaM Bool := do
  return (← e.toMessageData.toString).startsWith "VED U1 REFUSED"

/-- Debugging only (env `VED_KBISECT=file`, default unset; nothing else uses it): walk the closed proof term `pf` (DAG, binders
entered with fresh locals), and for every application argument whose Meta-inferred type differs structurally from the binder type
(the checks the kernel must make by definitional unfolding) run `Lean.Kernel.isDefEq` and log `#n size ms` lines (flushed BEFORE the
check, so the last line of a killed run names the expensive one).  With `VED_KBISECT_DUMP=n` the two sides of check `n` are printed
(truncated). -/
partial def kBisect (path : String) (dump : Option Nat) (pf : Lean.Expr) : MetaM Unit := do
  let h ← IO.FS.Handle.mk path .append
  let seen ← IO.mkRef (∅ : Std.HashSet Lean.Expr)
  let cnt ← IO.mkRef (0 : Nat)
  let rec go (e : Lean.Expr) : MetaM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      go f
      for a in args do go a
      unless f.isLambda || f.isMVar do
        let mut fty ← try inferType f catch _ => pure f
        for a in args do
          let fty' ← if fty.isForall then pure fty else (try whnf fty catch _ => pure fty)
          match fty' with
          | .forallE _ d b _ =>
            let aty ← try inferType a catch _ => pure d
            if !(aty == d) then
              let n ← cnt.modify (· + 1) *> cnt.get
              let hd (x : Lean.Expr) : String := toString (x.getAppFn.constName?.getD (if x.isProj then `proj else if x.isLambda then `lam else `_))
              let sides := match d.eq?, aty.eq? with
                | some (_, l1, r1), some (_, l2, r2) => s!" L={hd l1}~{hd l2} R={hd r1}~{hd r2}"
                | _, _ => s!" T={hd d}~{hd aty}"
              let heavy := if (d.find? (·.isAppOf ``ite)).isSome then " HEAVY" else ""
              h.putStrLn s!"#{n} head={f.constName?.getD `_} sizeA={aty.approxDepth} sizeB={d.approxDepth}{sides}{heavy}"
              h.flush
              if dump == some n then
                let sh (x : Lean.Expr) : MetaM String := withOptions
                  (fun o => ((o.setBool `pp.deepTerms false).set `pp.deepTerms.threshold (4 : Nat)).setBool `pp.explicit true)
                  do return ((toString (← ppExpr x)).take 6000).toString
                h.putStrLn s!"DUMP expected(binder)= {← sh d}"
                h.putStrLn s!"DUMP inferred(arg)  = {← sh aty}"
                h.putStrLn s!"DUMP arg head = {(a.getAppFn.constName?.getD `_)} nargs={a.getAppNumArgs}; f = {f}"
                h.putStrLn s!"DUMP arg = {← sh a}"
                for (j, b) in a.getAppArgs.toList.zipIdx.map (fun (x, i) => (i, x)) do
                  h.putStrLn s!"DUMP arg[{j}] type = {(← try sh (← inferType b) catch _ => pure "?")}"
                -- drill down: the two sides of the `Eq`, then the left side delta-unfolded step by step
                if let (some (_, l1, r1), some (_, l2, r2)) := (d.eq?, aty.eq?) then
                  let tryK (lbl : String) (x y : Lean.Expr) : MetaM Unit := do
                    h.putStrLn s!"DRILL {lbl} start"; h.flush
                    let t0 ← IO.monoMsNow
                    let r := Lean.Kernel.isDefEq (← getEnv) (← getLCtx) x y
                    h.putStrLn s!"DRILL {lbl} {(← IO.monoMsNow) - t0} ms {match r with | .ok b => toString b | .error _ => "kernel-error"}"; h.flush
                  tryK "rhs=rhs" r1 r2
                  let mut x := l1
                  for i in [0:10] do
                    h.putStrLn s!"DRILL left[{i}] head={x.getAppFn.constName?.getD `_}: {(← sh x).take 400}"
                    if ((← IO.getEnv "VED_KBISECT_RIGHT").bind String.toNat?) == some i then tryK s!"left[{i}]=right" x l2
                    let xc ← whnfCore x
                    let nx? ← if xc != x then pure (some xc) else unfoldDefinition? x
                    match nx? with
                    | some x' => tryK s!"left[{i}]=left[{i+1}]" x x'; x := x'
                    | none => break
                h.flush
              let t0 ← IO.monoMsNow
              let r := Lean.Kernel.isDefEq (← getEnv) (← getLCtx) aty d
              let t1 ← IO.monoMsNow
              h.putStrLn s!"#{n} done {t1 - t0} ms {match r with | .ok b => toString b | .error _ => "kernel-error"}"
              h.flush
            fty := b.instantiate1 a
          | _ => break
    | .lam n t b bi =>
      go t
      withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .forallE n t b bi =>
      go t
      withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .letE n t v b _ =>
      go t; go v
      withLetDecl n t v fun x => go (b.instantiate1 x)
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  go pf
  h.putStrLn s!"VED KBISECT finished {← cnt.get} checks"
  h.flush

/-- The checker under the entry.  `decl` names the refusal; `stmt` is the
term put into the statement (the entry: `decl` itself, or `@decl defaultDomain`); `m` is the module
(the entry: the value `synthesizeCombinational` returned).  Returns the theorem name.

`stmt` may be any closed term, but the GENERATED script (`.generated`) only
supports a constant applied to `defaultDomain` arguments: it reads
`stmt.getAppFn.constName!` and takes every argument (`getAppNumArgs`) to be a
domain.  Another `stmt` makes that script fail, so the entry refuses; it can
not be accepted, because the theorem is checked against the full expected
type by the kernel.

On a failure (any non-interrupt exception raised inside it, runtime limits
included) it restores the TermElabM state saved when IT started, which takes
back the constants and messages the checker added (nothing synthesis did
before the call is rolled back), and throws `VED U1 REFUSED <decl> [<stage>]`;
an exception not already in that form is reported at stage `checker`.
A runtime limit while elaborating the proof is refused at `proof`, one in the
synchronous kernel `addDecl` at `kernel` (not at `checker`).

`checkU1` verifies "this `m` has this declaration's meaning": the contract
reads the module name from `m` and does not bind it to `stmt`, so a
same-meaning `m` with another module name may be proved with a NEW proof.
That the entry inspects and returns the `m` it received, unsubstituted, is a
property of `vedU1Entry`, not of this statement. -/
def checkU1E (decl : Name) (base : Name) (stmt : Lean.Expr) (m : Sparkle.IR.AST.Module) (proof : ProofSrc)
    (outNames : List String := ["out"]) : TermElabM Name := do
  let nm := Names.ofBase base
  let saved ← saveState
  tryCatchRuntimeEx (do
    -- the table, from the TYPE of the statement's term
    let tbl0 ← try readTableOfType decl (← inferType stmt) catch e => refuse decl "table" e.toMessageData
    -- an anonymous binder `(_ : Signal …)` has the macro-scoped name `x._@.<module>._hyg.<n>`; the synthesizer
    -- names its port `_gen_x` (the macro scopes erased), which is the name the contract must carry
    let tbl := { tbl0 with binders := tbl0.binders.map fun b => (b.splitOn "._@.").headD b }
    -- more than one projection only for a statement bundled from a product of
    -- signals (`bundledStmt`, a lambda); a constant with a `Signal (A × B)`
    -- result is ONE packed port, not two
    unless tbl.out.flat.length == 1 || !stmt.getAppFn.isConst do
      refuse decl "multi-output"
        m!"{tbl.out.flat.length} output projections in one `Signal` (the synthesizer packs it into one port `out`); refused"
    unless outNames.length == tbl.out.flat.length do
      refuse decl "multi-output"
        m!"{outNames.length} output port names for {tbl.out.flat.length} output projections"
    -- registers under a bundled statement term: a `Signal.loop` body (`Tools/VedU1StructSeq.lean`)
    -- or one plain register with outputs wired to it / to inputs (`bundledRegPort?`)
    if !stmt.getAppFn.isConst && (regsOf m.body).length != 0 &&
        !(← Tools.VedU1Uns.usesLoop decl (← helperConsts decl)) &&
        (bundledRegPort? m).isNone then
      refuse decl "multi-output" m!"multi-output with registers is supported for `Signal.loop` bodies and one plain register with outputs wired to it or to inputs only"
    -- the closed term of `m`, checked to denote `m` itself
    let mE := toExpr m
    let back ← withEvalBudget (evalModule mE)
    unless decide (back = m) do
      refuse decl "artifact" m!"toExpr of the returned module does not evaluate back to it"
    let modTy := Lean.mkConst ``Sparkle.IR.AST.Module
    addDefn nm.mod modTy mE
    let some (.defnInfo di) := (← getEnv).find? nm.mod | refuse decl "artifact" m!"{nm.mod} missing"
    unless di.value == mE do refuse decl "artifact" m!"{nm.mod} does not hold toExpr m"
    let clkRst := clkRstOf m
    let cE := mkAppN (Lean.mkConst ``contractOf)
      #[toExpr tbl, toExpr outNames, toExpr clkRst, Lean.mkConst nm.mod]
    addDefn nm.contract (Lean.mkConst ``Contract) cE
    let c := contractOf tbl outNames clkRst m
    addDefn nm.outs (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Sparkle.IR.AST.Port))
      (toExpr c.outputs)
    -- the order-free meaning needs one well-ordered arrangement of the body
    let b0 := orderBody m.body
    unless OrderOk m b0 do
      refuse decl "order"
        m!"no arrangement of the body assigns every wire before it is read (combinational cycle, self-read, undriven net or duplicate update)"
    addDefn nm.body (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Sparkle.IR.AST.Stmt))
      (toExpr b0)
    -- the full expected statement over `stmt` (the original constant, or the
    -- bundled lambda over it, from `stmtOf`)
    let expected := mkAppN (Lean.mkConst ``U1Stmt) #[Lean.mkConst nm.contract, Lean.mkConst nm.mod, stmt]
    try check expected catch e => refuse decl "type" e.toMessageData
    unless ← isProp expected do refuse decl "type" m!"expected statement is not a Prop"
    -- elaborate the proof (errors are not turned into sorry)
    let inNames := (dataPortsOf m clkRst).map fun p => p.name
    let tblD? : Option Name ← do
      let inp := inNames.headD ""
      if let .generated := proof then
        if stmt.getAppFn.isConst && (regsOf m.body).isEmpty && inNames.length == 1 && decide (b0 = m.body) then
          if let some D := tblDataOf? m inp then
            let dn := nm.mod.getPrefix ++ `ved_tbl
            addDefn dn (Lean.mkConst ``Tools.VedU1TableGen.TblData) (toExpr D)
            pure (some dn)
          else pure none
        else pure none
      else pure none
    -- a loop-free register chain (`Tools/VedU1RegChain.lean`): its own script, else the usual dispatch
    let chainStx? : Option Syntax ← do
      if let .generated := proof then
        let regs := (regsOf m.body).map fun r => (r.1, declWidth m r.1)
        -- nested `if`s: a `(← …)` in the condition would be lifted before the `isConst` test
        if stmt.getAppFn.isConst && regs.length ≥ 2 then
          let F := stmt.getAppFn.constName!
          if !(← Tools.VedU1Uns.usesLoop F (← helperConsts F)) then
            Tools.VedU1RegChain.regChainScript nm.contract nm.mod nm.outs nm.body F
              stmt.getAppNumArgs b0 clkRst (dataPortsOf m clkRst)
          else pure none
        else pure none
      else pure none
    let stx ← match proof with
      | .generated =>
        if let some cs := chainStx? then pure cs else
        let widths := m.inputs.filter (fun p => match clkRstOf m with | some (k, r) => p.name != k && p.name != r | none => true) |>.map fun p => match p.ty with | .bitVector w => w | .bit => 1 | _ => 100
        if stmt.getAppFn.isConst then
          let regs := (regsOf m.body).map fun r => (r.1, declWidth m r.1)
          if regs.length ≥ 2 || (regs.length == 1 && (← Tools.VedU1Uns.usesLoop stmt.getAppFn.constName! (← helperConsts stmt.getAppFn.constName!))) then
            loopScriptFor nm stmt.getAppFn.constName! stmt.getAppNumArgs regs (← helperConsts stmt.getAppFn.constName!)
              (ved.u1.debugStage.get (← getOptions))
              (supp := regs.map fun r => ((Tools.VedU1Uns.regSupports m).lookup r.1).getD [])
          else
          scriptFor nm stmt.getAppFn.constName! stmt.getAppNumArgs (regShape m) inNames (bodyHasEq m.body) none (← helperConsts stmt.getAppFn.constName!) widths
            tblD? (heavy := if bodyHasSigned m.body then 1 else 0)
        else if let some rp := (if (← Tools.VedU1Uns.usesLoop decl (← helperConsts decl)) then none else bundledRegPort? m) then
          -- a bundled statement term with ONE plain register and no loop: the single-register script, its
          -- invariant read at the output port the register drives (`bundledRegPort?`)
          scriptFor nm decl 0 (regShape m) inNames (bodyHasEq m.body) (some (← Term.exprToSyntax stmt)) (← helperConsts decl) widths
            (regPort := rp)
        else if !(regsOf m.body).isEmpty then
          -- a bundled statement term (a structure / product result) with registers: one loop invariant,
          -- one equality per output port (`Tools/VedU1StructSeq.lean`)
          Tools.VedU1StructSeq.structLoopScript nm.contract nm.mod nm.outs nm.body decl (← Term.exprToSyntax stmt)
            ((regsOf m.body).map fun r => (r.1, declWidth m r.1)) (← helperConsts decl)
        else scriptFor nm decl 0 none inNames (bodyHasEq m.body) (some (← Term.exprToSyntax stmt)) (← helperConsts decl) widths
      | .term s => pure s
      | .built mk => try mk nm m catch e => refuse decl "proof" e.toMessageData
    -- first attempt: the per-statement multi-register script (`Tools/VedU1ScriptSeqGen.lean`)
    -- `VED_STAGE_STAMPS=1` (default off, one getEnv): per-stage lines on stderr (`Tools.VedU1ScriptSeq.stageLine`)
    let stamps := (← IO.getEnv "VED_STAGE_STAMPS") == some "1"
    let (firstPf?, firstRan) : Option Lean.Expr × Bool ← do
      if let .generated := proof then
        let regs := (regsOf m.body).map fun r => (r.1, declWidth m r.1)
        if stmt.getAppFn.isConst && regs.length ≥ 2 && chainStx?.isNone then
          match ← Tools.VedU1ScriptSeq.seqLoopScript nm.contract nm.mod nm.outs nm.body stmt.getAppFn.constName!
              stmt.getAppNumArgs m b0 clkRst (dataPortsOf m clkRst) regs (← helperConsts stmt.getAppFn.constName!) stamps
              (match ved.u1.preludeCapForTest.get (← getOptions) with | 0 => preludeCapHeartbeats | n => n) with
          | some sx => pure (← tryScriptFirst sx expected (if stamps then some decl else none), true)
          | none => pure (none, false)
        else pure (none, false)
      else pure (none, false)
    let errsBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    -- a runtime limit (heartbeats, recursion depth) here is a `proof` refusal
    -- (the script is too costly), not the catch-all `checker`
    -- (aff81fa7's size-scaled budget is replaced by `withProofBudget`: the limits are
    -- max(caller, `ved.u1.proofRecDepth` / `ved.u1.proofHeartbeats`), not a fixed
    -- multiple of the caller's; a caller with `maxHeartbeats 0` (unlimited) gets the
    -- finite option value)
    let pf ← match firstPf? with
      | some e => pure e
      | none =>
        let fbStamps := stamps && firstRan
        if fbStamps then Tools.VedU1ScriptSeq.stageStart decl.toString "u1" "fallback" "elab" (← IO.getNumHeartbeats)
        tryCatchRuntimeEx
          (withProofBudget do
          withoutErrToSorry do
            let e ← elabTermEnsuringType stx expected
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e)
          fun e => do
            if fbStamps then Tools.VedU1ScriptSeq.stageFail (Tools.VedU1ScriptSeq.stageReason e)
            refuse decl "proof" e.toMessageData
    -- `VED_MS_LOG` (debugging only, default unset): the proof is elaborated; the kernel starts next
    -- a failure to write this log is absorbed: it never refuses or changes a proof
    if let some path ← IO.getEnv "VED_MS_LOG" then
     try
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn s!"VED MS elaborated {← IO.monoMsNow} hb={(← IO.getNumHeartbeats) / 1000}k (kernel next)"
      let mut seen : Std.HashSet Lean.Expr := {}
      let mut todo : Array Lean.Expr := #[pf]
      while !todo.isEmpty do
        let x := todo.back!
        todo := todo.pop
        if seen.contains x then continue
        seen := seen.insert x
        match x with
        | .app f a => todo := (todo.push a).push f
        | .lam _ t b _ => todo := (todo.push b).push t
        | .forallE _ t b _ => todo := (todo.push b).push t
        | .letE _ t v b _ => todo := ((todo.push b).push v).push t
        | .mdata _ b => todo := todo.push b
        | .proj _ _ b => todo := todo.push b
        | _ => pure ()
      h.putStrLn s!"VED MS proof dag={seen.size}"
      h.flush
     catch _ => pure ()
    let errs := (← Core.getMessageLog).toList.filter (·.severity == .error)
    if errs.length != errsBefore then
      let first ← match errs.drop errsBefore with
        | msg :: _ => msg.data.toString
        | [] => pure ""
      if stamps && firstRan && firstPf?.isNone then Tools.VedU1ScriptSeq.stageFail "logged_error"
      refuse decl "proof" m!"errors were logged while elaborating the proof; first: {first}"
    if pf.hasMVar || pf.hasFVar then
      if stamps && firstRan && firstPf?.isNone then Tools.VedU1ScriptSeq.stageFail "open_term"
      refuse decl "proof" m!"proof term is not closed"
    if stamps && firstRan && firstPf?.isNone then Tools.VedU1ScriptSeq.stageOk
    -- debugging only (default unset): a failure of the bisection tool never refuses or changes the proof
    if let some path ← IO.getEnv "VED_KBISECT" then
      try kBisect path ((← IO.getEnv "VED_KBISECT_DUMP").bind String.toNat?) pf catch _ => pure ()
    if let some path ← IO.getEnv "VED_MS_LOG" then
      try
        let h ← IO.FS.Handle.mk path .append
        h.putStrLn s!"VED MS kernel start {← IO.monoMsNow}"
        h.flush
      catch _ => pure ()
    -- the kernel, synchronously, with EXACTLY the expected type
    tryCatchRuntimeEx
      (withProofBudget <| withOptions (fun o => o.setBool `Elab.async false) do
        addDecl (.thmDecl { name := nm.thm, levelParams := [], type := expected, value := pf }))
      fun e => refuse decl "kernel" e.toMessageData
    if let some path ← IO.getEnv "VED_MS_LOG" then
      try
        let h ← IO.FS.Handle.mk path .append
        h.putStrLn s!"VED MS kernel end {← IO.monoMsNow}"
        h.flush
      catch _ => pure ()
    let some (.thmInfo ti) := (← getEnv).find? nm.thm
      | refuse decl "kernel" m!"{nm.thm} is not a theorem in the environment"
    unless ti.type == expected do refuse decl "type" m!"stored type differs from the expected statement"
    -- strict audit (standard 3 axioms, reachable closure)
    try discard <| Tools.VedStrictAudit.strictAudit nm.thm
    catch e => refuse decl "audit" e.toMessageData
    return nm.thm) fun e => do
    saved.restore (restoreInfo := true)
    if ← isRefusal e then throw e
    refuse decl "checker" e.toMessageData

/-- `checkU1E` for a statement that is a plain constant. -/
def checkU1 (decl : Name) (base : Name) (stmtDecl : Name) (m : Sparkle.IR.AST.Module) (proof : ProofSrc) :
    TermElabM Name :=
  checkU1E decl base (Lean.mkConst stmtDecl) m proof

/-- The statement and the output port names for `declName`, from its TYPE:
the declaration itself (one output projection, port `out`), or, for a result
that is a product of `Signal`s, the bundled lambda (`bundledStmt`) with the
ports `portNamesOf`.  Refuses (stage `table` / `multi-output`) everything
else, before any synthesis. -/
def stmtOf (declName : Name) : TermElabM (Lean.Expr × Nat × List String) := do
  -- leading `DomainConfig` binders are instantiated with `defaultDomain`
  -- (the statement is then about `@declName defaultDomain`, NOT the
  -- polymorphic declaration); anything else is left for the table to refuse
  let (stmt, nDom) ← try specialiseDomain declName catch e => refuse declName "table" e.toMessageData
  let ty ← inferType stmt
  match ← (try pure (Except.ok (← readTableOfType declName ty)) catch e => pure (Except.error e)) with
  | .ok tbl =>
    unless tbl.out.flat.length == 1 do
      refuse declName "multi-output"
        m!"{tbl.out.flat.length} output projections in one `Signal` (the synthesizer packs it into one port `out`); refused"
    return (stmt, nDom, ["out"])
  | .error e =>
    -- a product of signals, or a structure of them (`Tools/VedU1StructSeq.lean`: `bundleTree`)?
    let (b, names) ← try Tools.VedU1StructSeq.bundledStmtT stmt catch _ => refuse declName "table" e.toMessageData
    let tbl ← try readTableOfType declName (← inferType b) catch e => refuse declName "table" e.toMessageData
    unless tbl.out.flat.length == names.length do
      refuse declName "table" m!"{tbl.out.flat.length} projections for {names.length} port names"
    return (b, nDom, names)

/-- The checker for a module `m` (the entry: the one `synthesizeCombinational`
returned): the statement from `declName`'s type, the output ports DERIVED
from the declaration's result tree by the synthesizer's rule and REQUIRED to
be exactly `m.outputs`' names (count, order), widths and the rest by
`ShapeStmt`. -/
def vedU1EntryOn (declName : Name) (stmt : Lean.Expr) (nDom : Nat) (names : List String)
    (m : Sparkle.IR.AST.Module) : TermElabM (Name × Nat) := do
  unless m.outputs.map (·.name) == names do
    refuse declName "multi-output"
      m!"the module's output ports {m.outputs.map (·.name)} are not the declaration's projections' ports {names}"
  let thm ← checkU1E declName declName stmt m .generated names
  return (thm, nDom)

/-- The U1 entry: `synthesizeCombinational` ONCE, the full statement over the
returned module and the declaration itself, kernel, strict audit; `m` is
returned only on success.  Failures of the steps before `checkU1` are tagged
(`table`, `multi-output`, `inliner`, `synthesis`) but NOT rolled back (see the
module docstring: runtime-limit exceptions there are not caught). -/
def vedU1EntryS (declName : Name) : TermElabM (Sparkle.IR.AST.Module × Design × Name × Nat) := do
  let (stmt, nDom, names) ← stmtOf declName
  let (m, d) ← try Sparkle.Compiler.Elab.synthesizeCombinational declName
    catch e => refuse declName "synthesis" e.toMessageData
  let (thm, _) ← vedU1EntryOn declName stmt nDom names m
  return (m, d, thm, nDom)

def vedU1Entry (declName : Name) : TermElabM (Sparkle.IR.AST.Module × Design × Name) := do
  let (m, d, thm, _) ← vedU1EntryS declName
  return (m, d, thm)

/-- `#ved_u1 decl`: run the entry; on success print the theorem, its audit
and the returned module; otherwise the refusal error. -/
elab "#ved_u1 " id:ident : command => do
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverload id
  Command.liftTermElabM do
    let (m, _, thm, nDom) ← vedU1EntryS decl
    let r ← Tools.VedStrictAudit.strictAudit thm
    let spec := if nDom > 0 then " (specialised at defaultDomain)" else ""
    logInfo m!"VED U1 OK {thm}{spec}: {Tools.VedStrictAudit.showNames r.axioms}\n{repr m}"

end Tools.VedU1Entry
