import Sparkle
import Sparkle.Core.CircuitMonad
import Tools.VedU1Entry
import Tools.VedReset

/-!
# Controls for the synchronous reset statement (`Tools/VedReset.lean`)

* POSITIVE: `resetStmt_of_u1` applied to two accepted `#ved_u1` entries (a delay and a counter);
  concrete runs from a start state that differs from `st0` (in the registers AND in the
  non-register names), with `r = 0` and `r = 2`: the outputs after the release equal the source.
* WITNESS: an output during the reset cycles that differs from the source (those cycles are
  unconstrained).
* NEGATIVE: a module whose second register is reset by a wire that is not the contract's reset
  input; `ResetStmt` does not hold (a concrete counterexample run, kernel-checked), and the
  checker's refusal is about that wire.
-/

namespace Tests.Ved.VedResetCheck

open Lean Elab Command Term Meta
open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedReset

/-! ## Declarations -/

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

def cnt : Signal defaultDomain (BitVec 8) :=
  Sparkle.Core.runCircuitH (αs := [BitVec 8]) (0#8, ())
    (fun regs => do
      let (r0, _) := regs
      Sparkle.Core.Circuit.next r0 (Sparkle.Core.Circuit.read r0 + 1#8)
      return Sparkle.Core.Circuit.read r0)

#guard_msgs (drop info) in
#ved_u1 delay8
#guard_msgs (drop info) in
#ved_u1 cnt

/-! ## 1. Positive: the general theorem on two accepted entries -/

theorem delay8_reset : ResetStmt delay8.ved_contract delay8.ved_mod delay8 :=
  resetStmt_of_u1 delay8.ved_u1

theorem cnt_reset : ResetStmt cnt.ved_contract cnt.ved_mod cnt :=
  resetStmt_of_u1 cnt.ved_u1

/-- info: 'Tests.Ved.VedResetCheck.delay8_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_reset

/-- info: 'Tests.Ved.VedResetCheck.cnt_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cnt_reset

/-! ## 2. Concrete runs from a start state that is not `st0`

The executable shape of `ResetOn` for one start state, one reset length and one stream.  The
checks are kernel evaluations (`decide +kernel`: no `native_decide`, standard axioms). -/

def resetCheck (c : Contract) (m : Sparkle.IR.AST.Module) (b : List Stmt) (f : c.table.Ty)
    (s0 : String → Nat) (r K : Nat) (ins : Nat → String → Nat) : Bool :=
  match runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) with
  | none => false
  | some envs => (List.range K).all fun t => !decide (r < t) || c.outputs.all fun o =>
      match envs[t]? with
      | some env => env o.name == srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)
      | none => false

/-- the value of port `o` at cycle `t` of the run, if the run succeeds and has that cycle -/
def outAt (m : Sparkle.IR.AST.Module) (b : List Stmt) (s0 : String → Nat) (K : Nat)
    (ins : Nat → String → Nat) (o : String) (t : Nat) : Option Nat :=
  match runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) with
  | none => none
  | some envs => (envs[t]?).map (· o)

/-- reset (1) at cycles `0..r`, then 0; data and a toggling clock otherwise -/
def mkIns (r : Nat) : Nat → String → Nat := fun t n =>
  if n = "rst" then (if t ≤ r then 1 else 0)
  else if n = "_gen_x" then (3 * t + 5) % 256
  else if n = "clk" then t % 2
  else 0

/-- every register at 77, every other name at 123: it differs from `st0` in the registers and
in every non-register name (the wires, the outputs, the unused names) -/
def s0Of (m : Sparkle.IR.AST.Module) : String → Nat := fun n =>
  if ((regsOf m.body).map (·.1)).contains n then 77 else 123

-- the start states really differ from `st0`
theorem delay8_s0_reg : s0Of delay8.ved_mod "_gen_out" ≠ st0 delay8.ved_contract delay8.ved_mod "_gen_out" := by
  decide +kernel
theorem delay8_s0_wire : s0Of delay8.ved_mod "out" ≠ st0 delay8.ved_contract delay8.ved_mod "out" := by
  decide +kernel
theorem cnt_s0_reg : s0Of cnt.ved_mod "_tmp_a_4" ≠ st0 cnt.ved_contract cnt.ved_mod "_tmp_a_4" := by
  decide +kernel
theorem cnt_s0_wire : s0Of cnt.ved_mod "_tmp_op_a_2" ≠ st0 cnt.ved_contract cnt.ved_mod "_tmp_op_a_2" := by
  decide +kernel

-- the delay: reset for one cycle (r = 0) and for three (r = 2); outputs after the release = source
theorem delay8_r0 : resetCheck delay8.ved_contract delay8.ved_mod delay8.ved_body delay8
    (s0Of delay8.ved_mod) 0 8 (mkIns 0) = true := by decide +kernel
theorem delay8_r2 : resetCheck delay8.ved_contract delay8.ved_mod delay8.ved_body delay8
    (s0Of delay8.ved_mod) 2 8 (mkIns 2) = true := by decide +kernel
-- the counter
theorem cnt_r0 : resetCheck cnt.ved_contract cnt.ved_mod cnt.ved_body cnt
    (s0Of cnt.ved_mod) 0 8 (mkIns 0) = true := by decide +kernel
theorem cnt_r2 : resetCheck cnt.ved_contract cnt.ved_mod cnt.ved_body cnt
    (s0Of cnt.ved_mod) 2 8 (mkIns 2) = true := by decide +kernel

/-! ## 3. Witness: the reset cycles are unconstrained

At cycle 0 of the run (a reset cycle) the delay shows the power-up register value, 77, while the
source's cycle 0 is the init, 0. -/

theorem delay8_witness_hw : outAt delay8.ved_mod delay8.ved_body (s0Of delay8.ved_mod) 8 (mkIns 2)
    "out" 0 = some 77 := by decide +kernel
theorem delay8_witness_src : srcOf delay8.ved_contract delay8 (mkIns 2) "out" 0 = 0 := by
  decide +kernel
theorem delay8_witness : ∃ v, outAt delay8.ved_mod delay8.ved_body (s0Of delay8.ved_mod) 8 (mkIns 2)
    "out" 0 = some v ∧ v ≠ srcOf delay8.ved_contract delay8 (mkIns 2) "out" 0 :=
  ⟨77, delay8_witness_hw, by rw [delay8_witness_src]; decide⟩

/-! ## 4. Negative: a register not reset by the contract's reset input -/

/-- The delay with an extra register, `_gen_aux` (reset by `rst`: the contract's reset, since the
entry takes it from the first register), and the OBSERVED register `_gen_out`, reset by `zero`, a
wire tied to 0. -/
def badMod : Sparkle.IR.AST.Module :=
  { name := "badReset", parameters := [],
    inputs := [⟨"_gen_x", .bitVector 8⟩, ⟨"clk", .bit⟩, ⟨"rst", .bit⟩],
    outputs := [⟨"out", .bitVector 8⟩],
    wires := [⟨"_gen_x", .bitVector 8⟩, ⟨"_gen_aux", .bitVector 8⟩, ⟨"_gen_out", .bitVector 8⟩,
      ⟨"zero", .bit⟩],
    body := [ .register "_gen_aux" "clk" ("rst", .synchronous) (.const 0 8) 0,
              .register "_gen_out" "clk" ("zero", .synchronous) (.ref "_gen_x") 0,
              .assign "zero" (.const 0 1),
              .assign "out" (.ref "_gen_out") ],
    assertions := [], isPrimitive := false }

/-- the contract the checker computes for `badMod` (the clock/reset come from the first register) -/
def badContract : Contract := contractOf (ved_table% delay8) ["out"] (clkRstOf badMod) badMod

theorem bad_clkRst : badContract.clkRst = some ("clk", "rst") := by decide +kernel

/-! ### The refusal is about the reset wire

`checkU1` refuses at `[proof]` because `ShapeStmt` is false; the kernel facts below pin the cause:
every clause of `ShapeCore` holds except the last one, which ties each register to the contract's
reset, and the register that breaks it is `_gen_out`, whose reset is `zero`, not `rst`. -/

theorem bad_shape_other : badMod.name = badContract.modName ∧ badMod.parameters = [] ∧
    badMod.assertions = [] ∧ badMod.isPrimitive = false ∧
    badMod.inputs = badContract.dataInputs ++ clkRstPorts badContract ∧
    badMod.outputs = badContract.outputs ∧ badMod.wires = badContract.wires ∧
    (regsOf badMod.body).map (fun r => (r.1, r.2.2.2)) = badContract.inits ∧
    memInstFree badMod.body = true := by decide +kernel

theorem bad_shape_reset : ¬ (∀ r ∈ regsOf badMod.body,
    badContract.clkRst = some (r.2.1, r.2.2.1)) := by decide +kernel

theorem bad_reset_wire : ∃ q ∈ regsOf badMod.body,
    q.2.2.1 = "zero" ∧ badContract.clkRst ≠ some (q.2.1, q.2.2.1) :=
  ⟨("_gen_out", "clk", "zero", 0), by decide +kernel, rfl, by decide +kernel⟩

theorem bad_not_shape : ¬ ShapeStmt badContract badMod := fun h =>
  bad_shape_reset h.1.2.2.2.2.2.2.2.2

/-- the refusal: stage `[proof]`, the shape statement is false, nothing left behind -/
def expectRefusedShape (absent : List Name) (act : TermElabM Unit) : CommandElabM Unit :=
  liftTermElabM do
    let accepted ← try act; pure true catch e =>
      let s ← e.toMessageData.toString
      unless s.startsWith "VED U1 REFUSED" && (s.splitOn "[proof]").length > 1 &&
          (s.splitOn "ShapeStmt").length > 1 && (s.splitOn "is false").length > 1 do throw e
      pure false
    if accepted then throwError "control ACCEPTED (expected a refusal at [proof])"
    let env ← getEnv
    for n in absent do
      if env.contains n then throwError "left behind: {n}"
    logInfo m!"refused [proof] (ShapeStmt is false), clean"

/-- info: refused [proof] (ShapeStmt is false), clean -/
#guard_msgs in
run_cmd expectRefusedShape ([`ved_mod, `ved_contract, `ved_outs, `ved_body, `ved_u1].map (`ctlBadReset ++ ·)) (do
  discard <| checkU1 ``delay8 `ctlBadReset ``delay8 badMod .generated)

/-! ### `ResetStmt` does not hold: a concrete counterexample run

Reset for one cycle (`r = 0`) with a data input of 5 at cycle 0.  The observed register is not
reset (its reset wire is 0), so after the release the output is 5, while the source is 0. -/

theorem bad_check_false : resetCheck badContract badMod badMod.body delay8
    (s0Of badMod) 0 2 (mkIns 0) = false := by decide +kernel

theorem bad_hw : outAt badMod badMod.body (s0Of badMod) 2 (mkIns 0) "out" 1 = some 5 := by
  decide +kernel

theorem bad_src : srcOf badContract delay8 (fun u => mkIns 0 (u + 0 + 1)) "out" (1 - 0 - 1) = 0 := by
  decide +kernel

theorem bad_not_reset : ¬ ResetStmt badContract badMod delay8 := by
  intro h
  have hwo : Sparkle.IR.Reorder.WO [] badMod.body :=
    Sparkle.IR.Reorder.woCheck_sound [] _ (by decide +kernel)
  have hS : StateOk badMod (s0Of badMod) := by unfold StateOk; decide +kernel
  have hD : DataOk badContract badMod (mkIns 0) := by
    have hl : badContract.dataInputs = [⟨"_gen_x", .bitVector 8⟩] := by decide +kernel
    intro t p hp
    rw [hl] at hp
    obtain rfl := List.mem_singleton.mp hp
    have e1 : declWidth badMod "_gen_x" = 8 := by decide +kernel
    have e2 : mkIns 0 t "_gen_x" = (3 * t + 5) % 256 := by simp [mkIns]
    show mkIns 0 t "_gen_x" < 2 ^ declWidth badMod "_gen_x"
    rw [e1, e2]
    omega
  have hP : ResetPrefix badContract 0 (mkIns 0) := by
    intro kr hkr
    rw [bad_clkRst] at hkr
    obtain rfl := Option.some.inj hkr.symm
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have : t = 0 := by omega
      subst this
      simp [mkIns]
    · simp [mkIns]
      omega
  obtain ⟨envs, hrun, hall⟩ := h badMod.body (List.Perm.refl _) hwo (s0Of badMod) hS 0 (mkIns 0) hD hP 2
  have hout : badContract.outputs = [⟨"out", .bitVector 8⟩] := by decide +kernel
  obtain ⟨env, henv, hval⟩ := hall 1 (by omega) (by omega) ⟨"out", .bitVector 8⟩
    (by rw [hout]; exact List.mem_singleton.mpr rfl)
  have key := bad_hw
  simp only [outAt, hrun, henv, Option.map_some, Option.some.injEq] at key
  have hv : env "out" = 5 := key
  rw [hv] at hval
  have := bad_src
  simp only [Nat.add_zero] at this hval
  rw [this] at hval
  exact absurd hval (by decide)

/-- every axiom of `n` is one of the three standard ones (which of them a `decide +kernel`
proof uses depends on the Lean version) -/
def checkStdAxioms (n : Name) : MetaM Unit := do
  let ax ← collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  unless ax.all std.contains do throwError "{n}: axioms {ax}"
  logInfo m!"{n}: standard axioms only"

/-- info: Tests.Ved.VedResetCheck.bad_not_reset: standard axioms only -/
#guard_msgs in
run_meta checkStdAxioms ``bad_not_reset

/-- info: Tests.Ved.VedResetCheck.cnt_r2: standard axioms only -/
#guard_msgs in
run_meta checkStdAxioms ``cnt_r2

/-- info: Tests.Ved.VedResetCheck.delay8_r2: standard axioms only -/
#guard_msgs in
run_meta checkStdAxioms ``delay8_r2

end Tests.Ved.VedResetCheck
