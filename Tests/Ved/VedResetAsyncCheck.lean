import Sparkle
import Sparkle.Core.CircuitMonad
import Tools.VedU1Entry
import Tools.VedReset
import Tools.VedResetAsync

/-!
# Controls for the asynchronous reset bridge (`Tools/VedResetAsync.lean`, statement 1)

`#ved_u1` reads only `defaultDomain` signals (a synchronous domain), so the asynchronous entries
are made with `checkU1` (the checker `#ved_u1` itself runs) on the module of a `#ved_u1`-accepted
declaration whose registers are switched to `.asynchronous`.  The source is the same declaration;
`ShapeStmt` and the proof do not look at the reset kind, so the entry is accepted and carries a
`U1Stmt` for the asynchronous body.

* POSITIVE: `resetStmtAsync_of_u1` applied to an asynchronous delay and an asynchronous counter.
* RUNS: from a start state that is not `st0`, the asynchronous run and the synchronous run give the
  same outputs after the release (and the source's); during the reset the delay differs (the
  asynchronous register already shows its init).
* `seedAsync = seedFwd` for the synchronous modules.
* AXIOMS: `resetStmtAsync_of_u1` uses the three standard axioms.
-/

namespace Tests.Ved.VedResetAsyncCheck

open Lean Elab Command Term Meta
open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedReset Tools.VedResetAsync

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

/-- the statement with its register reset made asynchronous -/
def stmtAsync : Stmt → Stmt
  | .register o c (r, _) e i => .register o c (r, .asynchronous) e i
  | s => s

/-- the module with every register's reset made asynchronous -/
def toAsync (m : Sparkle.IR.AST.Module) : Sparkle.IR.AST.Module :=
  { m with body := m.body.map stmtAsync }

/-- the asynchronous delay (a literal: the compiler cannot compile a closed `toAsync` of an
entry's module) -/
def asyncDelayMod : Sparkle.IR.AST.Module :=
  { name := "Tests.Ved.VedResetAsyncCheck.delay8", parameters := [],
    inputs := [⟨"_gen_x", .bitVector 8⟩, ⟨"clk", .bit⟩, ⟨"rst", .bit⟩],
    outputs := [⟨"out", .bitVector 8⟩],
    wires := [⟨"_gen_x", .bitVector 8⟩, ⟨"_gen_out", .bitVector 8⟩],
    body := [ .register "_gen_out" "clk" ("rst", .asynchronous) (.ref "_gen_x") 0,
              .assign "out" (.ref "_gen_out") ],
    assertions := [], isPrimitive := false }

/-- the asynchronous counter -/
def asyncCntMod : Sparkle.IR.AST.Module :=
  { name := "Tests.Ved.VedResetAsyncCheck.cnt", parameters := [],
    inputs := [⟨"clk", .bit⟩, ⟨"rst", .bit⟩],
    outputs := [⟨"out", .bitVector 8⟩],
    wires := [⟨"_tmp_loop_0", .bitVector 8⟩, ⟨"_tmp_reg_input_1", .bitVector 8⟩,
      ⟨"_tmp_op_a_2", .bitVector 8⟩, ⟨"_tmp_op_b_3", .bitVector 8⟩, ⟨"_tmp_a_4", .bitVector 8⟩,
      ⟨"_tmp_loop_body_6", .bitVector 8⟩, ⟨"_gen_out", .bitVector 8⟩],
    body := [ .assign "_tmp_op_a_2" (.slice (.ref "_tmp_loop_body_6") 7 0),
              .assign "_tmp_op_b_3" (.const 1 8),
              .assign "_tmp_reg_input_1" (.op .add [.ref "_tmp_op_a_2", .ref "_tmp_op_b_3"]),
              .register "_tmp_a_4" "clk" ("rst", .asynchronous) (.ref "_tmp_reg_input_1") 0,
              .assign "_tmp_loop_body_6" (.ref "_tmp_a_4"),
              .assign "_tmp_loop_0" (.ref "_tmp_loop_body_6"),
              .assign "_gen_out" (.ref "_tmp_op_a_2"),
              .assign "out" (.ref "_tmp_op_a_2") ],
    assertions := [], isPrimitive := false }

/-- they are exactly the entries' modules with the registers switched to asynchronous -/
theorem asyncDelayMod_eq : asyncDelayMod = toAsync delay8.ved_mod := by decide +kernel
theorem asyncCntMod_eq : asyncCntMod = toAsync cnt.ved_mod := by decide +kernel

#guard_msgs (drop info) in
run_cmd liftTermElabM (discard <| checkU1 ``delay8 `asyncDelay ``delay8 asyncDelayMod .generated)
#guard_msgs (drop info) in
run_cmd liftTermElabM (discard <| checkU1 ``cnt `asyncCnt ``cnt asyncCntMod .generated)

/-! ## 1. The bodies really are asynchronous -/

theorem asyncDelay_async : isAsyncReg asyncDelay.ved_mod "_gen_out" = true := by decide +kernel
theorem delay8_sync : isAsyncReg delay8.ved_mod "_gen_out" = false := by decide +kernel
theorem asyncCnt_async : isAsyncReg asyncCnt.ved_mod "_tmp_a_4" = true := by decide +kernel

/-! ## 2. Positive: the general theorem on the asynchronous entries -/

theorem asyncDelay_reset : ResetStmtAsync asyncDelay.ved_contract asyncDelay.ved_mod delay8 :=
  resetStmtAsync_of_u1 asyncDelay.ved_u1

theorem asyncCnt_reset : ResetStmtAsync asyncCnt.ved_contract asyncCnt.ved_mod cnt :=
  resetStmtAsync_of_u1 asyncCnt.ved_u1

-- and on the synchronous entries, where the seeding is `seedFwd`
theorem delay8_noAsync : ∀ n, isAsyncReg delay8.ved_mod n = false :=
  isAsyncReg_false_of_all _ (by decide +kernel)
theorem cnt_noAsync : ∀ n, isAsyncReg cnt.ved_mod n = false :=
  isAsyncReg_false_of_all _ (by decide +kernel)

theorem delay8_seed (K : Nat) (ins : Nat → String → Nat) :
    seedAsync delay8.ved_contract delay8.ved_mod K ins = seedFwd delay8.ved_mod K ins :=
  seedAsync_eq_seedFwd _ _ _ _ delay8_noAsync

theorem delay8_asyncStmt_iff : ResetStmtAsync delay8.ved_contract delay8.ved_mod delay8 ↔
    ResetStmt delay8.ved_contract delay8.ved_mod delay8 :=
  resetStmtAsync_iff_of_noAsync _ _ _ delay8_noAsync

theorem cnt_asyncStmt : ResetStmtAsync cnt.ved_contract cnt.ved_mod cnt :=
  (resetStmtAsync_iff_of_noAsync _ _ _ cnt_noAsync).mpr (resetStmt_of_u1 cnt.ved_u1)

/-! ## 3. Concrete runs from a start state that is not `st0` -/

/-- reset (1) at cycles `0..r`, then 0; data and a toggling clock otherwise -/
def mkIns (r : Nat) : Nat → String → Nat := fun t n =>
  if n = "rst" then (if t ≤ r then 1 else 0)
  else if n = "_gen_x" then (3 * t + 5) % 256
  else if n = "clk" then t % 2
  else 0

/-- every register at 77, every other name at 123 -/
def s0Of (m : Sparkle.IR.AST.Module) : String → Nat := fun n =>
  if ((regsOf m.body).map (·.1)).contains n then 77 else 123

/-- the asynchronous run -/
def asyncRun (c : Contract) (m : Sparkle.IR.AST.Module) (b : List Stmt) (K : Nat)
    (ins : Nat → String → Nat) : Option (List Env) :=
  runModule (declWidth m) b (seedAsync c m K ins) K (s0Of m) (fun _ _ => 0)

/-- the synchronous run (the original, synchronous module) -/
def syncRun (m : Sparkle.IR.AST.Module) (b : List Stmt) (K : Nat) (ins : Nat → String → Nat) :
    Option (List Env) :=
  runModule (declWidth m) b (seedFwd m K ins) K (s0Of m) (fun _ _ => 0)

/-- both runs succeed; after the release (`t > r`) every output is the same in the two runs and
equals the source on the shifted stream -/
def bridgeCheck (c : Contract) (ma ms : Sparkle.IR.AST.Module) (ba bs : List Stmt) (f : c.table.Ty)
    (r K : Nat) (ins : Nat → String → Nat) : Bool :=
  match asyncRun c ma ba K ins, syncRun ms bs K ins with
  | some ea, some es => (List.range K).all fun t => !decide (r < t) || c.outputs.all fun o =>
      match ea[t]?, es[t]? with
      | some x, some y => x o.name == y o.name &&
          x o.name == srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)
      | _, _ => false
  | _, _ => false

theorem delay_bridge_r0 : bridgeCheck asyncDelay.ved_contract asyncDelay.ved_mod delay8.ved_mod
    asyncDelay.ved_body delay8.ved_body delay8 0 8 (mkIns 0) = true := by decide +kernel
theorem delay_bridge_r2 : bridgeCheck asyncDelay.ved_contract asyncDelay.ved_mod delay8.ved_mod
    asyncDelay.ved_body delay8.ved_body delay8 2 8 (mkIns 2) = true := by decide +kernel
theorem cnt_bridge_r0 : bridgeCheck asyncCnt.ved_contract asyncCnt.ved_mod cnt.ved_mod
    asyncCnt.ved_body cnt.ved_body cnt 0 8 (mkIns 0) = true := by decide +kernel
theorem cnt_bridge_r2 : bridgeCheck asyncCnt.ved_contract asyncCnt.ved_mod cnt.ved_mod
    asyncCnt.ved_body cnt.ved_body cnt 2 8 (mkIns 2) = true := by decide +kernel

/-- the start state is not `st0` (registers and wires) -/
theorem s0_not_st0 : s0Of asyncDelay.ved_mod "_gen_out" ≠
    st0 asyncDelay.ved_contract asyncDelay.ved_mod "_gen_out" := by decide +kernel
theorem s0_not_st0_wire : s0Of asyncDelay.ved_mod "out" ≠
    st0 asyncDelay.ved_contract asyncDelay.ved_mod "out" := by decide +kernel

/-- the runs differ DURING the reset (cycle 0, `r = 2`): the asynchronous register shows its
init (0), the synchronous one the power-up value (77).  The bridge claims nothing there. -/
theorem delay_reset_differs :
    (asyncRun asyncDelay.ved_contract asyncDelay.ved_mod asyncDelay.ved_body 8 (mkIns 2)).map
      (fun es => es[0]?.map (· "out")) = some (some 0) ∧
    (syncRun delay8.ved_mod delay8.ved_body 8 (mkIns 2)).map
      (fun es => es[0]?.map (· "out")) = some (some 77) := by
  constructor <;> decide +kernel

/-- the shared asynchronous-seed fact: in a reset cycle the seed reads the init -/
theorem async_seed_reset_cycle :
    seedAsync asyncDelay.ved_contract asyncDelay.ved_mod 8 (mkIns 2) (8 - 1 - 0) (s0Of asyncDelay.ved_mod)
      "_gen_out" = 0 ∧
    seedAsync asyncDelay.ved_contract asyncDelay.ved_mod 8 (mkIns 2) (8 - 1 - 3) (s0Of asyncDelay.ved_mod)
      "_gen_out" = 77 := by
  constructor <;> decide +kernel

/-! ## 4. Axioms -/

/-- info: 'Tools.VedResetAsync.resetStmtAsync_of_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tools.VedResetAsync.resetStmtAsync_of_u1

end Tests.Ved.VedResetAsyncCheck
