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
* STATEMENT 2 (outputs during the reset, `resetDuringAsync_of_u1`): the theorem applied to the
  asynchronous delay and counter; concrete runs with the outputs of the reset cycles equal to the
  source at cycle 0 of the reset-0 comparison stream; negatives with concrete runs: (1) the
  review's `mux rst 1 q` module (`U1Stmt` holds, `ResetUnread` is false, `out = 1` during the
  reset, source 0); (2) a mixed sync/async delay chain (`AllAsync` is false, `out` = the power-up
  value of the synchronous register during the reset, source 0).
* AXIOMS: `resetStmtAsync_of_u1` and `resetDuringAsync_of_u1` use the three standard axioms.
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

/-- a two-stage delay (the mixed negative uses it as the source) -/
def delay2 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 (Signal.register 0#8 x)

#guard_msgs (drop info) in
#ved_u1 delay2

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

/-! ## 4. Statement 2: the outputs during the reset -/

/-- the outputs of the reset cycles `t ≤ r` equal the source at cycle 0 of the comparison
stream (reset 0, shifted to `t`) -/
def duringCheck (c : Contract) (m : Sparkle.IR.AST.Module) (b : List Stmt) (f : c.table.Ty)
    (r K : Nat) (ins : Nat → String → Nat) : Bool :=
  match asyncRun c m b K ins with
  | some ea => (List.range K).all fun t => !decide (t ≤ r) || c.outputs.all fun o =>
      match ea[t]? with
      | some x => x o.name == srcOf c f (insT "rst" ins t) o.name 0
      | none => false
  | none => false

theorem asyncDelay_clk : asyncDelay.ved_contract.clkRst = some ("clk", "rst") := by decide +kernel
theorem asyncCnt_clk : asyncCnt.ved_contract.clkRst = some ("clk", "rst") := by decide +kernel
theorem asyncDelay_allAsync : AllAsync asyncDelay.ved_contract asyncDelay.ved_mod = true := by
  decide +kernel
theorem asyncCnt_allAsync : AllAsync asyncCnt.ved_contract asyncCnt.ved_mod = true := by
  decide +kernel
theorem asyncDelay_unread : ResetUnread asyncDelay.ved_mod "rst" = true := by decide +kernel
theorem asyncCnt_unread : ResetUnread asyncCnt.ved_mod "rst" = true := by decide +kernel

/-- POSITIVE: the theorem on the asynchronous delay -/
theorem asyncDelay_during : ∀ b, b.Perm asyncDelay.ved_mod.body →
    Sparkle.IR.Reorder.WO [] b → DuringOn asyncDelay.ved_contract asyncDelay.ved_mod b delay8 "rst" :=
  fun b hp hw => resetDuringAsync_of_u1 asyncDelay_clk asyncDelay.ved_u1 asyncDelay_allAsync asyncDelay_unread b hp hw

/-- POSITIVE: the theorem on the asynchronous counter -/
theorem asyncCnt_during : ∀ b, b.Perm asyncCnt.ved_mod.body →
    Sparkle.IR.Reorder.WO [] b → DuringOn asyncCnt.ved_contract asyncCnt.ved_mod b cnt "rst" :=
  fun b hp hw => resetDuringAsync_of_u1 asyncCnt_clk asyncCnt.ved_u1 asyncCnt_allAsync asyncCnt_unread b hp hw

-- concrete runs from the start state that is not `st0`
theorem delay_during_r0 : duringCheck asyncDelay.ved_contract asyncDelay.ved_mod
    asyncDelay.ved_body delay8 0 8 (mkIns 0) = true := by decide +kernel
theorem delay_during_r2 : duringCheck asyncDelay.ved_contract asyncDelay.ved_mod
    asyncDelay.ved_body delay8 2 8 (mkIns 2) = true := by decide +kernel
theorem cnt_during_r0 : duringCheck asyncCnt.ved_contract asyncCnt.ved_mod
    asyncCnt.ved_body cnt 0 8 (mkIns 0) = true := by decide +kernel
theorem cnt_during_r2 : duringCheck asyncCnt.ved_contract asyncCnt.ved_mod
    asyncCnt.ved_body cnt 2 8 (mkIns 2) = true := by decide +kernel

/-- the claim is not vacuous: at cycle 0 of the run (`r = 2`) the output is the init 0, which is
what the source shows at cycle 0; the start state holds 77 there -/
theorem delay_during_value :
    (asyncRun asyncDelay.ved_contract asyncDelay.ved_mod asyncDelay.ved_body 8 (mkIns 2)).map
      (fun es => es[0]?.map (· "out")) = some (some 0) ∧
    srcOf asyncDelay.ved_contract delay8 (insT "rst" (mkIns 2) 0) "out" 0 = 0 := by
  constructor <;> decide +kernel

/-! ### Negative 1: the review's counterexample

`q` is an asynchronous register (init 0), `out = mux rst 1 q`.  The review's source is the constant
0 with `D = 0`; the entry's generated proof does not handle a constant output, so the register's
input is the data input `x` and the source is `delay8` (at reset 0 the module is `delay8`).
`U1Stmt` holds (it covers only reset 0), `ResetUnread` is false, and during the reset `out = 1`
while the source at cycle 0 is its init 0. -/

def muxRstMod : Sparkle.IR.AST.Module :=
  { name := "Tests.Ved.VedResetAsyncCheck.delay8", parameters := [],
    inputs := [⟨"_gen_x", .bitVector 8⟩, ⟨"clk", .bit⟩, ⟨"rst", .bit⟩],
    outputs := [⟨"out", .bitVector 8⟩],
    wires := [⟨"_gen_x", .bitVector 8⟩, ⟨"q", .bitVector 8⟩],
    body := [ .register "q" "clk" ("rst", .asynchronous) (.ref "_gen_x") 0,
              .assign "out" (.op .mux [.ref "rst", .const 1 8, .ref "q"]) ],
    assertions := [], isPrimitive := false }

#guard_msgs (drop info) in
run_cmd liftTermElabM (discard <| checkU1 ``delay8 `muxRst ``delay8 muxRstMod .generated)

theorem muxRst_u1 : U1Stmt muxRst.ved_contract muxRst.ved_mod delay8 := muxRst.ved_u1
theorem muxRst_allAsync : AllAsync muxRst.ved_contract muxRst.ved_mod = true := by decide +kernel
theorem muxRst_reads : ResetUnread muxRst.ved_mod "rst" = false := by decide +kernel
/-- during the reset the output is 1, the source 0 -/
theorem muxRst_during_differs :
    (asyncRun muxRst.ved_contract muxRst.ved_mod muxRst.ved_body 8 (mkIns 2)).map
      (fun es => es[0]?.map (· "out")) = some (some 1) ∧
    srcOf muxRst.ved_contract delay8 (insT "rst" (mkIns 2) 0) "out" 0 = 0 := by
  constructor <;> decide +kernel
theorem muxRst_check_fails : duringCheck muxRst.ved_contract muxRst.ved_mod muxRst.ved_body
    delay8 2 8 (mkIns 2) = false := by decide +kernel

/-! ### Negative 2: a mixed sync/async module on an observed path

`delay2` with the first register asynchronous and the second synchronous: during the reset the
output is the power-up value of the synchronous register (77), the source is 0. -/

def mixedMod : Sparkle.IR.AST.Module :=
  { name := "Tests.Ved.VedResetAsyncCheck.delay2", parameters := [],
    inputs := [⟨"_gen_x", .bitVector 8⟩, ⟨"clk", .bit⟩, ⟨"rst", .bit⟩],
    outputs := [⟨"out", .bitVector 8⟩],
    wires := [⟨"_gen_x", .bitVector 8⟩, ⟨"_tmp_reg_input_0", .bitVector 8⟩,
      ⟨"_gen_out", .bitVector 8⟩],
    body := [ .register "_tmp_reg_input_0" "clk" ("rst", .asynchronous) (.ref "_gen_x") 0,
              .register "_gen_out" "clk" ("rst", .synchronous) (.ref "_tmp_reg_input_0") 0,
              .assign "out" (.ref "_gen_out") ],
    assertions := [], isPrimitive := false }

#guard_msgs (drop info) in
run_cmd liftTermElabM (discard <| checkU1 ``delay2 `mixed ``delay2 mixedMod .generated)

theorem mixed_u1 : U1Stmt mixed.ved_contract mixed.ved_mod delay2 := mixed.ved_u1
theorem mixed_notAllAsync : AllAsync mixed.ved_contract mixed.ved_mod = false := by decide +kernel
theorem mixed_unread : ResetUnread mixed.ved_mod "rst" = true := by decide +kernel
theorem mixed_during_differs :
    (asyncRun mixed.ved_contract mixed.ved_mod mixed.ved_body 8 (mkIns 2)).map
      (fun es => es[0]?.map (· "out")) = some (some 77) ∧
    srcOf mixed.ved_contract delay2 (insT "rst" (mkIns 2) 0) "out" 0 = 0 := by
  constructor <;> decide +kernel
theorem mixed_check_fails : duringCheck mixed.ved_contract mixed.ved_mod mixed.ved_body
    delay2 2 8 (mkIns 2) = false := by decide +kernel

/-! ## 5. Axioms -/

/-- info: 'Tools.VedResetAsync.resetDuringAsync_of_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tools.VedResetAsync.resetDuringAsync_of_u1

/-! ## 6. Axioms of statement 1 -/

/-- info: 'Tools.VedResetAsync.resetStmtAsync_of_u1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tools.VedResetAsync.resetStmtAsync_of_u1

end Tests.Ved.VedResetAsyncCheck
