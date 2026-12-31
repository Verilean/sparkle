import Tests.Ved.U1EqLutCheck
import Tests.Ved.U1OpSurveyCases

/-!
# The fixes of the operation survey, as positives and wrong-circuit refusals (GitHub #269)

`Tests/Ved/U1OpSurvey.lean` pins `OK` / the refusal stage per case.  Here each fix is checked the way
`Tests/Ved/U1RegOpCheck.lean` checks the one-register script: a positive is accepted with exactly
the type `U1Stmt c m (@decl defaultDomain)` and the standard three axioms (`checkPos`), and another
declaration's module of the same port widths is refused at `[proof]` against the statement, leaving
nothing (`ctl`).

* one-bit `BitVec` ports (`PTy.hw`: a `bit` port, the synthesizer's rule): sign extension 1 → 8,
  add of two 1-bit values, a 1-bit delay; control: zero extension's module for sign extension;
* `Signal.sle` (`sle_eq`, `evalOp_le_s_lit`), register-free and behind a register; controls: the
  `slt` module for the `sle` statement (both forms);
* `Signal.lt` / `Signal.le` (`decide (x < y)` lowered to `lt_u` / `le_u`); control: `le` for `lt`;
* a constant shift through `Signal.map` (`shl` / `shr` with a constant wire); control: `shr` for `shl`;
* an operation feeding a `signExtend` over two 16-bit inputs (`ved_sext_shared`: the shared value
  decided over 16 bits, the circuit unchanged), register-free and behind a register; controls: the
  `sub` chain's module and the zero-extension chain's module for the `add` chain's statement;
* two sign extensions added (`ved_sext_split`: one case per sign bit), register-free and behind a
  register; control: the module of `signExtend (a + b)` for `signExtend a + signExtend b`.
-/

namespace Tests.Ved.U1OpFixCheck

open Lean Elab Command Term Meta
open Tests.Ved.U1EqLutCheck Tests.Ved.U1OpSurveyCases

/-! ## Positives -/

/-- info: OK Tests.Ved.U1OpSurveyCases.c_sext1_8.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_sext1_8 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_zext1_8.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_zext1_8 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_add1.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_add1 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_delay1.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_delay1 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_sle.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_sle 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_slt.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_slt 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_sle.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_sle 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_slt.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_slt 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_lt.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_lt 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_le.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_le 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_shl.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_shl 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_shr.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_shr 1

/-- info: OK Tests.Ved.U1OpSurveyCases.c_add_sext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_add_sext 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_sub_sext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_sub_sext 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_add_zext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_add_zext 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_add_sext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_add_sext 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_sub_sext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_sub_sext 1

/-- info: OK Tests.Ved.U1OpSurveyCases.c_sext_add.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_sext_add 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_sext_add.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``r_sext_add 1

/-! ## Controls: refused at `[proof]`, no `ved_*` constant left -/

/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSext1Zext1 ``c_sext1_8 (← liftTermElabM (modOf ``c_zext1_8))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSleSlt ``c_sle (← liftTermElabM (modOf ``c_slt))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlRSleRSlt ``r_sle (← liftTermElabM (modOf ``r_slt))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlLtLe ``c_lt (← liftTermElabM (modOf ``c_le))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlShlShr ``c_shl (← liftTermElabM (modOf ``c_shr))

/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlAddSextSub ``c_add_sext (← liftTermElabM (modOf ``c_sub_sext))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlAddSextZext ``c_add_sext (← liftTermElabM (modOf ``c_add_zext))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlRAddSextSub ``r_add_sext (← liftTermElabM (modOf ``r_sub_sext))

-- `signExtend a + signExtend b` against `signExtend (a + b)` (same ports, different function)
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSextAddAddSext ``c_sext_add (← liftTermElabM (modOf ``c_add_sext))

end Tests.Ved.U1OpFixCheck
