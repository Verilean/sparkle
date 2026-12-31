import Tests.Ved.U1EqLutCheck
import Tests.Ved.U1OpSurveyCases

/-!
# Unsigned division / remainder: the restoring divider, checked against Lean

`(· / ·)` / `(· % ·)` on two `BitVec w` signals are lowered to a combinational restoring divider
(`lowerUDivRem`, `Sparkle/Compiler/Elab.lean`): one stage per dividend bit, no register (one cycle).

* Positives: `#ved_u1` proves the module equal to Lean's `x / y` / `x % y` for EVERY input pair,
  the zero divisor included (Lean: `x / 0 = 0`, `x % 0 = x`), at 4 and 8 bits and behind a register;
  exact statement type, standard three axioms (`checkPos`).  At 8 bits the domain decide's
  `Decidable` instance search needs larger limits than the default (`synthInstance.maxHeartbeats`,
  `synthInstance.maxSize`), set here as in docs/research/examples/tutorial/Ex9_CryptoRefusals.lean
  (`sq12`); at the default limits it is refused at `[proof]` (the survey table).
* Controls: the remainder's module against the quotient's statement and the reverse are refused at
  `[proof]`, nothing left (`ctl`).
* Signed division is refused at synthesis with the reason.
* Size (pinned): statements and wires of the 8-bit divider.
-/

namespace Tests.Ved.U1DivCheck

open Lean Elab Command Term Meta
open Tests.Ved.U1EqLutCheck Tests.Ved.U1OpSurveyCases

/-- info: OK Tests.Ved.U1OpSurveyCases.c_div4.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``c_div4 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_div.ved_u1 -/
#guard_msgs in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
run_cmd checkPos ``c_div 1
/-- info: OK Tests.Ved.U1OpSurveyCases.c_mod.ved_u1 -/
#guard_msgs in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
run_cmd checkPos ``c_mod 1
/-- info: OK Tests.Ved.U1OpSurveyCases.r_div.ved_u1 -/
#guard_msgs in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
run_cmd checkPos ``r_div 1

/-- info: refused [proof], clean -/
#guard_msgs in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
run_cmd do ctl `ctlDivMod ``c_div (← liftTermElabM (modOf ``c_mod))
/-- info: refused [proof], clean -/
#guard_msgs in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
run_cmd do ctl `ctlModDiv ``c_mod (← liftTermElabM (modOf ``c_div))

/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd do
  let r ← liftTermElabM do
    try discard <| Sparkle.Compiler.Elab.synthesizeCombinational ``c_sdiv; pure none
    catch e => pure (some (← e.toMessageData.toString))
  match r with
  | none => throwError "c_sdiv: the compiler ACCEPTED it"
  | some msg =>
    unless (msg.splitOn "signed division").length > 1 do throwError "c_sdiv: the refusal does not name the reason: {msg}"
  expectRefused "synthesis" ``c_sdiv (discard <| Tools.VedU1Entry.vedU1EntryS ``c_sdiv)

/-- info: 8-bit divider: 37 statements, 38 wires -/
#guard_msgs in
run_cmd liftTermElabM do
  let m ← modOf ``c_div
  logInfo m!"8-bit divider: {m.body.length} statements, {m.wires.length} wires"

end Tests.Ved.U1DivCheck
