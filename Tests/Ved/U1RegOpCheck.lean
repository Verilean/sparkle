import Tests.Ved.U1EqLutCheck

/-!
# `#ved_u1` on one register fed by combinational logic (GitHub #269)

`Signal.register i (f x …)` with `f` an operator was refused at `[proof]`: the one-register
script of `scriptFor` evaluated only a delay of an input, and left the operator (`evalOp`) and the
specification's `Signal.map` / `BitVec` terms unreduced.  The script now falls back to the
register-free path's lemmas and closing tactics (issue sparkle-ved-sext).

What is fixed here (`#guard_msgs`):
1. Positives: the reported `sextReg` (16 → 32 sign extension behind a register), 8 → 32,
   8 → 8 (same width, no replicated sign bit), a non-zero initial value, and one register behind add / sub / mul / xor / not / mux / slice /
   concatenation / zero extension / arithmetic shift / `==` / signed `<` (a `Bool` register).
   Each is accepted with the standard three axioms and the registered theorem's type is rebuilt by
   hand (`checkPos`).  `delay` (a delay of an input) pins the original script's shape.
   The operation-by-operation table and the open cases: docs/known-issues/ved-u1-op-survey.md.
2. Controls: another declaration's module of the same port widths against the statement
   (zero extension for sign extension, add for sub) is refused at `[proof]` and leaves nothing.
-/

namespace Tests.Ved.U1RegOpCheck

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tests.Ved.U1EqLutCheck

-- GitHub #269 as reported
def sextReg {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (Signal.map (BitVec.signExtend 32 ·) x)
def sext8Reg {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (x.map (BitVec.signExtend 32 ·))
-- same width: `signExtend 8` of an 8-bit value is the value itself (no MSB replication)
def sext8to8Reg {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (x.map (BitVec.signExtend 8 ·))
def sextInitReg {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0xFFFF0000#32 (x.map (BitVec.signExtend 32 ·))
def zextReg {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (x.map (BitVec.zeroExtend 32 ·))
def addReg {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a + b)
def subReg {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a - b)
def mulReg {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (a * b)
def xorReg {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a ^^^ b)
def notReg {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (~~~a)
def muxReg {dom : DomainConfig} (c : Signal dom Bool) (a b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 16) :=
  Signal.register 0#16 (Signal.mux c a b)
def sliceReg {dom : DomainConfig} (x : Signal dom (BitVec 32)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (x.map (BitVec.extractLsb' 8 8 ·))
def appendReg {dom : DomainConfig} (a : Signal dom (BitVec 8)) (b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 24) :=
  Signal.register 0#24 ((fun x y => x ++ y) <$> a <*> b)
def sshrReg {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a.map (BitVec.sshiftRight · 3))
def eqReg {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom Bool :=
  Signal.register false (a === b)
def sltReg {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.slt a b)
def delay {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 x

/-- info: OK Tests.Ved.U1RegOpCheck.sextReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sextReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sext8Reg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sext8Reg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sext8to8Reg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sext8to8Reg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sextInitReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sextInitReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.zextReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``zextReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.addReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``addReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.subReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``subReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.mulReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``mulReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.xorReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``xorReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.notReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``notReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.muxReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``muxReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sliceReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sliceReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.appendReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``appendReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sshrReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sshrReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.eqReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``eqReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.sltReg.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``sltReg 1
/-- info: OK Tests.Ved.U1RegOpCheck.delay.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``delay 1

/-! ## Controls: refused at `[proof]`, no `ved_*` constant left -/

-- zero extension's module against the sign extension's statement (same port widths)
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSextZext ``sextReg (← liftTermElabM (modOf ``zextReg))

-- add's module against sub's statement
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSubAdd ``subReg (← liftTermElabM (modOf ``addReg))

end Tests.Ved.U1RegOpCheck
