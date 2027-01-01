import Tests.Ved.U1OpSurveyCases
import Tests.Ved.U1EqLutCheck
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo

/-!
# The nested-map counterexamples behind a register and in `circuit do`, checked by `#ved_u1`

`Tests/Ved/NestedMapLowerCheck.lean` compares combinational circuits with Lean input by input.
Here the same bodies sit behind a register (`Signal.register`, and `o <~ …` in `circuit do`), where
that evaluation does not apply; `#ved_u1` proves the synthesized module equal to the declaration
for every input and cycle (`U1Stmt`, axioms checked by `checkPos`), or refuses.  Measured on the
base before the fix (fdb250ace): the five registered rows were refused at `[proof]` (the modules
dropped the inner term; the proof never accepted them); now the four map rows are `OK` and the
three-input row is refused at synthesis.  In `circuit do` a map whose body is not the operation on
the parameter itself is refused at synthesis (before and after): not supported there, nothing
wrong emitted.

Controls: the module of the body WITHOUT the inner term, checked against the declaration WITH it,
is refused at `[proof]` (`ctl`): the proof distinguishes the two.  A three-input `Signal.ap` whose
body is not a left fold is refused at synthesis behind a register too.
-/

namespace Tests.Ved.NestedMapRegCheck

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tests.Ved.U1EqLutCheck

def rSliceNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 4) :=
  Signal.register 0#4 (Signal.map (fun x => BitVec.extractLsb' 0 4 (~~~x)) a)
def rSlice {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 4) :=
  Signal.register 0#4 (Signal.map (fun x => BitVec.extractLsb' 0 4 x) a)
def rExtendNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (Signal.map (fun x => BitVec.zeroExtend 16 (~~~x)) a)
def rExtend {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (Signal.map (fun x => BitVec.zeroExtend 16 x) a)
def rAddNotFun {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 ((fun x => (~~~x) + 1#8) <$> a)
def rConstSlice {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 4) :=
  Signal.register 0#4 (Signal.map (fun _ => BitVec.extractLsb' 0 4 0xA5#8) a)
def rRightSub {dom : DomainConfig} (a b c : Signal dom (BitVec 4)) : Signal dom (BitVec 4) :=
  Signal.register 0#4 (Signal.ap (Signal.ap (Signal.map (fun x y z => x - (y - z)) a) b) c)

def cdSliceNot (inp : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let o ← Signal.reg 0#4
    o <~ (inp : Signal defaultDomain (BitVec 8)).map (fun x => BitVec.extractLsb' 0 4 (~~~x))
    return (o : Signal defaultDomain (BitVec 4))
def cdExtendNot (inp : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 16) :=
  circuit do
    let o ← Signal.reg 0#16
    o <~ (inp : Signal defaultDomain (BitVec 8)).map (fun x => BitVec.zeroExtend 16 (~~~x))
    return (o : Signal defaultDomain (BitVec 16))

def rows : List Name :=
  [``rSliceNot, ``rExtendNot, ``rAddNotFun, ``rConstSlice, ``rRightSub, ``cdSliceNot, ``cdExtendNot]

/--
info: NESTED MAP REG TABLE
rSliceNot OK
rExtendNot OK
rAddNotFun OK
rConstSlice OK
rRightSub synthesis
cdSliceNot synthesis
cdExtendNot synthesis

-/
#guard_msgs in
run_cmd do
  let mut out := ""
  for d in rows do
    out := out ++ s!"{d.componentsRev.head!} {← liftTermElabM (Tests.Ved.U1OpSurveyCases.outcome d)}\n"
  logInfo m!"NESTED MAP REG TABLE\n{out}"

/-- info: OK Tests.Ved.NestedMapRegCheck.rSlice.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``rSlice 1
/-- info: OK Tests.Ved.NestedMapRegCheck.rExtend.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``rExtend 1
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlSliceNot ``rSliceNot (← liftTermElabM (modOf ``rSlice))
/-- info: refused [proof], clean -/
#guard_msgs in
run_cmd do ctl `ctlExtendNot ``rExtendNot (← liftTermElabM (modOf ``rExtend))

end Tests.Ved.NestedMapRegCheck
