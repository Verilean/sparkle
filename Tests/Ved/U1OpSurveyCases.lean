import Tools.VedU1Entry

/-!
# `#ved_u1` by operation: the cases and the runner (GitHub #269)

One small declaration per operation the compiler lowers (`Sparkle/Compiler/Elab.lean`:
`primitiveRegistry` and the special cases of `Signal.map` / `<$> … <*>`), register-free (`c_*`)
and behind one register (`r_*`), at the widths that take different lowering paths: 1 bit, the same
width, an extension, and an operation feeding an extension.

`outcome decl` runs the entry (`vedU1EntryS`) and rolls the state back, so a case leaves nothing.
It returns `OK` or the stage of the refusal, the proof stage split by its cause:
* `synthesis`: the compiler refused the declaration (before any statement);
* `proof:shape`: `ShapeStmt` (port list, wires, registers of the module vs the contract) is false;
* `proof:omega`: the generated script left an arithmetic goal `omega` could not close;
* `proof`: any other proof failure; any other stage by its name (`table`, `kernel`, …);
* `limit`: a runtime limit (heartbeats, recursion) that the entry did not turn into a refusal.

`Tests/Ved/U1OpSurvey.lean` pins the table; `scripts/ved-u1-survey.sh` runs this file at another
commit (the base) to compare.  This file uses only `vedU1EntryS`, which is the same on main.
-/

namespace Tests.Ved.U1OpSurveyCases

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal

/-! ## Extensions and truncation -/

def c_sext1_8 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 8) :=
  x.map (BitVec.signExtend 8 ·)
def r_sext1_8 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (x.map (BitVec.signExtend 8 ·))
def c_sext4_8 {dom : DomainConfig} (x : Signal dom (BitVec 4)) : Signal dom (BitVec 8) :=
  x.map (BitVec.signExtend 8 ·)
def c_sext8_8 {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  x.map (BitVec.signExtend 8 ·)
def r_sext8_8 {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (x.map (BitVec.signExtend 8 ·))
def c_sext8_32 {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 32) :=
  x.map (BitVec.signExtend 32 ·)
def r_sext8_32 {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (x.map (BitVec.signExtend 32 ·))
def c_sext16_32 {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  x.map (BitVec.signExtend 32 ·)
-- GitHub #269 as reported
def r_sext16_32 {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (Signal.map (BitVec.signExtend 32 ·) x)
def c_zext1_8 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 8) :=
  x.map (BitVec.zeroExtend 8 ·)
def c_zext16_32 {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  x.map (BitVec.zeroExtend 32 ·)
def r_zext16_32 {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (x.map (BitVec.zeroExtend 32 ·))
def c_setw32_16 {dom : DomainConfig} (x : Signal dom (BitVec 32)) : Signal dom (BitVec 16) :=
  x.map (BitVec.setWidth 16 ·)
def r_setw32_16 {dom : DomainConfig} (x : Signal dom (BitVec 32)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (x.map (BitVec.setWidth 16 ·))
def c_extract {dom : DomainConfig} (x : Signal dom (BitVec 32)) : Signal dom (BitVec 8) :=
  x.map (BitVec.extractLsb' 8 8 ·)
def r_extract {dom : DomainConfig} (x : Signal dom (BitVec 32)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (x.map (BitVec.extractLsb' 8 8 ·))
def c_extract1 {dom : DomainConfig} (x : Signal dom (BitVec 8)) : Signal dom (BitVec 1) :=
  x.map (BitVec.extractLsb' 7 1 ·)
def c_append {dom : DomainConfig} (a : Signal dom (BitVec 8)) (b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 24) :=
  (fun x y => x ++ y) <$> a <*> b
def r_append {dom : DomainConfig} (a : Signal dom (BitVec 8)) (b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 24) :=
  Signal.register 0#24 ((fun x y => x ++ y) <$> a <*> b)

/-! ## An operation feeding an extension -/

def c_add_sext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  (a + b).map (BitVec.signExtend 32 ·)
def r_add_sext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 ((a + b).map (BitVec.signExtend 32 ·))
def r_add_sext8 {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 ((a + b).map (BitVec.signExtend 16 ·))
def c_sub_sext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  (a - b).map (BitVec.signExtend 32 ·)
def r_sub_sext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 ((a - b).map (BitVec.signExtend 32 ·))
def c_add_zext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  (a + b).map (BitVec.zeroExtend 32 ·)
def r_add_zext {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 ((a + b).map (BitVec.zeroExtend 32 ·))
def c_sext_add {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  a.map (BitVec.signExtend 32 ·) + b.map (BitVec.signExtend 32 ·)
def r_sext_add {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (a.map (BitVec.signExtend 32 ·) + b.map (BitVec.signExtend 32 ·))

/-! ## Arithmetic -/

def c_add {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a + b
def r_add {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a + b)
def c_add1 {dom : DomainConfig} (a b : Signal dom (BitVec 1)) : Signal dom (BitVec 1) := a + b
def r_add1 {dom : DomainConfig} (a b : Signal dom (BitVec 1)) : Signal dom (BitVec 1) :=
  Signal.register 0#1 (a + b)
def c_sub {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a - b
def r_sub {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a - b)
def c_mul {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) := a * b
def r_mul {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (a * b)
def c_mul16 {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a * b
def c_neg {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a.map (- ·)
def r_neg {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a.map (- ·))
def c_div {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x y => x / y) <$> a <*> b
def c_mod {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x y => x % y) <$> a <*> b
def r_div {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 ((fun x y => x / y) <$> a <*> b)
def r_mod {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 ((fun x y => x % y) <$> a <*> b)
def c_div4 {dom : DomainConfig} (a b : Signal dom (BitVec 4)) : Signal dom (BitVec 4) :=
  (fun x y => x / y) <$> a <*> b
def c_div16 {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  (fun x y => x / y) <$> a <*> b
def c_sdiv {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x y => BitVec.sdiv x y) <$> a <*> b

/-! ## Bitwise -/

def c_not {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := ~~~a
def r_not {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (~~~a)
def c_and {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a &&& b
def r_and {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a &&& b)
def c_or {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a ||| b
def r_or {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a ||| b)
def c_xor {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) := a ^^^ b
def r_xor {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a ^^^ b)
def c_xor1 {dom : DomainConfig} (a b : Signal dom (BitVec 1)) : Signal dom (BitVec 1) := a ^^^ b

/-! ## Shifts -/

def c_shl {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  a.map (BitVec.shiftLeft · 3)
def r_shl {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a.map (BitVec.shiftLeft · 3))
def c_shr {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  a.map (BitVec.ushiftRight · 3)
def r_shr {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a.map (BitVec.ushiftRight · 3))
def c_sshr {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  a.map (BitVec.sshiftRight · 3)
def r_sshr {dom : DomainConfig} (a : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 (a.map (BitVec.sshiftRight · 3))
def c_shlv {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) := a <<< b
def r_shlv {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (a <<< b)
def c_shrv {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) := a >>> b
def r_shrv {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (a >>> b)
def c_ashr {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.ashr a b
def r_ashr {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.register 0#8 (Signal.ashr a b)

/-! ## Comparisons -/

def c_eq {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := a === b
def r_eq {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (a === b)
def c_beq {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  (· == ·) <$> a <*> b
def c_ult {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.ult a b
def r_ult {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.ult a b)
def c_ule {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.ule a b
def r_ule {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.ule a b)
def c_slt {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.slt a b
def r_slt {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.slt a b)
def c_sle {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.sle a b
def r_sle {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.sle a b)
def c_sle8 {dom : DomainConfig} (a b : Signal dom (BitVec 8)) : Signal dom Bool := Signal.sle a b
def c_lt {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.lt a b
def r_lt {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.lt a b)
def c_le {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool := Signal.le a b
def r_le {dom : DomainConfig} (a b : Signal dom (BitVec 16)) : Signal dom Bool :=
  Signal.register false (Signal.le a b)

/-! ## Bool -/

def c_band {dom : DomainConfig} (a b : Signal dom Bool) : Signal dom Bool := a &&& b
def r_band {dom : DomainConfig} (a b : Signal dom Bool) : Signal dom Bool :=
  Signal.register false (a &&& b)
def c_bor {dom : DomainConfig} (a b : Signal dom Bool) : Signal dom Bool := a ||| b
def c_bxor {dom : DomainConfig} (a b : Signal dom Bool) : Signal dom Bool :=
  (fun x y => xor x y) <$> a <*> b
def c_bnot {dom : DomainConfig} (a : Signal dom Bool) : Signal dom Bool := ~~~a
def r_bnot {dom : DomainConfig} (a : Signal dom Bool) : Signal dom Bool :=
  Signal.register false (~~~a)

/-! ## Mux and plain registers -/

def c_mux {dom : DomainConfig} (c : Signal dom Bool) (a b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 16) := Signal.mux c a b
def r_mux {dom : DomainConfig} (c : Signal dom Bool) (a b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 16) := Signal.register 0#16 (Signal.mux c a b)
def r_delay {dom : DomainConfig} (x : Signal dom (BitVec 16)) : Signal dom (BitVec 16) :=
  Signal.register 0#16 x
def r_delay1 {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 1) :=
  Signal.register 0#1 x
def r_delayb {dom : DomainConfig} (x : Signal dom Bool) : Signal dom Bool :=
  Signal.register false x

/-! ## The table -/

/-- A survey row: the case and the compiler names it exercises (`Elab.lean`). -/
structure Case where
  decl : Name
  ops : List Name

/-- Every case, in table order.  `ops` names the registry entry or special case of
`Sparkle/Compiler/Elab.lean` the case reaches (the coverage check reads it). -/
def cases : List Case := [
  ⟨``c_sext1_8, [``BitVec.signExtend]⟩, ⟨``r_sext1_8, [``BitVec.signExtend]⟩,
  ⟨``c_sext4_8, [``BitVec.signExtend]⟩,
  ⟨``c_sext8_8, [``BitVec.signExtend]⟩, ⟨``r_sext8_8, [``BitVec.signExtend]⟩,
  ⟨``c_sext8_32, [``BitVec.signExtend]⟩, ⟨``r_sext8_32, [``BitVec.signExtend]⟩,
  ⟨``c_sext16_32, [``BitVec.signExtend]⟩, ⟨``r_sext16_32, [``BitVec.signExtend]⟩,
  ⟨``c_zext1_8, [``BitVec.zeroExtend]⟩,
  ⟨``c_zext16_32, [``BitVec.zeroExtend]⟩, ⟨``r_zext16_32, [``BitVec.zeroExtend]⟩,
  ⟨``c_setw32_16, [``BitVec.setWidth]⟩, ⟨``r_setw32_16, [``BitVec.setWidth]⟩,
  ⟨``c_extract, [``BitVec.extractLsb']⟩, ⟨``r_extract, [``BitVec.extractLsb']⟩,
  ⟨``c_extract1, [``BitVec.extractLsb']⟩,
  ⟨``c_append, [``HAppend.hAppend, ``BitVec.append]⟩, ⟨``r_append, [``HAppend.hAppend]⟩,
  ⟨``c_add_sext, [``HAdd.hAdd, ``BitVec.signExtend]⟩, ⟨``r_add_sext, [``HAdd.hAdd, ``BitVec.signExtend]⟩,
  ⟨``r_add_sext8, [``HAdd.hAdd, ``BitVec.signExtend]⟩,
  ⟨``c_sub_sext, [``HSub.hSub, ``BitVec.signExtend]⟩, ⟨``r_sub_sext, [``HSub.hSub, ``BitVec.signExtend]⟩,
  ⟨``c_add_zext, [``HAdd.hAdd, ``BitVec.zeroExtend]⟩, ⟨``r_add_zext, [``HAdd.hAdd, ``BitVec.zeroExtend]⟩,
  ⟨``c_sext_add, [``BitVec.signExtend, ``HAdd.hAdd]⟩, ⟨``r_sext_add, [``BitVec.signExtend, ``HAdd.hAdd]⟩,
  ⟨``c_add, [``HAdd.hAdd, ``BitVec.add]⟩, ⟨``r_add, [``HAdd.hAdd]⟩,
  ⟨``c_add1, [``HAdd.hAdd]⟩, ⟨``r_add1, [``HAdd.hAdd]⟩,
  ⟨``c_sub, [``HSub.hSub, ``BitVec.sub]⟩, ⟨``r_sub, [``HSub.hSub]⟩,
  ⟨``c_mul, [``HMul.hMul, ``BitVec.mul]⟩, ⟨``r_mul, [``HMul.hMul]⟩, ⟨``c_mul16, [``HMul.hMul]⟩,
  ⟨``c_neg, [``Neg.neg, ``BitVec.neg]⟩, ⟨``r_neg, [``Neg.neg]⟩,
  ⟨``c_div, [``HDiv.hDiv]⟩, ⟨``c_mod, [``HMod.hMod]⟩, ⟨``r_div, [``HDiv.hDiv]⟩, ⟨``r_mod, [``HMod.hMod]⟩,
  ⟨``c_div4, [``HDiv.hDiv]⟩, ⟨``c_div16, [``HDiv.hDiv]⟩, ⟨``c_sdiv, [``BitVec.sdiv]⟩,
  ⟨``c_not, [``Complement.complement, ``BitVec.not]⟩, ⟨``r_not, [``Complement.complement]⟩,
  ⟨``c_and, [``HAnd.hAnd, ``BitVec.and]⟩, ⟨``r_and, [``HAnd.hAnd]⟩,
  ⟨``c_or, [``HOr.hOr, ``BitVec.or]⟩, ⟨``r_or, [``HOr.hOr]⟩,
  ⟨``c_xor, [``HXor.hXor, ``BitVec.xor]⟩, ⟨``r_xor, [``HXor.hXor]⟩, ⟨``c_xor1, [``HXor.hXor]⟩,
  ⟨``c_shl, [``BitVec.shiftLeft]⟩, ⟨``r_shl, [``BitVec.shiftLeft]⟩,
  ⟨``c_shr, [``BitVec.ushiftRight]⟩, ⟨``r_shr, [``BitVec.ushiftRight]⟩,
  ⟨``c_sshr, [``BitVec.sshiftRight]⟩, ⟨``r_sshr, [``BitVec.sshiftRight]⟩,
  ⟨``c_shlv, [``HShiftLeft.hShiftLeft, ``ShiftLeft.shiftLeft]⟩, ⟨``r_shlv, [``HShiftLeft.hShiftLeft]⟩,
  ⟨``c_shrv, [``HShiftRight.hShiftRight, ``ShiftRight.shiftRight]⟩, ⟨``r_shrv, [``HShiftRight.hShiftRight]⟩,
  ⟨``c_ashr, [``Sparkle.Core.Signal.ashr]⟩, ⟨``r_ashr, [``Sparkle.Core.Signal.ashr]⟩,
  ⟨``c_eq, [``BEq.beq]⟩, ⟨``r_eq, [``BEq.beq]⟩, ⟨``c_beq, [``BEq.beq]⟩,
  ⟨``c_ult, [``BitVec.ult]⟩, ⟨``r_ult, [``BitVec.ult]⟩,
  ⟨``c_ule, [``BitVec.ule]⟩, ⟨``r_ule, [``BitVec.ule]⟩,
  ⟨``c_slt, [``BitVec.slt]⟩, ⟨``r_slt, [``BitVec.slt]⟩,
  ⟨``c_sle, [``BitVec.sle]⟩, ⟨``r_sle, [``BitVec.sle]⟩, ⟨``c_sle8, [``BitVec.sle]⟩,
  ⟨``c_lt, [``LT.lt]⟩, ⟨``r_lt, [``LT.lt]⟩,
  ⟨``c_le, [``LE.le]⟩, ⟨``r_le, [``LE.le]⟩,
  ⟨``c_band, [``HAnd.hAnd, ``Bool.and]⟩, ⟨``r_band, [``HAnd.hAnd]⟩,
  ⟨``c_bor, [``HOr.hOr, ``Bool.or]⟩, ⟨``c_bxor, [``Bool.xor]⟩,
  ⟨``c_bnot, [``Complement.complement, ``Bool.not, ``not]⟩, ⟨``r_bnot, [``Complement.complement]⟩,
  ⟨``c_mux, [``Sparkle.Core.Signal.Signal.mux]⟩, ⟨``r_mux, [``Sparkle.Core.Signal.Signal.mux]⟩,
  ⟨``r_delay, [``Sparkle.Core.Signal.Signal.register]⟩,
  ⟨``r_delay1, [``Sparkle.Core.Signal.Signal.register]⟩,
  ⟨``r_delayb, [``Sparkle.Core.Signal.Signal.register]⟩
]

/-- `OK`, or the refusal stage (the proof stage split by cause); the state is rolled back. -/
def outcome (decl : Name) : TermElabM String := do
  let s ← saveState
  -- each case gets the heartbeat budget of its own command (`#ved_u1 decl`); a runtime limit that
  -- escapes the entry is a row `limit`, not the end of the table
  let r ← withCurrHeartbeats <| tryCatchRuntimeEx (do
      discard <| Tools.VedU1Entry.vedU1EntryS decl
      pure "OK")
    fun e => do
      if e.isRuntime then return "limit"
      let msg ← e.toMessageData.toString
      -- `VED U1 REFUSED <decl> [<stage>]: …`: the text between the first `[` and the next `]`
      let stage := match msg.splitOn " [" with
        | _ :: rest :: _ => (rest.splitOn "]").headD "error"
        | _ => "error"
      if !msg.startsWith "VED U1 REFUSED" then pure "error"
      else if stage == "proof" then
        if (msg.splitOn "ShapeStmt").length > 1 then pure "proof:shape"
        else if (msg.splitOn "omega could not prove").length > 1 then pure "proof:omega"
        else pure "proof"
      else pure stage
  s.restore
  return r

/-- The table of `cs`, one line per case: `<decl> <outcome>`. -/
def tableOf (cs : List Case) : TermElabM String := do
  let mut out := ""
  for c in cs do
    out := out ++ s!"{c.decl.componentsRev.head!} {← outcome c.decl}\n"
  return out

/-- The whole table (the comparison script). -/
def table : TermElabM String := tableOf cases

/-- The pinned table is split into `parts` modules (`Tests/Ved/U1OpSurveyT<k>.lean`) that build in
parallel: one `#ved_u1` per case, about 8 s each, 12 min for the whole table in one module. -/
def parts : Nat := 4

/-- Part `k` (`0 ≤ k < parts`) of the cases, in table order. -/
def part (k : Nat) : List Case :=
  let n := (cases.length + parts - 1) / parts
  (cases.drop (k * n)).take n

-- `VED_U1_SURVEY=1 lake env lean Tests/Ved/U1OpSurveyCases.lean` prints the table (the comparison
-- script); a build without the variable runs nothing here
run_cmd do
  if (← IO.getEnv "VED_U1_SURVEY").isSome then
    liftTermElabM do logInfo m!"VED U1 SURVEY\n{← table}"

end Tests.Ved.U1OpSurveyCases
