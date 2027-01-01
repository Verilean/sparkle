import Tests.Ved.U1EqLutCheck
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo

/-!
# `signExtend` / shifts by a constant in a map: lowered on the parameter only, or refused

`lowerMapUnaryOnWire` (`Sparkle/Compiler/Elab.lean`, shared by `Signal.map` and `<$>`) lowers
`signExtend w x`, `sshiftRight x n`, `shiftLeft x n`, `ushiftRight x n` on the operand's wire.  It used
to read only the head: `(fun x => BitVec.signExtend 16 (~~~x)) <$> a` was lowered as the sign extension
of `a`, the `~~~` dropped (input 0: expected 0xFFFF, the circuit gave 0x0000), and an `sshiftRight`
amount wider than the operand was truncated by its constant wire.

Here, in both syntaxes (`Signal.map f x` and `f <$> x`):
* refused at synthesis with the reason (and by `#ved_u1` at `[synthesis]`, nothing left): an inner
  operation in the operand, a constant body, an 8-bit shift by 256 (`sshiftRight`, `shiftLeft`);
* accepted with the exact statement type and the standard three axioms: the plain forms, and a
  sign extension to a narrower width (the low bits, `signExtend_eq_setWidth_of_le`).
-/

namespace Tests.Ved.MapUnaryLowerCheck

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tests.Ved.U1EqLutCheck

/-! ## Refused -/

def mSextNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.map (fun x : BitVec 8 => BitVec.signExtend 16 (~~~x)) a
def fSextNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  (fun x : BitVec 8 => BitVec.signExtend 16 (~~~x)) <$> a
def mSextConst {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.map (fun _ : BitVec 8 => BitVec.signExtend 16 (5#8)) a
def fSextConst {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  (fun _ : BitVec 8 => BitVec.signExtend 16 (5#8)) <$> a
def mSshrAdd {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.map (fun x : BitVec 8 => BitVec.sshiftRight (x + 1#8) 2) a
def fSshrAdd {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x : BitVec 8 => BitVec.sshiftRight (x + 1#8) 2) <$> a
def mSshr256 {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.map (fun x : BitVec 8 => BitVec.sshiftRight x 256) a
def fSshr256 {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x : BitVec 8 => BitVec.sshiftRight x 256) <$> a
def mShl256 {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.map (fun x : BitVec 8 => BitVec.shiftLeft x 256) a
def fShl256 {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (fun x : BitVec 8 => BitVec.shiftLeft x 256) <$> a

/-- the compiler refuses `decl` with a message containing `needle`, and `#ved_u1`'s entry refuses it at
`[synthesis]` leaving no `ved_*` constant -/
def refusedSynth (decl : Name) (needle : String) : CommandElabM Unit := do
  let r ← liftTermElabM do
    try discard <| Sparkle.Compiler.Elab.synthesizeCombinational decl; pure none
    catch e => pure (some (← e.toMessageData.toString))
  match r with
  | none => throwError "{decl}: the compiler ACCEPTED it"
  | some msg =>
    unless (msg.splitOn needle).length > 1 do throwError "{decl}: the refusal does not name `{needle}`: {msg}"
  expectRefused "synthesis" decl (discard <| Tools.VedU1Entry.vedU1EntryS decl)

/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``mSextNot "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``fSextNot "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``mSextConst "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``fSextConst "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``mSshrAdd "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``fSshrAdd "applied to the lambda parameter itself"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``mSshr256 "does not fit the 8-bit operand"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``fSshr256 "does not fit the 8-bit operand"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``mShl256 "does not fit the 8-bit operand"
/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``fShl256 "does not fit the 8-bit operand"

-- the same inside `circuit do` (the map reaches `translateExprToWireApp`)
def cSextNot (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#8
    a <~ inp
    o <~ (a : Signal defaultDomain (BitVec 4)).map (fun x => BitVec.signExtend 8 (~~~x))
    return (o : Signal defaultDomain (BitVec 8))

/-- info: refused [synthesis], clean -/
#guard_msgs in
run_cmd refusedSynth ``cSextNot "applied to the lambda parameter itself"

/-! ## Accepted -/

def fSext {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  (BitVec.signExtend 16 ·) <$> a
def fSshr {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (BitVec.sshiftRight · 3) <$> a
def fShl {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  (BitVec.shiftLeft · 3) <$> a
def mSshr255 {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  Signal.map (fun x : BitVec 8 => BitVec.sshiftRight x 255) a
-- no extension: the low 4 bits
def mSextNarrow {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 4) :=
  Signal.map (BitVec.signExtend 4 ·) a

/-- info: OK Tests.Ved.MapUnaryLowerCheck.fSext.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``fSext 1
/-- info: OK Tests.Ved.MapUnaryLowerCheck.fSshr.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``fSshr 1
/-- info: OK Tests.Ved.MapUnaryLowerCheck.fShl.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``fShl 1
/-- info: OK Tests.Ved.MapUnaryLowerCheck.mSshr255.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``mSshr255 1
/-- info: OK Tests.Ved.MapUnaryLowerCheck.mSextNarrow.ved_u1 -/
#guard_msgs in
run_cmd checkPos ``mSextNarrow 1

end Tests.Ved.MapUnaryLowerCheck
