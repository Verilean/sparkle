import Sparkle.Gaa.Core

/-!
  GAA: the rule systems of the examples, as stage (a) `Rule` values.  The circuits are
  generated from these by `gaa_circuit` (`Sparkle/Gaa/GenExamples.lean`).

  Counter: one 8-bit register `cnt`, inputs `inc`, `dec` (1 bit each);
  rules `up: inc => cnt <~ cnt + 1`, `down: dec => cnt <~ cnt - 1`;
  schedule `[up, down]`.
-/

namespace Sparkle.Gaa.Examples

open Sparkle.Gaa

/-! ## Counter -/

abbrev counterΓ : List Nat := [8]
abbrev counterΔ : List Nat := [1, 1]

def cntE : E counterΓ counterΔ 8 := E.reg ⟨0, by decide⟩
def incE : E counterΓ counterΔ 1 := E.inp ⟨0, by decide⟩
def decE : E counterΓ counterΔ 1 := E.inp ⟨1, by decide⟩

def counterUp : Rule counterΓ counterΔ :=
  Rule.ofList incE [⟨⟨0, by decide⟩, E.add cntE (E.const 1)⟩]

def counterDown : Rule counterΓ counterΔ :=
  Rule.ofList decE [⟨⟨0, by decide⟩, E.sub cntE (E.const 1)⟩]

def counterSched : List (Rule counterΓ counterΔ) := [counterUp, counterDown]

def counterInit : St counterΓ := fun _ => BitVec.ofNat _ 0

/-! ## GCD

  Two 8-bit registers `a`, `b`; inputs `load` (1 bit), `ia`, `ib` (8 bits).
  Rules, in schedule order:
  * `load : load => a <~ ia; b <~ ib`
  * `subA : b < a ∧ b ≠ 0 => a <~ a - b`
  * `subB : a ≤ b ∧ a ≠ 0 => b <~ b - a`
  All three conflict pairwise (`load` writes what `subA`/`subB` read; `subA`
  writes `a`, which `subB` reads), so priority picks one per cycle.
-/

abbrev gcdΓ : List Nat := [8, 8]
abbrev gcdΔ : List Nat := [1, 8, 8]

def gA : E gcdΓ gcdΔ 8 := E.reg ⟨0, by decide⟩
def gB : E gcdΓ gcdΔ 8 := E.reg ⟨1, by decide⟩
def gLoad : E gcdΓ gcdΔ 1 := E.inp ⟨0, by decide⟩
def gIa : E gcdΓ gcdΔ 8 := E.inp ⟨1, by decide⟩
def gIb : E gcdΓ gcdΔ 8 := E.inp ⟨2, by decide⟩

def gcdLoad : Rule gcdΓ gcdΔ :=
  Rule.ofList gLoad [⟨⟨0, by decide⟩, gIa⟩, ⟨⟨1, by decide⟩, gIb⟩]

def gcdSubA : Rule gcdΓ gcdΔ :=
  Rule.ofList (E.and (E.lt gB gA) (E.not (E.eq gB (E.const 0))))
    [⟨⟨0, by decide⟩, E.sub gA gB⟩]

def gcdSubB : Rule gcdΓ gcdΔ :=
  Rule.ofList (E.and (E.le gA gB) (E.not (E.eq gA (E.const 0))))
    [⟨⟨1, by decide⟩, E.sub gB gA⟩]

def gcdSched : List (Rule gcdΓ gcdΔ) := [gcdLoad, gcdSubA, gcdSubB]

def gcdInit : St gcdΓ := fun _ => BitVec.ofNat _ 0

/-- Return expression of the GCD circuit: `a ++ b`. -/
def gcdOut : E gcdΓ gcdΔ 16 := E.cat gA gB

/-! ## Two rules fire in one cycle

  Two 8-bit registers `a`, `b`; inputs `ea`, `eb`, `ec` (1 bit each), `d` (8 bits).
  Rules, in schedule order:
  * `incA : ea => a <~ a + d`
  * `decB : eb => b <~ b - d`
  * `clear : ec => a <~ 0; b <~ 0`
  `incA` and `decB` touch disjoint registers, so they are compatible and both fire when
  `ea` and `eb` hold.  `clear` writes what both of them read and write: it fires only
  when neither of them does (suppressed by priority).
-/

abbrev pairΓ : List Nat := [8, 8]
abbrev pairΔ : List Nat := [1, 1, 1, 8]

def pA : E pairΓ pairΔ 8 := E.reg ⟨0, by decide⟩
def pB : E pairΓ pairΔ 8 := E.reg ⟨1, by decide⟩
def pEa : E pairΓ pairΔ 1 := E.inp ⟨0, by decide⟩
def pEb : E pairΓ pairΔ 1 := E.inp ⟨1, by decide⟩
def pEc : E pairΓ pairΔ 1 := E.inp ⟨2, by decide⟩
def pD : E pairΓ pairΔ 8 := E.inp ⟨3, by decide⟩

def pairIncA : Rule pairΓ pairΔ :=
  Rule.ofList pEa [⟨⟨0, by decide⟩, E.add pA pD⟩]

def pairDecB : Rule pairΓ pairΔ :=
  Rule.ofList pEb [⟨⟨1, by decide⟩, E.sub pB pD⟩]

def pairClear : Rule pairΓ pairΔ :=
  Rule.ofList pEc [⟨⟨0, by decide⟩, E.const 0⟩, ⟨⟨1, by decide⟩, E.const 0⟩]

def pairSched : List (Rule pairΓ pairΔ) := [pairIncA, pairDecB, pairClear]

def pairInit : St pairΓ := fun _ => BitVec.ofNat _ 0

/-- Return expression: `a ++ b`. -/
def pairOut : E pairΓ pairΔ 16 := E.cat pA pB

/-! ## Minimal multi-fire

  Two 4-bit registers `a`, `b`; inputs `ea`, `eb` (1 bit each).
  Rules, in schedule order:
  * `incA : ea => a <~ a + 1`
  * `incB : eb => b <~ b + 1`
  They touch disjoint registers, so they are compatible: with `ea` and `eb` both
  set, both fire in the same cycle.  Return expression: `a ++ b` (8 bits).
-/

abbrev mfΓ : List Nat := [4, 4]
abbrev mfΔ : List Nat := [1, 1]

def mA : E mfΓ mfΔ 4 := E.reg ⟨0, by decide⟩
def mB : E mfΓ mfΔ 4 := E.reg ⟨1, by decide⟩
def mEa : E mfΓ mfΔ 1 := E.inp ⟨0, by decide⟩
def mEb : E mfΓ mfΔ 1 := E.inp ⟨1, by decide⟩

def mfIncA : Rule mfΓ mfΔ := Rule.ofList mEa [⟨⟨0, by decide⟩, E.add mA (E.const 1)⟩]
def mfIncB : Rule mfΓ mfΔ := Rule.ofList mEb [⟨⟨1, by decide⟩, E.add mB (E.const 1)⟩]

def mfSched : List (Rule mfΓ mfΔ) := [mfIncA, mfIncB]

def mfInit : St mfΓ := fun _ => BitVec.ofNat _ 0

def mfOut : E mfΓ mfΔ 8 := E.cat mA mB

end Sparkle.Gaa.Examples
