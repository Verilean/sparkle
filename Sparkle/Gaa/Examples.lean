import Sparkle.Gaa.Core

/-!
  GAA stage (b): the rule systems of the two examples, as stage (a) `Rule`
  values.  The circuits of `Sparkle/Gaa/Lower.lean` are written from these.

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

end Sparkle.Gaa.Examples
