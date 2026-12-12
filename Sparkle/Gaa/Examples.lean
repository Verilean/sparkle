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

end Sparkle.Gaa.Examples
