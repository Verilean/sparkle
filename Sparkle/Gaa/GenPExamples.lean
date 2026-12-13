import Sparkle.Gaa.GenPCmd

/-!
  GAA unit D (part 2): port-annotated example systems, circuits made by `gaa_circuitP`.

  * `fwd` (forwarded value and forwarded guard): two 4-bit registers `x`, `y`, input `k` (4 bit),
    `a : x := x@0 + 1 @0`, `b : when x@1 == k => y := x@1 @0`.  `b` reads the value `a` writes in the
    same cycle (port 1), both in its guard and in its right-hand side.  Output `x ++ y`.
  * `ow` (ordered writes W0 then W1 on one register): one 4-bit register `x`, inputs `ea`, `eb`,
    `a : ea => x := x@0 + 1 @0`, `b : eb => x := x@1 + x@1 @1`.  Both fire: `x := 2 (x + 1)`.
    Output `x`.
-/

namespace Sparkle.Gaa.GenPExamples

open Sparkle.Gaa Sparkle.Gaa.Gen

/-! ### fwd -/

abbrev fwdΓ : List Nat := [4, 4]
abbrev fwdΔ : List Nat := [4]

def fX0 : EP fwdΓ fwdΔ 4 := EP.regAt .p0 ⟨0, by decide⟩
def fX1 : EP fwdΓ fwdΔ 4 := EP.regAt .p1 ⟨0, by decide⟩
def fK : EP fwdΓ fwdΔ 4 := EP.inp ⟨0, by decide⟩

def fwdA : RuleP fwdΓ fwdΔ :=
  RuleP.ofList (EP.const 1) [⟨⟨0, by decide⟩, .p0, EP.add fX0 (EP.const 1)⟩]

def fwdB : RuleP fwdΓ fwdΔ :=
  RuleP.ofList (EP.eq fX1 fK) [⟨⟨1, by decide⟩, .p0, fX1⟩]

def fwdOut : E fwdΓ fwdΔ 8 := E.cat (E.reg ⟨0, by decide⟩) (E.reg ⟨1, by decide⟩)

def fwdSys : SysP fwdΓ fwdΔ 8 := ⟨fun _ => BitVec.ofNat _ 0, [fwdA, fwdB], fwdOut⟩

gaa_circuitP fwdSig (k) := fwdSys

/-! ### ow -/

abbrev owΓ : List Nat := [4]
abbrev owΔ : List Nat := [1, 1]

def oX0 : EP owΓ owΔ 4 := EP.regAt .p0 ⟨0, by decide⟩
def oX1 : EP owΓ owΔ 4 := EP.regAt .p1 ⟨0, by decide⟩

def owA : RuleP owΓ owΔ :=
  RuleP.ofList (EP.inp ⟨0, by decide⟩) [⟨⟨0, by decide⟩, .p0, EP.add oX0 (EP.const 1)⟩]

def owB : RuleP owΓ owΔ :=
  RuleP.ofList (EP.inp ⟨1, by decide⟩) [⟨⟨0, by decide⟩, .p1, EP.add oX1 oX1⟩]

def owOut : E owΓ owΔ 4 := E.reg ⟨0, by decide⟩

def owSys : SysP owΓ owΔ 4 := ⟨fun _ => BitVec.ofNat _ 0, [owA, owB], owOut⟩

gaa_circuitP owSig (ea eb) := owSys

end Sparkle.Gaa.GenPExamples
