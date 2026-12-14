/-
  GAA unit D tests: the controls of notes/gaa/ports-design.md §6 on concrete
  small rule systems (x = y = z = 0 at the start), and `#gaa_assert_axioms` (allowlist, fails the build) for the
  main theorems.  One block per control, named as in the table.
-/
import Sparkle.Gaa.PortsTheorems
import Sparkle.Gaa.Examples
import Sparkle.Gaa.AxiomCheck

namespace Sparkle.Gaa.PTest
open Sparkle.Gaa

abbrev G : List Nat := [8, 8, 8]   -- x, y, z
abbrev X : Fin G.length := ⟨0, by decide⟩
abbrev Y : Fin G.length := ⟨1, by decide⟩
abbrev Z : Fin G.length := ⟨2, by decide⟩

def noIn : In [] := fun j => j.elim0
/-- Start state with `x = a`, `y = b`, `z = 0`. -/
def st (a b : Nat) : St G
  | ⟨0, _⟩ => BitVec.ofNat _ a
  | ⟨1, _⟩ => BitVec.ofNat _ b
  | ⟨2, _⟩ => BitVec.ofNat _ 0
def s0 : St G := st 0 0

abbrev R := RuleP G []
def tt : EP G [] 1 := .const 1
def ff : EP G [] 1 := .const 0
def rd (p : Port) (i : Fin G.length) : EP G [] (G.get i) := .regAt p i
def c (n : Nat) : EP G [] 8 := .const n

/-- (number fired, x, y, z) after one cycle from `s`. -/
def obsFrom (s : St G) (sched : List R) : Nat × BitVec 8 × BitVec 8 × BitVec 8 :=
  ((firedP sched s noIn).length, cycleP sched s noIn X, cycleP sched s noIn Y,
    cycleP sched s noIn Z)
def obs (sched : List R) := obsFrom s0 sched

/-- The same observables of the stage (a) serial run of the erased rules. -/
def serObs (sched : List R) : BitVec 8 × BitVec 8 × BitVec 8 :=
  (serial noIn (sched.map RuleP.erase) s0 X, serial noIn (sched.map RuleP.erase) s0 Y,
    serial noIn (sched.map RuleP.erase) s0 Z)

/-! ### port-0 snapshot: a: x:=1@0; b: y := x@0 -/
def snA : R := .ofList tt [⟨X, .p0, c 1⟩]
def snB : R := .ofList tt [⟨Y, .p0, rd .p0 X⟩]
example : obs [snA, snB] = (1, 1#8, 0#8, 0#8) := by decide +kernel   -- b does not fire
example : serObs [snA] = (1#8, 0#8, 0#8) := by decide +kernel         -- = serial [a]
example : serObs [snA, snB] = (1#8, 1#8, 0#8) := by decide +kernel    -- serial a;b (y=1) not claimed

/-! ### forwarded value: a: x:=1@0; b: y := x@1 @0 -/
def fvB : R := .ofList tt [⟨Y, .p0, rd .p1 X⟩]
example : obs [snA, fvB] = (2, 1#8, 1#8, 0#8) := by decide +kernel
example : serObs [snA, fvB] = (1#8, 1#8, 0#8) := by decide +kernel   -- = serial a; b

/-! ### forwarded guard: a: x:=1@0; b: when x@1 == 1 => y := 2 -/
def fgB : R := .ofList (.eq (rd .p1 X) (c 1)) [⟨Y, .p0, c 2⟩]
example : obs [snA, fgB] = (2, 1#8, 2#8, 0#8) := by decide +kernel
-- the stage (a) `fired` would not fire b
example : (fired [snA.erase, fgB.erase] s0 noIn).length = 1 := by decide +kernel

/-! ### unfired earlier write: a: when false => x:=1@0; b: y := x@1 -/
def ufA : R := .ofList ff [⟨X, .p0, c 1⟩]
def ufB : R := .ofList tt [⟨Y, .p0, rd .p1 X⟩]
example : obs [ufA, ufB] = (1, 0#8, 0#8, 0#8) := by decide +kernel
example : (runLog s0 noIn Log.empty [ufA]).w0 X = none := by decide +kernel   -- a leaves no log
example : (runLog s0 noIn Log.empty [ufA]).R1 X = false := by decide +kernel
-- b sees x = 0 (a different start shows the view is the start state)
example : obsFrom (st 9 0) [ufA, ufB] = (1, 9#8, 9#8, 0#8) := by
  decide +kernel

/-! ### ordered multiple writes: a: x:=1@0; b: x := x@1 + 1 @1 -/
def omB : R := .ofList tt [⟨X, .p1, .add (rd .p1 X) (c 1)⟩]
example : obs [snA, omB] = (2, 2#8, 0#8, 0#8) := by decide +kernel

/-! ### wrong order refused: a: x:=1@1; b: x:=2@0 -/
def woA : R := .ofList tt [⟨X, .p1, c 1⟩]
def woB : R := .ofList tt [⟨X, .p0, c 2⟩]
example : obs [woA, woB] = (1, 1#8, 0#8, 0#8) := by decide +kernel

/-! ### two port-0 writes: a: x:=1@0; b: x:=2@0 -/
example : obs [snA, woB] = (1, 1#8, 0#8, 0#8) := by decide +kernel

/-! ### port-0 write after port-1 read: a: y := x@1; b: x:=1@0 -/
def prA : R := .ofList tt [⟨Y, .p0, rd .p1 X⟩]
def prB : R := .ofList tt [⟨X, .p0, c 1⟩]
example : obs [prA, prB] = (1, 0#8, 0#8, 0#8) := by decide +kernel
example : (runLog s0 noIn Log.empty [prA]).R1 X = true := by decide +kernel

/-! ### reverse dependency: same rules, scheduled [a, b] -/
example : cycleP [prA, prB] s0 noIn Y = 0#8 := by decide +kernel     -- a sees x = 0
example : obsFrom (st 4 0) [prA, prB] = (1, 4#8, 4#8, 0#8) := by
  decide +kernel                                                     -- a sees the start x, b blocked

/-! ### T1P non-commutation: a: y := x@0; b: x := 1@0 -/
def ncA : R := .ofList tt [⟨Y, .p0, rd .p0 X⟩]
example : obs [ncA, prB] = (2, 1#8, 0#8, 0#8) := by decide +kernel
example : serObs [ncA, prB] = (1#8, 0#8, 0#8) := by decide +kernel   -- = serial a; b

/-! ### read1 after W1: a: x:=1@1; b: y := x@1 -/
example : obs [woA, prA] = (1, 1#8, 0#8, 0#8) := by decide +kernel

/-! ### read0 after W1: a: x:=1@1; b: y := x@0 -/
example : obs [woA, snB] = (1, 1#8, 0#8, 0#8) := by decide +kernel

/-! ### two W1: a: x:=1@1; b: x:=2@1 -/
def twB : R := .ofList tt [⟨X, .p1, c 2⟩]
example : obs [woA, twB] = (1, 1#8, 0#8, 0#8) := by decide +kernel

/-! ### failed check leaves no log: a: x:=1@1; b: y := x@0; z:=1@0; c: z:=2@0 -/
def flB : R := .ofList tt [⟨Y, .p0, rd .p0 X⟩, ⟨Z, .p0, c 1⟩]
def flC : R := .ofList tt [⟨Z, .p0, c 2⟩]
example : obs [woA, flB, flC] = (2, 1#8, 0#8, 2#8) := by decide +kernel
example : (runLog s0 noIn Log.empty [woA, flB]).w0 Z = none := by decide +kernel

/-! ### own write invisible: a: x := x@1 + 1 @0; y := x@1 @0 -/
def owA : R := .ofList tt [⟨X, .p0, .add (rd .p1 X) (c 1)⟩, ⟨Y, .p0, rd .p1 X⟩]
example : obs [owA] = (1, 1#8, 0#8, 0#8) := by decide +kernel         -- y = old x
example : obsFrom (st 5 0) [owA] = (1, 6#8, 5#8, 0#8) := by
  decide +kernel

/-! ### mixed ports in one rule: a: x:=5@0; b: y := x@0 + x@1 -/
def mxB : R := .ofList tt [⟨Y, .p0, .add (rd .p0 X) (rd .p1 X)⟩]
def mxA : R := .ofList tt [⟨X, .p0, c 5⟩]
example : obs [mxA, mxB] = (1, 5#8, 0#8, 0#8) := by decide +kernel   -- b does not fire
example : obsFrom (st 3 0) [mxB] = (1, 3#8, 6#8, 0#8) := by
  decide +kernel                                                     -- a absent: y = 2·x

/-! ### output observation time: a: x:=1@0, ret = x -/
def ret : E G [] 8 := .reg X
example : ret.denote s0 noIn = 0#8 := by decide +kernel               -- t = 0
example : ret.denote (cycleP [snA] s0 noIn) noIn = 1#8 := by decide +kernel   -- t = 1
-- the forwarded value is not an output: during cycle 0 `x` read at port 1 is 1, `ret` still 0
example : (EP.regAt (Γ := G) (Δ := []) .p1 X).denote (Log.view (runLog s0 noIn Log.empty [snA]) s0) noIn
    = 1#8 := by decide +kernel

/-! ### compat: lifted stage (a) rules -/

-- CoreTest: never-fire rules a, b, c over [x, y]
abbrev XG : List Nat := [8, 8]
def ra : Rule XG [] := Rule.ofList (.const 1) [⟨⟨0, by decide⟩, .const 1⟩]
def rb : Rule XG [] :=
  Rule.ofList (.const 1) [⟨⟨0, by decide⟩, .const 2⟩, ⟨⟨1, by decide⟩, .const 1⟩]
def rc : Rule XG [] := Rule.ofList (.const 1) [⟨⟨1, by decide⟩, .const 2⟩]
def xs0 : St XG := fun _ => BitVec.ofNat _ 0
def xobs (f : St XG) : BitVec 8 × BitVec 8 := (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
example : xobs (cycleP ([ra, rb, rc].map Rule.lift0) xs0 noIn) = (1#8, 2#8) := by decide +kernel
example : xobs (cycle [ra, rb, rc] xs0 noIn) = (1#8, 2#8) := by decide +kernel
example : (firedP ([ra, rb, rc].map Rule.lift0) xs0 noIn).length
    = (fired [ra, rb, rc] xs0 noIn).length := by decide +kernel
example : cycleP ([ra, rb, rc].map Rule.lift0) xs0 noIn = cycle [ra, rb, rc] xs0 noIn :=
  (Compat _ _ _).2

-- the stage (a) counter, lifted
open Sparkle.Gaa.Examples in
def cin (a b : Bool) : In counterΔ
  | ⟨0, _⟩ => if a then 1#1 else 0#1
  | ⟨1, _⟩ => if b then 1#1 else 0#1
open Sparkle.Gaa.Examples in
def cst (n : Nat) : St counterΓ := fun _ => BitVec.ofNat _ n
open Sparkle.Gaa.Examples in
def ccmp (n : Nat) (a b : Bool) : Bool :=
  (firedP (counterSched.map Rule.lift0) (cst n) (cin a b)).length
      == (fired counterSched (cst n) (cin a b)).length &&
    cycleP (counterSched.map Rule.lift0) (cst n) (cin a b) ⟨0, by decide⟩
      == cycle counterSched (cst n) (cin a b) ⟨0, by decide⟩
open Sparkle.Gaa.Examples in
example : ccmp 5 true true && ccmp 5 true false && ccmp 5 false true && ccmp 5 false false
    && ccmp 255 true false && ccmp 0 false true = true := by decide +kernel
open Sparkle.Gaa.Examples in
example (s : St counterΓ) (x : In counterΔ) :
    cycleP (counterSched.map Rule.lift0) s x = cycle counterSched s x := (Compat _ _ _).2

-- the stage (a) GCD, lifted
open Sparkle.Gaa.Examples in
def gin (l : Bool) (a b : Nat) : In gcdΔ
  | ⟨0, _⟩ => if l then 1#1 else 0#1
  | ⟨1, _⟩ => BitVec.ofNat _ a
  | ⟨2, _⟩ => BitVec.ofNat _ b
open Sparkle.Gaa.Examples in
def gst (a b : Nat) : St gcdΓ
  | ⟨0, _⟩ => BitVec.ofNat _ a
  | ⟨1, _⟩ => BitVec.ofNat _ b
open Sparkle.Gaa.Examples in
def gcmp (a b : Nat) (l : Bool) : Bool :=
  (firedP (gcdSched.map Rule.lift0) (gst a b) (gin l 7 9)).length
      == (fired gcdSched (gst a b) (gin l 7 9)).length &&
    cycleP (gcdSched.map Rule.lift0) (gst a b) (gin l 7 9) ⟨0, by decide⟩
      == cycle gcdSched (gst a b) (gin l 7 9) ⟨0, by decide⟩ &&
    cycleP (gcdSched.map Rule.lift0) (gst a b) (gin l 7 9) ⟨1, by decide⟩
      == cycle gcdSched (gst a b) (gin l 7 9) ⟨1, by decide⟩
open Sparkle.Gaa.Examples in
example : gcmp 12 18 false && gcmp 18 12 false && gcmp 12 12 false && gcmp 0 5 false
    && gcmp 12 18 true && gcmp 0 0 true = true := by decide +kernel
open Sparkle.Gaa.Examples in
example (s : St gcdΓ) (x : In gcdΔ) :
    firedP (gcdSched.map Rule.lift0) s x = (fired gcdSched s x).map Rule.lift0 :=
  (Compat _ _ _).1

example (r : Rule XG []) : r.lift0.erase = r := erase_lift0 r

/-! ### Axioms -/

#gaa_assert_axioms T1P
#gaa_assert_axioms T2P
#gaa_assert_axioms T3P
#gaa_assert_axioms Compat
#gaa_assert_axioms erase_lift0
#gaa_assert_axioms visit_steps

end Sparkle.Gaa.PTest
