/-
  GAA unit E: the two-stage pipeline at the `cycleP` level (`notes/gaa/methods-design.md` §6.4).

  The flattened rules `rO`, `rS`, `rI` (`MethodsPipe.lean`) are visited in the order
  `[output, stage1, input]`.  This file computes, from the port tables, which rules fire and the
  next state, then proves the queue statements.  The circuit statements follow from T4P in
  `MethodsPipeCircuit.lean`.
-/
import Sparkle.Gaa.MethodsPipe

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.Gaa.Methods.Pipe
open Sparkle.Gaa Sparkle.Gaa.Methods.FifoT

variable (s : St ΓP) (x : In ΔP)

/-! ### Typed accessors -/

def cnt1 (s : St ΓP) : BitVec 3 := s ⟨1, by decide⟩
def cnt2 (s : St ΓP) : BitVec 3 := s ⟨7, by decide⟩
def xIV (x : In ΔP) : BitVec 1 := x iInValid
def xID (x : In ΔP) : BitVec 32 := x iInData
def xOR (x : In ΔP) : BitVec 1 := x iOutReady

/-! ### The events, from the cycle-start state -/

/-- `output` fires: `outReady` and `f2` not empty. -/
def oF (s : St ΓP) (x : In ΔP) : Bool :=
  decide ((xOR x &&& ~~~(if cnt2 s = 0#3 then 1#1 else 0#1)) = 1#1)

/-- `count2` as `stage1` sees it (after `output`'s `deq`). -/
def cnt2' (s : St ΓP) (x : In ΔP) : BitVec 3 := if oF s x then cnt2 s - 1#3 else cnt2 s

/-- `stage1` fires: `f1` not empty and `f2` not full after `output`. -/
def sF (s : St ΓP) (x : In ΔP) : Bool := decide (cnt2' s x ≠ 4#3 ∧ cnt1 s ≠ 0#3)

/-- `count1` as `input` sees it (after `stage1`'s `deq`). -/
def cnt1' (s : St ΓP) (x : In ΔP) : BitVec 3 := if sF s x then cnt1 s - 1#3 else cnt1 s

/-- `input` fires: `inValid` and `f1` not full after `stage1`. -/
def iF (s : St ΓP) (x : In ΔP) : Bool :=
  decide ((xIV x &&& ~~~(if cnt1' s x = 4#3 then 1#1 else 0#1)) = 1#1)

/-! ### The logs the rules see -/

def L1 (s : St ΓP) (x : In ΔP) : Log ΓP := if oF s x then rO.upd Log.empty s x else Log.empty
def L2 (s : St ΓP) (x : In ΔP) : Log ΓP := if sF s x then rS.upd (L1 s x) s x else L1 s x
def L3 (s : St ΓP) (x : In ΔP) : Log ΓP := if iF s x then rI.upd (L2 s x) s x else L2 s x

/-! ### Which rules fire -/

theorem rO_check : rO.check Log.empty = true := by decide +kernel
theorem rO_guardV : rO.guardV Log.empty s x = oF s x := rfl
theorem rO_fires : rO.fires Log.empty s x = oF s x := by
  rw [RuleP.fires, rO_guardV, rO_check, Bool.and_true]

theorem rS_check_L1 : rS.check (L1 s x) = true := by
  unfold L1
  split
  · rfl
  · decide +kernel

theorem rS_guardV_L1 : rS.guardV (L1 s x) s x = sF s x := by
  unfold L1 sF cnt2'
  by_cases h : oF s x = true
  · simp only [h, ite_true]
    show decide ((1#1 &&& (~~~(if cnt2 s - 1#3 = 4#3 then 1#1 else 0#1) &&&
      (~~~(if cnt1 s = 0#3 then 1#1 else 0#1) &&& ~~~(if cnt1 s = 0#3 then 1#1 else 0#1)))) = 1#1) = _
    generalize cnt2 s - 1#3 = a
    generalize cnt1 s = b
    revert a b; decide +kernel
  · simp only [h, Bool.false_eq_true, ite_false]
    show decide ((1#1 &&& (~~~(if cnt2 s = 4#3 then 1#1 else 0#1) &&&
      (~~~(if cnt1 s = 0#3 then 1#1 else 0#1) &&& ~~~(if cnt1 s = 0#3 then 1#1 else 0#1)))) = 1#1) = _
    generalize cnt2 s = a
    generalize cnt1 s = b
    revert a b; decide +kernel

theorem rS_fires_L1 : rS.fires (L1 s x) s x = sF s x := by
  rw [RuleP.fires, rS_guardV_L1, rS_check_L1, Bool.and_true]

theorem rI_check_L2 : rI.check (L2 s x) = true := by
  unfold L2 L1
  split <;> split <;> first | rfl | decide +kernel

theorem rI_guardV_L2 : rI.guardV (L2 s x) s x = iF s x := by
  unfold L2 iF cnt1'
  by_cases h : sF s x = true
  · simp only [h, ite_true]
    show decide ((xIV x &&& ~~~(if cnt1 s - 1#3 = 4#3 then 1#1 else 0#1)) = 1#1) = _
    rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    show decide ((xIV x &&& ~~~(if (L1 s x).view1 s ⟨1, by decide⟩ = 4#3 then 1#1 else 0#1)) = 1#1) = _
    unfold L1
    by_cases ho : oF s x = true
    · simp only [ho, ite_true]; rfl
    · simp only [ho, Bool.false_eq_true, ite_false]; rfl

theorem rI_fires_L2 : rI.fires (L2 s x) s x = iF s x := by
  rw [RuleP.fires, rI_guardV_L2, rI_check_L2, Bool.and_true]

/-- The log at the end of the visit. -/
theorem runLog_sched : runLog s x Log.empty sched = L3 s x := by
  have e1 : (if rO.fires Log.empty s x then rO.upd Log.empty s x else Log.empty) = L1 s x := by
    rw [rO_fires]; rfl
  have e2 : (if rS.fires (L1 s x) s x then rS.upd (L1 s x) s x else L1 s x) = L2 s x := by
    rw [rS_fires_L1]; rfl
  have e3 : (if rI.fires (L2 s x) s x then rI.upd (L2 s x) s x else L2 s x) = L3 s x := by
    rw [rI_fires_L2]; rfl
  simp only [runLog, sched, e1, e2, e3]

theorem cycle_L3 : cycleP sched s x = (L3 s x).commit s := by
  unfold cycleP; rw [runLog_sched]

/-- The rules that fire, in order. -/
theorem firedP_sched : firedP sched s x =
    (if oF s x then [rO] else []) ++ (if sF s x then [rS] else []) ++ (if iF s x then [rI] else []) := by
  have rS_A : oF s x = true → rS.fires (rO.upd Log.empty s x) s x = sF s x := fun h => by
    have := rS_fires_L1 s x; simpa [L1, h] using this
  have rS_B : oF s x = false → rS.fires Log.empty s x = sF s x := fun h => by
    have := rS_fires_L1 s x; simpa [L1, h] using this
  have rI_AA : oF s x = true → sF s x = true →
      rI.fires (rS.upd (rO.upd Log.empty s x) s x) s x = iF s x := fun h h' => by
    have := rI_fires_L2 s x; simpa [L2, L1, h, h'] using this
  have rI_AB : oF s x = true → sF s x = false → rI.fires (rO.upd Log.empty s x) s x = iF s x :=
    fun h h' => by
      have := rI_fires_L2 s x; simpa [L2, L1, h, h'] using this
  have rI_BA : oF s x = false → sF s x = true → rI.fires (rS.upd Log.empty s x) s x = iF s x :=
    fun h h' => by
      have := rI_fires_L2 s x; simpa [L2, L1, h, h'] using this
  have rI_BB : oF s x = false → sF s x = false → rI.fires Log.empty s x = iF s x :=
    fun h h' => by
      have := rI_fires_L2 s x; simpa [L2, L1, h, h'] using this
  unfold firedP sched
  cases hO : oF s x <;> cases hS : sF s x <;> cases hI : iF s x <;>
    simp [firedFrom, rO_fires, hO, hS, hI, rS_A, rS_B, rI_AA, rI_AB, rI_BA, rI_BB]

/-! ### The next state -/

/-- The state after one cycle: `f1` after `stage1`'s `deq` and `input`'s `enq`, `f2` after `output`'s
`deq` and `stage1`'s `enq` of `g (head f1)`. -/
def nextP (s : St ΓP) (x : In ΔP) : St ΓP
  | ⟨0, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨0, by decide⟩
  | ⟨1, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨1, by decide⟩
  | ⟨2, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨2, by decide⟩
  | ⟨3, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨3, by decide⟩
  | ⟨4, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨4, by decide⟩
  | ⟨5, _⟩ => nextG (sF s x) (iF s x) (xID x) (half ρ1 s) ⟨5, by decide⟩
  | ⟨6, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨0, by decide⟩
  | ⟨7, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨1, by decide⟩
  | ⟨8, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨2, by decide⟩
  | ⟨9, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨3, by decide⟩
  | ⟨10, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨4, by decide⟩
  | ⟨11, _⟩ => nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) ⟨5, by decide⟩

set_option maxHeartbeats 8000000 in
theorem cycleP_sched : cycleP sched s x = nextP s x := by
  rw [cycle_L3]
  rcases Bool.eq_false_or_eq_true (oF s x) with hO | hO <;>
  rcases Bool.eq_false_or_eq_true (sF s x) with hS | hS <;>
  rcases Bool.eq_false_or_eq_true (iF s x) with hI | hI <;>
  (simp only [L3, L2, L1, hO, hS, hI, ↓reduceIte, Bool.false_eq_true]
   funext i
   match i with
   | ⟨0, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨1, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨2, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨3, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨4, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨5, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨6, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨7, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨8, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨9, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨10, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl)
   | ⟨11, _⟩ => (simp only [nextP, hO, hS, hI, ↓reduceIte, Bool.false_eq_true] <;> rfl))

/-! ### The two FIFOs after one cycle -/

theorem half1_cycle : half ρ1 (cycleP sched s x) = nextG (sF s x) (iF s x) (xID x) (half ρ1 s) := by
  rw [cycleP_sched]
  funext k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

theorem half2_cycle : half ρ2 (cycleP sched s x) =
    nextG (oF s x) (sF s x) (gFun (firstVal (half ρ1 s))) (half ρ2 s) := by
  rw [cycleP_sched]
  funext k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

/-- The representation invariant of both FIFOs. -/
def Inv (s : St ΓP) : Prop := cnt1 s ≤ 4#3 ∧ cnt2 s ≤ 4#3

theorem cc_half1 : cc (half ρ1 s) = cnt1 s := rfl
theorem cc_half2 : cc (half ρ2 s) = cnt2 s := rfl

theorem sF_ne : sF s x = true → cnt1 s ≠ 0#3 ∧ cnt2' s x ≠ 4#3 := by
  simp [sF]; intro a b; exact ⟨b, a⟩

theorem oF_ne : oF s x = true → cnt2 s ≠ 0#3 := by
  unfold oF
  generalize xOR x = a
  generalize cnt2 s = c
  revert a c; decide +kernel

theorem iF_ne : iF s x = true → cnt1' s x ≠ 4#3 := by
  unfold iF
  generalize xIV x = a
  generalize cnt1' s x = c
  revert a c; decide +kernel

/-- One cycle preserves the invariant. -/
theorem inv_cycle (h : Inv s) : Inv (cycleP sched s x) := by
  obtain ⟨h1, h2⟩ := h
  have e1 := half1_cycle s x
  have e2 := half2_cycle s x
  have n1 := (sF_ne s x)
  have n2 := oF_ne s x
  have n3 := iF_ne s x
  constructor
  · have := inv_nextG (half ρ1 s) (xID x) (sF s x) (iF s x) h1 (fun h => n1 h |>.1)
      (fun h => by
        have := n3 h
        simpa [cnt1', cc_half1] using this)
    rw [← e1] at this
    exact this
  · have := inv_nextG (half ρ2 s) (gFun (firstVal (half ρ1 s))) (oF s x) (sF s x) h2 n2
      (fun h => by
        have := (n1 h).2
        simpa [cnt2', cc_half2] using this)
    rw [← e2] at this
    exact this

end Sparkle.Gaa.Methods.Pipe
