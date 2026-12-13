import Sparkle.Gaa.Fifo
import Sparkle.Gaa.PortsTheorems

namespace Sparkle.Gaa.Fifo
open Sparkle.Gaa

variable (s : St Γ) (x : In Δ)

theorem deq_check : deqRule.check Log.empty = true := by decide +kernel
theorem enq_check_empty : enqRule.check Log.empty = true := by decide +kernel
theorem enq_check_deq : enqRule.check (deqRule.upd Log.empty s x) = true := by rfl
theorem deq_guardV : deqRule.guardV Log.empty s x = deqOk s x := by rfl
theorem deq_ne_enq : deqRule ≠ enqRule := fun h => by
  have := congrArg (fun r : R => (r.writes H).isSome) h
  revert this; decide +kernel

/-- Typed accessors (the widths are `Γ.get` / `Δ.get` redexes otherwise). -/
def xEV (x : In Δ) : BitVec 1 := x iEnqValid
def xED (x : In Δ) : BitVec 32 := x iEnqData
def xDR (x : In Δ) : BitVec 1 := x iDeqReady
def sH (s : St Γ) : BitVec 2 := s H
def sC (s : St Γ) : BitVec 3 := s C

theorem enq_guardV_empty : enqRule.guardV Log.empty s x =
    decide ((xEV x &&& ~~~(if sC s = 4#3 then 1#1 else 0#1)) = 1#1) := by rfl
theorem enq_guardV_deq : enqRule.guardV (deqRule.upd Log.empty s x) s x =
    decide ((xEV x &&& ~~~(if sC s - 1#3 = 4#3 then 1#1 else 0#1)) = 1#1) := by rfl
theorem deqOk_eq : deqOk s x = decide ((xDR x &&& ~~~(if sC s = 0#3 then 1#1 else 0#1)) = 1#1) := by rfl
theorem enqOk_eq : enqOk s x =
    decide ((xEV x &&& (~~~(if sC s = 4#3 then 1#1 else 0#1) ||| xDR x)) = 1#1) := by rfl

theorem enq_fires_deq (hC : sC s ≤ 4#3) (h : deqOk s x = true) :
    enqRule.fires (deqRule.upd Log.empty s x) s x = enqOk s x := by
  rw [RuleP.fires, enq_guardV_deq, enq_check_deq, enqOk_eq]
  rw [deqOk_eq] at h
  generalize xEV x = a at *
  generalize xDR x = b at *
  generalize sC s = c at *
  simp only [Bool.and_true] at *
  revert a b c
  decide +kernel

theorem deq_fires : deqRule.fires Log.empty s x = deqOk s x := by
  rw [RuleP.fires, deq_check, Bool.and_true]; rfl

theorem enq_fires_nodeq (h : deqOk s x = false) :
    enqRule.fires Log.empty s x = enqOk s x := by
  rw [RuleP.fires, enq_guardV_empty, enq_check_empty, enqOk_eq]
  rw [deqOk_eq] at h
  generalize xEV x = a at *
  generalize xDR x = b at *
  generalize sC s = c at *
  simp only [Bool.and_true] at *
  revert a b c
  decide +kernel

theorem firedP_eq (hC : sC s ≤ 4#3) :
    firedP fifoSched s x = (if deqOk s x then [deqRule] else []) ++
      (if enqOk s x then [enqRule] else []) := by
  unfold firedP fifoSched
  by_cases hd : deqOk s x = true
  · simp [firedFrom, deq_fires, hd, enq_fires_deq s x hC hd]
  · have hd' : deqOk s x = false := by simpa using hd
    simp [firedFrom, deq_fires, hd', enq_fires_nodeq s x hd']

/-! ### The cycle, explicitly -/

/-- `head` and `count` as `enq` sees them (port 1): after the `deq` of the cycle. -/
def hd1 (s : St Γ) (x : In Δ) : BitVec 2 := if deqOk s x then sH s + 1#2 else sH s
def c1 (s : St Γ) (x : In Δ) : BitVec 3 := if deqOk s x then sC s - 1#3 else sC s
def idx (s : St Γ) (x : In Δ) : BitVec 2 := hd1 s x + (c1 s x).extractLsb' 0 2

def nextS (s : St Γ) (x : In Δ) : St Γ
  | ⟨0, _⟩ => hd1 s x
  | ⟨1, _⟩ => if enqOk s x then c1 s x + 1#3 else c1 s x
  | ⟨2, _⟩ => if enqOk s x then (if (if idx s x = 0#2 then 1#1 else 0#1) = 1#1 then xED x else s D0) else s D0
  | ⟨3, _⟩ => if enqOk s x then (if (if idx s x = 1#2 then 1#1 else 0#1) = 1#1 then xED x else s D1) else s D1
  | ⟨4, _⟩ => if enqOk s x then (if (if idx s x = 2#2 then 1#1 else 0#1) = 1#1 then xED x else s D2) else s D2
  | ⟨5, _⟩ => if enqOk s x then (if (if idx s x = 3#2 then 1#1 else 0#1) = 1#1 then xED x else s D3) else s D3

theorem cycle_eq (hC : sC s ≤ 4#3) : cycleP fifoSched s x = nextS s x := by
  unfold cycleP fifoSched
  have key : ∀ i, (runLog s x Log.empty [deqRule, enqRule]).commit s i = nextS s x i := by
    by_cases hd : deqOk s x = true
    · by_cases he : enqOk s x = true
      · simp only [runLog, deq_fires, hd, enq_fires_deq s x hC hd, he, ite_true]
        intro i
        match i with
        | ⟨0, _⟩ => simp only [nextS, hd1, hd, ite_true]; rfl
        | ⟨1, _⟩ => simp only [nextS, c1, hd, he, ite_true]; rfl
        | ⟨2, _⟩ => simp only [nextS, idx, hd1, c1, hd, he, ite_true]; rfl
        | ⟨3, _⟩ => simp only [nextS, idx, hd1, c1, hd, he, ite_true]; rfl
        | ⟨4, _⟩ => simp only [nextS, idx, hd1, c1, hd, he, ite_true]; rfl
        | ⟨5, _⟩ => simp only [nextS, idx, hd1, c1, hd, he, ite_true]; rfl
      · have he' : enqOk s x = false := by simpa using he
        simp only [runLog, deq_fires, hd, enq_fires_deq s x hC hd, he', ite_true,
          Bool.false_eq_true, ite_false]
        intro i
        match i with
        | ⟨0, _⟩ => simp only [nextS, hd1, hd, ite_true]; rfl
        | ⟨1, _⟩ => simp only [nextS, c1, hd, he', ite_true, Bool.false_eq_true, ite_false]; rfl
        | ⟨2, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨3, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨4, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨5, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
    · have hd' : deqOk s x = false := by simpa using hd
      by_cases he : enqOk s x = true
      · simp only [runLog, deq_fires, hd', enq_fires_nodeq s x hd', he, Bool.false_eq_true,
          ite_false, ite_true]
        intro i
        match i with
        | ⟨0, _⟩ => simp only [nextS, hd1, hd', Bool.false_eq_true, ite_false]; rfl
        | ⟨1, _⟩ => simp only [nextS, c1, hd', he, ite_true, Bool.false_eq_true, ite_false]; rfl
        | ⟨2, _⟩ => simp only [nextS, idx, hd1, c1, hd', he, ite_true, Bool.false_eq_true, ite_false]; rfl
        | ⟨3, _⟩ => simp only [nextS, idx, hd1, c1, hd', he, ite_true, Bool.false_eq_true, ite_false]; rfl
        | ⟨4, _⟩ => simp only [nextS, idx, hd1, c1, hd', he, ite_true, Bool.false_eq_true, ite_false]; rfl
        | ⟨5, _⟩ => simp only [nextS, idx, hd1, c1, hd', he, ite_true, Bool.false_eq_true, ite_false]; rfl
      · have he' : enqOk s x = false := by simpa using he
        simp only [runLog, deq_fires, hd', enq_fires_nodeq s x hd', he', Bool.false_eq_true,
          ite_false]
        intro i
        match i with
        | ⟨0, _⟩ => simp only [nextS, hd1, hd', Bool.false_eq_true, ite_false]; rfl
        | ⟨1, _⟩ => simp only [nextS, c1, hd', he', Bool.false_eq_true, ite_false]; rfl
        | ⟨2, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨3, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨4, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
        | ⟨5, _⟩ => simp only [nextS, he', Bool.false_eq_true, ite_false]; rfl
  funext i
  exact key i
