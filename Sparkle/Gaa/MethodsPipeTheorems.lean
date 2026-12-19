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

/-- Three rules visited in order: which of them fire, from the firing values of each one in the logs it can see.
Stated for any rule set (no `simp` on the concrete pipeline terms, which older Lean versions do not rewrite). -/
theorem firedFrom_three {Γ Δ : List Nat} {s : St Γ} {x : In Δ} {r1 r2 r3 : RuleP Γ Δ} {L : Log Γ}
    {b1 b2 b3 : Bool} (h1 : r1.fires L s x = b1)
    (h2t : b1 = true → r2.fires (r1.upd L s x) s x = b2) (h2f : b1 = false → r2.fires L s x = b2)
    (h3tt : b1 = true → b2 = true → r3.fires (r2.upd (r1.upd L s x) s x) s x = b3)
    (h3tf : b1 = true → b2 = false → r3.fires (r1.upd L s x) s x = b3)
    (h3ft : b1 = false → b2 = true → r3.fires (r2.upd L s x) s x = b3)
    (h3ff : b1 = false → b2 = false → r3.fires L s x = b3) :
    firedFrom s x L [r1, r2, r3] =
      (if b1 then [r1] else []) ++ (if b2 then [r2] else []) ++ (if b3 then [r3] else []) := by
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp [firedFrom, h1, h2t, h2f, h3tt, h3tf, h3ft, h3ff]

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
  exact firedFrom_three (rO_fires s x) rS_A rS_B rI_AA rI_AB rI_BA rI_BB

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

/-! ### The queues after one cycle -/

theorem q1_cycle (h : Inv s) :
    q1 (cycleP sched s x) = (if sF s x then (q1 s).tail else q1 s) ++
      (if iF s x then [xID x] else []) := by
  have n1 := sF_ne s x
  have n3 := iF_ne s x
  unfold q1
  rw [half1_cycle]
  exact queue_nextG (half ρ1 s) (xID x) (sF s x) (iF s x) h.1 (fun hh => (n1 hh).1)
    (fun hh => by simpa [cnt1', cc_half1] using n3 hh)

theorem q2_cycle (h : Inv s) :
    q2 (cycleP sched s x) = (if oF s x then (q2 s).tail else q2 s) ++
      (if sF s x then [gFun (firstVal (half ρ1 s))] else []) := by
  have n1 := sF_ne s x
  have n2 := oF_ne s x
  unfold q2
  rw [half2_cycle]
  exact queue_nextG (half ρ2 s) _ (oF s x) (sF s x) h.2 n2
    (fun hh => by simpa [cnt2', cc_half2] using (n1 hh).2)

/-- When `stage1` fires, `f1` is not empty and the value it forwards is its head, through `g`. -/
theorem q1_head (h : Inv s) (hS : sF s x = true) : (q1 s).head? = some (firstVal (half ρ1 s)) :=
  head_firstVal (half ρ1 s) h.1 (by simpa [cc_half1] using (sF_ne s x hS).1)

theorem q2_head (h : Inv s) (hO : oF s x = true) : (q2 s).head? = some (firstVal (half ρ2 s)) :=
  head_firstVal (half ρ2 s) h.2 (by simpa [cc_half2] using oF_ne s x hO)

theorem q1_length (s : St ΓP) : (q1 s).length = (cnt1 s).toNat := by
  simp [q1, Fifo.queue, cnt1, Fifo.queue_length, half, bvCast]
  rfl

theorem q2_length (s : St ΓP) : (q2 s).length = (cnt2 s).toNat := Fifo.queue_length (half ρ2 s)

theorem bv3_lt4 (c : BitVec 3) (h : c ≤ 4#3) : c ≠ 4#3 ↔ c.toNat < 4 := by
  revert c; decide +kernel

theorem bv3_pred (c : BitVec 3) (h : c ≠ 0#3) : (c - 1#3).toNat = c.toNat - 1 := by
  revert c; decide +kernel

theorem cnt_le_four_toNat (c : BitVec 3) (h : c ≤ 4#3) : c.toNat ≤ 4 := by
  revert c; decide +kernel

/-! ### Events are firings; readiness of `stage1`, `input` -/

theorem rO_ne_rS : rO ≠ rS := fun h => by
  have := congrArg (fun r : RuleP ΓP ΔP => (r.writes ⟨6, by decide⟩).isSome) h
  revert this; decide +kernel

theorem rO_ne_rI : rO ≠ rI := fun h => by
  have := congrArg (fun r : RuleP ΓP ΔP => (r.writes ⟨6, by decide⟩).isSome) h
  revert this; decide +kernel

theorem rS_ne_rI : rS ≠ rI := fun h => by
  have := congrArg (fun r : RuleP ΓP ΔP => (r.writes ⟨0, by decide⟩).isSome) h
  revert this; decide +kernel

/-- Membership in a list of at most three distinct elements, one per flag (any element type). -/
theorem mem_three_1 {α : Type _} {r b c : α} (hb : r ≠ b) (hc : r ≠ c) (p q t : Bool) :
    (p = true ↔ r ∈ (if p then [r] else []) ++ (if q then [b] else []) ++ (if t then [c] else [])) := by
  cases p <;> cases q <;> cases t <;> simp [hb, hc]

theorem mem_three_2 {α : Type _} {r a c : α} (ha : r ≠ a) (hc : r ≠ c) (p q t : Bool) :
    (q = true ↔ r ∈ (if p then [a] else []) ++ (if q then [r] else []) ++ (if t then [c] else [])) := by
  cases p <;> cases q <;> cases t <;> simp [ha, hc]

theorem mem_three_3 {α : Type _} {r a b : α} (ha : r ≠ a) (hb : r ≠ b) (p q t : Bool) :
    (t = true ↔ r ∈ (if p then [a] else []) ++ (if q then [b] else []) ++ (if t then [r] else [])) := by
  cases p <;> cases q <;> cases t <;> simp [ha, hb]

/-- The three event conditions are the three firings. -/
theorem events_fired :
    (oF s x = true ↔ rO ∈ firedP sched s x) ∧ (sF s x = true ↔ rS ∈ firedP sched s x) ∧
      (iF s x = true ↔ rI ∈ firedP sched s x) := by
  rw [firedP_sched]
  exact ⟨mem_three_1 rO_ne_rS rO_ne_rI _ _ _, mem_three_2 (Ne.symm rO_ne_rS) rS_ne_rI _ _ _,
    mem_three_3 (Ne.symm rO_ne_rI) (Ne.symm rS_ne_rI) _ _ _⟩

/-- `stage1` fires iff `f1` is not empty and `f2` is not full after `output`. -/
theorem stage1_ready (h : Inv s) :
    rS ∈ firedP sched s x ↔
      q1 s ≠ [] ∧ (if oF s x then (q2 s).tail else q2 s).length < 4 := by
  rw [← (events_fired s x).2.1]
  have hl : (if oF s x then (q2 s).tail else q2 s).length = (cnt2' s x).toNat := by
    unfold cnt2'
    by_cases ho : oF s x = true
    · simp only [ho, ite_true, List.length_tail, q2_length]
      rw [bv3_pred _ (oF_ne s x ho)]
    · simp only [ho, Bool.false_eq_true, ite_false, q2_length]
  have hc2 : cnt2' s x ≤ 4#3 := by
    unfold cnt2'
    have := h.2
    by_cases ho : oF s x = true
    · have hne := oF_ne s x ho
      simp only [ho, ite_true]
      generalize cnt2 s = c at *
      revert c; decide +kernel
    · simp only [ho, Bool.false_eq_true, ite_false]; exact this
  rw [hl, ← bv3_lt4 _ hc2]
  have h1 : q1 s ≠ [] ↔ cnt1 s ≠ 0#3 := by
    rw [Ne, ← List.length_eq_zero_iff, q1_length]
    constructor
    · intro hh h0; apply hh; rw [h0]; rfl
    · intro hh h0; apply hh
      have := congrArg (fun n => BitVec.ofNat 3 n) h0
      simpa using this
  rw [h1]
  unfold sF
  simp only [decide_eq_true_eq]
  exact and_comm

/-- `input` fires iff `inValid` and `f1` is not full after `stage1`. -/
theorem input_ready (h : Inv s) :
    rI ∈ firedP sched s x ↔
      xIV x = 1#1 ∧ (if sF s x then (q1 s).tail else q1 s).length < 4 := by
  rw [← (events_fired s x).2.2]
  have hl : (if sF s x then (q1 s).tail else q1 s).length = (cnt1' s x).toNat := by
    unfold cnt1'
    by_cases ho : sF s x = true
    · simp only [ho, ite_true, List.length_tail, q1_length]
      rw [bv3_pred _ (sF_ne s x ho).1]
    · simp only [ho, Bool.false_eq_true, ite_false, q1_length]
  have hc1 : cnt1' s x ≤ 4#3 := by
    unfold cnt1'
    have := h.1
    by_cases ho : sF s x = true
    · have hne := (sF_ne s x ho).1
      simp only [ho, ite_true]
      generalize cnt1 s = c at *
      revert c; decide +kernel
    · simp only [ho, Bool.false_eq_true, ite_false]; exact this
  rw [hl, ← bv3_lt4 _ hc1]
  unfold iF
  simp only [decide_eq_true_eq]
  generalize xIV x = a
  generalize cnt1' s x = c
  revert a c; decide +kernel

/-! ### Traces, conservation, bounds -/

/-- `st` is the trace of the pipeline from the empty state on the inputs `inp`. -/
structure IsTraceP (st : Nat → St ΓP) (inp : Nat → In ΔP) : Prop where
  init : st 0 = Pipe.init
  step : ∀ t, st (t + 1) = cycleP sched (st t) (inp t)

theorem inv_init : Inv Pipe.init := by
  unfold Inv cnt1 cnt2 Pipe.init
  exact ⟨by decide, by decide⟩

theorem IsTraceP.inv {st : Nat → St ΓP} {inp : Nat → In ΔP} (h : IsTraceP st inp) (t : Nat) :
    Inv (st t) := by
  induction t with
  | zero => rw [h.init]; exact inv_init
  | succ t ih => rw [h.step t]; exact inv_cycle (st t) (inp t) ih

/-- The data accepted by `input` before cycle `t`, in order. -/
def accepted (st : Nat → St ΓP) (inp : Nat → In ΔP) (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => iF (st u) (inp u)).map fun u => xID (inp u)

/-- The data emitted before cycle `t` (`out_data` at the `out_ok` cycles), in order. -/
def emitted (st : Nat → St ΓP) (inp : Nat → In ΔP) (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => oF (st u) (inp u)).map fun u => firstVal (half ρ2 (st u))

theorem cons_step {α : Type} (g : α → α) (A E Q1 Q2 : List α) (id h1 h2 : α) (o s i : Bool)
    (hIH : A.map g = E ++ Q2 ++ Q1.map g)
    (hq2 : o = true → Q2 = h2 :: Q2.tail) (hq1 : s = true → Q1 = h1 :: Q1.tail) :
    (A ++ (if i then [id] else [])).map g =
      (E ++ (if o then [h2] else [])) ++ ((if o then Q2.tail else Q2) ++ (if s then [g h1] else [])) ++
        ((if s then Q1.tail else Q1) ++ (if i then [id] else [])).map g := by
  rw [List.map_append, hIH]
  cases o
  · cases s
    · cases i <;> simp
    · obtain ⟨T1, hT1⟩ : ∃ T, Q1 = h1 :: T := ⟨Q1.tail, hq1 rfl⟩
      subst hT1
      cases i <;> simp
  · obtain ⟨T2, hT2⟩ : ∃ T, Q2 = h2 :: T := ⟨Q2.tail, hq2 rfl⟩
    subst hT2
    cases s
    · cases i <;> simp
    · obtain ⟨T1, hT1⟩ : ∃ T, Q1 = h1 :: T := ⟨Q1.tail, hq1 rfl⟩
      subst hT1
      cases i <;> simp

theorem list_cons_of_head? {α : Type} {l : List α} {a : α} (h : l.head? = some a) :
    l = a :: l.tail := by
  cases l with
  | nil => simp at h
  | cons b bs => simp at h; simp [h]

/-- Conservation: the accepted inputs, through `g`, are the emitted outputs, then what is in `f2`,
then what is in `f1` through `g`.  A safety statement: it says nothing about when items arrive. -/
theorem conservation {st : Nat → St ΓP} {inp : Nat → In ΔP} (h : IsTraceP st inp) (t : Nat) :
    (accepted st inp t).map gFun = emitted st inp t ++ q2 (st t) ++ (q1 (st t)).map gFun := by
  induction t with
  | zero =>
    rw [h.init]
    have e1 : q1 Pipe.init = [] := by
      have : half ρ1 Pipe.init = Fifo.init := by
        funext k
        match k with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
        | ⟨5, _⟩ => rfl
      unfold q1; rw [this]; exact Fifo.queue_init
    have e2 : q2 Pipe.init = [] := by
      have : half ρ2 Pipe.init = Fifo.init := by
        funext k
        match k with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
        | ⟨5, _⟩ => rfl
      unfold q2; rw [this]; exact Fifo.queue_init
    simp [accepted, emitted, e1, e2]
  | succ t ih =>
    have hi := h.inv t
    have q1s := q1_cycle (st t) (inp t) hi
    have q2s := q2_cycle (st t) (inp t) hi
    rw [← h.step t] at q1s q2s
    have hA : accepted st inp (t + 1) = accepted st inp t ++ (if iF (st t) (inp t) then [xID (inp t)] else []) := by
      unfold accepted
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases hh : iF (st t) (inp t) = true <;> simp [List.filter_cons, hh]
    have hE : emitted st inp (t + 1) =
        emitted st inp t ++ (if oF (st t) (inp t) then [firstVal (half ρ2 (st t))] else []) := by
      unfold emitted
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases hh : oF (st t) (inp t) = true <;> simp [List.filter_cons, hh]
    rw [hA, hE, q1s, q2s]
    exact cons_step gFun _ _ _ _ _ _ _ _ _ _ ih
      (fun ho => list_cons_of_head? (q2_head (st t) (inp t) hi ho))
      (fun hs => list_cons_of_head? (q1_head (st t) (inp t) hi hs))

/-- Each queue holds at most four items. -/
theorem bounds {st : Nat → St ΓP} {inp : Nat → In ΔP} (h : IsTraceP st inp) (t : Nat) :
    (q1 (st t)).length ≤ 4 ∧ (q2 (st t)).length ≤ 4 := by
  have hi := h.inv t
  rw [q1_length, q2_length]
  exact ⟨cnt_le_four_toNat _ hi.1, cnt_le_four_toNat _ hi.2⟩

end Sparkle.Gaa.Methods.Pipe
