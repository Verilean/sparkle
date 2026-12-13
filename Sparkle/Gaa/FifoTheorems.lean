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

/-! ### State invariant through T3P: one obligation per rule -/

/-- Representation invariant: `count ≤ 4`.  (`head` is 2 bits, so it needs no
clause; the data registers are unconstrained.) -/
def Inv (s : St Γ) : Prop := sC s ≤ 4#3

/-- The rules as stage (a) rules, as T3P takes them. -/
def fifoRules : List RA := [deqRule.erase, enqRule.erase]

theorem deq_preserves (s : St Γ) (x : In Δ) (h : Inv s)
    (g : deqRule.erase.guardV s x = true) : Inv (deqRule.erase.body s x) := by
  have g' : deqOk s x = true := g
  have e : sC (deqRule.erase.body s x) = sC s - 1#3 := rfl
  unfold Inv at *
  rw [e]
  rw [deqOk_eq] at g'
  clear e g
  generalize sC s = c at *
  generalize xDR x = b at *
  revert b c
  decide +kernel

theorem enq_preserves (s : St Γ) (x : In Δ) (h : Inv s)
    (g : enqRule.erase.guardV s x = true) : Inv (enqRule.erase.body s x) := by
  have g' : decide ((xEV x &&& ~~~(if sC s = 4#3 then 1#1 else 0#1)) = 1#1) = true := g
  have e : sC (enqRule.erase.body s x) = sC s + 1#3 := rfl
  unfold Inv at *
  rw [e]
  clear e g
  generalize sC s = c at *
  generalize xEV x = b at *
  revert b c
  decide +kernel

theorem fifo_inv_cycle (s : St Γ) (x : In Δ) (h : Inv s) : Inv (cycleP fifoSched s x) :=
  T3P fifoRules fifoSched
    (by intro r hr; simp only [fifoSched, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [fifoRules])
    Inv
    (by intro r hr s x hs g
        simp only [fifoRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact deq_preserves s x hs g
        · exact enq_preserves s x hs g)
    s x h

/-! ### Queue refinement -/

theorem bv2_cases (a : BitVec 2) : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by
  revert a; decide +kernel
theorem bv3_cases (a : BitVec 3) (h : a ≤ 4#3) :
    a = 0#3 ∨ a = 1#3 ∨ a = 2#3 ∨ a = 3#3 ∨ a = 4#3 := by
  revert a; decide +kernel
theorem bv1_cases (a : BitVec 1) : a = 0#1 ∨ a = 1#1 := by
  revert a; decide +kernel

/-- `queue` on its components. -/
def queueM (hd : BitVec 2) (c : BitVec 3) (d0 d1 d2 d3 : BitVec 32) : List (BitVec 32) :=
  (List.range c.toNat).map fun k =>
    match (hd.toNat + k) % 4 with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | _ => d3

theorem queue_eq (s : St Γ) : queue s = queueM (s H) (s C) (s D0) (s D1) (s D2) (s D3) := rfl

theorem queueM_step (hd : BitVec 2) (c : BitVec 3) (d0 d1 d2 d3 ed : BitVec 32) (a b : BitVec 1)
    (dk ek : Bool) (hc : c ≤ 4#3)
    (hdk : dk = decide ((b &&& ~~~(if c = 0#3 then 1#1 else 0#1)) = 1#1))
    (hek : ek = decide ((a &&& (~~~(if c = 4#3 then 1#1 else 0#1) ||| b)) = 1#1)) :
    queueM (if dk then hd + 1#2 else hd) (if ek then (if dk then c - 1#3 else c) + 1#3
        else if dk then c - 1#3 else c)
      (if ek then (if (if (if dk then hd + 1#2 else hd) +
          (BitVec.extractLsb' 0 2 (if dk then c - 1#3 else c)) = 0#2 then 1#1 else 0#1) = 1#1
          then ed else d0) else d0)
      (if ek then (if (if (if dk then hd + 1#2 else hd) +
          (BitVec.extractLsb' 0 2 (if dk then c - 1#3 else c)) = 1#2 then 1#1 else 0#1) = 1#1
          then ed else d1) else d1)
      (if ek then (if (if (if dk then hd + 1#2 else hd) +
          (BitVec.extractLsb' 0 2 (if dk then c - 1#3 else c)) = 2#2 then 1#1 else 0#1) = 1#1
          then ed else d2) else d2)
      (if ek then (if (if (if dk then hd + 1#2 else hd) +
          (BitVec.extractLsb' 0 2 (if dk then c - 1#3 else c)) = 3#2 then 1#1 else 0#1) = 1#1
          then ed else d3) else d3)
    = (if dk then (queueM hd c d0 d1 d2 d3).tail else queueM hd c d0 d1 d2 d3) ++
        (if ek then [ed] else []) := by
  have hh := bv2_cases hd
  have hc' := bv3_cases c hc
  have ha := bv1_cases a
  have hb := bv1_cases b
  rcases hh with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp_all [queueM, List.range_succ]

theorem queue_step (s : St Γ) (x : In Δ) (h : Inv s) :
    queue (cycleP fifoSched s x) = (if deqOk s x then (queue s).tail else queue s) ++
      (if enqOk s x then [xED x] else []) := by
  rw [cycle_eq s x h]
  exact queueM_step (s H) (s C) (s D0) (s D1) (s D2) (s D3) (xED x) (xEV x) (xDR x)
    (deqOk s x) (enqOk s x) h (deqOk_eq s x) (enqOk_eq s x)

theorem queue_length (s : St Γ) : (queue s).length = (sC s).toNat := by
  simp [queue, sC]

theorem firstM (hd : BitVec 2) (c : BitVec 3) (d0 d1 d2 d3 : BitVec 32) (hc : c ≤ 4#3)
    (hne : c ≠ 0#3) :
    (queueM hd c d0 d1 d2 d3).head? = some
      (if (if hd = 0#2 then 1#1 else 0#1) = 1#1 then d0 else
        if (if hd = 1#2 then 1#1 else 0#1) = 1#1 then d1 else
          if (if hd = 2#2 then 1#1 else 0#1) = 1#1 then d2 else d3) := by
  have hh := bv2_cases hd
  have hc' := bv3_cases c hc
  rcases hh with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [queueM, List.range_succ]

theorem deqOk_ne (s : St Γ) (x : In Δ) (hd : deqOk s x = true) : sC s ≠ 0#3 := by
  rw [deqOk_eq] at hd
  generalize sC s = c at *
  generalize xDR x = b at *
  revert b c; decide +kernel

/-- The dequeued value is the head of the queue. -/
theorem first_head (s : St Γ) (x : In Δ) (h : Inv s) (hd : deqOk s x = true) :
    (queue s).head? = some (first s x) :=
  firstM (s H) (s C) (s D0) (s D1) (s D2) (s D3) h (deqOk_ne s x hd)

theorem inv_init : Inv init := by unfold Inv; decide +kernel
theorem queue_init : queue init = [] := by decide +kernel

/-! ### Traces -/

section Trace
variable (st : Nat → St Γ) (inp : Nat → In Δ)

/-- The trace of `fifoSched` from the initial state. -/
structure IsTrace : Prop where
  init : st 0 = Fifo.init
  step : ∀ t, st (t + 1) = cycleP fifoSched (st t) (inp t)

variable {st inp}

theorem IsTrace.inv (h : IsTrace st inp) : ∀ t, Inv (st t) := by
  intro t
  induction t with
  | zero => rw [h.init]; exact inv_init
  | succ t ih => rw [h.step]; exact fifo_inv_cycle _ _ ih

/-- Events are the actual firings. -/
theorem IsTrace.events_fired (h : IsTrace st inp) (t : Nat) :
    (enqOk (st t) (inp t) = true ↔ enqRule ∈ firedP fifoSched (st t) (inp t)) ∧
    (deqOk (st t) (inp t) = true ↔ deqRule ∈ firedP fifoSched (st t) (inp t)) := by
  rw [firedP_eq _ _ (h.inv t)]
  have h1 : enqRule ≠ deqRule := fun e => deq_ne_enq e.symm
  have h2 := deq_ne_enq
  by_cases hd : deqOk (st t) (inp t) = true <;> by_cases he : enqOk (st t) (inp t) = true <;>
    simp [hd, he, h1, h2]

theorem IsTrace.queue_step (h : IsTrace st inp) (t : Nat) :
    queue (st (t + 1)) = (if deqOk (st t) (inp t) then (queue (st t)).tail else queue (st t)) ++
      (if enqOk (st t) (inp t) then [xED (inp t)] else []) := by
  rw [h.step]; exact Fifo.queue_step _ _ (h.inv t)

theorem IsTrace.first_head (h : IsTrace st inp) (t : Nat) (hd : deqOk (st t) (inp t) = true) :
    (queue (st t)).head? = some (first (st t) (inp t)) :=
  Fifo.first_head _ _ (h.inv t) hd

theorem IsTrace.length_le (h : IsTrace st inp) (t : Nat) : (queue (st t)).length ≤ 4 := by
  have := h.inv t
  rw [queue_length]
  unfold Inv at this
  simpa [BitVec.le_def] using this

/-- Data of the accepted enqueues of the cycles before `t`, in order. -/
def accepted (st : Nat → St Γ) (inp : Nat → In Δ) (t : Nat) : List (BitVec 32) :=
  (((List.range t).filter fun u => enqOk (st u) (inp u)).map fun u => xED (inp u))

/-- Values of the accepted dequeues of the cycles before `t`, in order. -/
def dequeued (st : Nat → St Γ) (inp : Nat → In Δ) (t : Nat) : List (BitVec 32) :=
  (((List.range t).filter fun u => deqOk (st u) (inp u)).map fun u => first (st u) (inp u))

theorem list_step {α : Type} (A D q : List α) (dk ek : Bool) (f e : α) (hA : A = D ++ q)
    (hq : dk = true → q = f :: q.tail) :
    A ++ (if ek then [e] else []) =
      (D ++ if dk then [f] else []) ++ ((if dk then q.tail else q) ++ if ek then [e] else []) := by
  subst hA
  cases dk
  · simp
  · simp only [ite_true]
    have := hq rfl
    cases ek <;> (rw [this]; simp)

/-- Conservation: no loss, no duplication, FIFO order. -/
theorem IsTrace.conservation (h : IsTrace st inp) (t : Nat) :
    accepted st inp t = dequeued st inp t ++ queue (st t) := by
  induction t with
  | zero => simp [accepted, dequeued, h.init, queue_init]
  | succ t ih =>
    have ha : accepted st inp (t + 1) =
        accepted st inp t ++ (if enqOk (st t) (inp t) then [xED (inp t)] else []) := by
      unfold accepted
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases he : enqOk (st t) (inp t) = true <;> simp [he]
    have hdq : dequeued st inp (t + 1) =
        dequeued st inp t ++ (if deqOk (st t) (inp t) then [first (st t) (inp t)] else []) := by
      unfold dequeued
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases hd : deqOk (st t) (inp t) = true <;> simp [hd]
    rw [ha, hdq, h.queue_step t]
    refine list_step _ _ _ _ _ _ _ ih ?_
    intro hd
    have := h.first_head t hd
    cases hqq : queue (st t) with
    | nil => simp [hqq] at this
    | cons a l => simp [hqq] at this ⊢; exact this

/-- Full, with `deqReady` and `enqValid`: both are accepted. -/
theorem full_both (s : St Γ) (x : In Δ) (h : (queue s).length = 4)
    (hr : xDR x = 1#1) (hv : xEV x = 1#1) : deqOk s x = true ∧ enqOk s x = true := by
  rw [queue_length] at h
  have hc : sC s = 4#3 := BitVec.eq_of_toNat_eq (by simpa using h)
  rw [deqOk_eq, enqOk_eq, hc, hr, hv]
  decide +kernel

/-- Empty: `deq` is not accepted, whatever `enqValid` is (no bypass). -/
theorem empty_no_deq (s : St Γ) (x : In Δ) (h : queue s = []) : deqOk s x = false := by
  have h' := queue_length s
  rw [h] at h'
  have hc : sC s = 0#3 := BitVec.eq_of_toNat_eq (by simpa using h'.symm)
  rw [deqOk_eq, hc]
  generalize xDR x = b
  revert b; decide +kernel

end Trace

theorem toSt_ofSt (s : St Γ) : (Regs.ofSt s).toSt = s := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

/-- The executable `trace` of the controls is a trace in the sense of `IsTrace`. -/
theorem isTrace_trace (inp : Nat → In Δ) : IsTrace (trace fifoSched init inp) inp :=
  ⟨by simp only [trace, traceR, toSt_ofSt],
   fun t => by simp only [trace, traceR, toSt_ofSt]⟩

/-! ### The all-port-0 version: at most one rule per cycle -/

theorem enq0_check_deq0 (s : St Γ) (x : In Δ) :
    enqRule0.check (deqRule0.upd Log.empty s x) = false := by rfl

/-- With every port at 0, `enq` and `deq` never fire in the same cycle: both write
`count`, and `enq` reads what `deq` writes. -/
theorem sched0_at_most_one (s : St Γ) (x : In Δ) : (firedP fifoSched0 s x).length ≤ 1 := by
  unfold firedP fifoSched0 firedFrom
  by_cases h : deqRule0.fires Log.empty s x = true
  · have h2 : enqRule0.fires (deqRule0.upd Log.empty s x) s x = false := by
      simp [RuleP.fires, enq0_check_deq0]
    simp [firedFrom, h, h2]
  · by_cases h3 : enqRule0.fires Log.empty s x = true <;> simp [firedFrom, h, h3]

end Sparkle.Gaa.Fifo
