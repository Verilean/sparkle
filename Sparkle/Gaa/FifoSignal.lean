import Sparkle.Gaa.FifoCircuit
import Sparkle.Gaa.FifoTheorems

/-!
  Transfer of the FIFO spec-level theorems (`FifoTheorems.lean`) to the generated Signal.

  `fifoSig a b c` is the circuit of `gaa_circuitP`.  Its register trace is
  `fifoSys.state x` (`x = InsT.get _ (a, (b, (c, ())))`, the input streams as Signals):
  the tuple of the generated loop's own registers.  The general `SysP.T4_toSignal` gives
  `state 0 = init`, `state (t+1) = cycleP fifoSched (state t) (inAt x t)` and the output clause;
  this is exactly `Fifo.IsTrace`, so each theorem below is one application.

  The output `E = enq_ok ++ deq_ok ++ first` is read back by `outEnq`, `outDeq`, `outFirst`.
-/

namespace Sparkle.Gaa.FifoSignal

open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Fifo Sparkle.Gaa.FifoCircuit
open Sparkle.Core.Signal

/-- The input streams of `fifoSig enqValid enqData deqReady`. -/
abbrev ins (a : SigIn 1) (b : SigIn 32) (c : SigIn 1) : ∀ j : Fin Δ.length, SigW (Δ.get j) :=
  InsT.get _ (a, (b, (c, ())))

/-- The register trace of the generated circuit: `head, count, d0..d3` at cycle `t`. -/
abbrev regs (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : Nat → St Γ := fifoSys.state x

/-- The input valuation at cycle `t`. -/
abbrev inp (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : Nat → In Δ := inAt x

/-- Output fields of `E`. -/
def outEnq (o : BitVec 34) : BitVec 1 := o.extractLsb' 33 1
def outDeq (o : BitVec 34) : BitVec 1 := o.extractLsb' 32 1
def outFirst (o : BitVec 34) : BitVec 32 := o.extractLsb' 0 32

theorem outEnq_cat (a b : BitVec 1) (f : BitVec 32) : outEnq (a ++ (b ++ f)) = a := by
  unfold outEnq; ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  have : i = 0 := by omega
  subst this
  simp [BitVec.getLsbD_eq_getElem]

theorem outDeq_cat (a b : BitVec 1) (f : BitVec 32) : outDeq (a ++ (b ++ f)) = b := by
  unfold outDeq; ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  have : i = 0 := by omega
  subst this
  simp [BitVec.getLsbD_eq_getElem]

theorem outFirst_cat (a b : BitVec 1) (f : BitVec 32) : outFirst (a ++ (b ++ f)) = f := by
  unfold outFirst; ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  have h33 : ¬ 33 ≤ i := by omega
  simp [hi, h33, BitVec.getLsbD_eq_getElem]

theorem outEnq_denote (s : St Γ) (x : In Δ) : outEnq (outE.denote s x) = enqOkE.denote s x :=
  outEnq_cat _ _ _
theorem outDeq_denote (s : St Γ) (x : In Δ) : outDeq (outE.denote s x) = deqOkE.denote s x :=
  outDeq_cat _ _ _
theorem outFirst_denote (s : St Γ) (x : In Δ) : outFirst (outE.denote s x) = firstE.denote s x :=
  outFirst_cat _ _ _

variable (a : SigIn 1) (b : SigIn 32) (c : SigIn 1)

/-- The register trace of the generated circuit is a trace of `fifoSched` from `init`
(`T4P`: initial state and step clauses). -/
theorem isTrace : Fifo.IsTrace (regs (ins a b c)) (inp (ins a b c)) :=
  ⟨(fifoSig.T4 a b c).1, (fifoSig.T4 a b c).2.1⟩

/-- The output of the generated Signal at `t` is `outE` on the register trace and the input. -/
theorem out_val (t : Nat) :
    (fifoSig a b c).val t = outE.denote (regs (ins a b c) t) (inp (ins a b c) t) :=
  (fifoSig.T4 a b c).2.2 t

/-- The output bits, read back, are the event and head functions of `Fifo.lean`. -/
theorem out_enq (t : Nat) :
    outEnq ((fifoSig a b c).val t) = enqOkE.denote (regs (ins a b c) t) (inp (ins a b c) t) := by
  rw [out_val]; exact outEnq_denote _ _
theorem out_deq (t : Nat) :
    outDeq ((fifoSig a b c).val t) = deqOkE.denote (regs (ins a b c) t) (inp (ins a b c) t) := by
  rw [out_val]; exact outDeq_denote _ _
theorem out_first (t : Nat) :
    outFirst ((fifoSig a b c).val t) = first (regs (ins a b c) t) (inp (ins a b c) t) := by
  rw [out_val]; exact outFirst_denote _ _

theorem enqOk_iff (t : Nat) :
    enqOk (regs (ins a b c) t) (inp (ins a b c) t) = true ↔ outEnq ((fifoSig a b c).val t) = 1#1 := by
  rw [out_enq]; simp [enqOk]
theorem deqOk_iff (t : Nat) :
    deqOk (regs (ins a b c) t) (inp (ins a b c) t) = true ↔ outDeq ((fifoSig a b c).val t) = 1#1 := by
  rw [out_deq]; simp [deqOk]

/-- The data input of cycle `t`. -/
theorem xED_eq (t : Nat) : xED (inp (ins a b c) t) = b.val t := rfl

/-! ### The transferred statements (one application each) -/

/-- Events are the actual firings: the `enq_ok` / `deq_ok` bits of the output are the membership of
the enqueue / dequeue rule in `firedP` on the register trace. -/
theorem events_fired (t : Nat) :
    (outEnq ((fifoSig a b c).val t) = 1#1 ↔
      enqRule ∈ firedP fifoSched (regs (ins a b c) t) (inp (ins a b c) t)) ∧
    (outDeq ((fifoSig a b c).val t) = 1#1 ↔
      deqRule ∈ firedP fifoSched (regs (ins a b c) t) (inp (ins a b c) t)) := by
  have h := (isTrace a b c).events_fired t
  rw [← enqOk_iff, ← deqOk_iff]; exact h

/-- One cycle maps the abstract queue to `(deq? tail) ++ (enq? [data])`. -/
theorem queue_step (t : Nat) :
    queue (regs (ins a b c) (t + 1)) =
      (if outDeq ((fifoSig a b c).val t) = 1#1 then (queue (regs (ins a b c) t)).tail
        else queue (regs (ins a b c) t)) ++
      (if outEnq ((fifoSig a b c).val t) = 1#1 then [b.val t] else []) := by
  have h := (isTrace a b c).queue_step t
  rw [xED_eq] at h
  have e1 : (deqOk (regs (ins a b c) t) (inp (ins a b c) t) = true) =
      (outDeq ((fifoSig a b c).val t) = 1#1) := propext (deqOk_iff a b c t)
  have e2 : (enqOk (regs (ins a b c) t) (inp (ins a b c) t) = true) =
      (outEnq ((fifoSig a b c).val t) = 1#1) := propext (enqOk_iff a b c t)
  rw [h]
  simp only [e1, e2]

/-- The `first` output at a cycle where `deq_ok` holds is the head of the abstract queue. -/
theorem first_head (t : Nat) (hd : outDeq ((fifoSig a b c).val t) = 1#1) :
    (queue (regs (ins a b c) t)).head? = some (outFirst ((fifoSig a b c).val t)) := by
  rw [out_first]; exact (isTrace a b c).first_head t ((deqOk_iff a b c t).2 hd)

/-- Data of the accepted enqueues (`enq_ok` high) before `t`, in order. -/
def acceptedS (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => decide (outEnq ((fifoSig a b c).val u) = 1#1)).map fun u => b.val u

/-- Values on `first` at the accepted dequeues (`deq_ok` high) before `t`, in order. -/
def dequeuedS (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => decide (outDeq ((fifoSig a b c).val u) = 1#1)).map fun u =>
    outFirst ((fifoSig a b c).val u)

/-- Conservation on every finite prefix: no loss, no duplication, FIFO order. -/
theorem conservation (t : Nat) :
    acceptedS a b c t = dequeuedS a b c t ++ queue (regs (ins a b c) t) := by
  have h := (isTrace a b c).conservation t
  unfold Fifo.accepted Fifo.dequeued at h
  unfold acceptedS dequeuedS
  have e1 : ∀ u, (enqOk (regs (ins a b c) u) (inp (ins a b c) u)) =
      decide (outEnq ((fifoSig a b c).val u) = 1#1) := fun u => by
    rw [Bool.eq_iff_iff]; simpa using enqOk_iff a b c u
  have e2 : ∀ u, (deqOk (regs (ins a b c) u) (inp (ins a b c) u)) =
      decide (outDeq ((fifoSig a b c).val u) = 1#1) := fun u => by
    rw [Bool.eq_iff_iff]; simpa using deqOk_iff a b c u
  simp only [e1, e2, xED_eq, out_first] at h ⊢
  exact h

/-- The queue never holds more than 4 entries. -/
theorem length_le (t : Nat) : (queue (regs (ins a b c) t)).length ≤ 4 :=
  (isTrace a b c).length_le t

/-! ### The all-port-0 FIFO as a circuit (`fifoSig0`): its events are its actual firings -/

section Sched0

def enqOk0 (s : St Γ) (x : In Δ) : Bool := decide (enqOk0E.denote s x = 1#1)

theorem deq0_check : deqRule0.check Log.empty = true := by decide +kernel
theorem enq0_check : enqRule0.check Log.empty = true := by decide +kernel
theorem deq0_guardV (s : St Γ) (x : In Δ) : deqRule0.guardV Log.empty s x = deqOk s x := by rfl
theorem enq0_guardV (s : St Γ) (x : In Δ) : enqRule0.guardV Log.empty s x =
    decide ((xEV x &&& ~~~(if sC s = 4#3 then 1#1 else 0#1)) = 1#1) := by rfl
theorem deq0_ne_enq0 : deqRule0 ≠ enqRule0 := fun h => by
  have := congrArg (fun r : R => (r.writes H).isSome) h
  revert this; decide +kernel

theorem enq0_fires_nodeq (s : St Γ) (x : In Δ) (h : deqOk s x = false) :
    enqRule0.fires Log.empty s x = enqOk s x := by
  rw [RuleP.fires, enq0_guardV, enq0_check, enqOk_eq]
  rw [deqOk_eq] at h
  generalize xEV x = a at *
  generalize xDR x = b at *
  generalize sC s = c at *
  simp only [Bool.and_true] at *
  revert a b c
  decide +kernel

theorem enqOk0_eq (s : St Γ) (x : In Δ) : enqOk0 s x = (enqOk s x && !deqOk s x) := by
  have e1 : enqOkE.denote s x = xEV x &&& (~~~(if sC s = 4#3 then 1#1 else 0#1) ||| xDR x) := rfl
  have e2 : deqOkE.denote s x = xDR x &&& ~~~(if sC s = 0#3 then 1#1 else 0#1) := rfl
  rw [enqOk_eq, deqOk_eq]
  unfold enqOk0 enqOk0E
  simp only [E.denote, e1, e2]
  generalize xEV x = a
  generalize xDR x = b
  generalize sC s = c
  revert a b c
  decide +kernel

theorem firedP0_eq (s : St Γ) (x : In Δ) :
    firedP fifoSched0 s x =
      (if deqOk s x then [deqRule0] else []) ++ (if enqOk0 s x then [enqRule0] else []) := by
  unfold firedP fifoSched0
  by_cases hd : deqOk s x = true
  · have h2 : enqRule0.fires (deqRule0.upd Log.empty s x) s x = false := by
      simp [RuleP.fires, enq0_check_deq0]
    simp [firedFrom, deq0_guardV, RuleP.fires, deq0_check, hd, enq0_check_deq0, enqOk0_eq]
  · have hd' : deqOk s x = false := by simpa using hd
    have h1 : deqRule0.fires Log.empty s x = false := by
      simp [RuleP.fires, deq0_check, deq0_guardV, hd']
    simp [firedFrom, h1, enq0_fires_nodeq s x hd', enqOk0_eq, hd']

variable (a : SigIn 1) (b : SigIn 32) (c : SigIn 1)

/-- The register trace of the generated `fifoSig0` (every port at 0): steps by `cycleP fifoSched0`. -/
theorem isTrace0 :
    (fifoSys0.state (ins a b c)) 0 = init ∧
    ∀ t, fifoSys0.state (ins a b c) (t + 1) =
      cycleP fifoSched0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t) :=
  ⟨(fifoSig0.T4 a b c).1, (fifoSig0.T4 a b c).2.1⟩

theorem out0_val (t : Nat) :
    (fifoSig0 a b c).val t = outE0.denote (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t) :=
  (fifoSig0.T4 a b c).2.2 t

/-- Events of `fifoSig0` are the actual firings of the all-port-0 schedule. -/
theorem events_fired0 (t : Nat) :
    (outEnq ((fifoSig0 a b c).val t) = 1#1 ↔
      enqRule0 ∈ firedP fifoSched0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t)) ∧
    (outDeq ((fifoSig0 a b c).val t) = 1#1 ↔
      deqRule0 ∈ firedP fifoSched0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t)) := by
  have h1 : outEnq ((fifoSig0 a b c).val t) = enqOk0E.denote (fifoSys0.state (ins a b c) t)
      (inAt (ins a b c) t) := by
    rw [out0_val]; exact outEnq_cat _ _ _
  have h2 : outDeq ((fifoSig0 a b c).val t) = deqOkE.denote (fifoSys0.state (ins a b c) t)
      (inAt (ins a b c) t) := by
    rw [out0_val]; exact outDeq_cat _ _ _
  rw [h1, h2, firedP0_eq]
  have h3 : enqRule0 ≠ deqRule0 := fun h => deq0_ne_enq0 h.symm
  have h4 := deq0_ne_enq0
  by_cases hd : deqOk (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t) = true <;>
  by_cases he : enqOk0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t) = true <;>
    simp_all [enqOk0, deqOk]

end Sched0

end Sparkle.Gaa.FifoSignal
