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

end Sparkle.Gaa.FifoSignal
