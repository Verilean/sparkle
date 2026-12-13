/-
  GAA unit E: the local method lemmas of the FIFO template (`notes/gaa/methods-design.md` §6.3).

  Level 1, on one instance state `t : St G` (the registers of the FIFO):
  * the guards are "not full" (`enq`), "not empty" (`deq`, `first`);
  * `enq a` appends `a` to the abstract queue, `deq` removes the head, `first` is the head;
  all stated on the writes of the template (`enqM.writes`, `deqM.writes`, `firstM.body`), not on a
  re-implementation.

  Level 2, in any calling context: a rule `rc` with the call `f.enq e` (resp. `f.deq`, a value call
  `f.first`) fires after the prefix log `L` (guard and port check hold), the prefix state is
  `T = L.commit s`, the instance state is `ρ.iview T`.  Hypotheses: the representation invariant
  `count ≤ 4` of the prefix instance state, the rule is not refused, it fires, and nobody else
  writes the registers of the instance that the method does not (`rc.wl … = []`).  Conclusion: the
  abstract queue after the rule is the queue before, appended / tailed, read through the view of
  the rule: `enq`'s guard is "not full" of the *prefix queue* (the queue after the earlier rules of
  the cycle), not of the cycle-start queue.
-/
import Sparkle.Gaa.MethodsContext
import Sparkle.Gaa.MethodsFifo

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa Sparkle.Gaa.Methods.FifoT

namespace FifoT

/-! ### Level 1: the methods on an instance state -/

/-- The representation invariant of one instance. -/
def Inv (t : St G) : Prop := cc t ≤ 4#3

theorem cc_nextG_notfull (t : St G) (h : cc t ≠ 4#3) : cc t ≠ 4#3 := h

theorem queue_length_cc (t : St G) : (Fifo.queue t).length = (cc t).toNat := Fifo.queue_length t

theorem not_full_iff (t : St G) (hI : Inv t) : cc t ≠ 4#3 ↔ (Fifo.queue t).length < 4 := by
  rw [queue_length_cc]
  have : cc t ≤ 4#3 := hI
  generalize cc t = c at *
  revert c; decide +kernel

theorem not_empty_iff (t : St G) : cc t ≠ 0#3 ↔ Fifo.queue t ≠ [] := by
  simp only [ne_eq]
  rw [← List.length_eq_zero_iff, queue_length_cc]
  generalize cc t = c
  revert c; decide +kernel

/-! `enq`: guard `count@1 ≠ 4`; writes `count`, `d0 .. d3` at port 1. -/

theorem enq_guard_iff (t : St G) (a : In enqM.params) :
    enqM.guard.denote (fun _ => t) a = 1#1 ↔ cc t ≠ 4#3 := by
  show (~~~(if cc t = 4#3 then 1#1 else 0#1)) = 1#1 ↔ _
  generalize cc t = c
  revert c; decide +kernel

/-- Every write of `enq` is the corresponding register of `nextG false true a`. -/
theorem enq_writes (t : St G) (a : In enqM.params) :
    ∀ e ∈ enqM.writes, e.2.2.denote (fun _ => t) a = nextG false true (a ⟨0, by decide⟩) t e.1 := by
  intro e he
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  exact absurd he List.not_mem_nil

/-- `enq` writes everything but `head`. -/
theorem enq_unwritten (t : St G) (a : BitVec 32) (k : Fin G.length)
    (h : ∀ e ∈ enqM.writes, e.1 ≠ k) : nextG false true a t k = t k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact absurd rfl (h (enqM.writes.get ⟨0, by decide⟩) (List.get_mem ..))
  | ⟨2, _⟩ => exact absurd rfl (h (enqM.writes.get ⟨1, by decide⟩) (List.get_mem ..))
  | ⟨3, _⟩ => exact absurd rfl (h (enqM.writes.get ⟨2, by decide⟩) (List.get_mem ..))
  | ⟨4, _⟩ => exact absurd rfl (h (enqM.writes.get ⟨3, by decide⟩) (List.get_mem ..))
  | ⟨5, _⟩ => exact absurd rfl (h (enqM.writes.get ⟨4, by decide⟩) (List.get_mem ..))

/-- `enq` appends its argument to the abstract queue; the guard is "not full". -/
theorem enq_local (t : St G) (a : BitVec 32) (hI : Inv t) (hg : cc t ≠ 4#3) :
    Fifo.queue (nextG false true a t) = Fifo.queue t ++ [a] ∧ Inv (nextG false true a t) ∧
      (Fifo.queue t).length < 4 := by
  refine ⟨?_, ?_, (not_full_iff t hI).1 hg⟩
  · have := queue_nextG t a false true hI (by simp) (fun _ => by simpa using hg)
    simpa using this
  · exact inv_nextG t a false true hI (by simp) (fun _ => by simpa using hg)

/-! `deq`: guard `count@0 ≠ 0`; writes `head`, `count` at port 0. -/

theorem deq_guard_iff (t : St G) (a : In deqM.params) :
    deqM.guard.denote (fun _ => t) a = 1#1 ↔ cc t ≠ 0#3 := by
  show (~~~(if cc t = 0#3 then 1#1 else 0#1)) = 1#1 ↔ _
  generalize cc t = c
  revert c; decide +kernel

theorem deq_writes (t : St G) (a : In deqM.params) :
    ∀ e ∈ deqM.writes, e.2.2.denote (fun _ => t) a = nextG true false 0#32 t e.1 := by
  intro e he
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  rcases List.mem_cons.1 he with h | he
  · subst h; rfl
  exact absurd he List.not_mem_nil

theorem deq_unwritten (t : St G) (a : BitVec 32) (k : Fin G.length)
    (h : ∀ e ∈ deqM.writes, e.1 ≠ k) : nextG true false a t k = t k := by
  match k with
  | ⟨0, _⟩ => exact absurd rfl (h (deqM.writes.get ⟨0, by decide⟩) (List.get_mem ..))
  | ⟨1, _⟩ => exact absurd rfl (h (deqM.writes.get ⟨1, by decide⟩) (List.get_mem ..))
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

/-- `deq` removes the head; the guard is "not empty". -/
theorem deq_local (t : St G) (hI : Inv t) (hg : cc t ≠ 0#3) :
    Fifo.queue (nextG true false 0#32 t) = (Fifo.queue t).tail ∧ Inv (nextG true false 0#32 t) ∧
      Fifo.queue t ≠ [] := by
  refine ⟨?_, ?_, (not_empty_iff t).1 hg⟩
  · have := queue_nextG t 0#32 true false hI (fun _ => hg) (by simp)
    simpa using this
  · exact inv_nextG t 0#32 true false hI (fun _ => hg) (by simp)

/-! `first`: guard `count@0 ≠ 0`, the head. -/

theorem first_guard_iff (w : Port → St G) (t : St G) (hv : ∀ k, w .p0 k = t k) (a : In firstM.params) :
    firstM.guard.denote w a = 1#1 ↔ cc t ≠ 0#3 := by
  have : w .p0 C = t C := hv C
  show (~~~(if (w .p0 C : BitVec 3) = 0#3 then 1#1 else 0#1)) = 1#1 ↔ _
  rw [this]
  show (~~~(if cc t = 0#3 then 1#1 else 0#1)) = 1#1 ↔ _
  generalize cc t = c
  revert c; decide +kernel

theorem first_body (w : Port → St G) (t : St G) (hv : ∀ k, w .p0 k = t k) (a : In firstM.params) :
    firstM.body.denote w a = firstVal t := by
  have h0 : ∀ k, w .p0 k = t k := hv
  show (if (if (w .p0 H : BitVec 2) = 0#2 then 1#1 else 0#1) = 1#1 then w .p0 D0 else
    if (if (w .p0 H : BitVec 2) = 1#2 then 1#1 else 0#1) = 1#1 then w .p0 D1 else
      if (if (w .p0 H : BitVec 2) = 2#2 then 1#1 else 0#1) = 1#1 then w .p0 D2 else w .p0 D3) = _
  rw [h0 H, h0 D0, h0 D1, h0 D2, h0 D3]
  rfl

/-- `first` is the head of the queue, when the guard holds. -/
theorem first_local (t : St G) (hI : Inv t) (hg : cc t ≠ 0#3) :
    (Fifo.queue t).head? = some (firstVal t) := head_firstVal t hI hg

/-- `full` is `count = 4` (its guard is `1`). -/
theorem full_body (w : Port → St G) (t : St G) (hv : ∀ k, w .p0 k = t k) (a : In fullM.params) :
    fullM.body.denote w a = 1#1 ↔ cc t = 4#3 := by
  have : w .p0 C = t C := hv C
  show (if (w .p0 C : BitVec 3) = 4#3 then 1#1 else 0#1) = 1#1 ↔ _
  rw [this]
  show (if cc t = 4#3 then 1#1 else 0#1) = 1#1 ↔ _
  generalize cc t = c
  revert c; decide +kernel

/-! ### Level 2: in any calling context -/

section Context
variable {Γ Δ : List Nat} {D : Design Γ}

/-- `f.enq e` of the instance placed at `ρ` (`n`: instance number, `j`: method number). -/
def callEnq (n j : Nat) (ρ : Ren G Γ) (e : EC Γ Δ 32) : ACall Γ Δ :=
  ⟨⟨n, j, G, ρ, enqM⟩, fun | ⟨0, _⟩ => e⟩

def callDeq (n j : Nat) (ρ : Ren G Γ) : ACall Γ Δ :=
  ⟨⟨n, j, G, ρ, deqM⟩, fun i => Fin.elim0 i⟩

def vcallFirst (n j : Nat) (ρ : Ren G Γ) : EC Γ Δ 32 :=
  .vcall ⟨n, j, G, ρ, firstM⟩ (fun i => Fin.elim0 i)

variable {rc : RuleC D Δ} {L : Log Γ} {s : St Γ} {x : In Δ}

/-- `enq` in any calling context: the guard is "not full" of the prefix queue, and the queue after
the rule is the prefix queue with the argument, evaluated in the view of the rule, appended. -/
theorem enq_in_context (hr : rc.refusal = none) (hf : rc.fires L s x = true)
    {n j : Nat} {ρ : Ren G Γ} {e : EC Γ Δ 32} (ha : callEnq n j ρ e ∈ rc.calls)
    (hH : rc.wl (ρ.f H) = []) (hI : Inv (ρ.iview (L.commit s))) :
    cc (ρ.iview (L.commit s)) ≠ 4#3 ∧ (Fifo.queue (ρ.iview (L.commit s))).length < 4 ∧
      Fifo.queue (ρ.iview ((rc.upd L s x).commit s)) =
        Fifo.queue (ρ.iview (L.commit s)) ++ [e.denote (L.view s) x] ∧
      Inv (ρ.iview ((rc.upd L s x).commit s)) := by
  have hg := call_guard_iview hr hf ha
  have hne : cc (ρ.iview (L.commit s)) ≠ 4#3 :=
    (enq_guard_iff (ρ.iview (L.commit s)) ((callEnq n j ρ e).argv (L.view s) x)).1 hg
  have key : ∀ en ∈ enqM.writes, ρ.iview ((rc.upd L s x).commit s) en.1 =
      nextG false true (e.denote (L.view s) x) (ρ.iview (L.commit s)) en.1 := fun en hen =>
    (call_write_iview hr hf ha en hen).trans
      (enq_writes (ρ.iview (L.commit s)) ((callEnq n j ρ e).argv (L.view s) x) en hen)
  have hnext : ρ.iview ((rc.upd L s x).commit s) =
      nextG false true (e.denote (L.view s) x) (ρ.iview (L.commit s)) := by
    funext k
    match k with
    | ⟨0, _⟩ =>
      exact (call_unwritten_iview (a := callEnq n j ρ e) hr (⟨0, by decide⟩ : Fin G.length) hH).trans
        (enq_unwritten _ _ ⟨0, by decide⟩ (by
          intro en hen h
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          exact absurd hen List.not_mem_nil)).symm
    | ⟨1, _⟩ => exact key (enqM.writes.get ⟨0, by decide⟩) (List.get_mem ..)
    | ⟨2, _⟩ => exact key (enqM.writes.get ⟨1, by decide⟩) (List.get_mem ..)
    | ⟨3, _⟩ => exact key (enqM.writes.get ⟨2, by decide⟩) (List.get_mem ..)
    | ⟨4, _⟩ => exact key (enqM.writes.get ⟨3, by decide⟩) (List.get_mem ..)
    | ⟨5, _⟩ => exact key (enqM.writes.get ⟨4, by decide⟩) (List.get_mem ..)
  rw [hnext]
  obtain ⟨hq, hi, hl⟩ := enq_local _ (e.denote (L.view s) x) hI hne
  exact ⟨hne, hl, hq, hi⟩

/-- `deq` in any calling context: the guard is "not empty" of the prefix queue, and the queue after
the rule is the prefix queue without its head.  Nobody else writes the data registers. -/
theorem deq_in_context (hr : rc.refusal = none) (hf : rc.fires L s x = true)
    {n j : Nat} {ρ : Ren G Γ} (ha : (callDeq n j ρ : ACall Γ Δ) ∈ rc.calls)
    (hD0 : rc.wl (ρ.f D0) = []) (hD1 : rc.wl (ρ.f D1) = []) (hD2 : rc.wl (ρ.f D2) = [])
    (hD3 : rc.wl (ρ.f D3) = []) (hI : Inv (ρ.iview (L.commit s))) :
    cc (ρ.iview (L.commit s)) ≠ 0#3 ∧ Fifo.queue (ρ.iview (L.commit s)) ≠ [] ∧
      Fifo.queue (ρ.iview ((rc.upd L s x).commit s)) = (Fifo.queue (ρ.iview (L.commit s))).tail ∧
      Inv (ρ.iview ((rc.upd L s x).commit s)) := by
  have hg := call_guard_iview hr hf ha
  have hne : cc (ρ.iview (L.commit s)) ≠ 0#3 :=
    (deq_guard_iff (ρ.iview (L.commit s)) ((callDeq n j ρ : ACall Γ Δ).argv (L.view s) x)).1 hg
  have key : ∀ en ∈ deqM.writes, ρ.iview ((rc.upd L s x).commit s) en.1 =
      nextG true false 0#32 (ρ.iview (L.commit s)) en.1 := fun en hen =>
    (call_write_iview hr hf ha en hen).trans
      (deq_writes (ρ.iview (L.commit s)) ((callDeq n j ρ : ACall Γ Δ).argv (L.view s) x) en hen)
  have hnext : ρ.iview ((rc.upd L s x).commit s) =
      nextG true false 0#32 (ρ.iview (L.commit s)) := by
    funext k
    match k with
    | ⟨0, _⟩ => exact key (deqM.writes.get ⟨0, by decide⟩) (List.get_mem ..)
    | ⟨1, _⟩ => exact key (deqM.writes.get ⟨1, by decide⟩) (List.get_mem ..)
    | ⟨2, _⟩ =>
      exact (call_unwritten_iview (a := callDeq n j ρ) hr (⟨2, by decide⟩ : Fin G.length) hD0).trans
        (deq_unwritten _ 0#32 ⟨2, by decide⟩ (by
          intro en hen h
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          exact absurd hen List.not_mem_nil)).symm
    | ⟨3, _⟩ =>
      exact (call_unwritten_iview (a := callDeq n j ρ) hr (⟨3, by decide⟩ : Fin G.length) hD1).trans
        (deq_unwritten _ 0#32 ⟨3, by decide⟩ (by
          intro en hen h
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          exact absurd hen List.not_mem_nil)).symm
    | ⟨4, _⟩ =>
      exact (call_unwritten_iview (a := callDeq n j ρ) hr (⟨4, by decide⟩ : Fin G.length) hD2).trans
        (deq_unwritten _ 0#32 ⟨4, by decide⟩ (by
          intro en hen h
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          exact absurd hen List.not_mem_nil)).symm
    | ⟨5, _⟩ =>
      exact (call_unwritten_iview (a := callDeq n j ρ) hr (⟨5, by decide⟩ : Fin G.length) hD3).trans
        (deq_unwritten _ 0#32 ⟨5, by decide⟩ (by
          intro en hen h
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          rcases List.mem_cons.1 hen with rfl | hen
          · exact absurd h (by decide)
          exact absurd hen List.not_mem_nil)).symm
  rw [hnext]
  obtain ⟨hq, hi, hn⟩ := deq_local _ hI hne
  exact ⟨hne, hn, hq, hi⟩

/-- `first` in any calling context (a value call, read at port 0 in the start view of the rule):
its value is the head of the prefix queue, and its guard is "not empty" of the prefix queue.
Hypothesis: the rule's footprint contains the registers `first` reads (true when the call occurs
in the rule). -/
theorem first_in_context (hr : rc.refusal = none) (hf : rc.fires L s x = true)
    {n j : Nat} {ρ : Ren G Γ} (hrd : ∀ k : Fin G.length, rc.rd .p0 (ρ.f k) = true)
    (hI : Inv (ρ.iview (L.commit s))) :
    (vcallFirst n j ρ : EC Γ Δ 32).denote (L.view s) x = firstVal (ρ.iview (L.commit s)) ∧
    ((vcallFirst n j ρ : EC Γ Δ 32).cg (L.view s) x = true ↔
      Fifo.queue (ρ.iview (L.commit s)) ≠ []) ∧
    ((vcallFirst n j ρ : EC Γ Δ 32).cg (L.view s) x = true →
      (Fifo.queue (ρ.iview (L.commit s))).head? =
        some ((vcallFirst n j ρ : EC Γ Δ 32).denote (L.view s) x)) := by
  have hv : ∀ k, ρ.view (L.view s) .p0 k = ρ.iview (L.commit s) k := fun k => by
    unfold Ren.view Ren.iview
    rw [view_eq_commit hr hf .p0 _ (hrd k)]
  have hval : (vcallFirst n j ρ : EC Γ Δ 32).denote (L.view s) x = firstVal (ρ.iview (L.commit s)) :=
    first_body (ρ.view (L.view s)) (ρ.iview (L.commit s)) hv _
  have hcg : (vcallFirst n j ρ : EC Γ Δ 32).cg (L.view s) x = true ↔
      cc (ρ.iview (L.commit s)) ≠ 0#3 := by
    have e : (vcallFirst n j ρ : EC Γ Δ 32).cg (L.view s) x =
        decide (firstM.guard.denote (ρ.view (L.view s))
          (fun i : Fin firstM.params.length => EC.denote (L.view s) x (Fin.elim0 i : EC Γ Δ _)) = 1#1) := by
      simp [vcallFirst, EC.cg]
      intro _ i
      exact Fin.elim0 i
    rw [e, decide_eq_true_eq]
    exact first_guard_iff _ _ hv _
  refine ⟨hval, hcg.trans (not_empty_iff _), fun h => ?_⟩
  rw [hval]
  exact first_local _ hI (hcg.1 h)

end Context

end FifoT

end Sparkle.Gaa.Methods
