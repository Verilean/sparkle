/-
  GAA unit E: the local method lemmas (`MethodsFifoLemmas.lean`) used in the pipeline.

  `stage1` calls `f2.enq (g f1.first)` and `f1.deq`.  After `output` (the prefix log `L1`), the
  hypotheses of the calling-context lemmas hold, and they give the effect of `stage1` on the
  abstract queues: `f2` gets `g (head f1)` appended to what `output` left, `f1` loses its head.
  This is the same statement as `q1_cycle` / `q2_cycle`, reached through the method lemmas instead
  of the register-level step.
-/
import Sparkle.Gaa.MethodsFifoLemmas
import Sparkle.Gaa.MethodsPipeTheorems

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.Gaa.Methods.Pipe
open Sparkle.Gaa Sparkle.Gaa.Methods.FifoT

variable (s : St ΓP) (x : In ΔP)

/-! ### The calls and the footprints of `stage1` -/

theorem stage1_enq_mem : (callEnq 1 0 ρ2 (gE f1First) : ACall ΓP ΔP) ∈ stage1.calls :=
  List.mem_cons_self ..

theorem stage1_deq_mem : (callDeq 0 1 ρ1 : ACall ΓP ΔP) ∈ stage1.calls :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem stage1_wl_head2 : stage1.wl (ρ2.f H) = [] := rfl
theorem stage1_wl_data1_0 : stage1.wl (ρ1.f D0) = [] := rfl
theorem stage1_wl_data1_1 : stage1.wl (ρ1.f D1) = [] := rfl
theorem stage1_wl_data1_2 : stage1.wl (ρ1.f D2) = [] := rfl
theorem stage1_wl_data1_3 : stage1.wl (ρ1.f D3) = [] := rfl

/-- `stage1` reads, at port 0, the registers `f1.first` reads. -/
theorem stage1_reads_first1 : ∀ k : Fin G.length, stage1.rd .p0 (ρ1.f k) = true := by
  decide +kernel

/-! ### The prefix after `output` -/

theorem L1_commit_f1 : ρ1.iview ((L1 s x).commit s) = half ρ1 s := by
  funext k
  unfold L1
  split <;>
  · match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

theorem L1_commit_f2 : ρ2.iview ((L1 s x).commit s) = nextG (oF s x) false 0#32 (half ρ2 s) := by
  funext k
  unfold L1
  split <;> next hO =>
  · simp only [hO, ↓reduceIte, Bool.false_eq_true]
    match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

theorem stage1_fires (hS : sF s x = true) : stage1.fires (L1 s x) s x = true := by
  have h1 := stage1.toP_fires refusal_stage1 (L1 s x) s x
  have h2 : stage1.toP = rS := flattenOk_stage1
  rw [h2, rS_fires_L1] at h1
  rw [← h1]; exact hS

/-- `stage1` through the method lemmas: `f2` gets `g (head f1)` appended to its content after `output`. -/
theorem stage1_enq_effect (h : Inv s) (hS : sF s x = true) :
    (Fifo.queue (nextG (oF s x) false 0#32 (half ρ2 s))).length < 4 ∧
    Fifo.queue (ρ2.iview ((stage1.upd (L1 s x) s x).commit s)) =
      Fifo.queue (nextG (oF s x) false 0#32 (half ρ2 s)) ++ [gFun (firstVal (half ρ1 s))] := by
  have hn := sF_ne s x
  have hI1 : FifoT.Inv (ρ1.iview ((L1 s x).commit s)) := by
    rw [L1_commit_f1]; exact h.1
  have hI2 : FifoT.Inv (ρ2.iview ((L1 s x).commit s)) := by
    rw [L1_commit_f2]
    exact inv_nextG _ _ _ _ h.2 (fun ho => oF_ne s x ho) (by simp)
  have hf := stage1_fires s x hS
  obtain ⟨_, hl, hq, _⟩ := enq_in_context refusal_stage1 hf stage1_enq_mem stage1_wl_head2 hI2
  have hfirst := first_in_context (n := 0) (j := 0) (ρ := ρ1) (Δ := ΔP) refusal_stage1 hf
    stage1_reads_first1 hI1
  rw [L1_commit_f2] at hl hq
  have hv : (gE f1First).denote ((L1 s x).view s) x = gFun (firstVal (half ρ1 s)) := by
    show (f1First.denote ((L1 s x).view s) x) * 3 + 7 = _
    rw [show f1First = vcallFirst 0 0 ρ1 from rfl, hfirst.1, L1_commit_f1]
    rfl
  exact ⟨hl, by rw [hq, hv]⟩

/-- `stage1` through the method lemmas: `f1` loses its head. -/
theorem stage1_deq_effect (h : Inv s) (hS : sF s x = true) :
    Fifo.queue (ρ1.iview ((stage1.upd (L1 s x) s x).commit s)) = (Fifo.queue (half ρ1 s)).tail := by
  have hI1 : FifoT.Inv (ρ1.iview ((L1 s x).commit s)) := by
    rw [L1_commit_f1]; exact h.1
  have hf := stage1_fires s x hS
  obtain ⟨_, _, hq, _⟩ := deq_in_context refusal_stage1 hf stage1_deq_mem
    stage1_wl_data1_0 stage1_wl_data1_1 stage1_wl_data1_2 stage1_wl_data1_3 hI1
  rw [L1_commit_f1] at hq
  exact hq

end Sparkle.Gaa.Methods.Pipe
