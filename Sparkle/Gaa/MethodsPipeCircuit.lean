/-
  GAA unit E: the pipeline theorems on the circuit (`notes/gaa/methods-design.md` §6.4).

  The statements of `MethodsPipeTheorems.lean` are about the `cycleP` trace.  Here they are stated
  for any signals `x` (inputs) and `o` (the returned bit vector) that satisfy `SysP.T4 sys x o`;
  `pipeSig.T4` (the general T4P) is such a pair for the generated circuit.  The returned bit
  vector is `in_ok ++ out_ok ++ out_data ++ out_valid` (35 bits).
-/
import Sparkle.Gaa.MethodsPipeTheorems
import Sparkle.Gaa.GenPT4

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.Gaa.Methods.Pipe
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Methods.FifoT

/-- The rule system of the pipeline: initial registers, the flattened schedule, the observations. -/
def sys : SysP ΓP ΔP 35 := ⟨init, sched, outE⟩

/-- The same rules with every port at 0 (the comparison circuit). -/
def sys0 : SysP ΓP ΔP 35 := ⟨init, sched0, outE⟩

theorem sys_out : sys.out = outE := rfl
theorem sys_sched : sys.sched = sched := rfl

/-! ### The returned observations, decoded -/

def vOkV (s : St ΓP) : BitVec 1 := ~~~(if cnt2 s = 0#3 then 1#1 else 0#1)
def oOkV (s : St ΓP) (x : In ΔP) : BitVec 1 := xOR x &&& vOkV s
def sOkV (s : St ΓP) (x : In ΔP) : BitVec 1 :=
  ~~~(if cnt1 s = 0#3 then 1#1 else 0#1) &&& (~~~(if cnt2 s = 4#3 then 1#1 else 0#1) ||| oOkV s x)
def iOkV (s : St ΓP) (x : In ΔP) : BitVec 1 :=
  xIV x &&& (~~~(if cnt1 s = 4#3 then 1#1 else 0#1) ||| sOkV s x)

/-- The returned vector, as the four observations. -/
theorem outE_denote (s : St ΓP) (x : In ΔP) :
    outE.denote s x = (((iOkV s x ++ oOkV s x) ++ firstVal (half ρ2 s)) ++ vOkV s) := rfl

def inOkOf (b : BitVec 35) : Bool := b.getLsbD 34
def outOkOf (b : BitVec 35) : Bool := b.getLsbD 33
def validOf (b : BitVec 35) : Bool := b.getLsbD 0
def dataOf (b : BitVec 35) : BitVec 32 := b.extractLsb' 1 32

theorem pack_inOk (a b d : BitVec 1) (c : BitVec 32) : inOkOf (((a ++ b) ++ c) ++ d) = a.getLsbD 0 := by
  unfold inOkOf; simp only [BitVec.getLsbD_append]; simp

theorem pack_outOk (a b d : BitVec 1) (c : BitVec 32) : outOkOf (((a ++ b) ++ c) ++ d) = b.getLsbD 0 := by
  unfold outOkOf; simp only [BitVec.getLsbD_append]; simp

theorem pack_valid (a b d : BitVec 1) (c : BitVec 32) : validOf (((a ++ b) ++ c) ++ d) = d.getLsbD 0 := by
  unfold validOf; simp only [BitVec.getLsbD_append]; simp

theorem pack_data (a b d : BitVec 1) (c : BitVec 32) : dataOf (((a ++ b) ++ c) ++ d) = c := by
  unfold dataOf
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_append]
  simp [hi]

theorem bv1_getLsbD (a : BitVec 1) : a.getLsbD 0 = decide (a = 1#1) := by
  revert a; decide

theorem oOkV_iff (s : St ΓP) (x : In ΔP) : oF s x = decide (oOkV s x = 1#1) := rfl

theorem iOkV_iff (s : St ΓP) (x : In ΔP) (h : Inv s) : iF s x = decide (iOkV s x = 1#1) := by
  have h1 := h.1
  have h2 := h.2
  unfold iF cnt1' sF cnt2' oF iOkV sOkV oOkV vOkV
  generalize xIV x = a
  generalize xOR x = b
  generalize cnt1 s = c1 at *
  generalize cnt2 s = c2 at *
  revert a b c1 c2; decide +kernel

/-- What the returned vector says, on a state with the invariant. -/
theorem out_spec (s : St ΓP) (x : In ΔP) (h : Inv s) :
    inOkOf (outE.denote s x) = iF s x ∧ outOkOf (outE.denote s x) = oF s x ∧
      dataOf (outE.denote s x) = firstVal (half ρ2 s) ∧
      validOf (outE.denote s x) = decide (cnt2 s ≠ 0#3) := by
  rw [outE_denote]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pack_inOk, bv1_getLsbD, iOkV_iff s x h]
  · rw [pack_outOk, bv1_getLsbD, oOkV_iff]
  · rw [pack_data]
  · rw [pack_valid, bv1_getLsbD]
    unfold vOkV
    generalize cnt2 s = c
    revert c; decide

/-! ### The circuit: any `x`, `o` with `SysP.T4 sys x o` -/

/-- The register trace of the circuit is a trace of the flattened schedule. -/
theorem trace_of_T4 {x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)} {o : SigW 35}
    (h : SysP.T4 sys x o) : IsTraceP (sys.state x) (inAt x) := ⟨h.1, h.2.1⟩

/-- The input data the circuit saw at cycle `u`. -/
def dataIn (x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)) (u : Nat) : BitVec 32 := (x iInData).val u

/-- The inputs accepted (`in_ok` high) before cycle `t`, in order. -/
def acceptedC (x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)) (o : SigW 35) (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => inOkOf (o.val u)).map fun u => dataIn x u

/-- The outputs emitted (`out_ok` high) before cycle `t`, in order: `out_data` at those cycles. -/
def emittedC (o : SigW 35) (t : Nat) : List (BitVec 32) :=
  ((List.range t).filter fun u => outOkOf (o.val u)).map fun u => dataOf (o.val u)

/-- Circuit: `in_ok` / `out_ok` hold exactly when `input` / `output` fired. -/
theorem circuit_events {x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)} {o : SigW 35}
    (h : SysP.T4 sys x o) (t : Nat) :
    (inOkOf (o.val t) = true ↔ rI ∈ firedP sched (sys.state x t) (inAt x t)) ∧
    (outOkOf (o.val t) = true ↔ rO ∈ firedP sched (sys.state x t) (inAt x t)) := by
  have hi := (trace_of_T4 h).inv t
  have hs := out_spec (sys.state x t) (inAt x t) hi
  rw [h.2.2 t, sys_out]
  have ev := events_fired (sys.state x t) (inAt x t)
  rw [hs.1, hs.2.1]
  exact ⟨ev.2.2, ev.1⟩

/-- Circuit: `stage1` fires iff `f1` is not empty and `f2` is not full after `output`. -/
theorem circuit_stage1 {x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)} {o : SigW 35}
    (h : SysP.T4 sys x o) (t : Nat) :
    rS ∈ firedP sched (sys.state x t) (inAt x t) ↔
      q1 (sys.state x t) ≠ [] ∧
        (if oF (sys.state x t) (inAt x t) then (q2 (sys.state x t)).tail else q2 (sys.state x t)).length < 4 :=
  stage1_ready _ _ ((trace_of_T4 h).inv t)

/-- Circuit: conservation. -/
theorem circuit_conservation {x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)} {o : SigW 35}
    (h : SysP.T4 sys x o) (t : Nat) :
    (acceptedC x o t).map gFun =
      emittedC o t ++ q2 (sys.state x t) ++ (q1 (sys.state x t)).map gFun := by
  have tr := trace_of_T4 h
  have c := conservation tr t
  have e1 : acceptedC x o t = accepted (sys.state x) (inAt x) t := by
    unfold acceptedC accepted
    congr 1
    · apply List.filter_congr
      intro u _
      have hi := tr.inv u
      have hs := out_spec (sys.state x u) (inAt x u) hi
      rw [h.2.2 u, sys_out, hs.1]
  have e2 : emittedC o t = emitted (sys.state x) (inAt x) t := by
    unfold emittedC emitted
    have : ∀ u ∈ List.range t, (outOkOf (o.val u) = oF (sys.state x u) (inAt x u)) ∧
        dataOf (o.val u) = firstVal (half ρ2 (sys.state x u)) := by
      intro u _
      have hs := out_spec (sys.state x u) (inAt x u) (tr.inv u)
      rw [h.2.2 u, sys_out]
      exact ⟨hs.2.1, hs.2.2.1⟩
    rw [List.filter_congr (fun u hu => (this u hu).1)]
    apply List.map_congr_left
    intro u hu
    exact (this u (List.mem_filter.1 hu).1).2
  rw [e1, e2]
  exact c

/-- Circuit: both queues hold at most four items. -/
theorem circuit_bounds {x : ∀ j : Fin ΔP.length, SigW (ΔP.get j)} {o : SigW 35}
    (h : SysP.T4 sys x o) (t : Nat) :
    (q1 (sys.state x t)).length ≤ 4 ∧ (q2 (sys.state x t)).length ≤ 4 :=
  bounds (trace_of_T4 h) t

end Sparkle.Gaa.Methods.Pipe
