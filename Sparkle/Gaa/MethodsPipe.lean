/-
  GAA unit E: the two-stage pipeline (`notes/gaa/methods-design.md` §6.2) as `RuleC` values.

  Two instances `f1`, `f2` of the FIFO template (registers 0-5 and 6-11 of the design), inputs
  `inValid`, `inData`, `outReady`, a fixed total pure function `g`, three rules
  * `output : outReady => f2.deq`
  * `stage1 : f2.enq (g f1.first); f1.deq`
  * `input  : inValid => f1.enq inData`
  scheduled `[output, stage1, input]`, and the returned observations `out_valid = f2.first.valid`,
  `out_data = f2.first`, `out_ok`, `in_ok`.
-/
import Sparkle.Gaa.MethodsFifo

set_option linter.unusedVariables false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

namespace Pipe

abbrev G : List Nat := FifoT.G
/-- The registers of the pipeline: `f1` (0-5), `f2` (6-11). -/
abbrev ΓP : List Nat := G ++ G
/-- `inValid`, `inData`, `outReady`. -/
abbrev ΔP : List Nat := Fifo.Δ

def ρ1 : Ren G ΓP where
  f := fun k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by decide)⟩
  hw := by decide

def ρ2 : Ren G ΓP where
  f := fun k => ⟨k.val + 6, by have := k.isLt; simp [G, FifoT.G, Fifo.Γ] at this ⊢; omega⟩
  hw := by decide

def f1 : Inst ΓP := ⟨"f1", FifoT.tpl, ρ1⟩
def f2 : Inst ΓP := ⟨"f2", FifoT.tpl, ρ2⟩

def design : Design ΓP := Design.ofInsts [f1, f2]

/-- The fixed total pure function of the pipeline (a core expression with one use of its argument). -/
def gE (e : EC ΓP ΔP 32) : EC ΓP ΔP 32 := .add (.mul e (.const 3)) (.const 7)

def gFun (v : BitVec 32) : BitVec 32 := v * 3 + 7

-- The callees are those of `design` (`design.vcs`: f1.first, f1.full, f2.first, f2.full;
-- `design.acs`: f1.enq, f1.deq, f2.enq, f2.deq); `callees_of_design` checks it.

abbrev iInValid : Fin ΔP.length := ⟨0, by decide⟩
abbrev iInData : Fin ΔP.length := ⟨1, by decide⟩
abbrev iOutReady : Fin ΔP.length := ⟨2, by decide⟩

def f1First : EC ΓP ΔP 32 := FifoT.vcallFirst 0 0 ρ1
def f1Full : EC ΓP ΔP 1 := FifoT.vcallFull 0 1 ρ1
def f2First : EC ΓP ΔP 32 := FifoT.vcallFirst 1 0 ρ2
def f2Full : EC ΓP ΔP 1 := FifoT.vcallFull 1 1 ρ2
def f1Valid : EC ΓP ΔP 1 := FifoT.vvalidFirst 0 0 ρ1
def f2Valid : EC ΓP ΔP 1 := FifoT.vvalidFirst 1 0 ρ2

/-- `output : outReady => f2.deq` -/
def output : RuleC design ΔP where
  guard := .inp iOutReady
  writes := fun _ => none
  calls := [FifoT.callDeq 1 1 ρ2]

/-- `stage1 : f2.enq (g f1.first); f1.deq` -/
def stage1 : RuleC design ΔP where
  guard := .const 1
  writes := fun _ => none
  calls := [FifoT.callEnq 1 0 ρ2 (gE f1First), FifoT.callDeq 0 1 ρ1]

/-- `input : inValid => f1.enq inData` -/
def input : RuleC design ΔP where
  guard := .inp iInValid
  writes := fun _ => none
  calls := [FifoT.callEnq 0 0 ρ1 (.inp iInData)]

def schedC : List (RuleC design ΔP) := [output, stage1, input]

/-- The observations, as one returned bit vector: `in_ok ++ out_ok ++ out_data ++ out_valid`
(most significant first). -/
def outOk : EC ΓP ΔP 1 := .and (.inp iOutReady) f2Valid
def stage1Ok : EC ΓP ΔP 1 := .and f1Valid (.or (.not f2Full) outOk)
def inOk : EC ΓP ΔP 1 := .and (.inp iInValid) (.or (.not f1Full) stage1Ok)

def outC : EC ΓP ΔP 35 := .cat (.cat (.cat inOk outOk) f2First) f2Valid

/-- The returned expression (port 0 reads only). -/
def outE : E ΓP ΔP 35 := outC.val.erase

def init : St ΓP := fun _ => BitVec.ofNat _ 0

/-- The callees written in the rules are the entries of the design's tables
(`design.vcs`: f1.first, f1.full, f2.first, f2.full; `design.acs`: f1.enq, f1.deq, f2.enq, f2.deq). -/
theorem callees_of_design :
    design.vcs.get ⟨0, by decide⟩ = (⟨0, 0, FifoT.G, ρ1, FifoT.firstM⟩ : VCallee ΓP) ∧
    design.vcs.get ⟨1, by decide⟩ = (⟨0, 1, FifoT.G, ρ1, FifoT.fullM⟩ : VCallee ΓP) ∧
    design.vcs.get ⟨2, by decide⟩ = (⟨1, 0, FifoT.G, ρ2, FifoT.firstM⟩ : VCallee ΓP) ∧
    design.vcs.get ⟨3, by decide⟩ = (⟨1, 1, FifoT.G, ρ2, FifoT.fullM⟩ : VCallee ΓP) ∧
    design.acs.get ⟨0, by decide⟩ = (⟨0, 0, FifoT.G, ρ1, FifoT.enqM⟩ : ACallee ΓP) ∧
    design.acs.get ⟨1, by decide⟩ = (⟨0, 1, FifoT.G, ρ1, FifoT.deqM⟩ : ACallee ΓP) ∧
    design.acs.get ⟨2, by decide⟩ = (⟨1, 0, FifoT.G, ρ2, FifoT.enqM⟩ : ACallee ΓP) ∧
    design.acs.get ⟨3, by decide⟩ = (⟨1, 1, FifoT.G, ρ2, FifoT.deqM⟩ : ACallee ΓP) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refusal_output : output.refusal = none := by decide +kernel
theorem refusal_stage1 : stage1.refusal = none := by decide +kernel
theorem refusal_input : input.refusal = none := by decide +kernel

/-! ### The three flattened rules, written out

These are what `flatten` returns (`flatten_sched`, by `rfl` on every register); the proofs and
the circuit generator use the written-out form. -/

/-- Register `i` read at port `p`. -/
abbrev rg (p : Port) (i : Nat) (h : i < ΓP.length := by decide) :
    EP ΓP ΔP (ΓP.get (⟨i, h⟩ : Fin ΓP.length)) := .regAt p ⟨i, h⟩

/-- `f1.first`'s body (port 0). -/
def first1 : EP ΓP ΔP 32 :=
  .mux (.eq (rg .p0 0) (.const 0)) (rg .p0 2)
    (.mux (.eq (rg .p0 0) (.const 1)) (rg .p0 3)
      (.mux (.eq (rg .p0 0) (.const 2)) (rg .p0 4) (rg .p0 5)))

/-- `output`: `outReady ∧ count2@0 ≠ 0`; `f2.deq` (port 0). -/
def rO : RuleP ΓP ΔP :=
  .ofList (.and (.inp iOutReady) (.not (.eq (rg .p0 7) (.const 0))))
    [⟨⟨6, by decide⟩, .p0, .add (rg .p0 6) (.const 1)⟩, ⟨⟨7, by decide⟩, .p0, .sub (rg .p0 7) (.const 1)⟩]

/-- Slot of `f2.enq`. -/
def slot2 : EP ΓP ΔP 2 := .add (rg .p1 6) (.slice (rg .p1 7) 1 0)

def gFirst1 : EP ΓP ΔP 32 := .add (.mul first1 (.const 3)) (.const 7)

/-- `stage1`: `f2.enq (g f1.first)` (port 1, after `output`'s `deq`) and `f1.deq` (port 0); the guard is
the guards of both calls and of `f1.first`. -/
def rS : RuleP ΓP ΔP :=
  .ofList (.and (.const 1) (.and (.not (.eq (rg .p1 7) (.const 4)))
      (.and (.not (.eq (rg .p0 1) (.const 0))) (.not (.eq (rg .p0 1) (.const 0))))))
    [⟨⟨7, by decide⟩, .p1, .add (rg .p1 7) (.const 1)⟩,
     ⟨⟨8, by decide⟩, .p1, .mux (.eq slot2 (.const 0)) gFirst1 (rg .p1 8)⟩,
     ⟨⟨9, by decide⟩, .p1, .mux (.eq slot2 (.const 1)) gFirst1 (rg .p1 9)⟩,
     ⟨⟨10, by decide⟩, .p1, .mux (.eq slot2 (.const 2)) gFirst1 (rg .p1 10)⟩,
     ⟨⟨11, by decide⟩, .p1, .mux (.eq slot2 (.const 3)) gFirst1 (rg .p1 11)⟩,
     ⟨⟨0, by decide⟩, .p0, .add (rg .p0 0) (.const 1)⟩,
     ⟨⟨1, by decide⟩, .p0, .sub (rg .p0 1) (.const 1)⟩]

/-- Slot of `f1.enq`. -/
def slot1 : EP ΓP ΔP 2 := .add (rg .p1 0) (.slice (rg .p1 1) 1 0)

/-- `input`: `inValid ∧ count1@1 ≠ 4`; `f1.enq inData` (port 1). -/
def rI : RuleP ΓP ΔP :=
  .ofList (.and (.inp iInValid) (.not (.eq (rg .p1 1) (.const 4))))
    [⟨⟨1, by decide⟩, .p1, .add (rg .p1 1) (.const 1)⟩,
     ⟨⟨2, by decide⟩, .p1, .mux (.eq slot1 (.const 0)) (.inp iInData) (rg .p1 2)⟩,
     ⟨⟨3, by decide⟩, .p1, .mux (.eq slot1 (.const 1)) (.inp iInData) (rg .p1 3)⟩,
     ⟨⟨4, by decide⟩, .p1, .mux (.eq slot1 (.const 2)) (.inp iInData) (rg .p1 4)⟩,
     ⟨⟨5, by decide⟩, .p1, .mux (.eq slot1 (.const 3)) (.inp iInData) (rg .p1 5)⟩]

/-- The flattened schedule `[output, stage1, input]`. -/
def sched : List (RuleP ΓP ΔP) := [rO, rS, rI]

/-- The same schedule with every read and write at port 0 (stage (a) behaviour). -/
def sched0 : List (RuleP ΓP ΔP) := sched.map fun r => r.erase.lift0

theorem RuleP.ext' {r r' : RuleP ΓP ΔP} (hg : r.guard = r'.guard)
    (hw : ∀ i, r.writes i = r'.writes i) : r = r' := by
  cases r; cases r'
  simp only at hg
  subst hg
  congr
  funext i
  exact hw i

theorem flattenOk_output : flattenOk output = rO := by
  apply RuleP.ext'
  · rfl
  · intro i
    match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl

theorem flattenOk_stage1 : flattenOk stage1 = rS := by
  apply RuleP.ext'
  · rfl
  · intro i
    match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl

theorem flattenOk_input : flattenOk input = rI := by
  apply RuleP.ext'
  · rfl
  · intro i
    match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl

/-- The schedule flattens (no refusal), to the written-out `sched`. -/
theorem flatten_sched : flattenAll schedC = .ok sched := by
  have h1 := (RuleC.flatten_ok_iff output).2 refusal_output
  have h2 := (RuleC.flatten_ok_iff stage1).2 refusal_stage1
  have h3 := (RuleC.flatten_ok_iff input).2 refusal_input
  simp only [schedC, sched, flattenAll, ← flattenOk_output, ← flattenOk_stage1, ← flattenOk_input,
    flattenOk, h1, h2, h3]

/-- The returned observations flatten to `outE` (all reads at port 0). -/
theorem flatten_out : flattenOut design outC = .ok outE := by
  unfold flattenOut
  have h1 : outC.reads.find? design.owned = none := by decide +kernel
  have h2 : (List.finRange ΓP.length).find? (fun i => outC.val.uses .p1 i) = none := by
    decide +kernel
  simp only [h1, h2]
  rfl

/-! ### The two FIFOs inside a pipeline state -/

/-- The registers of one instance, as a FIFO state. -/
def half (ρ : Ren G ΓP) (s : St ΓP) : St G := fun k => bvCast (ρ.hw k) (s (ρ.f k))

def q1 (s : St ΓP) : List (BitVec 32) := Fifo.queue (half ρ1 s)
def q2 (s : St ΓP) : List (BitVec 32) := Fifo.queue (half ρ2 s)

end Pipe

end Sparkle.Gaa.Methods
