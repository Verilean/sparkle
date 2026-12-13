/-
  GAA unit E: the pipeline FIFO as a module template (`notes/gaa/methods-design.md` §6.1).

  Registers as `Sparkle/Gaa/Fifo.lean` (`head`, `count`, `d0 .. d3`).  Methods:
  * action `enq (v)`: guard `count@1 ≠ 4`; `count := count@1 + 1`, `d_k := mux (slot = k) v d_k@1`,
    all at port 1 (it sees a `deq` of an earlier rule in the same cycle);
  * action `deq`: guard `count@0 ≠ 0`; `head := head@0 + 1`, `count := count@0 - 1`, port 0;
  * value `first`: guard `count@0 ≠ 0`, the head element, read at port 0;
  * value `full`: guard `1`, `count@0 = 4`, port 0 (so that a returned `ok` needs no register).
  The caller supplies the rest (`enqValid`, `deqReady`) as its own guard.
-/
import Sparkle.Gaa.MethodsTheorems
import Sparkle.Gaa.FifoTheorems

set_option linter.unusedVariables false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

namespace FifoT

abbrev G : List Nat := Fifo.Γ

abbrev H : Fin G.length := ⟨0, by decide⟩
abbrev C : Fin G.length := ⟨1, by decide⟩
abbrev D0 : Fin G.length := ⟨2, by decide⟩
abbrev D1 : Fin G.length := ⟨3, by decide⟩
abbrev D2 : Fin G.length := ⟨4, by decide⟩
abbrev D3 : Fin G.length := ⟨5, by decide⟩

abbrev P0 : List Nat := []
abbrev P1 : List Nat := [32]

def rd0 {Pr : List Nat} (i : Fin G.length) : EP G Pr (G.get i) := .regAt .p0 i
def rd1 {Pr : List Nat} (i : Fin G.length) : EP G Pr (G.get i) := .regAt .p1 i

/-- Slot written by `enq`: `head@1 + count@1[1:0]`. -/
def slot1 : EP G P1 2 := .add (rd1 H) (.slice (rd1 C) 1 0)

def enqGuard : EP G P1 1 := .not (.eq (rd1 C) (.const 4))

def enqM : AMeth G where
  name := "enq"
  params := P1
  guard := enqGuard
  writes :=
    [⟨C, .p1, .add (rd1 C) (.const 1)⟩,
     ⟨D0, .p1, .mux (.eq slot1 (.const 0)) (.inp ⟨0, by decide⟩) (rd1 D0)⟩,
     ⟨D1, .p1, .mux (.eq slot1 (.const 1)) (.inp ⟨0, by decide⟩) (rd1 D1)⟩,
     ⟨D2, .p1, .mux (.eq slot1 (.const 2)) (.inp ⟨0, by decide⟩) (rd1 D2)⟩,
     ⟨D3, .p1, .mux (.eq slot1 (.const 3)) (.inp ⟨0, by decide⟩) (rd1 D3)⟩]

def deqGuard : EP G P0 1 := .not (.eq (rd0 C) (.const 0))

def deqM : AMeth G where
  name := "deq"
  params := P0
  guard := deqGuard
  writes := [⟨H, .p0, .add (rd0 H) (.const 1)⟩, ⟨C, .p0, .sub (rd0 C) (.const 1)⟩]

def firstBody : EP G P0 32 :=
  .mux (.eq (rd0 H) (.const 0)) (rd0 D0)
    (.mux (.eq (rd0 H) (.const 1)) (rd0 D1)
      (.mux (.eq (rd0 H) (.const 2)) (rd0 D2) (rd0 D3)))

def firstM : VMeth G where
  name := "first"
  params := P0
  w := 32
  guard := deqGuard
  body := firstBody

def fullM : VMeth G where
  name := "full"
  params := P0
  w := 1
  guard := .const 1
  body := .eq (rd0 C) (.const 4)

/-- The template.  Value methods `first`, `full`; action methods `enq`, `deq`. -/
def tpl : Template where
  name := "Fifo"
  regs := G
  regNames := ["head", "count", "d0", "d1", "d2", "d3"]
  vms := [firstM, fullM]
  ams := [enqM, deqM]

/-- The identity placement (one instance in a design that is just the FIFO). -/
def Ren.refl (G : List Nat) : Ren G G := ⟨id, fun _ => rfl⟩

/-! ### One instance, flattened = the rules of `Fifo.lean` -/

def inst1 : Inst G := ⟨"f", tpl, Ren.refl G⟩

/-- The design that is just the FIFO. -/
def design1 : Design G := Design.ofInsts [inst1]

/-- `deq` rule: `deqReady => f.deq`. -/
def deqC : RuleC design1 Fifo.Δ where
  guard := .inp Fifo.iDeqReady
  writes := fun _ => none
  calls := [⟨design1.acs.get ⟨1, by decide⟩, fun j => Fin.elim0 j⟩]

/-- `enq` rule: `enqValid => f.enq enqData`. -/
def enqC : RuleC design1 Fifo.Δ where
  guard := .inp Fifo.iEnqValid
  writes := fun _ => none
  calls := [⟨design1.acs.get ⟨0, by decide⟩, fun | ⟨0, _⟩ => .inp Fifo.iEnqData⟩]

def schedC : List (RuleC design1 Fifo.Δ) := [deqC, enqC]

theorem RuleP.ext' {Γ Δ : List Nat} {r r' : RuleP Γ Δ} (hg : r.guard = r'.guard)
    (hw : ∀ i, r.writes i = r'.writes i) : r = r' := by
  cases r; cases r'
  simp only at hg
  subst hg
  congr
  funext i
  exact hw i

theorem deq_refusal : deqC.refusal = none := by decide +kernel
theorem enq_refusal : enqC.refusal = none := by decide +kernel

/-- The flattening of the one-instance `deq` rule is the `deq` rule of `Fifo.lean`. -/
theorem deq_flatten : deqC.flatten = .ok Fifo.deqRule := by
  have h : deqC.toP = Fifo.deqRule := by
    apply RuleP.ext'
    · rfl
    · intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
  rw [← h]
  exact (RuleC.flatten_ok_iff deqC).2 deq_refusal

/-- The flattening of the one-instance `enq` rule is the `enq` rule of `Fifo.lean`. -/
theorem enq_flatten : enqC.flatten = .ok Fifo.enqRule := by
  have h : enqC.toP = Fifo.enqRule := by
    apply RuleP.ext'
    · rfl
    · intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
  rw [← h]
  exact (RuleC.flatten_ok_iff enqC).2 enq_refusal

theorem sched_flatten : flattenAll schedC = .ok Fifo.fifoSched := by
  simp only [schedC, flattenAll, deq_flatten, enq_flatten]
  rfl

/-! ### Calls of the template's methods (the callee of an instance, placed at `ρ`) -/

section Calls
variable {Γ Δ : List Nat}

/-- `f.enq e` of the instance placed at `ρ` (`n`: instance number, `j`: method number in the
template, as in `Design.ofInsts`). -/
def callEnq (n j : Nat) (ρ : Ren G Γ) (e : EC Γ Δ 32) : ACall Γ Δ :=
  ⟨⟨n, j, G, ρ, enqM⟩, fun | ⟨0, _⟩ => e⟩

def callDeq (n j : Nat) (ρ : Ren G Γ) : ACall Γ Δ :=
  ⟨⟨n, j, G, ρ, deqM⟩, fun i => Fin.elim0 i⟩

/-- `f.first`, a value call. -/
def vcallFirst (n j : Nat) (ρ : Ren G Γ) : EC Γ Δ 32 :=
  .vcall ⟨n, j, G, ρ, firstM⟩ (fun i => Fin.elim0 i)

/-- `f.first.valid`: the guard of `first` as a value. -/
def vvalidFirst (n j : Nat) (ρ : Ren G Γ) : EC Γ Δ 1 :=
  .vvalid ⟨n, j, G, ρ, firstM⟩ (fun i => Fin.elim0 i)

/-- `f.full`, a value call. -/
def vcallFull (n j : Nat) (ρ : Ren G Γ) : EC Γ Δ 1 :=
  .vcall ⟨n, j, G, ρ, fullM⟩ (fun i => Fin.elim0 i)

end Calls

/-! ### The effect of the methods on the abstract queue -/

/-- `head` and `count` at their widths. -/
def hh (t : St G) : BitVec 2 := t H
def cc (t : St G) : BitVec 3 := t C

/-- The slot `enq` writes, given whether a `deq` happened before it in the cycle. -/
def idxG (dk : Bool) (t : St G) : BitVec 2 :=
  (if dk then hh t + 1#2 else hh t) + ((if dk then cc t - 1#3 else cc t).extractLsb' 0 2)

/-- The FIFO state after an optional `deq` (port 0) and an optional `enq ed` (port 1, seeing the
`deq`).  The write formulas are those of the template. -/
def nextG (dk ek : Bool) (ed : BitVec 32) (t : St G) : St G
  | ⟨0, _⟩ => if dk then hh t + 1#2 else hh t
  | ⟨1, _⟩ => if ek then (if dk then cc t - 1#3 else cc t) + 1#3 else (if dk then cc t - 1#3 else cc t)
  | ⟨2, _⟩ => if ek then (if (if idxG dk t = 0#2 then 1#1 else 0#1) = 1#1 then ed else t D0) else t D0
  | ⟨3, _⟩ => if ek then (if (if idxG dk t = 1#2 then 1#1 else 0#1) = 1#1 then ed else t D1) else t D1
  | ⟨4, _⟩ => if ek then (if (if idxG dk t = 2#2 then 1#1 else 0#1) = 1#1 then ed else t D2) else t D2
  | ⟨5, _⟩ => if ek then (if (if idxG dk t = 3#2 then 1#1 else 0#1) = 1#1 then ed else t D3) else t D3

/-- `Fifo.nextS` is `nextG` with the events of the FIFO rules. -/
theorem nextS_eq_nextG (s : St G) (x : In Fifo.Δ) :
    Fifo.nextS s x = nextG (Fifo.deqOk s x) (Fifo.enqOk s x) (Fifo.xED x) s := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

/-- The head of the queue of a FIFO state. -/
def firstVal (t : St G) : BitVec 32 :=
  if (if hh t = 0#2 then 1#1 else 0#1) = 1#1 then t D0 else
    if (if hh t = 1#2 then 1#1 else 0#1) = 1#1 then t D1 else
      if (if hh t = 2#2 then 1#1 else 0#1) = 1#1 then t D2 else t D3

/-- One step of the queue: an optional `deq`, then an optional `enq`. -/
theorem queueG_step (hd : BitVec 2) (c : BitVec 3) (d0 d1 d2 d3 ed : BitVec 32) (dk ek : Bool)
    (hc : c ≤ 4#3) (hdk : dk = true → c ≠ 0#3)
    (hek : ek = true → (if dk then c - 1#3 else c) ≠ 4#3) :
    Fifo.queueM (if dk then hd + 1#2 else hd)
      (if ek then (if dk then c - 1#3 else c) + 1#3 else (if dk then c - 1#3 else c))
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
    = (if dk then (Fifo.queueM hd c d0 d1 d2 d3).tail else Fifo.queueM hd c d0 d1 d2 d3) ++
        (if ek then [ed] else []) := by
  have hh := Fifo.bv2_cases hd
  have hc' := Fifo.bv3_cases c hc
  rcases hh with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    cases dk <;> cases ek <;> simp_all [Fifo.queueM, List.range_succ]

/-- The queue of `nextG`. -/
theorem queue_nextG (t : St G) (ed : BitVec 32) (dk ek : Bool) (hc : cc t ≤ 4#3)
    (hdk : dk = true → cc t ≠ 0#3) (hek : ek = true → (if dk then cc t - 1#3 else cc t) ≠ 4#3) :
    Fifo.queue (nextG dk ek ed t) =
      (if dk then (Fifo.queue t).tail else Fifo.queue t) ++ (if ek then [ed] else []) := by
  rw [Fifo.queue_eq, Fifo.queue_eq]
  exact queueG_step (t H) (t C) (t D0) (t D1) (t D2) (t D3) ed dk ek hc hdk hek

/-- `count ≤ 4` is preserved by an optional `deq` and an optional `enq` that respect the guards. -/
theorem inv_nextG (t : St G) (ed : BitVec 32) (dk ek : Bool) (hc : cc t ≤ 4#3)
    (hdk : dk = true → cc t ≠ 0#3) (hek : ek = true → (if dk then cc t - 1#3 else cc t) ≠ 4#3) :
    cc (nextG dk ek ed t) ≤ 4#3 := by
  show (if ek then (if dk then cc t - 1#3 else cc t) + 1#3 else (if dk then cc t - 1#3 else cc t)) ≤ 4#3
  generalize cc t = c at *
  revert c; cases dk <;> cases ek <;> decide +kernel

/-- The head of the queue, when not empty. -/
theorem head_firstVal (t : St G) (hc : cc t ≤ 4#3) (hne : cc t ≠ 0#3) :
    (Fifo.queue t).head? = some (firstVal t) :=
  Fifo.firstM (t H) (t C) (t D0) (t D1) (t D2) (t D3) hc hne

end FifoT

end Sparkle.Gaa.Methods
