/-
  GAA pipeline FIFO at the spec level (`notes/gaa/ports-design.md` §7): depth 4,
  32-bit data, as `RuleP` values on the port-annotated core of `Ports.lean`.

  Registers: `head` (2 bit), `count` (3 bit), four data registers.  Inputs:
  `enqValid`, `enqData`, `deqReady`.  Schedule `[deq, enq]`.  `deq` reads and
  writes `head`/`count` at port 0; `enq` reads them at port 1 (so it sees the
  `deq` writes of the same cycle) and writes `count` and the data registers at
  port 1.  Outputs are stage (a) expressions `E` on the cycle-start state.

  `fifoSched0` is the same FIFO with every port dropped to 0 (stage (a)
  behaviour), for the throughput comparison.
-/
import Sparkle.Gaa.Ports

namespace Sparkle.Gaa.Fifo
open Sparkle.Gaa

/-- `head`, `count`, `d0 .. d3`. -/
abbrev Γ : List Nat := [2, 3, 32, 32, 32, 32]
/-- `enqValid`, `enqData`, `deqReady`. -/
abbrev Δ : List Nat := [1, 32, 1]

abbrev H : Fin Γ.length := ⟨0, by decide⟩
abbrev C : Fin Γ.length := ⟨1, by decide⟩
abbrev D0 : Fin Γ.length := ⟨2, by decide⟩
abbrev D1 : Fin Γ.length := ⟨3, by decide⟩
abbrev D2 : Fin Γ.length := ⟨4, by decide⟩
abbrev D3 : Fin Γ.length := ⟨5, by decide⟩

abbrev iEnqValid : Fin Δ.length := ⟨0, by decide⟩
abbrev iEnqData : Fin Δ.length := ⟨1, by decide⟩
abbrev iDeqReady : Fin Δ.length := ⟨2, by decide⟩

/-- The empty FIFO. -/
def init : St Γ
  | ⟨0, _⟩ => 0#2
  | ⟨1, _⟩ => 0#3
  | ⟨2, _⟩ => 0#32
  | ⟨3, _⟩ => 0#32
  | ⟨4, _⟩ => 0#32
  | ⟨5, _⟩ => 0#32

/-- Build one input valuation. -/
def mkIn (enqValid : Bool) (enqData : Nat) (deqReady : Bool) : In Δ
  | ⟨0, _⟩ => if enqValid then 1#1 else 0#1
  | ⟨1, _⟩ => BitVec.ofNat 32 enqData
  | ⟨2, _⟩ => if deqReady then 1#1 else 0#1

abbrev R := RuleP Γ Δ
abbrev RA := Rule Γ Δ

def rdp (p : Port) (i : Fin Γ.length) : EP Γ Δ (Γ.get i) := .regAt p i

/-! ### Rules (ported) -/

/-- Slot written by `enq`, read through port 1: `head + count` mod 4. -/
def slot1 : EP Γ Δ 2 := .add (rdp .p1 H) (.slice (rdp .p1 C) 1 0)

/-- `deq`: `deqReady ∧ count ≠ 0`; `head := head + 1`, `count := count - 1`, port 0. -/
def deqRule : R :=
  .ofList (.and (.inp iDeqReady) (.not (.eq (rdp .p0 C) (.const 0))))
    [⟨H, .p0, .add (rdp .p0 H) (.const 1)⟩, ⟨C, .p0, .sub (rdp .p0 C) (.const 1)⟩]

/-- Write `enqData` into slot `k` if it is the slot of this enqueue, else hold. -/
def dslot (k : Nat) (i : Fin Γ.length) (h : Γ.get i = 32) :
    Σ i : Fin Γ.length, Port × EP Γ Δ (Γ.get i) :=
  ⟨i, .p1, .mux (.eq slot1 (.const k)) (h ▸ .inp iEnqData) (rdp .p1 i)⟩

/-- `enq`: `enqValid ∧ count@1 ≠ 4`; `count := count@1 + 1` and the data slot at port 1. -/
def enqRule : R :=
  .ofList (.and (.inp iEnqValid) (.not (.eq (rdp .p1 C) (.const 4))))
    [⟨C, .p1, .add (rdp .p1 C) (.const 1)⟩, dslot 0 D0 rfl, dslot 1 D1 rfl, dslot 2 D2 rfl, dslot 3 D3 rfl]

def fifoSched : List R := [deqRule, enqRule]

/-! ### Outputs: `E` on the cycle-start state and input -/

def deqOkE : E Γ Δ 1 := .and (.inp iDeqReady) (.not (.eq (.reg C) (.const 0)))
def enqOkE : E Γ Δ 1 :=
  .and (.inp iEnqValid) (.or (.not (.eq (.reg C) (.const 4))) (.inp iDeqReady))
def firstE : E Γ Δ 32 :=
  .mux (.eq (.reg H) (.const 0)) (.reg D0)
    (.mux (.eq (.reg H) (.const 1)) (.reg D1)
      (.mux (.eq (.reg H) (.const 2)) (.reg D2) (.reg D3)))

def deqOk (s : St Γ) (x : In Δ) : Bool := decide (deqOkE.denote s x = 1#1)
def enqOk (s : St Γ) (x : In Δ) : Bool := decide (enqOkE.denote s x = 1#1)
def first (s : St Γ) (x : In Δ) : BitVec 32 := firstE.denote s x

/-! ### The abstract queue represented by a state -/

/-- Data register `n mod 4`. -/
def dat (s : St Γ) (n : Nat) : BitVec 32 :=
  match n % 4 with
  | 0 => s D0
  | 1 => s D1
  | 2 => s D2
  | _ => s D3

/-- Contents, oldest first: `count` entries from slot `head`. -/
def queue (s : St Γ) : List (BitVec 32) :=
  (List.range (s C).toNat).map fun k => dat s ((s H).toNat + k)

/-! ### Traces -/

/-- The six register values as a plain record.  A `St` is a function, and compiled
code evaluates `cycleP s x` anew at every application, so a trace kept as `St` values
re-evaluates earlier cycles exponentially often; the record is evaluated once. -/
structure Regs where
  h : BitVec 2
  c : BitVec 3
  d0 : BitVec 32
  d1 : BitVec 32
  d2 : BitVec 32
  d3 : BitVec 32

def Regs.ofSt (s : St Γ) : Regs := ⟨s H, s C, s D0, s D1, s D2, s D3⟩

def Regs.toSt (r : Regs) : St Γ
  | ⟨0, _⟩ => r.h
  | ⟨1, _⟩ => r.c
  | ⟨2, _⟩ => r.d0
  | ⟨3, _⟩ => r.d1
  | ⟨4, _⟩ => r.d2
  | ⟨5, _⟩ => r.d3

def traceR (sched : List R) (s0 : St Γ) (x : Nat → In Δ) : Nat → Regs
  | 0 => Regs.ofSt s0
  | t + 1 => Regs.ofSt (cycleP sched (traceR sched s0 x t).toSt (x t))

/-- State after `t` cycles of `sched` from `s0` on inputs `x`. -/
def trace (sched : List R) (s0 : St Γ) (x : Nat → In Δ) (t : Nat) : St Γ :=
  (traceR sched s0 x t).toSt

/-! ### The same FIFO with every port at 0 (stage (a) behaviour) -/

def deqRule0 : R := deqRule.erase.lift0
def enqRule0 : R := enqRule.erase.lift0
def fifoSched0 : List R := [deqRule0, enqRule0]

end Sparkle.Gaa.Fifo
