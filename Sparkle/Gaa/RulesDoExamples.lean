import Sparkle.Gaa.RulesDo
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.GenPExamples
import Sparkle.Gaa.Fifo
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit B: the examples in `rules do`.  Each produces the same `Sys`/`SysP` as the existing
  hand-built definition (`rfl`, except the FIFO initial state, which is a `match` there); the
  generated `eq_toSignal` and `T4` pass the axiom allowlist.
-/

namespace Sparkle.Gaa.RulesDoExamples

open Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

/-! ### counter (no `schedule`: the declaration order up, down) -/

rules counter (inc dec : Bool) do
  reg cnt : BitVec 8 := 0#8
  rule up when inc => cnt <~ cnt + 1
  rule down when dec => cnt <~ cnt - 1
  return cnt

/-- the circuit is the one `gaa_circuit` makes from the existing system -/
theorem counter_circuit : counter = GenExamples.counterSig := rfl

theorem counter_sys : counter.sys = GenExamples.counterSys := rfl

/-! ### GCD (no `schedule`: the declaration order load, subA, subB) -/

rules gcdR (load : Bool) (ia ib : BitVec 8) do
  reg a : BitVec 8 := 0#8
  reg b : BitVec 8 := 0#8
  rule load when load => a <~ ia; b <~ ib
  rule subA when (b < a) &&& (b != 0) => a <~ a - b
  rule subB when (a ≤ b) &&& (a != 0) => b <~ b - a
  return a ++ b

/-- the circuit is the one `gaa_circuit` makes from the existing system -/
theorem gcdR_circuit : gcdR = GenExamples.gcdSig := rfl

theorem gcdR_sys : gcdR.sys = GenExamples.gcdSys := rfl

/-! ### mf: two rules that fire in the same cycle -/

rules mf (ea eb : Bool) do
  reg a : BitVec 4 := 0#4
  reg b : BitVec 4 := 0#4
  rule incA when ea => a <~ a + 1
  rule incB when eb => b <~ b + 1
  schedule [incA, incB]
  return a ++ b

/-- the circuit is the one `gaa_circuit` makes from the existing system -/
theorem mf_circuit : mf = GenExamples.mfSig := rfl

theorem mf_sys : mf.sys = GenExamples.mfSys := rfl

/-! ### fwd and ow: port 1 (forwarded value / forwarded guard, W0 then W1) -/

rules fwd (k : BitVec 4) do
  reg x : BitVec 4 := 0#4
  reg y : BitVec 4 := 0#4
  rule a => x <~ x + 1
  rule b when x@1 == k => y <~ x@1
  schedule [a, b]
  return x ++ y

/-- the circuit is the one `gaa_circuit` makes from the existing system -/
theorem fwd_circuit : fwd = GenPExamples.fwdSig := rfl

theorem fwd_sys : fwd.sys = GenPExamples.fwdSys := rfl

rules ow (ea eb : Bool) do
  reg x : BitVec 4 := 0#4
  rule a when ea => x <~ x + 1
  rule b when eb => x <~@1 x@1 + x@1
  schedule [a, b]
  return x

/-- the circuit is the one `gaa_circuit` makes from the existing system -/
theorem ow_circuit : ow = GenPExamples.owSig := rfl

theorem ow_sys : ow.sys = GenPExamples.owSys := rfl

/-! ### The pipeline FIFO (depth 4, 32-bit data) -/

rules fifo (enqValid : Bool) (enqData : BitVec 32) (deqReady : Bool) do
  reg head : BitVec 2 := 0#2
  reg count : BitVec 3 := 0#3
  reg d0 : BitVec 32 := 0#32
  reg d1 : BitVec 32 := 0#32
  reg d2 : BitVec 32 := 0#32
  reg d3 : BitVec 32 := 0#32
  let slot := head@1 + (count@1)[1 : 0]
  let deqOk := deqReady &&& (count != 0)
  let enqOk := enqValid &&& ((count != 4) ||| deqReady)
  let first := mux (head == 0) d0 (mux (head == 1) d1 (mux (head == 2) d2 d3))
  rule deq when deqOk =>
    head <~ head + 1
    count <~ count - 1
  rule enq when enqValid &&& (count@1 != 4) =>
    count <~@1 count@1 + 1
    if slot == 0 then d0 <~@1 enqData
    if slot == 1 then d1 <~@1 enqData
    if slot == 2 then d2 <~@1 enqData
    if slot == 3 then d3 <~@1 enqData
  schedule [deq, enq]
  return first ++ enqOk ++ deqOk

/-- The existing definitions of `Fifo.lean` as one system (outputs: first, enqOk, deqOk). -/
def fifoRef : SysP Fifo.Γ Fifo.Δ 34 :=
  ⟨Fifo.init, Fifo.fifoSched, E.cat (E.cat Fifo.firstE Fifo.enqOkE) Fifo.deqOkE⟩

theorem fifo_init : fifo.init = Fifo.init := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨n + 6, h⟩ => exact absurd h (by simp [fifo.Γ])

theorem fifo_sched : fifo.sys.sched = Fifo.fifoSched := rfl

theorem fifo_out : fifo.sys.out = fifoRef.out := rfl

theorem fifo_sys : fifo.sys = fifoRef := by
  show SysP.mk fifo.init fifo.sys.sched fifo.sys.out = SysP.mk Fifo.init Fifo.fifoSched fifoRef.out
  rw [fifo_init, fifo_sched, fifo_out]

#gaa_assert_axioms counter_circuit gcdR_circuit mf_circuit fwd_circuit ow_circuit
#gaa_assert_axioms counter_sys counter.eq_toSignal counter.T4
#gaa_assert_axioms gcdR_sys gcdR.eq_toSignal gcdR.T4
#gaa_assert_axioms mf_sys mf.eq_toSignal mf.T4
#gaa_assert_axioms fwd_sys fwd.eq_toSignal fwd.T4
#gaa_assert_axioms ow_sys ow.eq_toSignal ow.T4
#gaa_assert_axioms fifo_sys fifo.eq_toSignal fifo.T4

end Sparkle.Gaa.RulesDoExamples
