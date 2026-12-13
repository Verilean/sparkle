import Sparkle.Gaa.MethodsRulesFifo
import Sparkle.Gaa.MethodsPipeGen

/-!
  GAA unit E, part 2: the two-stage pipeline of `MethodsPipe.lean` in `rules do`, with the surface
  syntax of methods.

  The command elaborates the three rules to `RuleC` values over `pipeRules.design`, runs the core's
  `flatten` / `flattenOut` (a refusal would be an error here), writes the flattened `RuleP`s and the
  returned expression out, proves by `rfl` that `flatten` returns them (`pipeRules.flatten_sched`,
  `pipeRules.flatten_out`) and emits the circuit `pipeRules` through the `rules do` emission (shared
  subterms).  Below: the values equal the hand-written ones, so the theorems on `Pipe` apply.
-/

namespace Sparkle.Gaa.Methods.Surface
open Sparkle.Gaa.RulesDo

rules pipeRules (inValid : Bool) (inData : BitVec 32) (outReady : Bool) do
  inst f1 : Fifo
  inst f2 : Fifo
  let out_ok := outReady &&& f2.first.valid
  let stage1_ok := f1.first.valid &&& (~~~f2.full ||| out_ok)
  let in_ok := inValid &&& (~~~f1.full ||| stage1_ok)
  rule output when outReady => f2.deq
  rule stage1 => f2.enq (f1.first * 3 + 7); f1.deq
  rule input when inValid => f1.enq inData
  schedule [output, stage1, input]
  return in_ok ++ out_ok ++ f2.first ++ f2.first.valid

/-! ### The values are the core's values -/

theorem pipeRules_insts : pipeRules.insts = [Pipe.f1, Pipe.f2] := rfl
theorem pipeRules_design : pipeRules.design = Pipe.design := rfl
theorem pipeRules_ΓΔ : pipeRules.Γ = Pipe.ΓP ∧ pipeRules.Δ = Pipe.ΔP := ⟨rfl, rfl⟩
theorem pipeRules_init : pipeRules.init = Pipe.init := rfl

theorem pipeRules_output : pipeRules.ruleC.output = Pipe.output := rfl
theorem pipeRules_outC : pipeRules.outC = Pipe.outC := rfl

-- the call arguments are `match` functions; each side has its own `match_1`, so these two are by `congr`
theorem pipeRules_input : pipeRules.ruleC.input = Pipe.input := by
  simp only [pipeRules.ruleC.input, Pipe.input, FifoT.callEnq, RuleC.ofList]
  congr
  all_goals (funext j; match j with | ⟨0, _⟩ => rfl)

theorem pipeRules_stage1 : pipeRules.ruleC.stage1 = Pipe.stage1 := by
  simp only [pipeRules.ruleC.stage1, Pipe.stage1, FifoT.callEnq, FifoT.callDeq, RuleC.ofList]
  congr
  all_goals (funext j; match j with | ⟨0, _⟩ => rfl)

/-- The schedule of rules with calls. -/
theorem pipeRules_schedC : pipeRules.schedC = Pipe.schedC := by
  simp only [pipeRules.schedC, Pipe.schedC, pipeRules_output, pipeRules_stage1, pipeRules_input]
  rfl

/-- The flattened schedule and the returned expression. -/
theorem pipeRules_sched : pipeRules.sched = Pipe.sched := rfl
theorem pipeRules_out : pipeRules.out = Pipe.outE := rfl
theorem pipeRules_sys : pipeRules.sys = Pipe.sys := rfl

/-! ### The theorems of the pipeline, on the circuit of the surface version

`pipeRules.T4` is the general T4P for `pipeRules.sys`; `pipeRules_sys` rewrites it to `Pipe.sys`, and the
statements about `Pipe.sys` apply (`MethodsPipeCircuit.lean`). -/

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- `pipeRules.T4` for `Pipe.sys`. -/
theorem pipeRules_T4 (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) :
    Sparkle.Gaa.Gen.SysP.T4 Pipe.sys (Pipe.pipeIns iv id rdy) (pipeRules iv id rdy) := by
  rw [← pipeRules_sys]; exact pipeRules.T4 iv id rdy

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- Events are firings, on the circuit `pipeRules`. -/
theorem pipeRules_events (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (Pipe.inOkOf ((pipeRules iv id rdy).val t) = true ↔
        Pipe.rI ∈ firedP Pipe.sched (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) (Sparkle.Gaa.Gen.inAt (Pipe.pipeIns iv id rdy) t)) ∧
    (Pipe.outOkOf ((pipeRules iv id rdy).val t) = true ↔
        Pipe.rO ∈ firedP Pipe.sched (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) (Sparkle.Gaa.Gen.inAt (Pipe.pipeIns iv id rdy) t)) :=
  Pipe.circuit_events (pipeRules_T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
/-- Conservation, on the circuit `pipeRules`: the accepted inputs through `g` = the emitted outputs, then the
content of `f2`, then the content of `f1` through `g`. -/
theorem pipeRules_conservation (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (Pipe.acceptedC (Pipe.pipeIns iv id rdy) (pipeRules iv id rdy) t).map Pipe.gFun =
      Pipe.emittedC (pipeRules iv id rdy) t ++ Pipe.q2 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) ++
        (Pipe.q1 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).map Pipe.gFun :=
  Pipe.circuit_conservation (pipeRules_T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
theorem pipeRules_stage1_ready (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    Pipe.rS ∈ firedP Pipe.sched (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) (Sparkle.Gaa.Gen.inAt (Pipe.pipeIns iv id rdy) t) ↔
      Pipe.q1 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) ≠ [] ∧
        (if Pipe.oF (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) (Sparkle.Gaa.Gen.inAt (Pipe.pipeIns iv id rdy) t)
          then (Pipe.q2 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).tail
          else Pipe.q2 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).length < 4 :=
  Pipe.circuit_stage1 (pipeRules_T4 iv id rdy) t

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
theorem pipeRules_bounds (iv : Signal defaultDomain Bool) (id : Signal defaultDomain (BitVec 32))
    (rdy : Signal defaultDomain Bool) (t : Nat) :
    (Pipe.q1 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).length ≤ 4 ∧
      (Pipe.q2 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).length ≤ 4 :=
  Pipe.circuit_bounds (pipeRules_T4 iv id rdy) t

end Sparkle.Gaa.Methods.Surface
