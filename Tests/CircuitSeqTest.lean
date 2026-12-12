/-
  Tests for `circuit seq do` — multi-cycle sequential programs.

    1. Cycle-by-cycle simulation against hand-derived reference traces
       (waitUntil, single-step `while`, multi-state `while` body, `pause`,
       sequence-level `if`, `halt`, restart after the last statement).
    2. Cross-check: the same algorithm written by hand as a `circuit do`
       FSM (`match` on an explicit state register) gives the same trace.
    3. `#synthesizeVerilog` for every circuit.
    4. Macro errors via `#guard_msgs`.
    5. Frozen timing, each against a hand-written `circuit do` FSM:
       multi-state `while` + `pause` + sequence `if` + `halt`; a `while`
       that runs zero times (leaving takes one cycle); `waitUntil` whose
       condition is already true at cycle 0.
    6. `halt` until reset: the JIT model (`#sim`) restarts the program from
       its first statement after `reset`.
    7. The rules of a `circuit do` body hold inside each `step`: a register
       written twice in one step (also as a single-step `while` body) is
       refused; exclusive branches and writes in different steps are
       accepted.  Exactly one `return`, as the last statement.  A sequence
       `if` whose false branch is empty, and a user register named `seqPc`
       (the hidden program counter is hygienic).
-/

import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitSeq
import Sparkle.Core.JIT

open Sparkle.Core.Domain
open Sparkle.Core.Signal

namespace Sparkle.Tests.CircuitSeqTest

/-! ### 1. Sum four consecutive inputs after `start`. -/

/-- Wait for `start`, clear, add `x` on four consecutive cycles, then
    publish the sum in `result`. -/
def sum4Seq (start : Signal defaultDomain Bool) (x : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let acc ← Signal.reg 0#8
    let i ← Signal.reg 0#3
    let result ← Signal.reg 0#8
    waitUntil start
    step
      acc <~ 0#8
      i <~ 0#3
    while Signal.ult i (Signal.pure 4#3) do
      step
        acc <~ acc + x
        i <~ i + 1#3
    step
      result <~ acc
    return result

/-- The same algorithm as a hand-written FSM: 0 wait, 1 clear, 2 loop,
    3 publish. -/
def sum4Fsm (start : Signal defaultDomain Bool) (x : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  circuit do
    let acc ← Signal.reg 0#8
    let i ← Signal.reg 0#3
    let result ← Signal.reg 0#8
    let st ← Signal.reg 0#2
    match st with
    | 0#2 =>
      if start then
        st <~ 1#2
      else
    | 1#2 =>
      acc <~ 0#8
      i <~ 0#3
      st <~ 2#2
    | 2#2 =>
      if Signal.ult i (Signal.pure 4#3) then
        acc <~ acc + x
        i <~ i + 1#3
      else
        st <~ 3#2
    | _ =>
      result <~ acc
      st <~ 0#2
    return result

/-! ### 2. Multi-state loop body, `pause`, sequence-level `if`, `halt`. -/

def nestedSeq : Signal defaultDomain (BitVec 4) :=
  circuit seq do
    let n ← Signal.reg 0#4
    let k ← Signal.reg 0#2
    while Signal.ult k (Signal.pure 2#2) do
      step
        n <~ n + 1#4
      pause
      step
        k <~ k + 1#2
    if Signal.ult n (Signal.pure 3#4) then
      step
        n <~ 10#4
    else
      step
        n <~ 0#4
    halt
    return n

/-! ### 3. A program that restarts: a two-state toggle. -/

def toggleSeq : Signal defaultDomain (BitVec 1) :=
  circuit seq do
    let b ← Signal.reg 0#1
    step
      b <~ 1#1
    step
      b <~ 0#1
    return b

/-- `nestedSeq` by hand: 0 loop test, 1 n+1, 2 pause, 3 k+1, 4 if-test,
    5 n <~ 10, 6 n <~ 0, 7 halt. -/
def nestedFsm : Signal defaultDomain (BitVec 4) :=
  circuit do
    let n ← Signal.reg 0#4
    let k ← Signal.reg 0#2
    let st ← Signal.reg 0#3
    match st with
    | 0#3 =>
      if Signal.ult k (Signal.pure 2#2) then
        st <~ 1#3
      else
        st <~ 4#3
    | 1#3 =>
      n <~ n + 1#4
      st <~ 2#3
    | 2#3 =>
      st <~ 3#3
    | 3#3 =>
      k <~ k + 1#2
      st <~ 0#3
    | 4#3 =>
      if Signal.ult n (Signal.pure 3#4) then
        st <~ 5#3
      else
        st <~ 6#3
    | 5#3 =>
      n <~ 10#4
      st <~ 7#3
    | 6#3 =>
      n <~ 0#4
      st <~ 7#3
    | _ =>
      st <~ 7#3
    return n

/-! ### 4. A `while` whose test is false at once. -/

def zeroIterSeq : Signal defaultDomain (BitVec 4) :=
  circuit seq do
    let c ← Signal.reg 0#4
    while Signal.ult c (Signal.pure 0#4) do
      step
        c <~ c + 1#4
    step
      c <~ 7#4
    halt
    return c

/-- `zeroIterSeq` by hand: 0 loop (test false: leave), 1 c <~ 7, 2 halt. -/
def zeroIterFsm : Signal defaultDomain (BitVec 4) :=
  circuit do
    let c ← Signal.reg 0#4
    let st ← Signal.reg 0#2
    match st with
    | 0#2 =>
      if Signal.ult c (Signal.pure 0#4) then
        c <~ c + 1#4
      else
        st <~ 1#2
    | 1#2 =>
      c <~ 7#4
      st <~ 2#2
    | _ =>
      st <~ 2#2
    return c

#sim nestedSeq

section SynthesisChecks
#synthesizeVerilog sum4Seq
#synthesizeVerilog sum4Fsm
#synthesizeVerilog nestedSeq
#synthesizeVerilog toggleSeq
#synthesizeVerilog nestedFsm
#synthesizeVerilog zeroIterSeq
#synthesizeVerilog zeroIterFsm
end SynthesisChecks

/-! ### 4. Macro errors. -/

/-- error: circuit seq do: the program is empty (add a `step`, `waitUntil`, …) -/
#guard_msgs in
example : Signal defaultDomain (BitVec 1) :=
  circuit seq do
    let b ← Signal.reg 0#1
    return b

/-- error: circuit seq do: put `<~`, `if` and `match` inside a `step` -/
#guard_msgs in
example : Signal defaultDomain (BitVec 1) :=
  circuit seq do
    let b ← Signal.reg 0#1
    b <~ 1#1
    return b

/-- error: circuit seq do: register `r` is assigned with `<~` more than once in one `step`; merge the assignments into a single `<~` -/
#guard_msgs in
example : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let r ← Signal.reg 0#8
    step
      r <~ 1#8
      r <~ 2#8
    return r

/-- error: circuit seq do: register `r` is assigned with `<~` more than once in one `step`; merge the assignments into a single `<~` -/
#guard_msgs in
example (c : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let r ← Signal.reg 0#8
    while c do
      step
        r <~ r + 1#8
        r <~ 2#8
    return r

/-- error: circuit seq do: `return` must be the last statement (exactly one `return`, after the program) -/
#guard_msgs in
example : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let r ← Signal.reg 0#8
    pause
    return r
    return (Signal.pure 9#8)

/-- error: circuit seq do: `return` must be the last statement (exactly one `return`, after the program) -/
#guard_msgs in
example : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let r ← Signal.reg 0#8
    pause
    return r
    step
      r <~ 1#8

/-- Accepted: exclusive branches inside one step write `r` once each. -/
def exclusiveSeq (c : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let r ← Signal.reg 0#8
    step
      if c then
        r <~ 1#8
      else
        r <~ 2#8
    halt
    return r

/-- Accepted: the same register in different steps; a sequence `if` with an
    empty false branch; a user register named `seqPc`. -/
def stepsSeq (c : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let seqPc ← Signal.reg 0#8
    step
      seqPc <~ 1#8
    step
      seqPc <~ seqPc + 10#8
    if c then
      step
        seqPc <~ 100#8
    else
    halt
    return seqPc

/-! ### Simulation driver. -/

def sampleN {α} (s : Signal defaultDomain α) (n : Nat) : List α :=
  (List.range n).map (fun i => s.val i)

def check (label : String) (got expected : List Nat) : IO Bool := do
  if got == expected then
    IO.println s!"  PASS {label}"
    return true
  IO.println s!"  FAIL {label}\n    got      {got}\n    expected {expected}"
  return false

def main : IO Unit := do
  IO.println "--- circuit seq do ---"
  let mut ok := true
  -- start pulses at cycle 2; x(t) = t.  Clear at t3, loop t4..t7 adds
  -- 4+5+6+7 = 22, exit test t8, publish t9 (visible t10), then wait again.
  let start : Signal defaultDomain Bool := ⟨fun t => t == 2⟩
  let x : Signal defaultDomain (BitVec 8) := ⟨fun t => BitVec.ofNat 8 t⟩
  let sumExpected := List.replicate 10 0 ++ List.replicate 4 22
  let sumGot := (sampleN (sum4Seq start x) 14).map (·.toNat)
  ok := (← check "sum4Seq trace" sumGot sumExpected) && ok
  -- A second start pulse after the program restarts: sums x at t14..t17.
  let start2 : Signal defaultDomain Bool := ⟨fun t => t == 2 || t == 12⟩
  let seqLong := (sampleN (sum4Seq start2 x) 24).map (·.toNat)
  let fsmLong := (sampleN (sum4Fsm start2 x) 24).map (·.toNat)
  ok := (← check "sum4Seq restarts (second start)" (seqLong.drop 20)
    (List.replicate 4 (14 + 15 + 16 + 17))) && ok
  ok := (← check "sum4Seq == hand-written FSM (24 cycles)" seqLong fsmLong) && ok
  -- while header t0/t4/t8, n+1 at t1/t5, pause t2/t6, k+1 at t3/t7;
  -- if-test at t9 (n = 2 < 3), n <~ 10 at t10, then halt.
  let nestedExpected := [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 10, 10, 10, 10, 10]
  ok := (← check "nestedSeq trace" ((sampleN nestedSeq 16).map (·.toNat)) nestedExpected) && ok
  ok := (← check "toggleSeq restarts"
    ((sampleN toggleSeq 6).map (·.toNat)) [0, 1, 0, 1, 0, 1]) && ok
  -- 5. frozen timing against hand-written FSMs
  ok := (← check "nestedSeq == hand-written FSM (16 cycles)"
    ((sampleN nestedSeq 16).map (·.toNat)) ((sampleN nestedFsm 16).map (·.toNat))) && ok
  -- t0 test false (leaving takes this cycle), t1 c <~ 7 (visible t2), halt
  ok := (← check "zeroIterSeq trace" ((sampleN zeroIterSeq 6).map (·.toNat)) [0, 0, 7, 7, 7, 7]) && ok
  ok := (← check "zeroIterSeq == hand-written FSM (6 cycles)"
    ((sampleN zeroIterSeq 6).map (·.toNat)) ((sampleN zeroIterFsm 6).map (·.toNat))) && ok
  -- start already true at t0: waitUntil passes at t0, clear t1, loop t2..t5
  -- adds 2+3+4+5 = 14, exit test t6, publish t7 (visible t8)
  let start0 : Signal defaultDomain Bool := ⟨fun t => t == 0⟩
  let imm := (sampleN (sum4Seq start0 x) 14).map (·.toNat)
  ok := (← check "sum4Seq waitUntil true at cycle 0" imm (List.replicate 8 0 ++ List.replicate 6 14)) && ok
  ok := (← check "sum4Seq == hand-written FSM, start at cycle 0 (14 cycles)"
    imm ((sampleN (sum4Fsm start0 x) 14).map (·.toNat))) && ok
  -- 7. accepted forms
  ok := (← check "exclusiveSeq, c true" ((sampleN (exclusiveSeq ⟨fun _ => true⟩) 4).map (·.toNat)) [0, 1, 1, 1]) && ok
  ok := (← check "exclusiveSeq, c false" ((sampleN (exclusiveSeq ⟨fun _ => false⟩) 4).map (·.toNat)) [0, 2, 2, 2]) && ok
  -- t0 seqPc <~ 1, t1 +10 (11 at t2), t2 if-test, t3 <~ 100 when c (visible t4), else halt from t3
  ok := (← check "stepsSeq, c true" ((sampleN (stepsSeq ⟨fun _ => true⟩) 6).map (·.toNat)) [0, 1, 11, 11, 100, 100]) && ok
  ok := (← check "stepsSeq, c false (empty false branch)" ((sampleN (stepsSeq ⟨fun _ => false⟩) 6).map (·.toNat)) [0, 1, 11, 11, 11, 11]) && ok
  -- 6. halt until reset (JIT): 14 cycles, reset, 14 more cycles repeat the trace
  let sim ← nestedSeq.Sim.load
  Sparkle.Core.JIT.JIT.reset sim.handle
  let run14 : IO (List Nat) := do
    let mut acc : List Nat := []
    for _ in [:14] do
      Sparkle.Core.JIT.JIT.evalTick sim.handle
      acc := acc ++ [(← Sparkle.Core.JIT.JIT.getOutput sim.handle 0).toNat]
    return acc
  let first ← run14
  let afterHalt ← run14
  Sparkle.Core.JIT.JIT.reset sim.handle
  let again ← run14
  Sparkle.Core.JIT.JIT.destroy sim.handle
  ok := (← check "JIT nestedSeq == Signal trace (14 cycles)" first ((sampleN nestedSeq 14).map (·.toNat))) && ok
  ok := (← check "JIT nestedSeq stays halted" afterHalt (List.replicate 14 10)) && ok
  ok := (← check "JIT nestedSeq restarts after reset" again first) && ok
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.CircuitSeqTest
