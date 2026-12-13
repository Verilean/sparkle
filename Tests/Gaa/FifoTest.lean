/-
  GAA pipeline FIFO controls (spec level): concrete `cycleP` runs of the rules of
  `Sparkle/Gaa/Fifo.lean`, and `#print axioms` for the theorems of
  `Sparkle/Gaa/FifoTheorems.lean`.

  Long runs use `#guard` (compiled evaluation); the short ones are also kernel
  checked (`decide +kernel`).  `trace` keeps the state as a `Regs` record between
  cycles (see `Fifo.lean`): as a chain of functions it is exponential in the
  number of cycles in compiled code.
-/
import Sparkle.Gaa.FifoTheorems
import Sparkle.Gaa.AxiomCheck
namespace Sparkle.Gaa.Fifo.FTest
open Sparkle.Gaa Sparkle.Gaa.Fifo

abbrev Script := List (Bool × Nat × Bool)

/-- Input script: (enqValid, enqData, deqReady) per cycle, then idle. -/
def script (l : Script) (t : Nat) : In Δ :=
  match l[t]? with
  | some (a, d, r) => mkIn a d r
  | none => mkIn false 0 false

/-- Did the rule that writes register `i` (enq: `D0`, deq: `H`) actually fire? -/
def firedW (sched : List R) (i : Fin Γ.length) (s : St Γ) (x : In Δ) : Bool :=
  (firedP sched s x).any fun r => (r.writes i).isSome

/-- Per cycle `t < n`: (enq fired, deq fired, dequeued value if deq fired). -/
def evs (sched : List R) (l : Script) (n : Nat) : List (Bool × Bool × Nat) :=
  (List.range n).map fun t =>
    let s := trace sched init (script l) t
    let x := script l t
    (firedW sched D0 s x, firedW sched H s x,
      if firedW sched H s x then (first s x).toNat else 0)

/-- Queue contents after `n` cycles. -/
def qAfter (sched : List R) (l : Script) (n : Nat) : List Nat :=
  (queue (trace sched init (script l) n)).map (·.toNat)

def both (n : Nat) : Script := (List.range n).map fun i => (true, i + 10, true)

/-! ### 1. sustained 1 enq + 1 deq per cycle: one transfer per cycle, data in order -/

-- cycle 0 is the warm-up (empty: nothing to dequeue); then one enq and one deq every cycle
#guard (evs fifoSched (both 12) 12).map (·.1) = List.replicate 12 true
#guard (evs fifoSched (both 12) 12).map (·.2.1) = false :: List.replicate 11 true
#guard ((evs fifoSched (both 12) 12).filter (·.2.1)).map (·.2.2) = (List.range 11).map (· + 10)
#guard qAfter fifoSched (both 12) 12 = [21]
example : (evs fifoSched (both 4) 4) =
    [(true, false, 0), (true, true, 10), (true, true, 11), (true, true, 12)] := by
  decide +kernel

/-! ### 2. full + simultaneous deq/enq -/

def fillThenBoth : Script :=
  [(true, 1, false), (true, 2, false), (true, 3, false), (true, 4, false), (true, 9, true)]

#guard qAfter fifoSched fillThenBoth 4 = [1, 2, 3, 4]
#guard (evs fifoSched fillThenBoth 5).getLast? = some (true, true, 1)   -- both fire, deq value 1
#guard qAfter fifoSched fillThenBoth 5 = [2, 3, 4, 9]
example : (evs fifoSched fillThenBoth 5).getLast? = some (true, true, 1) := by decide +kernel
example : qAfter fifoSched fillThenBoth 5 = [2, 3, 4, 9] := by decide +kernel

/-! ### 3. empty + simultaneous enq/deq: deq refused (no bypass) -/

#guard evs fifoSched [(true, 5, true)] 1 = [(true, false, 0)]
#guard qAfter fifoSched [(true, 5, true)] 1 = [5]
example : evs fifoSched [(true, 5, true)] 1 = [(true, false, 0)] := by decide +kernel
example : qAfter fifoSched [(true, 5, true)] 1 = [5] := by decide +kernel

/-! ### 4. back-pressure: deqReady low fills to 4, then enq is refused -/

def bp : Script := (List.range 6).map fun i => (true, i + 1, false)
#guard (evs fifoSched bp 6).map (·.1) = [true, true, true, true, false, false]
#guard (evs fifoSched bp 6).map (·.2.1) = List.replicate 6 false
#guard qAfter fifoSched bp 6 = [1, 2, 3, 4]
example : qAfter fifoSched bp 5 = [1, 2, 3, 4] := by decide +kernel

/-! ### 5. the same FIFO with every port at 0 (stage (a) behaviour) -/

-- never both rules in one cycle (also a theorem, `sched0_at_most_one`)
#guard (evs fifoSched0 (both 12) 12).all fun e => !(e.1 && e.2.1)
-- warm-up cycle enqueues, then enq and deq alternate: 6 transfers in 12 cycles, not 11
#guard (evs fifoSched0 (both 12) 12).map (·.1) =
  [true, false, true, false, true, false, true, false, true, false, true, false]
#guard ((evs fifoSched0 (both 12) 12).filter (·.2.1)).length = 6
#guard ((evs fifoSched (both 12) 12).filter (·.2.1)).length = 11
-- the transfers that do happen keep the data in order
#guard ((evs fifoSched0 (both 12) 12).filter (·.2.1)).map (·.2.2) = [10, 12, 14, 16, 18, 20]
example : ((evs fifoSched0 (both 4) 4).map fun e => (e.1, e.2.1)) =
    [(true, false), (false, true), (true, false), (false, true)] := by decide +kernel

/-! ### events and `first` against the output expressions (samples of the theorems) -/

#guard (List.range 12).all fun t =>
  let s := trace fifoSched init (script (both 12)) t
  let x := script (both 12) t
  enqOk s x == firedW fifoSched D0 s x && deqOk s x == firedW fifoSched H s x

-- the theorems apply to the executable trace of the controls
example (l : Script) (t : Nat) :
    accepted (trace fifoSched init (script l)) (script l) t =
      dequeued (trace fifoSched init (script l)) (script l) t ++
        queue (trace fifoSched init (script l) t) :=
  (isTrace_trace (script l)).conservation t

-- conservation on the sustained run: accepted = dequeued ++ queue, 12 cycles
#guard accepted (trace fifoSched init (script (both 12))) (script (both 12)) 12 =
  dequeued (trace fifoSched init (script (both 12))) (script (both 12)) 12 ++
    queue (trace fifoSched init (script (both 12)) 12)

/-! ### Axioms -/

#gaa_assert_axioms isTrace_trace

#gaa_assert_axioms IsTrace.events_fired
#gaa_assert_axioms IsTrace.queue_step
#gaa_assert_axioms IsTrace.first_head
#gaa_assert_axioms IsTrace.conservation
#gaa_assert_axioms IsTrace.length_le
#gaa_assert_axioms full_both
#gaa_assert_axioms empty_no_deq
#gaa_assert_axioms fifo_inv_cycle
#gaa_assert_axioms sched0_at_most_one

end Sparkle.Gaa.Fifo.FTest
