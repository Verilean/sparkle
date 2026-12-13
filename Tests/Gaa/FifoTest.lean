import Sparkle.Gaa.FifoTheorems
namespace Sparkle.Gaa.Fifo.FTest
open Sparkle.Gaa Sparkle.Gaa.Fifo

/-- Input script: (enqValid, enqData, deqReady) per cycle, then idle. -/
def script (l : List (Bool × Nat × Bool)) (t : Nat) : In Δ :=
  match l[t]? with
  | some (a, d, r) => mkIn a d r
  | none => mkIn false 0 false

/-- Per cycle `t < n`: (enq_ok, deq_ok, count, first value as Nat). -/
def evs (sched : List R) (l : List (Bool × Nat × Bool)) (n : Nat) :
    List (Bool × Bool × Nat × Nat) :=
  (List.range n).map fun t =>
    let s := trace sched init (script l) t
    (enqOk s (script l t), deqOk s (script l t), (s C).toNat, (first s (script l t)).toNat)

def cnt (sched : List R) (l : List (Bool × Nat × Bool)) (n : Nat) : Nat := (trace sched init (script l) n C).toNat

#eval evs fifoSched ((List.range 8).map fun i => (true, i + 10, true)) 8
#eval evs fifoSched0 ((List.range 8).map fun i => (true, i + 10, true)) 8
