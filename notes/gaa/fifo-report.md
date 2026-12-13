# GAA pipeline FIFO at the spec level (unit D §7, unit C part 2)

Branch kjob/gaa-fifo, base 5464173f (kjob/gaa-ports). New files: `Sparkle/Gaa/Fifo.lean`,
`Sparkle/Gaa/FifoTheorems.lean`, `Tests/Gaa/FifoTest.lean`. Spec level only: `cycleP` traces, no circuit.

## Design
- Registers (`Γ = [2,3,32,32,32,32]`): `head` (2 bit), `count` (3 bit), `d0..d3`.
  Inputs (`Δ = [1,32,1]`): `enqValid`, `enqData`, `deqReady`. Schedule `[deqRule, enqRule]`.
- `deq`: guard `deqReady ∧ count@0 ≠ 0`; `head := head@0 + 1`, `count := count@0 - 1`, all at port 0.
- `enq`: guard `enqValid ∧ count@1 ≠ 4`; `count := count@1 + 1` and `d_k := mux (slot = k) enqData d_k@1`
  with `slot = head@1 + count@1[1:0]`, all writes at port 1. `enq` sees `deq`'s writes through port 1.
- Outputs are stage (a) `E` expressions on the cycle-start state and input:
  - `deq_ok = deqReady ∧ count ≠ 0`
  - `enq_ok = enqValid ∧ (count ≠ 4 ∨ deqReady)`
  - `first = d[head]` (mux chain on `head`)
- `queue s = (List.range count).map (fun k => d[(head + k) mod 4])`.

## Statements (as in the Lean files; `IsTrace st inp` is `st 0 = init ∧ ∀ t, st (t+1) = cycleP fifoSched (st t) (inp t)`)
```lean
theorem IsTrace.events_fired (h : IsTrace st inp) (t : Nat) :
    (enqOk (st t) (inp t) = true ↔ enqRule ∈ firedP fifoSched (st t) (inp t)) ∧
    (deqOk (st t) (inp t) = true ↔ deqRule ∈ firedP fifoSched (st t) (inp t))

theorem IsTrace.queue_step (h : IsTrace st inp) (t : Nat) :
    queue (st (t + 1)) = (if deqOk (st t) (inp t) then (queue (st t)).tail else queue (st t)) ++
      (if enqOk (st t) (inp t) then [xED (inp t)] else [])

theorem IsTrace.first_head (h : IsTrace st inp) (t : Nat) (hd : deqOk (st t) (inp t) = true) :
    (queue (st t)).head? = some (first (st t) (inp t))

def accepted st inp t := (((List.range t).filter fun u => enqOk (st u) (inp u)).map fun u => xED (inp u))
def dequeued st inp t := (((List.range t).filter fun u => deqOk (st u) (inp u)).map fun u => first (st u) (inp u))
theorem IsTrace.conservation (h : IsTrace st inp) (t : Nat) :
    accepted st inp t = dequeued st inp t ++ queue (st t)

theorem IsTrace.length_le (h : IsTrace st inp) (t : Nat) : (queue (st t)).length ≤ 4

theorem full_both (s) (x) (h : (queue s).length = 4) (hr : xDR x = 1#1) (hv : xEV x = 1#1) :
    deqOk s x = true ∧ enqOk s x = true
theorem empty_no_deq (s) (x) (h : queue s = []) : deqOk s x = false

-- state part, through T3P: one obligation per rule, cycle never unfolded
def Inv (s : St Γ) : Prop := sC s ≤ 4#3
theorem deq_preserves / enq_preserves   -- Inv s → guardV → Inv (body s x), on the erased rules
theorem fifo_inv_cycle (s x) (h : Inv s) : Inv (cycleP fifoSched s x)   -- T3P

-- the executable trace used by the controls is a trace in this sense
theorem isTrace_trace (inp) : IsTrace (trace fifoSched init inp) inp

-- stage (a) comparison, theorem
theorem sched0_at_most_one (s x) : (firedP fifoSched0 s x).length ≤ 1
```
Supporting steps: `firedP_eq` (the fired list is `[deq | deq_ok] ++ [enq | enq_ok]`, given `count ≤ 4`),
`cycle_eq` (`cycleP fifoSched s x = nextS s x`), `queueM_step` (pure refinement, finite case split on
`head`, `count`, `enqValid`, `deqReady`).

How the proof splits (as the brief says): the state part (`count ≤ 4`, which with the definition of
`queue` gives `length ≤ 4`) comes from T3P with one obligation per rule on the erased rules. The
events, the values and the conservation come from a step simulation: `firedP` and `cycleP` of the two
rules are computed from the port tables, and the queue refinement is a finite case split. The step
simulation uses the invariant `count ≤ 4` (a later `count - 1 = 4` would otherwise fake a full queue),
which is why `events_fired` is stated on a trace from `init`.

## Axioms (`#print axioms`, in `Tests/Gaa/FifoTest.lean`)
- `[propext, Quot.sound]`: `isTrace_trace`, `IsTrace.events_fired`, `IsTrace.first_head`,
  `IsTrace.length_le`, `full_both`, `empty_no_deq`, `fifo_inv_cycle`, `sched0_at_most_one`.
- `[propext, Classical.choice, Quot.sound]`: `IsTrace.queue_step`, `IsTrace.conservation`.
- No `sorry`, no `native_decide`, no `bv_decide`. Finite BitVec facts use `decide +kernel`
  (kernel reduction only).

## Controls (`Tests/Gaa/FifoTest.lean`; start state empty; per cycle (enq fired, deq fired, dequeued value))
`#guard` = compiled evaluation, `example … := by decide +kernel` = kernel checked (short runs).
"Fired" is measured from `firedP` (which rule wrote its register), not from the output formulas.
1. Sustained 1 enq + 1 deq each cycle, 12 cycles: enq fired every cycle; deq fired in cycles 1..11
   (cycle 0 is the warm-up, empty); dequeued values `[10..20]` in order; final queue `[21]`.
   Kernel: first 4 cycles `[(t,f,0),(t,t,10),(t,t,11),(t,t,12)]`.
2. Full + simultaneous: fill `1,2,3,4` with `deqReady` low, then `enq 9` with `deqReady`: both fire,
   dequeued value 1, queue `[2,3,4,9]` (guard and kernel).
3. Empty + simultaneous: `enq 5` with `deqReady` high on the empty FIFO: `(true, false, 0)`, queue `[5]`
   (guard and kernel). No bypass.
4. Back-pressure: `deqReady` low, 6 enq offers: accepted `[t,t,t,t,f,f]`, no deq, queue `[1,2,3,4]`.
5. Stage (a) all-port-0 version (`fifoSched0`, the same rules with every port at 0): over the same
   12-cycle offer enq and deq never fire together (also `sched0_at_most_one`); enq fires in cycles
   0,2,4,..; deq in 1,3,..,11. That is 6 transfers in 12 cycles against 11 for the ported version;
   data in order `[10,12,..,20]`. Kernel: first 4 cycles `[(t,f),(f,t),(t,f),(f,t)]`.
   This is the half-throughput limit for this encoding only (both rules write `count`).
6. Output formulas agree with the actual firings on the 12-cycle run (sample of `events_fired`);
   conservation holds on the run (`#guard`) and for every script as `example` via `isTrace_trace`.

## Build commands (this worktree, HEAD 1c02df91)
```
kjob lake build Sparkle.Gaa.Fifo Sparkle.Gaa.FifoTheorems Tests.Gaa.FifoTest
exit 0; "Build completed successfully (15 jobs)."
```
Earlier the same targets were built stepwise (exit 0 each). No `Tests.Ved.*` was built.

## Deviations from the frozen §7 and notes
- `lakefile.lean` was edited (three new roots: the two modules in lib `Sparkle.Gaa`, the test in lib
  `Tests.Gaa.CoreTest`). The brief lists new files only, but Lake cannot build a module that is
  not a root. No other existing file was changed.
- `first` validity is stated as `(queue s).head? = some (first s x)` for `deq_ok`; this gives `head` of
  a non-empty list without a separate non-emptiness argument.
- `queue` is a representation function of the state, not a relation; the representation invariant is
  `count ≤ 4` only (`head` is 2 bits; data registers are unconstrained).
- Events and values are proved for traces from `init` (the invariant is needed); `firedP_eq` and
  `queue_step` for a state are stated under `Inv`.
- Reset: only the initial state (`st 0 = init`) is covered. Reset in the middle of a run is not modelled.
- `trace` keeps a `Regs` record between cycles. As a chain of `St` functions it is exponential in the
  number of cycles in compiled code (measured: about 10x per cycle). `isTrace_trace` shows it is a trace.

## What the circuit-level step needs (not done here)
- T4P on the A generator for this system: the flag chain (R1, W0, W1 per register) and one port-1
  bypass mux per port-1 read (`head`, `count`, `d0..d3` read by `enq`). Then the
  `state (t+1) = cycleP …` clause and the output clause hold for the generated Signal, so the
  theorems above transfer unchanged (they are stated on the `cycleP` trace).
- A kernel-checked link between the emitted declaration and the generic `toSignal`.
- Outputs `enq_ok`, `deq_ok`, `first` as `E` expressions already exist (`enqOkE`, `deqOkE`, `firstE`);
  the generator must emit them on the cycle-start state.
- Baselines: `SyncFIFO` (refuses enq when full even with deq; own column) and a hand-written
  `circuit do` FIFO with equal depth, width, reset and boundary behaviour; area by the repo cost model,
  yosys cell count if available, combinational path separately; the 1 enq + 1 deq throughput run
  above as the acceptance pattern.
