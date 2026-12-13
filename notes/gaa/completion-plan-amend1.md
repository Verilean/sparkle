# Completion plan amendment 1 (after the reviewer plan opinion on f54aba95)

Applies to notes/gaa/completion-plan.md. To be committed to feat/gaa-core once the running agents
(gaa-gen, gaa-inv) have finished; their worktree base must not change under them.

## A (generator + general T4)
- Two separate things:
  - the generic `toSignal` theorem;
  - the declaration that is actually generated and synthesized.

  Route 2 requires a kernel-checked link "emitted declaration = toSignal sys", covering init, next, hold,
  output and the input mapping.
- The acceptance condition of the generator is a type or a decidable checker, plus a soundness theorem.
- **No downgrade:** the returned-IR `U1Stmt` for the counter, the GCD and the multi-fire example is
  required for done. If VED times out, that is a blocker reported to the user, not a JIT substitute.
- Claim scope: the general T4 reaches the Signal. The returned IR is reached per design (VED). It does
  not cover every input program.

## B (`rules do`)
- The schedule is a complete, duplicate-free list of the known rules. Refuse a missing name, an unknown
  name and a duplicate entry.
- Checks:
  - aliasing and shadowing;
  - hidden state;
  - disallowed helpers;
  - name hygiene;
  - hold on untaken branches;
  - shared `let`.
- The conflict table states what `a < b` means: "may fire in the same cycle in this serial order",
  not just priority.

## C (invariants)
- GCD: `load` takes arbitrary inputs, so the invariant is a relation with a ghost reference.
  - `load` sets the reference to `gcd(ia, ib)`; subA and subB preserve it.
  - Specify what a new `load` during a computation does (it replaces the computation).
  - Cover 0, equal values and width boundaries.
  - Keep gcd preservation separate from termination and result completion.
- FIFO: `count ≤ depth` is not enough. Done requires:
  - a state relation to an abstract queue (list);
  - enqueue/dequeue acceptance events;
  - data order of first/deq;
  - no loss and no duplication;
  - empty / full / stall / reset behaviour;
  - the observation point of `first` within a cycle (state-boundary T1 alone does not cover method
    return values).

  Fix whether the FIFO is a pipeline FIFO (deq then enq when full) or a bypass FIFO (enq then deq when
  empty). Do not claim depth-generic results from a depth-2 implementation.

## D (ports)
- The semantics is frozen in notes/gaa/ports-design.md and the statement is reviewed **before
  implementation**.
- Required controls:
  - forwarded value and forwarded guard;
  - an unfired earlier write;
  - port-0 snapshot;
  - ordered multiple writes to one register;
  - reverse dependencies: no static refusal; the later write does not fire at run time (combinational cycles cannot arise, since port 1 sees only earlier rules);
  - conservative compatibility with the old all-port-0 core (theorem).
- A and T4 move onto the new core.
- B and D are parallelised only after the D core API and statements are frozen.

## Performance comparison (D/E)
- SyncFIFO is depth 4, 32-bit data, memoryComboRead, and refuses enq when full even with a simultaneous
  deq. Build a baseline that matches depth, data width, reset, boundary behaviour and backend. Put
  specification differences in their own column.
- Throughput:
  - after warm-up, check one enq and one deq every cycle, by events and data;
  - measure empty, full and back-pressure separately.
- Area and combinational path are reported separately. The repo cost model is not called LUT/Fmax.
- The 20-rule example: fix the pass threshold and the measurement environment before running it.
- Every claim (shorter code, performance, proof effort) needs a concrete control.

## E (methods)
- caller writes and all callee writes commit together; if any guard is false, nothing fires.
- Same-instance sharing vs different-instance separation.
- Argument evaluation point, return values, and the conservative guard for conditional calls: each
  has a control.
- Done includes a theorem or check relating the method specification before flattening to the
  rules after flattening. A JIT pipeline test alone is not a general guarantee.

## All stages
- Axioms are checked in CI against an allowed set (refuse anything outside it), not only `#print`.

## Eval note corrections
Fix in notes/gaa/eval-2026-12-13.md:
- "A schedule change only changes performance" is wrong in general: for the up/down conflict, the order
  changes the output. T2 is a refinement to an allowed serial trace, not equality across schedules.
- Remove "commercial tools do not prove" and "ahead of the literature" (not supported by this
  investigation).
- Separate the c7a95399 results from the open A-E items in a table.
