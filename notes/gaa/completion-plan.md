# GAA completion plan (PR #225)

Decision (user, 2026-12-13): GAA is not "done" until the improvements claimed for rule-based design actually
hold in Sparkle. PR #225 stays open and is completed on this branch; no partial merge.
The gap analysis is `notes/gaa/eval-2026-12-13.md`.

Base: feat/gaa-core c7a95399 (stage a core + T1-T3; stage b hand-written counter/GCD with per-design T4).

## Definition of done (all of A-E, on this branch, CI green at the exact head, reviewer approved)

### A. Generator and general T4 (Issue sparkle-gaa-gen)
- A rule system is written once. The synthesizable Signal function is **derived from it by code**.
  No hand-written circuit next to the rules.
- One **general** theorem: for every rule system the generator accepts, every input stream and every `t`:
  - the register tuple at 0 is the initial state;
  - the tuple at `t+1` is `cycle sched (state t) (input t)`, including the hold case;
  - the output at `t` is the return expression on the state and input at `t`.
- No per-design closed forms of `fired`. A per-design instance is a one-line application.
- The generated function goes through the existing elaborator (`#synthesizeVerilog`, `#sim`/JIT). For the
  counter, the GCD, and one design where two rules fire in the same cycle:
  - a JIT test compares the generated circuit with `cycle`, cycle by cycle;
  - the returned IR is linked by `#verify_elab_deep` + `#ved_u1_deep` (U1Stmt).
  If VED time makes this impossible for a design, record the time and keep the JIT test for it.
- The hand-written `Lower.lean` / `LowerGcd.lean` circuits are replaced by generated ones.
  The stage (b) per-design proofs are removed or reduced to the general theorem.
- The route is chosen by a probe first. Two candidates:
  1. the elaborator synthesizes the generic `toSignal sys` directly for a concrete `sys`;
  2. the generator emits `circuit do` text plus a proof that it equals `toSignal sys`.

  The probe result and the choice go in the report.

### B. `rules do` surface syntax (Issue sparkle-gaa-syntax; after A)
- Syntax: `input`, `reg`, `let` (combinational sharing), `rule NAME when G => writes`, `schedule [..]`, `return`.
- It elaborates to the A rule system and the generated circuit. The user never writes `E` terms.
- Refusals, each with a test and a source-located message:
  - double write in a rule;
  - unknown register;
  - write to an input;
  - a rule missing from the schedule;
  - a duplicate rule name.
- Reports:
  - a conflict table command (`#gaa_conflicts f`: conflict-free / `a < b` / conflict per pair);
  - the limited never-fire lint (literal `false` only, per design §5.2).
- Counter and GCD in `rules do` are no longer than their `circuit do` versions.
- A 20-rule example: elaboration time and memory measured and recorded.

### C. Per-rule invariants on real designs (Issue sparkle-gaa-inv)
- GCD: `gcd a b` is preserved by `subA`/`subB` and fixed by `load`. Proved per rule via T3, and transferred
  to the generated Signal through A's general T4.
- FIFO (from D/E): `count ≤ depth` proved per rule via T3, and transferred the same way.

### D. Port-1 registers (EHR-like) and full-throughput FIFO (Issue sparkle-gaa-ports; after A)
- Core extension: a rule may read a register at port 1, which sees the writes of earlier fired rules in
  the same cycle. Footprints and `compatible` are refined accordingly.
- T1-T3 re-proved for the extended core (no sorry, standard axioms). A's general T4 is extended.
- A 2-entry pipeline FIFO in rules where enq and deq fire in the same cycle.
- Compared with `Sparkle/Library/Queue/SyncFIFO.lean` on:
  - throughput under sustained producer + consumer (JIT run);
  - cell/LUT count or the repo cost model.

### E. Methods, flattened (Issue sparkle-gaa-methods; after B and D)
- Module templates with value and action methods and implicit guards. Calls are flattened into the caller
  rule, so each call is atomic with the rule.
- The refusals of design §6.4 apply, each with a test.
- Examples:
  - the FIFO as a module with `enq` / `deq` / `first` methods;
  - a 2-stage pipeline joined by that FIFO, where stalls come only from method guards (no hand-written
    ready/valid);
  - a JIT test of the pipeline and the C invariant for its FIFO.

## Order and parallelism
1. A probe + A (one agent). C/GCD in parallel (it uses only the core and T3; its Signal transfer waits for A).
2. B and D in parallel after A (different files; D touches the core, so B builds on A's interface only).
3. E after B and D. C/FIFO after D/E.
4. Final: update the PR description, run CI at the exact head, then review.

## Rules for workers
- Commit small verified steps on the worker branch. No push, rebase or force.
- No sorry. Standard axioms only (`#print axioms` in tests).
- Build only named modules with `kjob lake build MODULE...`. Do not build all `Tests.Ved.*`.
- No names of people or institutions anywhere. No commit trailers.
- Each worker writes its report under `notes/gaa/` and commits it.
