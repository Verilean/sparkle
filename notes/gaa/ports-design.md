# GAA unit D: port-annotated registers — semantics to freeze before implementation

Status: proposal for review (statement check). No code yet. It extends the stage (a) core
(Sparkle/Gaa/Core.lean at c7a95399) and must keep the old all-port-0 behaviour, proved.

## 1. Why

The stage (a) core evaluates every guard and right-hand side on the cycle-start state. An earlier rule
`a` and a later rule `b` may fire together only if `a` writes nothing that `b` reads or writes. A later
rule reading what an earlier one wrote is a conflict. The reverse direction is allowed: `a` reads `x`,
`b` writes `x`.

For the FIFO encodings considered here, enq and deq conflict in **both** orders:
- with a count register, both rules write `count`;
- with separate pointers, each rule reads the pointer the other writes (full/empty checks).

So, for these encodings, a sustained producer plus consumer gets at most one transfer per two cycles.
This is not a claim about every possible FIFO encoding. There is also no way to express a bypass
(a value written earlier in the same cycle).

The fix is an EHR-like port discipline in the style of the log-based formal rule language (Kôika),
with this core's own choices: static footprints and atomic right-hand sides. It does not claim to be
that language's semantics.
- every read and every write of a register carries a port, 0 or 1;
- each rule runs against a per-cycle log of the rules fired before it in the schedule;
- a rule that would violate the port order does not fire. This is not an error: it is the same as a
  false guard.

## 2. Syntax change in the core

New types, next to the stage (a) ones, which stay unchanged:

```lean
inductive Port | p0 | p1

-- EP: like E, plus a ported register read; no constructor named `reg`
| regAt (p : Port) (i : Fin Γ.length) : EP Γ Δ (Γ.get i)

structure RuleP (Γ Δ) where
  guard  : EP Γ Δ 1
  writes : ∀ i, Option (Port × EP Γ Δ (Γ.get i))   -- at most one write per register per rule
```

- `lift0 : Rule Γ Δ → RuleP Γ Δ` puts every read and write at port 0.
- `erase : RuleP Γ Δ → Rule Γ Δ` drops the ports. The result is a stage (a) `Rule`, interpreted by the
  stage (a) semantics (`run`, `serial`, `Steps`).
- `erase (lift0 r) = r`.

## 3. Footprints (static, per rule, per register)

- `r0 r i`: `i` is read at port 0 in the guard or in any right-hand side.
- `r1 r i`: the same at port 1.
- `w0 r i` / `w1 r i`: `i` is written at that port.

These are syntactic: every read anywhere in the rule counts, including untaken mux arms. This is
conservative, the same as the stage (a) `inR`.

## 4. The cycle (deterministic; the schedule is a total order = priority = serial order)

The log `L` holds, per register, three things: a boolean `R1` and `w0 w1 : Option (BitVec _)`. The flag
W0 means `w0.isSome`, and W1 likewise. A port flag set without a value cannot be represented. It starts empty at the cycle start `s`. Rules are visited in schedule order. For rule `r`:

1. **View.** Port 0 of register `i` reads `s i`. Port 1 reads `L.w0 i` if it is `some`, otherwise `s i`.
   The guard and every right-hand side are evaluated in this view.
2. **Port check** against `L`. It uses earlier fired rules only; within one rule all reads see the view
   and all writes are simultaneous. Rule `r` may fire only if, for every `i`:

   | `r` does | forbidden if an earlier fired rule already did |
   |---|---|
   | read port 0 (`r0`) | W0 or W1 of `i` |
   | read port 1 (`r1`) | W1 of `i` |
   | write port 0 (`w0`) | R1, W0 or W1 of `i` |
   | write port 1 (`w1`) | W1 of `i` |

3. If the guard is true in the view and the check passes, `r` fires. Its reads and writes are added to
   `L`: `R1 |= r1`, and the written values go into `w0` / `w1` at their ports. Otherwise `L` is unchanged:
   an unfired rule leaves no trace, whether its guard was false or its port check failed.
4. **End of cycle.** `next i = (L.w1 i).getD ((L.w0 i).getD (s i))`.

**Within one rule:** all reads, at either port, see the view taken before the rule. All writes are
simultaneous. A rule that reads `x@1` and writes `x@0` does not see its own write.

`firedP sched s x` is the list of rules that fired. `cycleP sched s x` is the end state.

Port 1 reads only values of rules earlier in the schedule, so the combinational dependence follows
the schedule order. It is acyclic by construction. A reverse dependency can be written, for example an
earlier rule reading `x@1` while a later rule writes `x@0`. The earlier rule never sees the later
write, and the later write does not fire because of the R1 entry. That is a run-time non-firing, not a
static refusal. The hardware is the per-register flag chain plus one bypass mux per
port-1 read.

## 5. Theorems to prove (frozen statements, modulo Lean spelling)

Let `erase r` be the rule with all ports dropped, read as a stage (a) rule. Its guard and right-hand
sides read the current state. `serial`, `run` and `Steps` are those of stage (a), applied to erased rules.

**T1P (the cycle is a serial run).** For all `sched : List (RuleP Γ Δ)`, `s` and `x`:

`cycleP sched s x = serial x ((firedP sched s x).map erase) s`

**Prefix invariant (the lemma behind T1P).** The log is reached from the empty log by the visit. Let
`σ = serial x (prefix.map erase) s` for the fired prefix so far, and let `L` be its log. Then:
- (i) for every register, `σ i = (L.w1 i).getD ((L.w0 i).getD (s i))`;
- (ii) **if the next rule passes the port check against `L`**, its view agrees with `σ` on every
  register it reads:
  - port 0: no earlier write, so `σ i = s i`;
  - port 1: no earlier W1, so `σ i` is `w0` or `s i`, which is the port-1 view.

  This says nothing about a rule that fails the check.

So its erased guard has the same value at `σ`, and its erased body gives the same writes. Since W0 never
follows R1, W0 or W1, and W1 never follows W1, (i) carries over.

**T2P (refinement, stated on the stage (a) `Steps`).** If `∀ r ∈ sched, erase r ∈ rules`, then:

`Steps rules x s ((firedP sched s x).map erase) (cycleP sched s x)`

Each step is the stage (a) `run` of an erased rule whose guard is true at **its own prefix state**, not at
the cycle start. The stage (a) lemma "all fired guards are true at the start state" is not reused.

**T3P.** If an invariant is preserved by every rule of `rules` under the ordinary stage (a) state
semantics (`Inv s → r.guardV s x → Inv (r.body s x)` for `r ∈ rules`, the hypothesis shape of T3), then
`Inv s → Inv (cycleP sched s x)`, under the hypothesis of T2P. The scope is the same as T2/T3: inputs are
fixed within a cycle, observation is at cycle boundaries, and there is no fairness or liveness.

**Compat (old core unchanged).** For `sched : List (Rule Γ Δ)` (stage (a) rules):

- `firedP (sched.map lift0) s x = (fired sched s x).map lift0`
- `cycleP (sched.map lift0) s x = cycle sched s x`

`fired` and `cycle` are the stage (a) definitions, unchanged, so the c7a95399 results stay valid. For an
arbitrary all-port-0 `RuleP` list `ps`, the same holds through `ps = (ps.map erase).map lift0`.

Check of the claim: with all port 0, the table of §4 forbids exactly
- a read of `i` after an earlier write of `i` (`W a ∩ R b`), and
- a write after an earlier write (`W a ∩ W b`).

This is `¬compatible a b`. The guard view is `s`, because there are no port-1 reads.

**Output observation (fixed here).** The return expression is a stage (a) `E` (no ports). It is
evaluated **pointwise on the cycle-start state and that cycle's input**: `out t = ret.denote (state t)
(input t)`. A ported read in the return expression is refused (it is not in the type). Values seen in
the middle of a cycle (method return values, forwarded values) are not outputs in D. If E needs them,
E defines a separate event/observation semantics.

**T4P (full type).** For a generated system `sys` (registers with init, inputs, `sched : List (RuleP
Γ Δ)`, `ret : E Γ Δ w`) and any input stream `inp : Nat → In Δ`, with `state` the register tuple of the
generated Signal:
- `state 0 = sys.init`
- `∀ t, state (t+1) = cycleP sys.sched (state t) (inp t)`

Here `state t` is the tuple of the **generated circuit's own register values** at `t`, read from the
generated Signal and its register trace. It is not a spec-side iterate that is defined to satisfy the
equations.
- `∀ t, (gen sys).val t = sys.ret.denote (state t) (inp t)`

The generator of unit A emits the log chain (per register: R1, W0, W1 flags as signals) and the
port-1 bypass muxes.

## 6. Required controls (tests; each its own `example` or JIT check)

| Control | Rules (initial `x = y = 0`) | Expected |
|---|---|---|
| port-0 snapshot (the reviewer counterexample) | `a: x:=1 @0`; `b: y := x@0` | `b` does not fire (read0 after W0). The end state is `x=1, y=0`, equal to serial `[a]`. The serial order `a; b` (giving `y=1`) is NOT claimed. |
| forwarded value | `a: x:=1 @0`; `b: y := x@1 @0` | both fire; `x=1, y=1` = serial `a; b` |
| forwarded guard | `a: x:=1 @0`; `b: when x@1 == 1 => y := 2` | `b` fires in the same cycle (the stage (a) `fired` would not) |
| unfired earlier write | `a: when false => x:=1 @0`; `b: y := x@1` | `b` sees `x=0`; `a` leaves no log |
| ordered multiple writes | `a: x:=1 @0`; `b: x := x@1 + 1 @1` | both fire, `x=2` |
| wrong order refused | `a: x:=1 @1`; `b: x:=2 @0` | `b` does not fire, `x=1` |
| two port-0 writes | `a: x:=1 @0`; `b: x:=2 @0` | `b` does not fire |
| port-0 write after port-1 read | `a: y := x@1`; `b: x:=1 @0` | `b` does not fire |
| reverse dependency | `a: y := x@1`; `b: x:=1 @0`, scheduled `[a, b]` | `a` sees `x=0` (no later rule visible); with the rule above, `b` is blocked |
| compat | the stage (a) counter, GCD and CoreTest rules, lifted to port 0 | `firedP = fired`, `cycleP = cycle` (by the theorem, plus `decide` on samples) |
| T1P non-commutation | `a: y := x@0`; `b: x := 1 @0` | both fire; `(x,y) = (1,0)` = serial `a; b` |
| read1 after W1 | `a: x:=1 @1`; `b: y := x@1` | `b` does not fire |
| read0 after W1 | `a: x:=1 @1`; `b: y := x@0` | `b` does not fire |
| two W1 | `a: x:=1 @1`; `b: x:=2 @1` | `b` does not fire, `x=1` |
| failed check leaves no log | `a: x:=1 @1`; `b: y := x@0; z:=1 @0` (fails: read0 after W1); `c: z:=2 @0` | `b` fails, so `c` fires (`z=2`): `b` added no W0 on `z` |
| own write invisible | `a: x := x@1 + 1 @0; y := x@1` | `y` = old `x` (reads the view, writes simultaneous) |
| mixed ports in one rule | `a: x:=5 @0`; `b: y := x@0 + x@1` | `b` does not fire (read0 after W0); with `a` absent, `y = 2·x` |
| output observation time | `a: x:=1 @0`, `ret = x` | at `t` the output is `x` at the start of `t` (0 at t=0, 1 at t=1), not the forwarded value |

## 7. FIFO kind and comparison conditions (decided here)

- The FIFO is a **pipeline FIFO**, depth 4, 32-bit data (to match SyncFIFO):
  - `deq` is scheduled before `enq`; `deq` uses port 0, `enq` uses port 1;
  - when full, deq then enq in one cycle is accepted;
  - when empty, enq then deq in one cycle is not accepted (that would be a bypass FIFO, not built).
- **Baselines:**
  1. `SyncFIFO` as is. It refuses enq when full, even with a deq; this specification difference gets its
     own column.
  2. A hand-written `circuit do` register FIFO with the same depth, width, reset and pipeline boundary
     behaviour, the "same function" baseline.
- **Measurements:**
  - throughput after warm-up with 1 enq + 1 deq offered every cycle, checked by acceptance events and data;
  - empty, full and back-pressure runs separately;
  - area by the repo cost model, named as such, and by yosys cell count if available;
  - the combinational path reported separately.
- **FIFO correctness (C).** This is a step simulation including observations. It is not obtained from
  T3P alone: T3P lifts the state part, and the events and values need the simulation.
  - A ghost abstract queue `q : List (BitVec 32)` and the event stream.
  - The events are outputs computed from the cycle start: `enq_ok t`, `deq_ok t`, and `first t`.
    `first` is valid only when non-empty.
  - The simulation relation: the register state represents `q`. One cycle maps `q` to
    `(if deq_ok then q.tail else q) ++ (if enq_ok then [d] else [])`.
  - When `deq_ok` holds, the dequeued value is `q.head`, the head at the cycle start.
  - When full, deq then enq in one cycle are both accepted. When empty, deq is not accepted in the same
    cycle as enq (no bypass).
  - **Events are the actual firings:** `enq_ok t ↔ enqRule ∈ firedP sched (state t) (inp t)`, and the same
    for `deq_ok`. The event outputs are not an independent model of acceptance.
  - **Conservation over every finite prefix:** for all `t`,
    `acceptedInputs t = dequeuedOutputs t ++ queue t`.
    - `acceptedInputs t` is the data of the enq events before `t`, in order;
    - `dequeuedOutputs t` is the values of the deq events before `t`, in order;
    - `queue t` is the abstract queue represented by `state t`.

    No loss, no duplication and FIFO order follow from this equation. Prefix order alone is not taken as
    "no loss".
  - Also `count ≤ 4`.
  - Reset: only the initial state (T4P `state 0`) is covered. Reset in the middle of a run is not
    modelled in D. If needed, it is a separate reset transition with its own proof, not derived from
    the initial-state clause.

## 8. Not in D

Bypass FIFO, more than two ports, writes visible at port 0 of the same cycle, path-sensitive
footprints, and memories.
