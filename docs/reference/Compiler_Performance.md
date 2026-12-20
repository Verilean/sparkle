# Sparkle Compiler — Performance & Profiling Notes

This doc captures what we learned chasing the
`#synthesizeVerilog rxFramer` timeout, how to reproduce
the measurements, and how to diagnose similar regressions
in the future.  It is intentionally long on numbers and
short on theory so a future maintainer can pattern-match.

---

## What a user waits for: measured baseline and proposed budgets

Status: measured baseline and **proposed, provisional** budgets (Issue sparkle-performance-contract). The numbers
below are measurements on one machine; they are not guarantees for every design, and nothing here
claims linear scaling in general.

The waits are separate budgets, measured separately:

| wait | what it covers | where measured |
|---|---|---|
| cold setup | toolchain, dependencies, the first `lake build` of Sparkle and of a user project | docs/research/BuildAndCI.md §3 (GitHub runner, 4 vCPU / 15 GB, revision 2bcf256b, one sample) |
| warm edit | rebuild after a one-line edit of the user's circuit | same |
| Verilog generation, by design size | elaborating the user's definition, Sparkle's synthesis (`synthesizeHierarchical`), optimisation, emission | this section |
| proofs | `#ved_*` and other proof tools | separate budget, docs/research/BuildAndCI.md |
| place and route | yosys / nextpnr | separate budget, e.g. notes/tang20k/fit-report.md |

### Cold setup and warm edit (older revisions, quoted)

From docs/research/BuildAndCI.md §3: one sample at each of two revisions (baseline 6c29b9b8 and
candidate 2bcf256b), on a GitHub runner, so each pair below is two single runs, not a range at one
revision:

- cold `lake build` of Sparkle: 84.0 s / 83.0 s, peak RSS 1.8 GB;
- a user project depending on Sparkle, cold: 95.7 s / 86.1 s, 1.8 GB;
- a one-line edit of the user's circuit, rebuilt: 2.6 s / 2.2 s, 1.6 GB.

They are quoted, not re-measured here, and come from other revisions and another machine than the
table below.

### Verilog generation vs. design size (measured)

- **Probe:** `scripts/ci/mesh_probe.py`, an N × N mesh of processing elements (PEs). Each PE is a
  32-bit multiply–add with 2 registers.
- **Runner:** `scripts/perf/run_scale.py`. Each run is one fresh `lean` process. The runner's own
  test is `scripts/perf/test_run_scale.py`.
- **Setup:** revision aeec1b6a (main 5818b146 plus the probe's statistics), node mkvs-dell, 4 CPUs,
  Lean 4.36.0, 3 repetitions. The table shows medians. The largest deviation of a single run from
  its median was 5.8 % (`hw` 16 × 16 stages); most were under 3 %.
- **Raw data:** [`perf/scale-aeec1b6a.jsonl`](perf/scale-aeec1b6a.jsonl), one JSON object per run.
  This baseline was recorded with the earlier version of the runner, whose timeout was fixed at
  600 s; no run came near it.

**Size is the IR, not the mesh edge.** N is the mesh edge. The circuit size is reported from the
optimised IR, summed over the module **definitions**:
- `ir_nodes`: expression nodes;
- `ir_refs`: occurrences of references (`.ref`), not all operand edges;
- `signal_bits`: the total width of declared signals;
- the bytes of emitted Verilog.

Because counts are per definition, `hw` (one PE module instantiated N² times) reports 2 registers and
N² instances, not the expanded register count.

**Columns:**
- `stages` = synthesis + optimisation + emission, timed inside the probe;
- `wall` = the whole `lean` process;
- `RSS` = the peak memory of that process.

**Wall − stages is an unseparated residual.** Besides the stages, wall time contains:
- loading the imports (0.65 s and 1.59 GB on their own);
- elaborating every definition in the probe file (the user's design and the probe's statistics code);
- the probe's hashing and statistics after emission;
- process start and exit.

| variant | N | PEs | IR nodes | Verilog bytes | stages s | wall s | peak RSS MB |
|---|---|---|---|---|---|---|---|
| `rec` (rows built by list recursion) | 16 | 256 | 1,777 | 135,649 | 0.454 | 1.27 | 1,642 |
| | 32 | 1,024 | 7,137 | 556,357 | 2.934 | 3.76 | 1,663 |
| | 48 | 2,304 | 16,081 | 1,263,226 | 9.623 | 10.44 | 1,690 |
| | 64 | 4,096 | 28,609 | 2,270,556 | 24.493 | 25.33 | 1,755 |
| `inl` (one `let` per PE, PE inlined) | 16 | 256 | 1,823 | 133,166 | 0.533 | 1.58 | 1,707 |
| | 32 | 1,024 | 7,231 | 539,325 | 3.469 | 7.51 | 1,926 |
| | 48 | 2,304 | 16,223 | 1,219,357 | 11.200 | 30.49 | 2,403 |
| | 64 † | 4,096 | 28,800 | 2,174,631 | 28.390 | 98.70 | 3,369 |
| `hw` (PE as a `@[hardware_module]`) | 16 | 256 | 1,864 | 77,812 | 0.446 | 1.78 | 1,762 |
| | 32 | 1,024 | 7,304 | 316,429 | 2.071 | 10.19 | 2,169 |
| | 48 | 2,304 | 16,328 | 716,045 | 5.907 | 51.13 | 2,909 |
| | 64 | 4,096 | 28,882 | 1,286,328 | 13.424 | 181.53 | 4,864 |

**What it shows:**
- **Sparkle's stages grow faster than the circuit.** Stage time per IR node from 16 × 16 to 64 × 64
  grows 3.35 × for `rec` and 1.94 × for `hw`. Synthesis alone (`elab_ms` per IR node) grows 3.87 × and
  2.10 ×. That is near-linear only for small designs.
- **For large designs written as one long definition, most of the wall time is outside Sparkle's
  stages.**
  - At 64 × 64 `hw`, the stages take 13.4 s of a 181.5 s process. That source has 4,096 PE calls
    with 3 `let`s each (12,288) plus the XOR chain.
  - `rec`, whose source is short, spends almost all of its wall time in the stages (24.5 of 25.3 s).
  - The 168 s residual is not broken down here (see above). Attributing it to the elaboration of the
    user's definition needs a direct measurement of that part, which is a next step, not a result.
- **Memory grows with the source more than with the circuit.** `rec` stays at 1.76 GB at 64 × 64,
  while `hw` reaches 4.9 GB.
- **† `inl` 64 × 64** is from a separate run with the optimiser fix of #237 merged
  ([`perf/scale-inl64-18b8de78.jsonl`](perf/scale-inl64-18b8de78.jsonl): revision 18b8de78 =
  90ac3545 + #237, same node and settings, 3 repetitions, all 8,192 registers present). The
  baseline run had exposed that bug: without the fix the optimiser dropped 1,792 live registers of
  this design. Its stage time per IR node grows 3.37 × from 16 × 16, like `rec`.

**Profile.** `SPARKLE_PROFILE=1 lake env lean MeshInl48.lean` (on another node, mkvs-macpro, so the
times are not comparable in absolute terms; the log is `/tmp/sparkle-profile.log`, kept with the
issue's records):
- type-metadata calls are small: `inferType` 3,332 calls / 27 ms, `whnf` 0 in `inl` 48 × 48;
- the time is in the register and definition-unfold handlers, whose cost per call grows with design
  size.

So a general "derive the type metadata once" rework is not indicated by this profile. The next step
is to find the per-call work that grows with the design (candidates in Elab.lean: whole-subterm scans
per node, canonical-key construction per `let`), and to measure before changing it.

### Proposed budgets (to be accepted by review; provisional until calibrated)

**Short CI gate** (every PR, minutes):
- The existing `scripts/ci/gen_linearity.py --small 8 --large 16` stays. It allows time per statement
  to grow up to 2.5 ×; measured today 1.1–1.35 ×.
- One 32 × 32 run per variant (`rec`, `inl`, `hw`), with budgets of the measured baseline × 1.5:

  | variant | stages s ≤ | wall s ≤ | peak RSS GB ≤ |
  |---|---|---|---|
  | `rec` | 4.4 | 5.6 | 2.5 |
  | `inl` | 5.2 | 11.3 | 2.9 |
  | `hw` | 3.1 | 15.3 | 3.3 |

  Wall time is included because it is what the user waits for, and it is where the largest growth
  is.
- **The budgets are provisional.** The ×1.5 factor and these values come from one node. GitHub
  runners differ, so on the CI runner the first runs **flag** a regression rather than fail; the
  values are re-calibrated from those runs before they become a gate.
- **Optimiser correctness at depth** is covered by the regression test of #237
  (`opt-inline-depth-test`: single-use chains of 130 and 300 levels), not by the 32 × 32 runs. A
  32 × 32 mesh has a 63-deep chain and would not have shown #237.
- In this mesh probe, the optimised register count must equal the pre-optimisation count. That
  invariant holds for this probe only: in general the optimiser may legally remove registers.

**Periodic measurement** (weekly or on demand; about 40 minutes, too long for every PR):
- the full series N = 4 … 64 × 4 variants × 3 repetitions, with the register-count invariant at every
  size;
- published as data;
- a median growing more than 20 % against the previous run on the same node is flagged (a
  provisional threshold).

**Goals, not met today:**
- stage time per IR node from 16 × 16 to 64 × 64 within 2 × (today `rec` 3.35 ×, `hw` 1.94 ×);
- the wall time of 64 × 64 `hw` under 60 s (today 181.5 s). Most of it is outside Sparkle's stages,
  and that part has not been broken down yet. The next step is to measure it directly before deciding
  what Sparkle can change.

**Not covered:** cold setup on today's main (the quoted numbers are older), proof time,
place-and-route time, and designs unlike a mesh (deep memories, wide buses: `bus` is in the data
but not in the table).

---

## The bottom line

The Sparkle synth pipeline (`translateExprToWire` and its
~10 sibling handlers in `Sparkle/Compiler/Elab.lean`) walks
a Lean `Expr` and emits Verilog assignments.  When a
sub-expression appears N times in the surface syntax, a
naïve walk re-translates it N times — and because each
recursion fires `Lean.Meta.whnf` / typeclass dispatch /
`unfoldDefinition?` chains as side effects of *handler
logic* (not the Meta calls themselves), the per-call cost
grows from "a few µs of bookkeeping" to "tens of ms of
typeclass churn".

**Two cache leaks were live until June 2026** that turned
this from a theoretical concern into a 180-second timeout:

1. The Expr cache was *read* on entry but *written* only
   from one fall-through arm.  Every early-intercept
   handler (Signal `HAdd`/`HSub`/..., `OfNat` literal,
   `HAppend`) returned its wire directly without populating
   the cache.  Hit rate sat at **0 %**.

2. `RxOut.dmac (rxFramer …)` was routed to
   `synthesizeCombinational RxOut.dmac` (the structure
   field accessor was treated as a hardware module),
   leading to *"requires 6 args, but got 2"*.

The fix landed in `119817c` + `7da1e58`:

- Split into a thin caching shim wrapping the inner impl
  so every successful translate populates the cache.
- Detect projections via `env.getProjectionStructureName?`
  and inline them.

On the `acc4` probe (4 × repeated `(a+b+c+d)`):

```
BEFORE: 1 giant unshared assign,           runtime ~820 ms (Lean startup-dominated)
AFTER:  1 shared sub-expression + 4 refs,  runtime ~800 ms
        wire count: 0 → 1 named wire
```

On the `rxFramer` Ethernet probe (single-output projection):

```
BEFORE: 180 s timeout, cache hit rate 0 %
AFTER:  ~1 s fast-fail (different downstream bug),
        cache hit rate 20 % (1 273 hits / 6 358 calls)
```

The "fast-fail" is itself progress — the cache let us
*reach* the next blocker, which is the
`RxOut.mk`-construction-not-reduced issue documented in
TODO.md C5.b.

---

## Was it really a typeclass problem?

**No — at least not directly.**  The natural hypothesis
("Lean's `outParam`-driven typeclass resolution is the
culprit") was wrong in the literal sense.  Direct counters
on `Lean.Meta.inferType` / `Lean.Meta.whnf` /
`Lean.Meta.unfoldDefinition?` show they each cost
~2 µs/call:

```
Meta inferType:  1887 calls /     4 ms   (cache miss path only)
Meta whnf:          0 calls /     0 ms
Meta unfoldDef?:    0 calls /     0 ms
```

The actual cost lives in `translateExprToWire` itself —
specifically in how often the same sub-expression is
re-walked.  The handler-level profile shows:

```
handleTupleProjections:  2549 calls / 189 532 ms   (~74  ms / call inclusive)
handleDefinitionUnfold:   903 calls /  22 934 ms   (~25  ms / call inclusive)
handleMux:               1285 calls /   3 169 ms   (~2.5 ms / call inclusive)
handleCircuitMonad:      2965 calls /     758 ms   (~256 µs / call inclusive)
```

These are **inclusive** times.  A 74 ms `handleTupleProjections`
call recursively walks ~tens of thousands of sub-expressions,
each of which would re-fire its own handler chain without
caching.  The cache wrapper attacks this by short-circuiting
the second-through-Nth identical walks.

That said, typeclass dispatch *is* the underlying expense:
each handler-internal `inferType` / `whnf` is mostly
unification of `Signal dom α` types, and Lean 4's `outParam`
resolution does fire `whnf` on every search step.  The cache
makes this irrelevant by avoiding the calls in the first
place.

---

## How to reproduce the measurements

### 1. Enable the profile log

The compiler ships an `SPARKLE_PROFILE` env hook.  When set
to `1`, `translateExprToWire` writes a per-handler tick log
to `/tmp/sparkle-profile.log` every 10 000 calls.

```bash
rm -f /tmp/sparkle-profile.log
SPARKLE_PROFILE=1 timeout 180 lake env lean path/to/probe.lean \
  > /tmp/probe.out 2>&1
tail -30 /tmp/sparkle-profile.log
```

A tick line looks like:

```
[profile] tick 10000 (cache hits 1273, typeCache hits=1746 miss=1887)
  Meta whnf:       0 calls / 0 ms
  Meta inferType:  1887 calls / 4 ms
  Meta unfoldDef?: 0 calls / 0 ms
  handleErrorPatterns:    2967 calls /     3 ms
  handleCircuitMonad:     2965 calls /   758 ms
  handleTupleProjections: 2549 calls / 189532 ms   ← hot
  handleApplicative:      1285 calls /     0 ms
  handleBitVecOps:        1285 calls /     7 ms
  handleRegister:         1285 calls /     3 ms
  handleMux:              1285 calls /  3169 ms
  handleMemory:            907 calls /     1 ms
  handleLoop:              906 calls /     0 ms
  handleDefinitionUnfold:  903 calls / 22934 ms   ← hot
```

The two things to look at:

- **`cache hits` / total calls** — a ratio under ~10 % on a
  multi-output circuit usually means a handler is returning
  without writing back to the cache.  Investigate which
  handler.
- **Per-handler `inclusive ms / calls`** — anything above
  ~10 ms / call is suspect.  Walk that handler's recursion
  and look for missing cache writes, redundant `whnf`s, or
  un-bounded `unfoldDefinition?` chains.

### 2. Cache-effectiveness probe (`acc4`)

```lean
-- /tmp/acc4.lean
import Sparkle ; import Sparkle.Compiler.Elab
open Sparkle.Core.Domain Sparkle.Core.Signal

def acc4 (a b c d : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  (a + b + c + d) + (a + b + c + d) + (a + b + c + d) + (a + b + c + d)

#synthesizeVerilog acc4
```

Run, then `grep assign` the output:

- **Cache effective**: one `_tmp_op_a_N` assignment, then a
  single `out = (_tmp_op_a_N + _tmp_op_a_N + …)`.
- **Cache broken**: the `(a+b+c+d)` chain repeats verbatim
  inside the `out` assignment.

### 3. End-to-end timing

```bash
for i in 1 2 3; do
  t0=$(date +%s%N)
  lake env lean /tmp/probe.lean > /dev/null 2>&1
  t1=$(date +%s%N)
  echo "run$i: $(( (t1-t0)/1000000 ))ms"
done
```

Most of the ~800 ms baseline is Lean startup + import
processing — synth cost only dominates once probes get
into the multi-second range (Ethernet `rxFramer`,
PicoRV32 SoC, etc.).

---

## Where to look in the code

| Symbol                                 | Location                       | What to check                                    |
|----------------------------------------|--------------------------------|--------------------------------------------------|
| `translateExprToWire`                  | `Sparkle/Compiler/Elab.lean`   | Caching shim around `Impl`                       |
| `translateExprToWireImpl`              | same file                      | Inner impl — must NOT write to cache directly    |
| `sparkleCallCounter` / `sparkleCacheHits` | same file                  | Profile counters; tick log every 10 000 calls    |
| `sparkleHandlerCalls` / `sparkleHandlerMs` | same file                 | Per-handler inclusive timings (11 handlers)      |
| `handleDefinitionUnfold`               | same file, ~L1777              | Inlines / sub-module synthesis dispatch          |
| `handleTupleProjections`               | same file                      | `Prod.fst` / `Prod.snd` and structure fields     |
| `splitReturnLeaves`                    | same file                      | Pre-reduces ρ-generic record returns at synth entry |
| `openRecordInputs`                     | same file                      | Pre-unpacks record-typed parameters              |
| `cachedInferType`                      | same file                      | Expr-keyed `inferType` memoisation               |

If you add a new handler arm, **always return through the
shim** — don't bypass `translateExprToWire` with a direct
`emitAssign` and `return`.  The shim is what populates the
Expr cache; bypassing it re-introduces the leak that took
180 s to manifest.

---

## What still doesn't work

- ~~**Multi-output record return**~~ — **fixed in `bd50e7a`.**
  Single-output projection (`(rxFramer …).dmac`) and full
  6-output record return both synthesize in ~1.5 s.  See
  `Tests/IP/Net/EthernetTest.lean:SynthesisChecks` for the
  regression fixture.

  The fix had three independent pieces and the lesson
  generalises: when `#synthesizeVerilog` fails on a shape it
  used to fail on, expect more than one bug.  Build a probe
  that bisects the call graph and fix layer by layer:
  1. Does `splitReturnLeaves` see the body inside the lambdas
     or outside?  Stick a debug `eprintln` at the top with
     `e.getAppFn` and `ty.getAppFn`.
  2. Does the projection arm of `handleDefinitionUnfold`
     reach a `.mk` constructor head, or does it stop at a
     `runCircuitH` / opaque def call?  Use a `whnf` step
     budget loop, not a single `unfoldDefinition?` call.
  3. Is the lambda arm of `translateExprToWire` allocating
     fresh input ports per leaf, or reusing existing ones?
     Check `module.inputs.length` vs the function arity in
     the emitted Verilog.

- **`@[reducible] instance` chains in user code** — when an
  instance head expands at typeclass resolution time, the
  result is invisible to the Expr cache (different fvar
  IDs each time).  If a user writes
  `@[reducible] instance : HAdd (MyT α) (MyT α) (MyT α) := …`
  expect cache hit rates to drop on that type.  Workaround:
  drop the `@[reducible]` and rely on `@[default_instance]`
  instead.

- **`Date.now()` / wall-clock measurement inside the
  compiler** — not available in the Lean runtime as used
  by `lake env lean`.  Use `IO.monoMsNow` (we do) or shell
  `date +%s%N` for outer wall-clock.
