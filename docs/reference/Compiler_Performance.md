# Sparkle Compiler — Performance & Profiling Notes

This doc captures what we learned chasing the
`#synthesizeVerilog rxFramer` timeout, how to reproduce
the measurements, and how to diagnose similar regressions
in the future.  It is intentionally long on numbers and
short on theory so a future maintainer can pattern-match.

---

## What a user waits for: measured baseline and proposed budgets

Status: measured baseline and **proposed** budgets (Issue sparkle-performance-contract). The numbers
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

### Cold setup and warm edit (older revision, quoted)

From docs/research/BuildAndCI.md §3, revision 2bcf256b, one sample each:

- cold `lake build` of Sparkle 83–84 s, peak RSS 1.8 GB;
- a user project depending on Sparkle, cold, 86–96 s, 1.8 GB;
- a one-line edit of the user's circuit, rebuilt, 2.2–2.6 s, 1.6 GB.

These are from an older revision and a different machine than the table below; they are quoted, not
re-measured here.

### Verilog generation vs. design size (measured)

- **Probe:** `scripts/ci/mesh_probe.py`, an N × N mesh of processing elements (PEs). Each PE is a
  32-bit multiply–add with 2 registers.
- **Runner:** `scripts/perf/run_scale.py`. Each run is one fresh `lake env lean` process.
- **Setup:** revision aeec1b6a (main 5818b146 plus the probe's statistics), node mkvs-dell, 4 CPUs,
  Lean 4.36.0, 3 repetitions (medians shown; the spread was within ±3 %).
- **Raw data:** [`perf/scale-aeec1b6a.jsonl`](perf/scale-aeec1b6a.jsonl), one JSON object per run.

**Size is the IR, not the mesh edge.** N is the mesh edge. The circuit size is reported as the
optimised IR:
- `ir_nodes`: expression nodes;
- `ir_refs`: references, i.e. operand edges;
- `signal_bits`: the total width of declared signals;
- the bytes of emitted Verilog.

**Columns:**
- `stages` = synthesis + optimisation + emission, timed inside the probe;
- `wall` = the whole `lean` process. It includes loading the imports (0.65 s, 1.59 GB alone) and
  elaborating the user's definition;
- `RSS` = the peak memory of that process.

| variant | N | PEs | IR nodes | Verilog bytes | stages s | wall s | peak RSS MB |
|---|---|---|---|---|---|---|---|
| `rec` (rows built by list recursion) | 16 | 256 | 1,777 | 135,649 | 0.43 | 1.3 | 1,642 |
| | 32 | 1,024 | 7,137 | 556,357 | 2.9 | 3.8 | 1,663 |
| | 48 | 2,304 | 16,081 | 1,263,226 | 9.6 | 10.4 | 1,690 |
| | 64 | 4,096 | 28,609 | 2,270,556 | 24.4 | 25.3 | 1,755 |
| `inl` (one `let` per PE, PE inlined) | 16 | 256 | 1,823 | 133,166 | 0.53 | 1.6 | 1,707 |
| | 32 | 1,024 | 7,231 | 539,325 | 3.4 | 7.5 | 1,926 |
| | 48 | 2,304 | 16,223 | 1,219,357 | 11.2 | 30.5 | 2,403 |
| | 64 | 4,096 | — (see below) | — | — | 98 | 3,366 |
| `hw` (PE as a `@[hardware_module]`) | 16 | 256 | 1,864 | 77,812 | 0.44 | 1.8 | 1,762 |
| | 32 | 1,024 | 7,304 | 316,429 | 2.1 | 10.2 | 2,169 |
| | 48 | 2,304 | 16,328 | 716,045 | 5.9 | 51.1 | 2,909 |
| | 64 | 4,096 | 28,882 | 1,286,328 | 13.4 | 181.5 | 4,864 |

**What it shows:**
- **Sparkle's stages grow faster than the circuit.** From 32 × 32 to 64 × 64 (4 × the PEs, about 4 ×
  the IR nodes), synthesis time grows 8.9 × for `rec` and 6.8 × for `hw`, about PEs^1.4–1.6 over
  this range. That is near-linear only for small designs.
- **For large designs written as one long definition, most of the wait is not Sparkle's synthesis.**
  At 64 × 64 `hw`, the stages take 13.4 s of a 181.5 s process. The rest is Lean elaborating the
  user's definition: 8,192 `let`s, each an instance call. `rec`, whose source is short, spends
  almost all of its time in the stages.
- **Memory grows with the source more than with the circuit.** `rec` stays at 1.76 GB at 64 × 64,
  while `hw` reaches 4.9 GB.
- **`inl` 64 × 64:** this run exposed an optimiser bug that dropped 1,792 live registers (fixed in
  #237). Its numbers are not shown until it is re-measured with the fix.

**Profile** (`SPARKLE_PROFILE=1`, on another node, so not comparable in absolute time):
- the type-metadata calls are small: `inferType` 3,332 calls / 27 ms, `whnf` 0 in `inl` 48 × 48;
- the time is in the register and definition-unfold handlers, whose cost per call grows with design
  size.

So a general "derive the type metadata once" rework is not indicated by this profile. The next step
is to find the per-call work that grows with the design (candidates in Elab.lean: whole-subterm
scans per node, canonical-key construction per `let`), and to measure before changing it.

### Proposed budgets (to be accepted by review)

**Short CI gate** (every PR, minutes):
- The existing `scripts/ci/gen_linearity.py --small 8 --large 16` stays. It allows time per statement
  to grow up to 2.5 ×; measured today 1.1–1.35 ×.
- Add one 32 × 32 run per variant (`rec`, `inl`, `hw`), whose budgets are measured baseline × 1.5:
  - stages ≤ 4.4 s (`rec`), 5.1 s (`inl`), 3.2 s (`hw`);
  - peak RSS ≤ 2.5 GB (`rec`), 2.9 GB (`inl`), 3.3 GB (`hw`);
  - the optimised IR register count equal to the pre-optimisation count (the check that would have
    caught #237).
- The factor 1.5 covers runner variation; GitHub runners differ from this node, so the CI gate is
  calibrated on its first CI run, and this table is updated with those numbers.

**Periodic measurement** (weekly or on demand; about 40 minutes):
- the full series N = 4 … 64 × 3 variants × 3 repetitions, as above;
- published as data;
- a change is flagged if a median grows more than 20 % against the previous run on the same node.

**Goals, not met today:**
- synthesis time per IR node from 16 × 16 to 64 × 64 within 2 × (today `rec` about 3.5 ×, `hw`
  about 1.9 ×);
- the user-definition elaboration at 64 × 64 `hw` under 60 s (today 168 s). That part is Lean's
  elaboration of the user's source; the proposal is to measure which constructs cost the most
  before deciding whether Sparkle can help (for example by generating fewer instance calls).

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
