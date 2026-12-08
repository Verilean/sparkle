# Generation time vs. design size: measurements for PR #217

Cause and investigation: branch `research/gen-scaling`, `notes/compiler/gen-scaling/` there (list
recursion re-reduced its list term at every step). This file records the before/after measurements of
the fix.

## Setup

- Probes: `scripts/ci/mesh_probe.py` writes `Mesh{Inl,Hw,Bus,Rec}<N>.lean` (an N x N mesh of PEs):
  - `Inl`: one `let` per PE, PE inlined;
  - `Hw`: one `let` per PE, PE as a `@[hardware_module]`;
  - `Rec`: rows built by recursion over a `List (Signal ..)`, outputs folded by a recursive function.
- Each probe prints one line per design: `elab_ms` (`synthesizeHierarchical`), `opt_ms`
  (`optimizeModule` on each module), `emit_ms` (`emitModule`), statement counts, output size, and
  `hash` = Lean `hash` of the emitted Verilog of all optimized modules (joined by newlines).
- Runner: `notes/compiler/gen-scaling/run_probes.sh "<N...>"` with `VARIANTS`, `PROBE_TIMEOUT=600`
  (seconds per probe; a variant stops at its first timeout).
- kjob, node mkvs-dell, `-c 8 -m 24Gi`, pinned Lean 4.36.0. One run per probe (no repetitions); times
  are wall clock inside the probe.
- Base: main `636ff38e` (with the probe scripts copied in, untracked), job `gen-fix-base1`.
- Head: `perf/gen-scaling` `85165270` (the compiler code of `42919495`: the commits up to `42919495`
  change only CI, docs and these notes), job `gen-fix-new2`. The review fixes after `42919495` change
  `ListArgEval` (failure fallback, cache scope); they were measured again only by the linearity check
  (below), not by these tables.

## Results (ms)

`total` = elab + opt + emit.

### Rec (list recursion)

| N | base elab / opt / emit | base total | head elab / opt / emit | head total | hash equal |
|---|---|---|---|---|---|
| 4 | 17 / 4 / 2 | 23 | 14 / 4 / 2 | 20 | yes |
| 8 | 157 / 16 / 6 | 179 | 56 / 15 / 7 | 78 | yes |
| 12 | 2641 / 33 / 20 | 2694 | 149 / 32 / 15 | 196 | yes |
| 16 | 48507 / 65 / 52 | 48624 | 326 / 59 / 27 | 412 | yes |
| 32 | timeout (600 s) | – | 2456 / 260 / 116 | 2832 | – |
| 48 | not run | – | 8668 / 641 / 255 | 9564 | – |

### Inl (let per PE, PE inlined)

| N | base elab / opt / emit | base total | head elab / opt / emit | head total | hash equal |
|---|---|---|---|---|---|
| 4 | 19 / 5 / 2 | 26 | 17 / 4 / 2 | 23 | yes |
| 8 | 76 / 16 / 6 | 98 | 72 / 17 / 7 | 96 | yes |
| 12 | 208 / 34 / 20 | 262 | 190 / 34 / 15 | 239 | yes |
| 16 | 484 / 63 / 52 | 599 | 417 / 67 / 27 | 511 | yes |
| 32 | 3810 / 275 / 603 | 4688 | 2918 / 279 / 109 | 3306 | yes |
| 48 | not run | – | 9919 / 692 / 246 | 10857 | – |

### Hw (PE as `@[hardware_module]`), head only

| N | elab / opt / emit | total |
|---|---|---|
| 4 | 26 / 3 / 4 | 33 |
| 8 | 84 / 11 / 15 | 110 |
| 12 | 178 / 22 / 33 | 233 |
| 16 | 315 / 39 / 58 | 412 |
| 32 | 1574 / 188 / 236 | 1998 |
| 48 | 4690 / 498 / 532 | 5720 |

Hash comparison: the same probe file on base and head, for every size both completed (Rec 4–16,
Inl 4–32); all equal. Hw and the sizes only head completed have no base hash to compare against.

## Numbers quoted elsewhere

The PR description and `docs/releases/next.md` quote totals (elab + opt + emit): Rec 16 x 16
48.6 s → 0.41 s, Rec 32 x 32 > 600 s → 2.8 s, emission of Inl 32 x 32 0.60 s → 0.11 s. (An earlier
draft of the release note quoted the elaboration time only, 0.3 s / 2.5 s; it was corrected.)

## Linearity check

`scripts/ci/gen_linearity.py --small 8 --large 16` (time per statement, large / small; limit 2.5):

| run | inl | hw | rec |
|---|---|---|---|
| base `636ff38e`, job `gen-fix-control1` | x1.51 | x1.33 | x67.16 (FAIL, exit 1) |
| head `42919495`, job `gen-fix-check1` | x1.34 | x1.16 | x0.73 |
| head `42919495`, CI Build 47927497293 | x1.33 | x1.10 | x1.35 |

Remaining: elaboration of the `Inl` mesh still grows faster than linear (about PEs^1.4 between 16 x 16
and 48 x 48); within the check's limit, not addressed in this PR.

## Review fix (P2-1): controls on the first version `42919495`

`FailCacheControl.lean` and `EvalFailControl.lean` here were run against `42919495` (they use its
API; not built in CI):

- `gen-fix-ctl2`: `listParams` under `maxRecDepth 1` — the recursion-limit exception escaped
  (`low=none`; plain `try`/`catch` does not catch runtime exceptions); nothing was cached, so the next
  normal call found `#[true]`. An ordinary (non-runtime) error would have been cached as `#[]`.
- `gen-fix-ctl3`: `evalListArgs` under `maxRecDepth 1` — the exception escaped (a synthesis would
  fail instead of falling back).

The fix: `tryCatchRuntimeEx` in both places, failures not cached (`39a4b43c`); then (second review)
the parameter cache moved into the state of one `evalListArgs` call, so nothing is shared between
calls, commands or environments (the process-wide cache keyed by name, reset at each top-level
synthesis, could still be read from another environment). `Tests/Compiler/ListArgEvalTest.lean` checks
this directly, including two environments that declare the same name with different types, used
alternately.

Second-review control: `EnvControl.lean` here, run against `49da47fc` (job `gen-fix-ctl4`): with the
process-wide cache, environment B's `ctlC : Nat → Nat` was treated as taking a list after A's
`ctlC : List Nat → Nat` was analysed (`B unchanged=false`), and after a reset, A was not reduced once B
had been analysed (`A2 reduced=false`). The per-call cache passes the same sequence
(`Tests/Compiler/ListArgEvalTest.lean`, job `gen-fix-rev6`).
