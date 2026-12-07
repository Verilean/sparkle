# Generation time vs. design size (sparkle-gen-scaling)

Question: an N x N systolic mesh with an inlined PE took 2 min at 16x16 and 33 min at 32x32
(external report). Is generation superlinear, and where?

Probes: `gen_probe.py` writes `probes/Mesh{Inl,Hw,Bus,Rec}<N>.lean`; `run_probes.sh`,
`profile_probe.sh`, `perf_probe.sh` run them in a kjob Pod. Branch `research/gen-scaling`
also carries RESEARCH-ONLY instrumentation commits in `Sparkle/Compiler/Elab.lean` (not for main).

## Results (kjob, pinned Lean 4.36, base main 636ff38e)

Explicit `let` per PE (`Inl`, PE inlined), elaboration / optimizer / emission in ms:

| N | PEs | elab | opt | emit |
|---|---|---|---|---|
| 16 | 256 | 450 | 62 | 51 |
| 24 | 576 | 1313 | 131 | 191 |
| 32 | 1024 | 3264 | 251 | 567 |
| 48 | 2304 | 12150 | 641 | 3039 |

- elab grows about PEs^1.6, emission about PEs^2 (wire-width lookup scans the wire list per
  reference, `Sparkle/Backend/Verilog.lean` `widthOf`), optimizer about linear. Absolute times stay
  small: 32x32 in 4 s.
- `Hw` (PE as `@[hardware_module]`) has the same elab curve (it comes from the top's let chain)
  but smaller emission (the top holds only instances).
- `Bus` (all PE outputs concatenated, 32·N² bits) is the same as `Inl`: the wide output is not the
  cause.

Mesh built by recursion over lists (`Rec`: `peRow`/`meshRows` over `List (Signal ..)`, outputs
folded by a recursive `xorAll`):

| N | elab ms |
|---|---|
| 8 | 146 |
| 12 | 2327 |
| 16 | 46468 |
| 24 | > 20 min (stopped) |

This reproduces the report: the cost is elaboration, optimizer and emission stay small.

## Where the time goes (Rec)

- Translator calls: only ~1.8k at N=16; handlers 1.4 s of 46 s; the counted whnf / inferType /
  unfoldDefinition? calls, the expression-cache lookup and the mapped-fvar scan are all small.
- perf (host): the time is inside Lean itself — `instantiate` (`replace_rec_fn` and its cache),
  `whnfCore`, beta, allocation. Callers are not resolvable (interpreted / no frame pointers).
- Slow-call log (calls >= 100 ms, N=12): each level of the recursive `xorAll` over the mesh's
  output list costs a constant ~180 ms exclusive, one level per list element. The list argument is
  the unevaluated `meshRows ...` term; every step reduces it again to reach the next cons cell, and
  each row is itself built lazily from the previous row's unevaluated list. Nothing is shared
  between steps, so the work multiplies with the mesh size.

## Conclusions

1. Measured: a mesh written with one `let` per PE (inlined or `@[hardware_module]` PE) has no
   blow-up (32x32 in about 4 s). Not measured: list recursion where each row is `let`-bound.
2. Compiler fix candidates (not done):
   - cache the reduced form of non-signal subterms (lists of signals) during elaboration so the
     recursion is reduced once;
   - emitter: one width map per module instead of a list scan per reference (the PEs^2 term);
   - elaborator `varMap` as a hash map instead of a list.
3. A CI linearity check: synthesize the same generator at two sizes and fail when time per
   statement grows by more than a set ratio (e.g. 2x from 8x8 to 16x16); include a list-recursive
   variant once it is fixed.
