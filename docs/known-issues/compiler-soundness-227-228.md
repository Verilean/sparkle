# Compiler soundness: #227 (inline fuel) and #228 (hash-keyed caches)

PR description draft. "Measured" = produced by a run in this session;
"estimate" = arithmetic from the code, not run.

## Root causes

**#227 — a fuel cut-off decided correctness.**  `substituteExpr` replaced a
single-use wire by its definition with a recursion budget of 100.  At the
budget it left `.ref w` for a wire `w` that was nevertheless on the "inlinable"
list, and the pass then deleted every inlinable assign.  The reference dangled
and the cone behind it was pruned as dead (a 127-deep XOR chain lost 1792 of
8192 registers).  The earlier fix (keep an assign that is still referenced
after substitution) made the failure benign but still left correctness
depending on where a budget ran out.

**#228 — a 32-bit hash used as a key.**  The hardware-`let`, `Signal.loop` and
multi-output sub-instance caches were keyed by `Expr.hash` of the canonical
expression (a 32-bit value; a nat literal hashes through `UInt64`, so `n` and
`n + 2^64` collide as well).  Two different expressions with equal hashes were
merged and the second `let` reused the first one's wire.  Measured: literals
54795 and 229944 have the same `Expr.hash`.

## Fixes (one commit each)

1. *Fuel-free inlining* (`Sparkle/IR/Optimize.lean`).  `planInlining` decides
   up front which single-use wires are inlined: children-first pass (Kahn,
   iterative) finds cycles — they never become ready and are refused, not
   unrolled — then a parents-first pass assigns each wire its depth from the
   nearest kept reader and accepts it when `depth <= maxInlineDepth` (100, a
   size policy, not a correctness mechanism).  `substituteExpr` has no fuel and
   runs over an acyclic, bounded set, so every accepted wire is fully
   substituted and its assign removed; a refused wire keeps its assign and its
   references.  Chains of 99/100/101/102/192/300/5000 are tested; for 5000 the
   result keeps 49 wires (measured), as `5000 / 100`.
   The depth is counted from the reader so cut positions equal the old ones:
   the dumped Verilog of the YOLOv8 `convBnSiLU` LUT chain is byte-identical to
   the pre-change output (measured; an earlier variant counting from the
   leaves moved the cut points and was rejected for that reason).
2. *Expression keys* (`Sparkle/Compiler/Elab.lean`).  `CanonKey` wraps the
   canonical expression; `BEq` is `Expr.eqv` (alpha-equivalence), `Hashable`
   is `Expr.hash` and only picks the bucket.  Used for the let cache, loop
   cache and the `(call, field)` sub-instance port map.  Regression test
   `let-cache-collision-test`: the colliding pairs are found by a seeded sweep
   at elaboration time, designs `let a := x + c1; let b := x + c2` are
   synthesized, both constants must reach the netlist (the old code yields only
   the first — verified by running the test against the old `Elab.lean`),
   control `c1 = c2` still shares one adder; plus the `2^64`-apart literals at
   width 128 and the key type itself.
3. *IR value numbering* (`cseAndMergeInstances`) keyed by `toString rhs`, which
   is not injective (an `and(a, b)` operation and a wire named `and(a, b)`
   print the same).  Now keyed by `(width, rhs)` with structural `BEq`;
   `Hashable` is only a bucket.
4. *Audit* (`Sparkle/IR/Audit.lean`): see below.

## Fuel / budget inventory

| Site | Decision |
|---|---|
| `substituteExpr` fuel 100 | removed (this change) |
| `resolveSlice` fuel 500 | replaced by a visited set; cutting returned an equivalent `slice (ref n)`, so it was suboptimal not unsound |
| `memoryPortRefs` and Phase 4.5 `grow` (fuel = seeds + total refs + 64) | replaced by `reachClosure`, a worklist with a visited set; the old bound had to be re-derived whenever an edge kind was added and a short bound silently pruned live registers |
| `Elab.lowerLam2General` depth 64 | kept: exhaustion returns `none` and the caller refuses with an error |
| `Elab.canonHardwareExpr` 200000 steps, 16 zeta rounds | kept: exhaustion only loses cache sharing (different key), never merges |
| `Backend/CudaIntra.combWalk`, `resolveRef` | kept: exhaustion throws |
| `Backend/CSim` cluster/schedule loops (fuel = items + 1) | kept: each iteration removes an item, the bound cannot be reached on acyclic input |
| `Compiler/DRC.isRegisteredExpr` 64, `resolveAlias` | kept: only affects a DRC diagnostic; a long alias chain gives a conservative warning, not different hardware (not changed here) |

## Hash / textual key inventory

| Cache | Key | Decision |
|---|---|---|
| `sparkleLetWireCache`, `sparkleLoopWireCache`, `sparkleSubInstanceOutputs` | was 32-bit hash | now `CanonKey` (full expression) |
| `exprCache` (`ExprStructMap`), `sparkleTypeCache` (`HashMap Expr`) | `Expr` with structural `BEq` | already safe, unchanged |
| `sparkleSingleOutInstanceCache` | parent/child module names + connection wire names as text | not a hash; wire names are unique per module, unchanged |
| `sparkleFvarWireMap`, `sparkleWireCanon`, `sparkleSubModuleCache` | names | unchanged |
| `cseAndMergeInstances` `assignVN`, `instVN` | printed text | now structural keys (above) |
| `Optimize` `DefMap`/`WidthMap`/use counts | wire names | unchanged |
| `Elab` `#sim` HTML element id from `hash src` | display id only | not a cache; a collision can only mix up two copy buttons, unchanged |
| Backends (`Verilog`, `CSim`, `CudaSim`, `CudaIntra`, `Smt`) | no hash-keyed maps found by grep | none |

## Systematic checks

`Sparkle.IR.Audit`:

* `wellFormed`: every referenced name (expressions, register clock/reset,
  memory clock, drivers) is declared; one driver per name; no driven input;
  outputs driven; read wires driven; operator arity; slice inside operand; no
  combinational cycle.
* `optimizeModuleM` is now the single implementation of `optimizeModule`; it
  calls a hook after every phase.  `Audit.optimizeChecked` fails (in `Except`)
  naming the phase if a phase introduces a violation the input did not have.
* `checkEquivalent`: seeded stimulus, unoptimized vs optimized, every output
  every cycle.  Scope: modules made of assigns and registers.  Modules with
  memories, sub-module instances or `sliceDim`/`index` are reported as SKIPPED
  with the reason (well-formedness is still checked).
* Elaborator commands call the audit when `SPARKLE_IR_AUDIT=1` (abort) or
  `warn` (report), and write optimized SystemVerilog per module when
  `SPARKLE_IR_DUMP_DIR` is set.  Both are no-ops otherwise.

Results (measured):

* `opt-fuzz-test`: 400 seeded random modules (chains, shared wires, muxes,
  slices, concats, registers, aliases, constants, wide wires, 16 of them with a
  140-deep chain): all well-formed after every phase, all equivalent over
  4 runs x 48 cycles.
* Defects found by the per-phase check and fixed at the root:
  1. the reachability phase cut the wire list to the live set but kept the
     assigns whose wires it had cut (names undeclared until a later pass
     happened to drop them as zero-width); it now prunes both together;
  2. a memory whose read data nobody reads lost its declaration while the
     memory statement stayed, so the emitted SystemVerilog assigned an
     undeclared name.  This existed in six H.264 designs (listed below).
* Not a defect: the simulation model (`Semantics.widthOf`, max of operand
  widths for `shl`) and `foldConstants` (Verilog self-determined width) differ
  for a narrow value shifted by a wider amount; the generator avoids that
  corner (documented in the test).  Which of the two is intended for
  `shl(1#1, 1#3)` is a question for the semantics owners; not decided here.

## Generated output before/after (measured)

140 modules were dumped from the libraries `IP.Arbiter, IP.Control, IP.Bus,
IP.Net, IP.USB, IP.TLS, IP.Video, IP.Drone, IP.Humanoid, IP.RV32, IP.BitNet,
IP.YOLOv8, Examples.CDC` and a set of `Tests/*.lean` files (baseline = the
commit before this work, new = this branch, same dump hook in both).
`IP.USB`, `IP.Crypto`, `Examples.FPU` fail to build in both trees (unrelated,
identical errors), and a few test files could not be elaborated outside their
own build (missing object files); those are not covered.

* 134 of 140 modules byte-identical.
* 6 differ, and each difference is only added `logic [15:0] ..._rdata;`
  declarations for unread memory read ports (defect 2 above): `decoderPipeline`
  (2), `encoderPipeline` (2), `fwdDCTModule` (1), `h264FrameEncoder` (3),
  `idctModule` (1), `h264MP4Encoder` (3).  The old text assigned those names
  without declaring them.
* No design in the dumped set contains a single-use chain deeper than the
  inline policy that changed behaviour; `convBnSiLU` (the deepest) is
  identical.
* Audit over the same designs with `SPARKLE_IR_AUDIT=warn` (156 audit lines;
  a module synthesized by several commands appears several times): 131
  equivalent by simulation, 24 skipped (memory), 1 skipped (sub-module
  instance), 0 failures after fix 2.  Before it, the six modules above failed the per-phase check.

## Not done

* Simulation equivalence does not cover memories, instances, `sliceDim`,
  `index`; those modules only get the well-formedness checks.  Hierarchical
  equivalence (flattened) is the translation-validation follow-up.
* Icarus/Verilator were not available in this environment, so the emitted
  SystemVerilog was not elaborated by a third-party tool; "elaborates" is
  represented by the declared-names / driver checks.
* The `IP.USB`, `IP.Crypto` and `Examples.FPU` libraries were not audited
  (they do not build here with or without this change).
* DRC `isRegisteredExpr` fuel left as is (diagnostic only).
