# VED reset unit 3: corpus report for the sensitivity-list change

Design: `VED-RESET-PARSER.md` (rev 2).  Implementation: parser keeps the whole list, lowering
classifies it once into (clock, reset kind), emitter mirror prints the same list.

## What was run

- Corpus: `xiangshan-ci-corpus-v1.tar.zst` (the release asset `bench/xiangshan/ci_check.sh` fetches),
  sha256 `0424c19e…951f` checked, 52 `.sv` files.
- `lake exe sv-roundtrip <corpus> --jobs 2 --metric --emit <dir>` (parse → lower → re-emit) on two
  builds: the base commit `bf722dc5` (before the change) and this branch.  The re-emitted
  Verilog is the printed form of the lowered IR, including the register reset kind (the
  sensitivity list).  The two output directories were compared file by file with `cmp`.

## Result

| | count |
|---|---|
| files in the corpus | 52 |
| round trip OK, base | 52 / 52 |
| round trip OK, branch | 52 / 52 |
| files whose lowered (re-emitted) output changed | **0** |
| files now refused | **0** |

Why nothing changed: the sensitivity lists in the corpus are only `posedge clock or posedge reset`
(26 blocks, each with `if (reset)`, active-high, async), `posedge clock` (12 blocks, none with a
reset check: enable-only, already synchronous before the change) and the SRAM macros'
`posedge W0_clk` / `posedge RW0_clk` (7 blocks, no reset).  So no corpus file has a synchronous reset
that was lowered as asynchronous, and none has a list the acceptance rule refuses (no third edge,
negedge, `*` mix, polarity mismatch, or async event on a memory block).  The "changed" and
"refused" lists the design expected are empty for this corpus; the controls in
`Tests/SVParser/ResetKindCheck.lean` cover those cases on small modules instead.

## Not run

- **Co-simulation of changed files**: there are no changed files, so there is nothing to
  co-simulate.  `sv-cosim` and the yosys equivalence phase of `ci_check.sh` also need `iverilog` and
  `yosys`, which are not installed in this job; they were not run.  CI's XiangShan gate
  (`.github/workflows/xiangshan-roundtrip.yml`) runs them on this branch.
- `Tests/Verification/XiangShanDslRoundtrip.lean` holds pasted circuit-DSL source and does not call
  the parser, so it is unaffected by this change and was not re-run.
- The IR-metric baseline check (`ci_baseline.tsv`) was not run; the re-emitted text is identical, so
  it cannot move.

## Known limits (unchanged by this work)

- A register missing from the reset branch still gets init 0 (`initMap`): out of scope.
- A reset signal whose name does not contain `rst`/`reset` is not detected as a reset, so an
  `@(posedge clk or posedge x)` list over it is refused ("no reset check") rather than lowered.
- Memory-write and memory-read blocks are refused when the block has an async reset event, even
  when the write sits only in the `else` arm: `Stmt.memory` has no reset event.
