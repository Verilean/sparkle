# Hier JIT mismatch on VexRiscv: root cause and fix

## Root cause

The Optimize CSE pass (`cseAndMergeInstances`, Sparkle/IR/Optimize.lean) value-numbers
`assign` statements by (width, rhs text) and drops a duplicate, rewriting every
`Expr` reference to the kept representative. The register's reset and clock
(and a memory's clock) are `String` fields, so the rename never reaches them.

VexRiscv has `pcReg <= externalResetVector` in its reset branch. The reset value is
not a constant, so the lowering gives that register the synthesized reset wire
`_no_rst` (`assign _no_rst = 1'b0`, 83 registers name it). VexRiscv also has earlier
1-bit zero assigns (`dBus_rsp_error`, `..._c_io_flush`, ...). CSE merged `_no_rst`
into one of them and deleted the assign. The registers still named `_no_rst`, and the
wire was still declared.

CSim (since 042ec82a, the per-cycle `rstGuard`) emits `if (_no_rst) reg_next = init;`.
`_no_rst` was now a declared but never assigned C local in `eval`, so it read stack
garbage. When it was non-zero every such register was forced to 0 every cycle, which
includes `pcReg` (the iBus address stayed 0 instead of `externalResetVector`).
Before 042ec82a CSim ignored the register's reset field, so the dangling name was
harmless. That is why ce885ecf was clean. Leaf modules passed because they have no
earlier 1-bit zero assign to merge with.

Not the cause: wide multiply (merging the wide-mul fix changes nothing), the re-emitted
SV (RT mismatches 0), Lower's stripResetMux.

Found by dumping the IR at each stage: `_no_rst` assign count 1 after lowering,
1 after reachabilityDCE, 0 after `optimizeDesign`, with 75 registers still using it.

## Minimal reproduction

Tests/SVParser/ParserTest.lean, test 82 (IR level): module with `assign z = 1'b0`,
`assign _no_rst = 1'b0` and a register using `_no_rst` as reset, run through
`Optimize.optimizeDesign`. Before the fix `_no_rst` has no driver afterwards
("FAIL: `_no_rst` has no driver after optimization", 79 passed / 1 failed). After the
fix it passes and the emitted C assigns `_no_rst`.

An SV-level reduction is not small: `_no_rst` is emitted at the start of the first
sequential block that has a non-constant-reset register, and the zero assign it merges
with has to come earlier in the lowered body, which depends on lowering order. Several
small SV variants did not trigger it, so the test is at IR level. Real reproduction:
VexRiscv_Min hier sv-cosim (`JIT✗ VexRiscv.sv: gold C3 ... 150809f8 ... / jit C3 ... 0 ...`).

## Fix

Sparkle/IR/Optimize.lean, `cseAndMergeInstances`: a wire named in a register's reset or
clock field, or a memory's clock field, is protected and never dropped as a duplicate.
Other duplicates still merge; the first assign stays as representative.

## Commits

- fffccc39 Optimize CSE protects reset/clock wires + svparser-test 82 (on top of 2ecd3632)

## Verification

- `kjob lake build` (default targets): exit 0, "Build completed successfully (221 jobs)".
- `kjob lake exe svparser-test`: exit 0, "=== Results: 80 passed, 0 failed ===" (test 82 fails without the fix).
- `kjob lake exe reset-kind-check`: exit 0, "reset-kind check: 32/32 ok".
- `bash bench/cpus/run.sh /tmp/gate 6` (SV_ROUNDTRIP_BIN / SV_COSIM_BIN set to the built binaries, iverilog 13.0 on PATH): exit 0, "GATE OK".
  All 20 corpora: roundtrip OK, RT mismatch 0, JIT mismatch 0 in leaf and hier
  (e.g. VexRiscv_Min hier 2/0/0/1, VexRiscv_Debug hier 1/0/0/2, picorv32 hier 2/0/0/6),
  including the 13 VexRiscv corpora that failed before.

## Not done

- No SV-level regression test (see above); the VexRiscv shape is covered by the bench gate only.
- Tests.Ved.* not built locally (CI runs them); Optimize.lean changed, so CI VED checks will rebuild.
- Optimize's CSE could rename the reset/clock String fields instead of keeping duplicates;
  protecting the wire was chosen as the smaller, safer change.
- Nothing pushed.
