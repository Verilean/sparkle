# PR #139 review fixes (P1-1, P2-1)

Base head 7260fa1e. Commits (branch feat/cpu-roundtrip, not pushed):
- b390331b0ccb95382d8ea9475b54436952f31731 — bench/cpus/run.sh gate + test_run_gate.sh + README
- 82eb4b3b64940bef322d867536b3a99e84aabc06 — SVParser conservative skipped-always check + tests 78-81

## P1-1 skipped always blocks
- Parser.lean: `analyzeSkipped` replaces `assignTargets`. Comments and string contents are blanked first. Targets come from `=`, `<=`, every compound operator (`+= -= *= /= %= &= |= ^= <<= >>= <<<= >>>=`) and prefix/postfix `++`/`--`. A block is *unclassified* when a target is not a plain name, it has `assign/force/deassign/release`, a system task outside a benign list (`$display/$write/$finish/...`; `$readmemh` etc. are refused), a call to a user task/function, or `++`/`--` without an operand.
- AST.lean: `skippedAlways targets (unclassified : Option String := none)`.
- Lower.lean: an unclassified block always refuses the module, with the line in the error. The `used` set now also includes register clock and reset and memory clock. Blocks that only run benign system tasks or write names nothing uses are still dropped, and the module is unchanged.
- Why: the old check missed `q++`/compound assignments and clock/reset-only drivers, so logic could be dropped silently.
- Tests (ParserTest 78-81): `++/--/compound` on a used signal refused (15 forms); a block driving only an internal clock or reset refused; the debug-only block accepted and the lowered module equals the module without the block; unclassifiable blocks refused.

## P2-1 bench/cpus/run.sh
- Every build/roundtrip/cosim exit code is checked, plus missing `=== sv-cosim` summary and "leaf+hier OK == 0" (no valid comparison). Failures print `GATE FAIL: ...`, and the script ends with `GATE OK` / `GATE FAILED`. `SV_ROUNDTRIP_BIN` / `SV_COSIM_BIN` override the binaries.
- Control `bench/cpus/test_run_gate.sh` (described in README): valid stub passes; non-zero without marker, no summary, no valid comparison, failing roundtrip stub all fail.

## Verification (Pod, kjob lake)
- `bench/cpus/test_run_gate.sh`: exit 0, 5/5 ok.
- `kjob lake exe svparser-test`: exit 0, `=== Results: 79 passed, 0 failed ===`.
- `kjob lake exe reset-kind-check`: exit 0, `reset-kind check: 32/32 ok`.
- `kjob lake build` (default): exit 0, `Build completed successfully (221 jobs).`
- `kjob lake build` of all Tools.* and Tests.Ved.* lean_libs (the ones that import/unfold SVParser): exit 0, `Build completed successfully (848 jobs).` (took 67m54s, the VED checks are slow; the ALERT was expected). No lean_lib with Roundtrip in its name exists in lakefile.lean.

## Not done
- `sv-roundtrip` on PicoRV32/VexRiscv: `bench/cpus/fetch.sh` failed (cannot resolve github.com in the Pod), so the new refusal rule is unchecked against those corpora. Risk: constructs the new classifier calls unclassified (e.g. `<=` comparison with `)` on the left, user task calls) could refuse a module the old check accepted. The coordinator's full co-simulation gate will show this.
- iverilog/verilator co-simulation, XiangShan gate and the program gate not run (P2-2 remains for the coordinator).
- `kjob-session report` was not available in the Pod (command not found), so no phase reports were sent.
