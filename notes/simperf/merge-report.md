# PR #144 (perf/csim-jit): merge of feat/cpu-roundtrip (7260fa1e)

## Commits

- Merge commit: `2a40a2ae` (merge of `origin/feat/cpu-roundtrip` into `perf/csim-jit` e842f58f; no rebase, nothing pushed)
- Follow-up: `9516333b` CSim: drop the unused `evalTickLocals` binding (strict-lint warning; the fused path uses `fusedLocals`)
- This report: committed after `9516333b`.

## Conflict hunks

### Sparkle/Backend/CSim.lean (5 hunks, 6 markers)

1. **`exprIsMasked` / `exprFits` / `storeIsMasked` (near line 147).** Dropped the PR's three helpers and kept main's
   `exprIsMasked typeMap w atStore` plus `maskOperandExact`. Main's version is a superset: `.ref` is checked by declared width,
   `.shr` by the value operand's width, `.asr` is never masked, and the default arm answers "masked" only at a store.
   All PR call sites now use `exprIsMasked typeMap width true`.
2. **`==` / `== 0` arms.** Kept the PR's `zeroTest` (a concat compared with 0 becomes an OR of its parts). Its fallbacks and the
   general `==` now go through main's `maskOperandExact`, so the operands are exact as in #185.
3. **`emitMuxAsIfElse` / `emitMuxAsTree` / `fusedReg` / clustering (near line 1119).** Kept the PR's whole decision-tree and
   cluster block. Its mask test became main's `exprIsMasked typeMap width true`. Main's old `emitMuxAsIfElse` body was dropped
   because the PR had already replaced it.
4. **Scalar `assign` store mask.** Took main's `exprIsMasked typeMap width true`. This is the same decision as hunk 3.
5. **Scalar register input mask.** Same as hunk 4.

Auto-merged pieces from main that needed follow-through:

- **Per-cycle register reset.** Main's `.register o clk (rst, kind) ..` now emits `if (rst) next = init` after the data
  (the `rstGuard`). The PR's fused / in-place path bypasses `emitStmt`'s body, so the guard would have been lost there.
  Fix: in `emitModule`, before scheduling, every scalar (<= 64 bit) register whose reset wire exists gets
  `rst ? init : input` as its input and an empty reset name. The reset is then the first arm of the register's decision tree.
  The scheduler, the in-place ordering and the clustering all see the `rst` read. Wide registers keep main's `rstGuard`.
- main's `inferExprWidth` `.shr` rule, `scheduleEvalBody` without `m`, `trimAsciiStart` / `dropEnd` / `String.ofList`, and the
  removal of unused bindings: kept as they came. The PR's unused `evalTickLocals` was removed in the follow-up.

### Tools/SVParser/Lower.lean (3 hunks)

Main's representation was kept (`stripResetMux`, sensitivity lists, public helpers). The PR's three miscompile fixes (9b8ea61c):

- **Multi-bit `if (x)` means `x != 0` (`boolCond`):** the merge brought it in without conflict. Main had no equivalent, so this
  is the PR's own fix.
- **`reg x = v;` initialisers (`declInitExprs`, `declInit`):** the merge brought in the `declInit` lookup. Hunks 1 and 2 were
  re-applied on top of main's code: the `some initVal` arm strips the reset mux only when the declared and reset values agree.
  Otherwise the register is emitted with `_no_rst` and `rawData` (the unstripped data keeps the reset arm). With the PR's old
  `dataExpr` the register would have lost its reset under main's stripping. The `none` arm uses `declInit.getD 0`.
- **Memory read-data wire renamed with the other internal wires (`addGen rd`):** the code merged; the hunk 3 conflict was only
  the comment, and I kept it.

No equivalent of any of the three fixes existed in main.

## Verification (all `kjob lake`, in this Pod)

| command | exit | count line |
|---|---|---|
| `kjob lake build` (default targets) | 0 | `Build completed successfully (221 jobs).` (a strict-lint warning for `evalTickLocals` was fixed in the follow-up; the run after that was the default-target build used by the later tests) |
| `kjob lake exe svparser-test` | 0 | `=== Results: 81 passed, 0 failed ===` |
| `kjob lake exe reset-kind-check` | 0 | `reset-kind check: 32/32 ok` |
| JIT tests (build + exe, CI list from ip-tests.yml): sha256-jit-test, hmac-sha256-jit-test, rlp-hw-jit-test, keccakf-hw-jit-test, goldilocks-hw-jit-test, uart-hw-jit-test, ipv4-hw-jit-test, sha512-block-hw-jit-test, ghash-full-hw-jit-test, toplevel-sim-jit-test, memcached-server-jit-test, h264-jit-test | 0 each | `ALL PASS` (h264: `ALL H.264 JIT TESTS PASSED`) |
| `rv32-jit-test`, `rv32-jit-oracle-test`, `rv32-jit-loop-test` (with the absolute path to the `generated_soc_jit.c` produced from the merged tree) | 0 each | `ALL TESTS PASSED (cycle 2919)`, `PASS: 0xCAFE0000 marker seen, 48 UART words`, `ALL TESTS PASSED` |
| `bench/gate/run.sh` with `NO_VERILATOR=1`, `HEAD_C` = merged generator output | 0 | `PASS`, `this tree vs golden: -0.0 %` |

The same `bench/gate/run.sh` run also checks that the merged model's UART trace over 1,000,000 cycles is identical to the
committed golden model's (the pre-merge model). That is a cycle-exact regression check against the old CSim output, but it is
not Verilator co-simulation.

## Instructions per cycle (LiteX PicoRV32 SoC; same node, same Pod, same compiler; `perf stat -e instructions:u`, cycles 200000..600000)

| tree | instr / cycle |
|---|---|
| before: e842f58f | 1444.7 |
| after: merge + follow-up | 1444.4 |

The delta is -0.02 %. Main's correctness fixes (exact operand masks, reset arm) cost no measurable instructions on this
workload, and no fix was dropped. valgrind is not installed here, so these are `perf` counts. The figure in the PR history
(1459) was measured with valgrind and is not comparable to these. The "before" C was generated from a scratch worktree of
e842f58f (Lean 4.32.1); the "after" C from this tree (Lean 4.36.0).

## Wide-multiply probe (information only, nothing committed)

I copied `Tests/Compiler/WideMulJITTest.lean` from `origin/fix/bitnet-selftest` and its `lake_exe` entry into a scratch
worktree of the merged HEAD, then ran `kjob lake exe wide-mul-jit-test`. **Exit 1**: `FAIL raw: 6 input pairs x 19 words`
and `FAIL optimized: 6 input pairs x 19 words`. Every product word reads back 0 (e.g. `a=1 b=1 p80[0]: got 0x0 want 0x1`).
So the merged CSim emits wide multiplies the old, broken way (the same bug main has before #222). I did not port the fix;
it will come in through main.

## Not run

- `bench/gate/run.sh` Verilator co-simulation and Verilator timing: `verilator` is not installed (`NO_VERILATOR=1` used);
  `valgrind` is also missing, so `perf` was the counter. Nothing was installed.
- `scripts/verify_symbolic_parameters.sh`, `scripts/verify_parameterized_csim.sh`, `lake exe iverilog-roundtrip-test`:
  need `iverilog`, which is not installed.
- `bench/xiangshan/ci_check.sh` (`sv-cosim`, `sv-roundtrip` gate): needs iverilog, yosys and the downloaded corpus. Not run.
- The remaining JIT executables in the ip-tests.yml groups (about 35 more) and the `verilator/` benchmark steps.
- Lint job (`lean-lint.yml`) was not run as such; the build output showed no new warnings in the files touched after the
  follow-up.

## Second merge: main 6bf2ec0b (2026-12-12)

PR #139 was squash-merged into main as 6bf2ec0b, together with #136 (eb1fbb23) and #222 (6db044ea, wide-multiply fix).

- `2a40a2ae`-era base was feat/cpu-roundtrip 7260fa1e. First merged the final #139 head 2891b956 into this branch
  (real three-way merge, base 7260fa1e). Conflicts:
  - `bench/cpus/run.sh`: took #139's gate version (exit codes checked, `$rt_bin`/`$cosim_bin`) and kept this branch's
    `${SV_COSIM_FLAGS:-}` on both cosim calls.
  - `Tests/SVParser/ParserTest.lean`: both sides added Tests 78-83. #139's keep 78-83; this branch's are renumbered 84-89
    (multi-bit `if`, `reg x = v;`, memory read into an internal wire, narrow register load, decision-tree semantics,
    fused-local eval_tick).
- Then merged main 6bf2ec0b. Main's copies of the SV files equal 2891b956 (`git diff origin/feat/cpu-roundtrip origin/main`
  on those paths is empty), so the four conflicting paths take this branch's side. CSim.lean (wideMulInto) and build.yml
  auto-merged.
- The build.yml difference against main (LiteX Verilator/JIT steps removed) is this branch's 14bc18d8, which moves
  the LiteX benchmark to bench/gate.
