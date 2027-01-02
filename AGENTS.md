# Working on Sparkle with an AI assistant

Start with [CONTRIBUTING.md](CONTRIBUTING.md) for the checks for your change.
Use this guide when planning work, generating code or reviewing a patch.
The person submitting the change should be able to reproduce the evidence
without the assistant's chat history.

## Before changing code

1. Record the base commit, Lean version and the smallest circuit that shows
   the problem. State what must stay true about values, widths, reset,
   latency, throughput and the theorem callers rely on.
2. Locate the first failing step. Check elaboration, synthesis, the generated
   intermediate representation (IR), proof construction, kernel checking
   and emitted RTL separately where relevant. Save the actual diagnostic.
3. Look for other callers of the same lowering rule or proof generator.
   Compare direct and mapped expressions, inline and child modules, and
   combinational, registered and register → child → register forms.
   Record which combinations you tested and which remain unknown.

## Show that the change preserves behavior

- Add a positive regression and a negative control that would expose the
  original error. For example, distinguish sign extension **after** an
  overflowing 16-bit addition from adding two separately extended values.
  With inputs 0x7fff and 1 the 32-bit results are 0xffff8000 and 0x00008000.
- For a compiler change, compare the generated RTL with an independent
  Lean expectation, including boundary values and cycle alignment. If a
  lowering cannot preserve an inner expression, reject it explicitly.
- For a proof change, follow [all five proof checks](CONTRIBUTING.md#what-a-proof-extension-must-bring).
  Keep the statement, assumptions and axiom checks visible. A timeout
  does not demonstrate rejection of an incorrect circuit. Report any
  extra hypotheses, unsupported shapes or local increases to proof limits.

## Keep the whole project fast to build

Minimize the time from a clean checkout to a usable Sparkle and from an
edit to a checked result. A linear algorithm can still take hours. A
ten-hour compile is unacceptable for ordinary development, even if each
individual module meets its budget.

Use the [build and CI review rules](docs/research/BuildAndCI.md) as a
starting point. On a comparable 4-vCPU runner the historical cold default
build took 83–84 seconds. Re-measure the current base before comparing a
change. These figures are historical samples, not a promise for every host.

| What the developer waits for | What to measure and review |
| --- | --- |
| First usable build | Time toolchain and dependency setup separately, then a cold `lake build` in a fresh checkout. Report their combined wall time too. |
| Edit and rebuild | Change a representative circuit and rebuild its consumer. Check how many unrelated modules are rebuilt. |
| Whole system | List the full set of targets for the feature or release, including proof tools and required proofs. Time the complete build from start to finish. The default target alone is the `sparkle` executable. |
| Required PR checks | Aim for about 20 minutes to a result. Record queue delay separately. Investigate individual steps over 10 minutes for splitting or reuse. |

Rerun an apparent slowdown of about 20% or more on comparable hardware
and record the reason if it persists. Compare against the last release
as well as the PR base to catch cumulative drift. Keep simulation, FPGA
place and route, and board tests separate from compile time.

### When is a longer proof worth it?

State what the extra time buys. For example, proving all input pairs
including division by zero covers a gap left by a handful of vectors.
Report the extra minutes, how often contributors pay them, the precise
guarantee and remaining assumptions. Try sharing intermediate proofs,
narrowing imports and reusing unchanged build artifacts first.

Keep routine builds independent of optional proof suites. If an expensive
proof is needed for a release claim, document its command, expected runtime,
owner and the milestone that requires it. Keep a small PR regression and
verify the full proof at that milestone. Moving a required check off the
PR path needs explicit review. Record the full result before claiming
coverage.

## Design for predictable compile and proof time

**Target near-linear growth in circuit size for both generation and
proof checking** as a fixed circuit pattern is replicated. This is an
engineering target. General theorem proving has no such guarantee.

Hold bit widths, operator mix and proof obligation per block fixed.
Measure the source block count and IR size together. A faster time per
statement can hide a compiler that duplicates logic. Count instances as
well as module definitions for hierarchical designs. Sweep bit width,
fan-out or nesting separately if the change depends on them.

Prefer shared expressions, reusable local lemmas and compositional proofs.
Avoid repeatedly traversing the entire design for each wire. Exhaustive
checks are useful for small domains. Two independent w-bit inputs already
give 2^(2w) pairs, so use a structural argument before scaling that method.

### What CI checks today

After building the dependencies, run the [Build workflow](.github/workflows/build.yml)
probe from the repository root.

```sh
python3 scripts/ci/gen_linearity.py --small 8 --large 16
```

The [check](scripts/ci/gen_linearity.py) runs three mesh variants
(`inl`, `hw`, `rec`). It sums the [probe's](scripts/ci/mesh_probe.py)
elaboration, optimization and emission times and divides by **pre-optimization
IR statements**. The default limit on the large/small ratio of time per
statement is 2.5, with a 600-second timeout per probe. If statement count
quadruples, this allows roughly 10× total generation time. Ideal linear
growth would be 4×. The check excludes proof time and full build latency.

### How to review a performance-sensitive change

Use the following review procedure for compiler passes, proof generators
and expensive tests. These are review guidelines, not additional CI gates.

1. Compare base and candidate on the same machine, toolchain, thread count
   and cache conditions. Separate cold setup from a warm edit. Rebuild the
   target or run a fresh Lean process so a cached proof cannot count as a run.
2. Use at least three sizes, for example 8×8, 16×16 and 32×32 meshes, or
   16, 32 and 64 repeated stages of the same proved circuit. Take the median
   of three runs per size. Include failures and peak resident memory.
3. Record generation and proof time separately. For proofs, time a file
   invoking the entry on the full circuit with dependencies already built.
   Include kernel checking. Report imports or elaboration overhead separately
   if measured. Label combined timings when a phase cannot be isolated.
4. For each phase compare `(T_large / T_small) / (N_large / N_small)`
   between adjacent sizes. A ratio near 1 is the goal. Investigate sustained
   growth, or a slowdown at the same size, even when CI passes. Report the
   range measured and avoid extrapolating from one pair of points.
5. Keep small representative cases and negative controls on the PR path.
   Put costly sweeps on a scheduled or manual path with a reproducible
   command. Compare CI's longest dependent sequence of jobs and total runner
   minutes separately. Parallel jobs may reduce waiting while increasing
   cost. Explain regressions before raising timeouts or heartbeat limits.

See [compiler profiling](docs/reference/Compiler_Performance.md) for diagnostics.

## Handoff

Include the following evidence in the issue or PR. Identify any checks
you could not run and distinguish local results from CI on the candidate.

```text
Base and candidate SHAs, Lean version, machine, threads, cache state
Behavior and proof contract preserved, changed or still assumed
Commands, positive cases, negative controls, RTL comparison and results
Setup | cold default build | warm edit | full target list and wall time
Additional proof cost | guarantee gained | frequency | required milestone
Sizes | blocks | IR statements | generation time | proof time | peak RSS
CI before/after | critical path | runner minutes | slowest new test
Remaining limits, decisions and follow-up owner
```
