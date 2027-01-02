# Generated U1 composition checks

Run from the repository root with Python 3, Bash and the project Lean toolchain.

```sh
bash scripts/ved-matrix.sh
bash scripts/ved-matrix.sh --seed 270
bash scripts/ved-matrix.sh --full
bash scripts/ved-matrix.sh --case signExtend_4_add_1_inst
bash scripts/ved-gen-rtl.sh            # also needs verilator: the generated Verilog against Lean
```

The default seed (269) picks 24 of 144 tuples. Each covers one value
from each of five factors. The generator checks, before printing the Lean
source, that the tuples cover all 77 pairs of values across distinct
factors and all 24 combinations of the three factors that decide the
structure the compiler and the proof see: operation, register and shape.

| Factor | Values |
| --- | --- |
| Outer operation | double-width sign extension, left shift by one, logical right shift by one |
| Operand width | 2, 4, 8 bits |
| Operand | input, sum of two inputs at that width |
| Output register | absent (0), present with zero initial state (1) |
| Shape | `flat`; `shared` (the operand feeds two copies of the operation, summed); `inline` (the operand computed by a plain helper declaration, inlined by synthesis); `inst` (the operand computed by a `@[hardware_module]` child: a real instance in the design) |

The seed breaks ties during greedy pair selection. Every tuple runs both
`Signal.map` and `<$>`, and Lean checks definitional equality of the two
source forms.

## What each declaration must pass

* **Proof.** `flat`, `shared` and `inline` declarations: the U1 theorem
  (`#ved_u1`'s entry), its type and axioms (`checkPos`). `inst`
  declarations: `#ved_u1` covers one module, so the entry must refuse them
  at `[order]` leaving no `ved_*` constant (`expectRefused`); they are
  checked by the trace and the RTL below.
* **Trace** (`traceCheck`, `Tests/Ved/GenTrace.lean`). The inputs get a
  seeded sequence of 64 values per cycle (0, all ones, the sign bit, 1,
  then a linear congruential sequence). Lean's output at each cycle is
  compared with the synthesized top module, instances inlined
  (`flatten`), before and after `optimizeModule`. Registers start at
  their reset value, as `Signal.register` does at cycle 0.
* **RTL** (`scripts/ved-gen-rtl.sh`, manual). The same traces are
  written with the Verilog (`VED_GEN_RTL_DIR`) into a new or empty
  directory (nothing is deleted). Verilator simulates each top module (one
  reset pulse, then per cycle: inputs, evaluate, compare `out`, one rising
  clock edge). The trace's values are read as one stream of numbers (line
  breaks are not checked). A module passes only if each cycle's number,
  inputs and output can all be read, the cycle numbers run 0, 1, … without
  a gap, their count is the planned one (in the trace's header) and `out`
  matches on every cycle;
  the run also needs one Verilog file per trace and one module per traced
  declaration. `scripts/ved-gen-rtl.sh --selftest` damages copies of a
  passing module (truncated trace, missing cycle, missing column, wrong
  value, missing Verilog, missing module) and each must be refused.

## Controls

Each control is an IR mutation of a selected tuple's VED module. It
must be **refused by the proof** (`ctl`, at `[proof]`) **and** differ
from Lean on the trace (`traceKill` names the first differing cycle).
A mutator that finds nothing to change is an error, not a pass.

| Control | Mutation |
| --- | --- |
| `dropReg` | the output register replaced by a wire (one cycle early) |
| `bumpInit` | the register's reset value plus one |
| `addToSub`, `addToXor` | the operand's `+` replaced by `-` or `^^^` |
| `shrToAsr` | logical right shift replaced by arithmetic right shift |
| `shlToShr` | left shift replaced by logical right shift |
| `shiftAmount` | the constant shift amount plus one |
| `badExtension` | the zero-extension module checked against the sign-extension declaration |

Controls pick the first selected tuple they fit, skipping `inst` rows
and rows whose output is constant (`(x << 1) + (x << 1)` at width 2).

**Pass condition.** The run passes only if every positive check AND every
control passes. Lean elaborates the generated file top to bottom, but
that order is not part of the check: a control passing does not depend on
a positive passing first, or the reverse, and each failure is reported on
its own.

## In CI

The `ved-matrix` job of `.github/workflows/ved-run.yml` (every supported
Lean version) runs `scripts/ved_matrix_run.py`, which generates the file,
runs Lean with a time limit and counts each outcome separately: positive
proofs, traces equal to Lean, expected refusals, controls refused by the
proof, controls differing on the trace, declarations not synthesized
(unsupported), other errors and timeouts. Each count must equal the
number of such commands in the generated file, so a check that never
reports fails as well; the control counts are fixed (every mutation kind
and `badExtension`), so a kind that no selected tuple fits fails the run.
A non-zero exit of Lean fails the run even if every outcome was reported. The summary table and the logs are uploaded.

| Set | Seeds | Unsupported | Gate |
| --- | --- | --- | --- |
| PR (`ved-pr`) | 269 (fixed) | fails the run | `ved-pr` |
| full (`ved-full`, weekly and on demand) | 269, and the date (`YYYYMMDD`) | reported, allowed | `ved-full` |

A timeout is inconclusive and never a pass. An exploration seed that
fails is replayed with `bash scripts/ved-matrix.sh --seed <seed>` (the
seed is in the summary).

## Reproducing and filing

Use `python3 scripts/ved_matrix.py --seed 269` to inspect the source.
On failure record the commit, Lean version, seed, declaration name and
diagnostic; `traceCheck` prints the first differing cycle and the inputs
up to it, which is the minimal trace to file. Remove the final `_map` or
`_functor` from a declaration name to replay the tuple with `--case`; the
controls that fit the replayed tuple run with it, and `badExtension` always. Treat a timeout or tool failure as
inconclusive. Separate synthesis refusals, proof failures, trace
differences and RTL mismatches when filing a bug.

Pair coverage describes the **generated inputs** within this table. It
does not imply that every operator of the compiler is covered. See the
[operation survey](ved-u1-op-survey.md) for individual operators. The RTL
comparison is manual (it needs Verilator); the trace comparison runs in
CI with the matrix.
