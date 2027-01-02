# Generated U1 composition checks

Run from the repository root with Python 3, Bash and the project Lean toolchain.

```sh
bash scripts/ved-matrix.sh
bash scripts/ved-matrix.sh --seed 270
bash scripts/ved-matrix.sh --full
bash scripts/ved-matrix.sh --case signExtend_4_add_1
```

The default seed (269) picks nine of 36 tuples. Each covers one value
from each of four factors. The generator checks all 37 pairs of values
across distinct factors before printing the Lean source.

| Factor | Values |
| --- | --- |
| Outer operation | double-width sign extension, left shift by one, logical right shift by one |
| Operand width | 2, 4, 8 bits |
| Operand | input, sum of two inputs at that width |
| Output register | absent (0), present with zero initial state (1) |

The seed breaks ties during greedy pair selection. Every tuple runs both
`Signal.map` and `<$>`. Lean checks definitional equality of the source
circuits and the U1 theorem type and axioms separately for each form.
The same run also checks a wrong extension against a registered circuit.
Input 8 at width 4 distinguishes the two extensions. Both correct
circuits must pass before the swapped module is tested.

Use `python3 scripts/ved_matrix.py --seed 269` to inspect the source.
On failure record the commit, Lean version, seed, declaration name and
diagnostic. Remove the final `_map` or `_functor` from a tuple's declaration
name to replay it with `--case`. The mutation control also runs on replay.
Treat a timeout or tool failure as inconclusive. Separate synthesis
refusals, proof failures and failed equality checks when filing a bug.

Pair coverage describes the **generated inputs** within this table.
It does not imply that every proof succeeded or that all compiler operators
are covered. See the [operation survey](ved-u1-op-survey.md) for individual
operators. This small manual suite does not run the Verilog backend.
