# `#ved_u1` by operation (GitHub #269)

Issue sparkle-ved-sext, branch `fix/sext-ved-u1`.  One small declaration per BitVec / Bool
operation the compiler lowers (`Sparkle/Compiler/Elab.lean`), register-free (`c_*`) and behind one
register (`r_*`), each run through `#ved_u1`.  "main" is `24f99f78a`; "fix" is this branch.  All
results are measured (kjob runs `kjob-run-sparkle-sext-fbb2` on main, `kjob-run-sparkle-sext-e356`
on the fix); every OK is the standard three axioms.

## The report and its cause

GitHub #269: `Signal.register 0#32 (Signal.map (BitVec.signExtend 32 ·) x)` with a 16-bit `x` was
refused at `[proof]` with unsolved goals.

Sign extension was not the cause: the register-free `x.map (BitVec.signExtend 32 ·)` is accepted on
main.  The cause is the one-register script of `scriptFor` (`Tools/VedU1Entry.lean`).  It proved a
delay of an input (`Signal.register i x`) and nothing else: with an operator before the register it
left the operator (`evalOp`) and the specification's `Signal.map` / `BitVec` terms unreduced.  On
main an add, a zero extension or a mux behind a register is refused the same way.

The fix keeps the original steps and, when they do not close the goal, evaluates the step with
`ved_core_simp` (the register-free path's lemmas) and closes the next-state equation with the
register-free path's closing tactics (`tail`, now computed once before the `match`).  A `Bool`
register gets its range fact from `Bool.toNat_lt`.  The generated hardware is unchanged (the
`signExtend` lowering, MSB replicated by a concatenation, is kept).

Regression: `Tests/Ved/U1RegOpCheck.lean` (in the `entry-b-h2` VED job).

## Results

| Operation | Form | main | fix | Cause / tracking |
|---|---|---|---|---|
| sign extension 16→32 | `c_`: `x.map (signExtend 32 ·)` | OK | OK | |
| sign extension 8→32, 4→8, 8→8 | `c_` | OK | OK | |
| sign extension 1→8 | `c_` | refused `[proof]` | refused `[proof]` | `ShapeStmt` is false for the module (contract shape); sparkle-ved-sext1 |
| sign extension 16→32 (#269) | `r_`: `register 0#32 (x.map (signExtend 32 ·))` | refused `[proof]` | OK | one-register script (above) |
| sign extension 8→32 | `r_` | not run | OK | |
| sign extension 8→8 | `r_` | not run | OK (`U1RegOpCheck`) | |
| sign extension, initial value `0xFFFF0000` | `r_` | not run | OK | |
| add, then sign extension | `r_`: `register 0#32 ((a + b).map (signExtend 32 ·))` | not run | refused `[proof]` | `omega` fails on the 2×16-bit wide path; sparkle-ved-sext-chain |
| zero extension 16→32 | `c_` / `r_` | OK / refused | OK / OK | `r_`: one-register script |
| `setWidth` 32→16 | `c_` | OK | OK | |
| `extractLsb' 8 8` | `c_` / `r_` | OK / not run | OK / OK | |
| `++` (8 ++ 16) | `c_` / `r_` | OK / not run | OK / OK | |
| add, sub | `c_` / `r_` | OK / refused (add), not run (sub) | OK / OK | `r_`: one-register script |
| mul (8, 16 bit) | `c_` / `r_` (8 bit) | OK / refused | OK / OK | same |
| neg | `c_` | OK | OK | |
| div, mod | `c_`: `(· / ·) <$> a <*> b` | refused `[synthesis]` | refused `[synthesis]` | "Complex lift of HDiv.hDiv not yet supported"; sparkle-ved-synth-ops |
| not, and, or, xor | `c_` / `r_` (not, xor) | OK / not run | OK / OK | |
| shift by a constant | `c_`: `a.map (BitVec.shiftLeft · 3)`, `ushiftRight` | refused `[synthesis]` | refused `[synthesis]` | "Cannot synthesise Signal.map"; sparkle-ved-synth-ops |
| arithmetic shift by a constant | `c_` / `r_`: `a.map (sshiftRight · 3)` | OK / refused | OK / OK | `r_`: one-register script |
| shift by a signal (`<<<`, `>>>`, `Signal.ashr`) | `c_` | OK | OK | |
| `===` | `c_` / `r_` (`Bool` register) | OK / not run | OK / OK | `r_`: `Bool` range fact |
| `Signal.ult`, `Signal.ule`, `Signal.slt` | `c_`; `r_` (`slt`) | OK; not run | OK; OK | |
| `Signal.sle` | `c_` | refused `[proof]` | refused `[proof]` | `omega` fails (signed ≤); sparkle-ved-sle |
| `Signal.lt`, `Signal.le` | `c_` | refused `[synthesis]` | refused `[synthesis]` | "not inlinable and not a hardware module"; sparkle-ved-synth-ops |
| Bool and, xor, not | `c_` | OK | OK | |
| `Signal.mux` | `c_` / `r_` | OK / not run | OK / OK | |
| delay of an input | `r_`: `register 0#16 x` | not run (pinned by `U1RegOpCheck`) | OK | original script, unchanged |

"not run": the case was added to the probe after the main run.  A refusal never accepts: the
entry refuses at the stage named, and leaves no `ved_*` constant.

## Open (tracked)

- sparkle-ved-sext-chain: an operation feeding a sign extension behind a register (wide inputs).
- sparkle-ved-sle: `Signal.sle`.
- sparkle-ved-sext1: sign extension from a 1-bit value.
- sparkle-ved-synth-ops: division / modulo, `Signal.lt` / `Signal.le`, a constant shift written
  through `Signal.map` (synthesis, before the proof).
