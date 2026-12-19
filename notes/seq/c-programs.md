# C-style programs in `circuit seq do`, and what a Clight-subset front end would need

Status: work note (Issue sparkle-seq-clight). Examples: Tests/CircuitSeqCTest.lean (`lake exe circuit-seq-c-test`).

## 1. What is shown

Four C functions written statement by statement in `circuit seq do`: Euclid's GCD by subtraction,
shift-and-add multiplication, integer square root by counting, and the Collatz step count.
Each is checked against a Lean model of the C function on the value AND the cycle the value appears
(20 cases: 5 gcd, 5 mul, 6 isqrt, 4 Collatz; up to 254 loop iterations). `#synthesizeVerilog` emits a
Verilog module for each.

The translation is mechanical:

| C | `circuit seq do` |
|---|---|
| local variable | `let v ← Signal.reg 0#w` |
| argument | input signal, copied into a register in the first `step` after `waitUntil start` |
| `x = e; y = f;` (independent) | one `step` with `x <~ e` and `y <~ f` (both read the old values) |
| `while (c) { body }` (one statement group) | `while c do step …`: one cycle per iteration |
| `if (c) A else B` inside the loop body | `if` inside the `step` |
| `return e` | `result <~ e` in the last `step`, `return result` |

Timing: start at cycle `s`, `k` iterations → result visible at `s + 4 + k`.

## 2. Limits met while writing them (on #138 at cbba5016)

- In a `while`/`if` condition, an operator applied directly to a register (`r + 1#16`, `y &&& 1#16`,
  `Signal.ult b a` with both registers) elaborates through the `Reg` operator instances, and synthesis
  refuses it (`Cannot synthesise Reg.mk … Prod.fst`). Writing the register as
  `(r : Signal defaultDomain (BitVec 16))` works. The same operators are accepted in `<~` right-hand
  sides. `Signal.ule` and `===` against `Signal.pure` are not synthesizable; `Signal.ult` and
  `=== 1#16` (literal) are. These are front-end gaps, not semantic ones.
- C statements that depend on each other (`x = x + 1; y = x;`) must be split into two `step`s or
  rewritten, since a `step` is simultaneous.
- No arrays/pointers (no memory access in a `step` was tried), no function calls, no `for`/`break`/
  `continue`, no early `return`.

## 3. A Clight-subset front end: what it would need

1. A C subset AST: integer locals with fixed widths, assignment, `if`, `while`, `return`; later
   arrays as `Signal.memory` ports.
2. Scheduling: sequential C assignments → `step`s. The simple rule is one assignment per cycle;
   grouping independent assignments into one `step` (no read-after-write between them) is an
   optimisation with a clear correctness condition.
3. Semantics and proof: a Lean model of the subset (big-step, with fuel), and a theorem that the
   generated program's result register equals the model's result after the model's cycle count. The
   examples above check this by simulation per input; the theorem would make it hold for every input.
4. Memory: one read/write port per `step` per array, the same limits as `Signal.memory`.

Proposed first unit if wanted: the AST + one-assignment-per-cycle lowering + the simulation check
against the C model for these four programs, without the general theorem.
