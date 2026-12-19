# C-style programs in `circuit seq do`, and what a Clight-subset front end would need

Status: work note (Issue sparkle-seq-clight). Examples: Tests/CircuitSeqCTest.lean (`lake exe circuit-seq-c-test`).

## 1. What is shown

Four C functions written statement by statement in `circuit seq do`: Euclid's GCD by subtraction,
shift-and-add multiplication, integer square root by counting, and the Collatz step count.
Each is checked against a Lean model of the C function on the value AND the cycle the value appears
(29 cases: 7 gcd, 7 mul, 9 isqrt, 6 Collatz; up to 255 loop iterations). `#synthesizeVerilog` emits a
Verilog module for each.

Contract: a fixed-width model. Every operation is computed modulo 2^N, the same as `BitVec N`. This is
not C's rule in general: in C, `uint8_t` and `uint16_t` operands are first converted to `int`, so an
intermediate such as `(r + 1) * (r + 1)` does not wrap at 16 bits, and a comparison sees the `int`
value. The four programs agree with C because each intermediate value either fits in N bits or is
truncated by an assignment or a cast before it is compared. The models compute on `Nat` and reduce
modulo 2^N where the program wraps, and return `none` when their fuel runs out; such a case fails the
test (it is not a finished run). Domains: gcd needs `a, b > 0` (exactly one of them 0 never ends;
`(0, 0)` ends at once with 0);
isqrt holds for every 16-bit `n` (the loop test is written so it is exact in 16 bits, see the source
comment; boundary cases 65024, 65025, 65535); mul is the product modulo 2^16 (cases 256*256 and
65535*65535 wrap); Collatz is the 16-bit wrapping program (case 21845 wraps `3n+1` to 0), which equals the
true Collatz count only while `3n+1 < 2^16`. These hold for the tested inputs, not proved for all inputs.

Latency: the `result` register starts at all ones, a value no case expects, so "all ones at `s+3+k`, the
result from `s+4+k`" checks the cycle also for results equal to 0.

The translation is mechanical:

| C | `circuit seq do` |
|---|---|
| local variable | `let v ← Signal.reg 0#w` |
| argument | input signal, copied into a register in the first `step` after `waitUntil start` |
| `x = e; y = f;` (independent) | one `step` with `x <~ e` and `y <~ f` (both read the old values) |
| `while (c) { body }` (one statement group) | `while c do step …`: one cycle per iteration |
| `if (c) A else B` inside the loop body | `if` inside the `step` |
| `return e` | `result <~ e` in the last `step`, `return result` |

Timing: start at cycle `s`, `k` iterations → result visible at `s + 4 + k` (for these programs: a load
`step`, a single-`step` loop body, a publish `step`).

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
- Width overflow is easy to miss. A first version of isqrt tested `(r+1)^2 < n+1`, which is wrong at
  `n = 65535` (`n+1` wraps to 0, so the loop test is false at once and 0 is published; the square root is
  255). Review found it by derivation, not by a run; the
  boundary cases now cover it.

## 3. A Clight-subset front end: what it would need

1. A C subset AST: integer locals with fixed widths, assignment, `if`, `while`, `return`; later
   arrays as `Signal.memory` ports.
2. Arithmetic: C's integer promotions (operands narrower than `int` are computed in `int`), the
   conversion back on assignment (truncation modulo 2^N for unsigned), comparisons after promotion, and
   what is refused (signed overflow is undefined in C; division by zero). The lowering must pick widths
   so that the circuit computes the promoted value, e.g. a 32-bit temporary for `(r+1)*(r+1)`.
3. Termination: the source program may not end. The model is fuel-bounded; a fuel-exhausted model run is
   "unknown", never a result. A theorem would be stated for runs that end within the fuel, plus the
   cycle count.
4. Scheduling: sequential C assignments → `step`s. The simple rule is one assignment per cycle;
   grouping independent assignments into one `step` (no read-after-write between them) is an
   optimisation with a clear correctness condition.
5. Semantics and proof: a Lean model of the subset (big-step, with fuel), and a theorem that the
   generated program's result register equals the model's result after the model's cycle count. The
   examples above check this by simulation per input; the theorem would make it hold for every input.
6. Memory: one read/write port per `step` per array, the same limits as `Signal.memory`.

Proposed first unit if wanted: the AST + one-assignment-per-cycle lowering + the simulation check
against the C model for these four programs, without the general theorem.
