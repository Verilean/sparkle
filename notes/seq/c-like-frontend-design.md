# Experimental C-like front end to `circuit seq do`: design contract (unit 1)

Status: design frozen at b45bee72 (Issue sparkle-seq-c-frontend); revision 2 plus the non-blocking
clarifications of the freeze review.
Base: main 17a8001b (#138 merged).

The language here is an **experimental C-like language**. It looks like a small part of C, but it is
not C and not CompCert Clight: its arithmetic has no integer promotions (§2), and only the constructs
of §1 exist. A program that is also valid C can compute a different value in C (§2.4). No C
compatibility is claimed.

Unit 1 delivers: a parser for source text, a typed AST, a checker, an independent reference
interpreter, a lowering to `circuit seq do`, tests, Verilog for small examples and a tutorial section.
Unit 1 proves no correctness theorem about the lowering. The tests compare the circuit with the
interpreter by simulation on chosen inputs; that is all that is claimed.

## 1. Syntax

One function per source:

```
func   ::= type IDENT "(" [param ("," param)*] ")" "{" stmt* "return" expr ";" "}"
param  ::= type IDENT
type   ::= "uint8_t" | "uint16_t" | "uint32_t" | "uint64_t"
stmt   ::= type IDENT "=" expr ";"                 -- declaration, initializer required
         | IDENT "=" expr ";"                      -- assignment
         | "if" "(" cond ")" block ["else" block]
         | "while" "(" cond ")" block1
block1 ::= "{" stmt+ "}"                           -- a while body has at least one statement
block  ::= "{" stmt* "}"
expr   ::= literal | IDENT | "(" type ")" expr | "(" expr ")"
         | expr binop expr                         -- binop: + - * & | ^ << >>
         | "~" expr
cond   ::= expr relop expr                         -- relop: == != < <= > >=
         | cond "&&" cond | cond "||" cond | "!" cond | "(" cond ")"
```

Precedence and associativity of the operators that exist are C's. `//` and `/* */` comments are
skipped. Braces are required on `if`/`else`/`while` bodies, so there is no dangling `else`. An empty `while`
body (`while (c) { }`) is refused: `circuit seq do` has no empty loop body, and unit 1 adds no lowering
for one. Empty `if` branches are allowed (cost 0, §5.2).

Refused with an error naming the construct (unit 1): pointers, arrays, `struct`, function calls,
`for`, `do`, `switch`, `break`, `continue`, `goto`, `return` anywhere except as the last statement of
the function, signed types and plain `int`/`char`/`unsigned`, `/` and `%`, `++`/`--`, compound
assignment (`+=` …), `?:`, `,`, assignment inside an expression, a condition used as a value and a value
used as a condition (`while (x)`), `uint1_t`-style or other widths.

## 2. Types and arithmetic

1. Every value has a type `uintN_t`, N ∈ {8, 16, 32, 64}, and is a `BitVec N`.
2. **No promotions.** Both operands of `+ - * & | ^` have the same type T, and the result has type T,
   computed modulo 2^N (`BitVec` operations). Operands of different types are refused; a cast is
   required.
3. Shifts `e << k`, `e >> k`: `k` must be an integer literal with `0 ≤ k < N`; the result has the
   type of `e` (logical shift, modulo 2^N). Other shift amounts are refused.
4. **Difference from C.** On a C platform with 32-bit `int`, `uint8_t` and `uint16_t` operands are
   first converted to `int`. So `(uint16_t)65535 * (uint16_t)65535` is computed in `int` and overflows
   it (undefined in C; a later cast does not repair that), `a - b < c` on `uint8_t` compares signed
   `int` values, and `uint8_t x = 255; uint8_t y = (x + 1) >> 1;` gives `y = 128` in C but 0 here
   (`x + 1` wraps to 0 in 8 bits). No general condition for agreement with C is claimed. Where a test
   or note says a program gives the C value, that is argued for that program alone, with the platform
   stated.
5. Literals: decimal or hex, no suffix. Typing is deterministic, bottom up; a typed expression is never
   re-typed by its context.
   - The operand of a binary operator next to a typed (non-literal) operand gets that operand's type.
   - A literal that is the whole right-hand side of a declaration or assignment, or the whole `return`
     expression, gets the target's type.
   - Anything else is refused: two literal operands (`255 + 1`), a literal as the operand of a cast or
     of `~`, a comparison of two literals.
   - The literal must be < 2^N of the type it gets; otherwise it is refused.
   Examples, with `uint8_t x`: `uint16_t f(…) { return x + 1; }` is refused (`x + 1` is `uint8_t`, the
   return type is `uint16_t`); `return (uint16_t)(x + 1);` is accepted and gives 0 for `x = 255` (the
   sum wraps in 8 bits, then the cast extends it); `(uint16_t)(255 + 1)` is refused (two literals).
6. Casts `(uintM_t) e`: zero extension when M > N, truncation modulo 2^M when M < N.
7. Comparisons: both sides same type, unsigned. `&&`, `||`, `!` on conditions; evaluation has no side
   effects, so short-circuiting does not change the value.
8. Assignment `x = e`: `e` must have the type of `x` (no implicit conversion).

## 3. Names, scope, initialization

- Parameters are variables of their declared type; they can be assigned.
- A declaration `T x = e;` type-checks `e` in the environment *before* `x` is added, then introduces
  `x` from the next statement to the end of its block. So `uint8_t x = x;` and `uint8_t x = x + 1;`
  are refused (unknown `x`).
- A name is declared at most once in a function (parameters included): no shadowing, no
  redeclaration in a sibling block. This keeps one register per name.
- Use before declaration and use outside the declaring block are refused. Since every declaration has
  an initializer that cannot read the variable it declares, and a name is visible only after its
  declaration, every variable read has been written in the same run (definite initialization).
  Controls: self-initialization, use in a sibling block, use after the declaring block, and a block
  re-entered by a loop.
- Re-entering a block runs its declarations again (re-initialization), as in C.

## 4. Reference interpreter (independent of the lowering)

`run (f : Func) (args : List Nat) (fuel : Nat) : Outcome`, written directly on the typed AST, with
`BitVec` values and an environment, no `Signal`:

```
inductive Outcome | done (value : Nat) (cycles : Nat) | outOfFuel | badArgs (msg : String)
```

- Arguments: `args` must have exactly one entry per parameter, and entry `i` must be < 2^Nᵢ;
  otherwise the result is `badArgs` (no truncation, no defaults). Arguments are checked before any
  event, so `badArgs` takes precedence over `outOfFuel` (also with fuel 0).
- Fuel: one unit per *event*: a declaration or assignment, an `if` test, each evaluation of a `while`
  test (including the final false one), and the final `return`. When an event is due and the fuel is
  0, the result is `outOfFuel`. So fuel 0 gives `outOfFuel` for every function (the `return` is an
  event). `outOfFuel` is never a result: a test whose interpreter run gives `outOfFuel` fails.
- `cycles` is the body cost `C` of §5.2: the cycles of the statements before `return`, summed over what
  was actually executed. It excludes Idle, Capture and Publish. It is computed by the interpreter from
  the table, not from the generated state machine.

## 5. Circuit contract

### 5.1 Interface and protocol

The command `c_like_def NAME r#"…source…"#` defines

```
NAME : Signal dom Bool → (one Signal dom (BitVec Nᵢ) per parameter) → Signal dom (BitVec (1 + N))
```

whose output packs `done ++ result` (bit N is `done`; bits N-1..0 are `result`), and the projections
`NAME.result`, `NAME.done` for simulation. It also defines the typed AST `NAME.ast`, so a test runs
the interpreter on the same program.

Program (a `circuit seq do` restarting after its last statement):

1. **Idle**: `waitUntil start`. In the cycle `s` where the program is in this state and `start` is
   high, it leaves the state.
2. **Capture** (cycle `s+1`): one `step` copies every parameter input into its register (the input
   values *at cycle `s+1`*) and clears `done`. Inputs must therefore be valid at cycle `s+1`; holding
   them from `s` to `s+1` is the simple rule for callers.
3. **Body** (cycles `s+2` …): the statements, by §5.2.
4. **Publish** (one cycle `p`): `result <~ e` and `done <~ 1`.
5. Back to Idle at `p+1`. `result` keeps its value until the next Publish; `done` keeps its value
   until the next Capture clears it.

Register writes are visible the cycle after they are made. Per invocation with start seen at `s` and
body cost `C`: `done` reads 1 at `s+1` if a previous invocation completed (0 before the first one), 0
from `s+2` to `s+2+C`, and 1 from `s+3+C` until the next Capture; `result` reads the previous result
(all ones before the first) up to `s+2+C` and the new one from `s+3+C`.

Initial values: `result` all ones, `done` 0, variables 0 (not observable: every variable is assigned
before it is read).

`start` is level-sensitive and only looked at in Idle; a `start` during Capture/Body/Publish is
ignored. If `start` is held high, the program starts again as soon as it is back in Idle: Idle at
`p+1`, Capture at `p+2`, `done` reads 0 from `p+3`. So on an immediate restart `done` is high for two
cycles (`p+1`, `p+2`); the tests check exactly that window. Inputs are read only at Capture (`s+1`); changes
at `s` or after `s+1` have no effect on that invocation.

### 5.2 Cycle cost (one assignment per cycle, no optimisation)

| statement | cycles |
|---|---|
| declaration or assignment | 1 (one `step` with one `<~`) |
| `if (c) A else B` | 1 for the test + cost of the branch taken (missing `else` = empty) |
| `while (c) S`, `k` iterations, body is one declaration or assignment | `k + 1` (test and statement share a cycle; the final false test is 1) |
| `while (c) S`, `k` iterations, other body | `(k + 1) + C₁ + … + Cₖ`, `Cᵢ` the cost of iteration `i` (it can differ between iterations) |
| empty `if` branch | 0 |

These are the `circuit seq do` rules of #138: a condition is evaluated in its own state and sees all
earlier writes, so one assignment per `step` gives C's sequential meaning (`x = x + 1; y = x;` reads
the new `x`).

With body cost `C`, start seen at cycle `s`: Capture at `s+1`, body `s+2 … s+1+C`, Publish at
`s+2+C`, `done = 1` and the result visible from cycle `s+3+C`. A function whose body is empty has
`C = 0`. The tests check, per invocation: `done = 0` from `s+2` to `s+2+C`, the previous `result`
up to `s+2+C`, and `done = 1` with the interpreter's value from `s+3+C` for a few cycles.

### 5.3 Lowering

Each statement maps to `circuit seq do` items one to one: declaration/assignment → `step x <~ e`;
`if` → sequence `if`; `while` → `while c do …`; `return e` → the Publish step. Registers: one per
name, width N. Expressions map to `Signal` operations with registers ascribed as
`Signal dom (BitVec N)` in conditions (the #138 front-end limits, notes/seq/c-programs.md §2):
`<` uses `Signal.ult`; `<=`, `>`, `>=` are rewritten to `ult` with swapped operands and `!`; `==`/`!=`
use a form that synthesizes. Unit 1 generates the syntax and lets `circuit seq do` elaborate it; there
is no new elaborator path.

## 6. Tests (unit 1)

Each case runs the circuit and the interpreter and compares the result value, the cycle at which `done`
rises, and that `done` was 0 before it. Cases:

- dependent assignments in sequence (`x = x + 1; y = x;`);
- both branches of an `if`, an `if` without `else`, nested branches with different costs;
- `while` with 0, 1 and many iterations; a multi-statement body whose cost differs per iteration; a
  loop inside a loop;
- a function with an empty body (`C = 0`);
- boundaries and wrap: 0, max, `max + 1` wrapping, a cast down and up, the literal-typing examples of §2;
- literal position: a literal on the left or the right of an operator, in parentheses, and two literals
  under a parenthesised operator (`(1 + 2) * x`, refused);
- invocations: two back to back with `start` held high, two returning the same result (checked by the
  `done` low interval, not by a change of `result`), a `start` pulse during Body that is ignored, an
  input change between `s` and `s+1` (the `s+1` value is used) and after `s+1` (ignored);
- refusals, each with a `#guard_msgs` case: each construct of the §1 list, empty `while` bodies (with
  a true and a false condition), the type errors of §2, self-initialization, sibling-scope and
  out-of-scope use;
- interpreter controls: wrong arity and out-of-range arguments give `badArgs`; fuel 0 and a
  non-terminating loop give `outOfFuel`, and a case whose interpreter run is not `done` fails.

Programs: the four of Tests/CircuitSeqCTest.lean rewritten in the C-like source (GCD, multiply,
isqrt, Collatz) plus small ones for the cases above. `#synthesizeVerilog` on at least two.

## 7. Not in unit 1

No theorem relating the lowering to the interpreter; no automatic pipelining, no merging of
assignments into one cycle, no other optimisation; no arrays/memories, pointers, calls, early return;
no signed arithmetic or promotions. A general correctness theorem is the next unit.
