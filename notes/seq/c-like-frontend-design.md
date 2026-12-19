# Experimental C-like front end to `circuit seq do`: design contract (unit 1)

Status: design for review (Issue sparkle-seq-c-frontend). Base: main 17a8001b (#138 merged).

The language here is an **experimental C-like language**. It looks like a small part of C, but it is
not C and not CompCert Clight: its arithmetic has no integer promotions (§2), and only the constructs
of §1 exist. A program that is also valid C can compute a different value in C (§2.4).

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
         | "while" "(" cond ")" block
block  ::= "{" stmt* "}"
expr   ::= literal | IDENT | "(" type ")" expr | "(" expr ")"
         | expr binop expr                         -- binop: + - * & | ^ << >>
         | "~" expr
cond   ::= expr relop expr                         -- relop: == != < <= > >=
         | cond "&&" cond | cond "||" cond | "!" cond | "(" cond ")"
```

Precedence and associativity of the operators that exist are C's. `//` and `/* */` comments are
skipped. Braces are required on `if`/`else`/`while` bodies, so there is no dangling `else`.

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
4. **Difference from C.** In C, `uint8_t` and `uint16_t` operands are first converted to `int`, so
   `(uint16_t)65535 * (uint16_t)65535` is computed in `int` (and overflows a 32-bit `int`, which is
   undefined), and `a - b < c` on `uint8_t` compares signed `int` values. Here both compute in 16 or 8
   bits. Programs agree with C when every intermediate value is truncated by an assignment or a cast
   before it is compared, or fits in N bits; the tests use such programs, and the tutorial states the
   difference.
5. Literals: decimal or hex. A literal takes the type the context requires (the other operand, the
   assigned variable, the cast, the return type) and must fit in it; otherwise it is refused. A
   literal with no typed context (`1 + 2` alone) is refused.
6. Casts `(uintM_t) e`: zero extension when M > N, truncation modulo 2^M when M < N.
7. Comparisons: both sides same type, unsigned. `&&`, `||`, `!` on conditions; evaluation has no side
   effects, so short-circuiting does not change the value.
8. Assignment `x = e`: `e` must have the type of `x` (no implicit conversion).

## 3. Names, scope, initialization

- Parameters are variables of their declared type; they can be assigned.
- A declaration `T x = e;` introduces `x` from that statement to the end of its block.
- A name is declared at most once in a function (parameters included): no shadowing, no
  redeclaration in a sibling block. This keeps one register per name.
- Use before declaration and use outside the declaring block are refused. Since every declaration has
  an initializer, every variable is initialized when read (definite initialization by construction).
- Re-entering a block runs its declarations again (re-initialization), as in C.

## 4. Reference interpreter (independent of the lowering)

`run (f : Func) (args : List Nat) (fuel : Nat) : Outcome`, written directly on the typed AST, with
`BitVec` values and an environment, no `Signal`:

```
inductive Outcome | done (value : Nat) (cycles : Nat) | outOfFuel
```

- `fuel` bounds the number of executed statements (each loop test counts). `outOfFuel` is never a
  result: a test whose interpreter run gives `outOfFuel` fails.
- `cycles` is computed from the cost table of §5.2, applied to the statements actually executed. It
  is written from the table, not from the generated state machine.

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
5. Back to Idle at `p+1`. `result` and `done` keep their values until the next Capture clears `done`.

Initial values: `result` all ones, `done` 0, variables 0 (not observable: every variable is assigned
before it is read).

Repeated calls: `start` is only looked at in Idle; a `start` during Capture/Body/Publish is ignored.
The earliest next start is cycle `p+1`; then `done` falls at `p+3` (the next Capture at `p+2`, visible
the cycle after).

### 5.2 Cycle cost (one assignment per cycle, no optimisation)

| statement | cycles |
|---|---|
| declaration or assignment | 1 (one `step` with one `<~`) |
| `if (c) A else B` | 1 for the test + cost of the branch taken (missing `else` = empty) |
| `while (c) S`, `k` iterations, body is one assignment | `k + 1` (test and assignment share a cycle; the final false test is 1) |
| `while (c) S`, `k` iterations, other body | `k · (1 + cost(S)) + 1` |
| empty block | 0 |

These are the `circuit seq do` rules of #138: a condition is evaluated in its own state and sees all
earlier writes, so one assignment per `step` gives C's sequential meaning (`x = x + 1; y = x;` reads
the new `x`).

With body cost `C`, start seen at cycle `s`: Capture at `s+1`, body `s+2 … s+1+C`, Publish at
`s+2+C`, `done = 1` and the result visible from cycle `s+3+C`. The tests check: `done = 0` at
`s+2+C`, and `done = 1` with the interpreter's value at `s+3+C` through a few cycles after.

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
- both branches of an `if`, an `if` without `else`;
- `while` with 0, 1 and many iterations; a multi-statement body;
- boundaries and wrap: 0, max, `max + 1` wrapping, a cast down and up;
- two runs back to back (second `start` at `p+1`), and a `start` pulse during Body that is ignored;
- refusals: each construct in the §1 list and each type error in §2–3 has a `#guard_msgs` case;
- an interpreter run that ends `outOfFuel` makes its case fail (checked by a control).

Programs: the four of Tests/CircuitSeqCTest.lean rewritten in the C-like source (GCD, multiply,
isqrt, Collatz) plus small ones for the cases above. `#synthesizeVerilog` on at least two.

## 7. Not in unit 1

No theorem relating the lowering to the interpreter; no automatic pipelining, no merging of
assignments into one cycle, no other optimisation; no arrays/memories, pointers, calls, early return;
no signed arithmetic or promotions. A general correctness theorem is the next unit.
