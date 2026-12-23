# Chapter 3b — From C-like Source to a Circuit (experimental)

> **Status: experimental.**  `c_like_def` reads a small **C-like**
> language.  It looks like C, but it is not C and not CompCert Clight:
> there are no integer promotions, and only fixed-width unsigned
> variables, assignment, `if`, `while` and a final `return` exist.  A
> program that is also valid C can give a different value in C (§3b.3).
> No theorem relates the generated circuit to the source yet; the tests
> compare them by simulation on chosen inputs.  The syntax may change.
> Design: `notes/seq/c-like-frontend-design.md`.

Chapter 3 introduced `circuit seq do`, where each `step` is one clock
cycle.  `c_like_def` writes that program for you from a C-like function:
every declaration or assignment becomes one `step`, `if` and `while`
become the sequence `if` and `while`, and `return` publishes the result.

## 3b.1 A first function

```lean
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.CLike.Lower

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.CLike

namespace Ch03b

c_like_def gcd "
uint8_t gcd(uint8_t a, uint8_t b) {
  while (a != b) {
    if (b < a) { a = a - b; } else { b = b - a; }
  }
  return a;
}"

#check gcd
```

`gcd` is now an ordinary Sparkle circuit:

```text
gcd : Signal defaultDomain Bool → Signal defaultDomain (BitVec 8) →
      Signal defaultDomain (BitVec 8) → Signal defaultDomain (BitVec (1 + 8))
```

The first input is `start`; the output packs `done` (the top bit) and the
result.  `gcd.result` and `gcd.done` are the two parts, and `gcd.ast` is the
checked program.

## 3b.2 The reference interpreter

`run` executes the checked program directly, without any circuit.  It
returns the value and the number of cycles the body takes (`C`), or
`outOfFuel` when it did not finish within the given number of steps:

```lean
#eval run gcd.ast [12, 18] 1000     -- done 6 7
#eval run gcd.ast [7, 7] 1000       -- done 7 1: the loop test runs once
#eval run gcd.ast [1, 0] 1000       -- outOfFuel: this input never ends
#eval run gcd.ast [256, 1] 1000     -- badArgs: 256 does not fit in uint8_t
```

`outOfFuel` is not a result.  The tests count it as a failure.

## 3b.3 Types and arithmetic

- Types are `uint8_t`, `uint16_t`, `uint32_t` and `uint64_t`.  Every
  operation is computed modulo 2^N in the type of its operands.
- Both operands of an operator must have the same type; there are no
  implicit conversions.  Write a cast, `(uint16_t)x`, to change a type.
- A literal takes the type of the operand next to it, or of the variable
  it is assigned to.  `255 + 1` alone has no type and is refused.
- **Difference from C.**  On a C platform with 32-bit `int`, `uint8_t`
  operands are first converted to `int`.  With `uint8_t x = 255`,
  `(x + 1) >> 1` is 128 in C but 0 here, because `x + 1` wraps to 0 in
  8 bits:

```lean
c_like_def halfUp "
uint8_t halfUp(uint8_t x) {
  uint8_t y = (x + 1) >> 1;
  return y;
}"

#eval run halfUp.ast [255] 100     -- done 0 1 (C would give 128)
```

Refused, with a message naming the construct: pointers, arrays, function
calls, `for`, `break`, `return` before the end, signed types, `/` and `%`,
`++` and `+=`, `?:`, a `while` with an empty body, a declaration without
an initializer, and a declaration that reads itself (`uint8_t y = y;`):

```lean
#eval compile "uint8_t f(uint8_t x) { x++; return x; }"
#eval compile "uint16_t f(uint8_t x) { return x + 1; }"
```

## 3b.4 The cycle contract

The circuit waits in Idle until `start` is high at some cycle `s`.  At
`s+1` it copies the inputs into registers (Capture).  It runs the body from
`s+2`, publishes at `s+2+C`, and from `s+3+C` `done` is 1 and the result is
on the output.  Then it is back in Idle; `start` is ignored while it runs.

| statement | cycles |
|---|---|
| declaration or assignment | 1 |
| `if` | 1 for the test + the branch taken |
| `while`, body of one assignment, `k` iterations | `k + 1` |
| `while`, other body, `k` iterations | `(k + 1)` + the cost of each iteration |

For `gcd 12 18` the loop runs twice, and each iteration is an `if` test and
one assignment: `C = 3 + 2·2 = 7`.  So with `start` at cycle 1 the result 6
appears at cycle 11.  `lake exe clike-test` checks this, cycle by cycle, for
every example against `run`.

There is no automatic pipelining and no merging of assignments into one
cycle: one assignment is one cycle.

## 3b.5 Verilog

```lean
#synthesizeVerilog gcd

end Ch03b
```

The module has the inputs `start`, `in_a` and `in_b`, and the 9-bit output
`{done, result}`.  It is the `circuit seq do` state machine of Chapter 3,
with one state per statement.
