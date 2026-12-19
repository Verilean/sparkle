/-
  C-style programs as circuits with `circuit seq do`.

  Each example is a small C function (in the comment above it), written in
  `circuit seq do` statement by statement:
    * C locals            → `Signal.reg` registers;
    * C arguments         → input signals, copied into registers on `start`;
    * `x = e; y = f;`     → one `step` (all right-hand sides read the old values);
    * `while (c) { … }`   → `while c do step …` (one cycle per iteration);
    * `if (c) … else …`   → `if` inside a `step`;
    * `return e`          → a `result` register written in the last `step`.

  Inside a condition (`while`, `if`), a register is used through a type
  ascription `(r : Signal defaultDomain (BitVec w))`: the operators defined
  directly on registers are not accepted by synthesis there.

  Arithmetic contract: a fixed-width model, every operation modulo 2^N, the
  same as `BitVec N`.  This is not C's rule in general (C converts `uint8_t`
  and `uint16_t` operands to `int` first); the programs below agree with C
  because every intermediate value fits in N bits or is truncated by an
  assignment or a cast before it is compared.  The Lean models compute on
  `Nat` and reduce modulo 2^N wherever the program wraps.  Each
  model returns `none` when its fuel runs out; a test whose model runs out
  fails, so a fuel-exhausted run is never taken as a finished C program.

  The program waits for `start`, runs, publishes the result, and waits again.
  Every example is checked against its model on the value AND the cycle at
  which it appears.  With `start` high at cycle 1 and `k` loop iterations, the
  operands load at cycle 2, the loop runs on cycles 3..2+k, the exit test is
  cycle 3+k, the publish is cycle 4+k, and the result is visible from cycle
  5+k.  The `result` register starts at all ones (a value no test expects), so
  the check "all ones at 4+k, the result from 5+k" fixes the latency also when
  the result is 0.
-/

import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitSeq

open Sparkle.Core.Domain
open Sparkle.Core.Signal

namespace Sparkle.Tests.CircuitSeqCTest

/-! ### 1. Euclid's GCD by subtraction

```c
uint8_t gcd(uint8_t a, uint8_t b) {   // domain: a, b > 0 (exactly one 0 never ends; (0,0) gives 0)
  while (a < b || b < a) {
    if (b < a) a = a - b; else b = b - a;
  }
  return a;
}
``` -/

def gcdSeq (start : Signal defaultDomain Bool) (a0 b0 : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  circuit seq do
    let a ← Signal.reg 0#8
    let b ← Signal.reg 0#8
    let result ← Signal.reg 255#8
    waitUntil start
    step
      a <~ a0
      b <~ b0
    while Signal.ult (a : Signal defaultDomain (BitVec 8)) b ||| Signal.ult (b : Signal defaultDomain (BitVec 8)) a do
      step
        if Signal.ult (b : Signal defaultDomain (BitVec 8)) a then
          a <~ a - b
        else
          b <~ b - a
    step
      result <~ a
    return result

/-- The C function: its result and iteration count, `none` if the fuel runs out. -/
def gcdC (a b : Nat) (fuel : Nat := 1000) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if a == b then some (a, 0)
    else
      (if b < a then gcdC (a - b) b f else gcdC a (b - a) f).map fun (r, k) => (r, k + 1)

/-! ### 2. Shift-and-add multiplication

```c
uint16_t mul(uint16_t x, uint16_t y) {   // the product modulo 2^16
  uint16_t r = 0;
  while (0 < y) {
    if (y & 1) r = r + x;
    x = x << 1;
    y = y >> 1;
  }
  return r;
}
``` -/

def mulSeq (start : Signal defaultDomain Bool) (x0 y0 : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain (BitVec 16) :=
  circuit seq do
    let x ← Signal.reg 0#16
    let y ← Signal.reg 0#16
    let r ← Signal.reg 0#16
    let result ← Signal.reg 65535#16
    waitUntil start
    step
      x <~ x0
      y <~ y0
      r <~ 0#16
    while Signal.ult (Signal.pure 0#16) (y : Signal defaultDomain (BitVec 16)) do
      step
        if ((y : Signal defaultDomain (BitVec 16)) &&& 1#16) === 1#16 then
          r <~ r + x
        else
          r <~ r
        x <~ (x : Signal defaultDomain (BitVec 16)) <<< 1#16
        y <~ (y : Signal defaultDomain (BitVec 16)) >>> 1#16
    step
      result <~ r
    return result

def mulC (x y : Nat) (fuel : Nat := 64) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if y == 0 then some (0, 0)
    else
      (mulC ((2 * x) % 65536) (y / 2) f).map fun (r, k) =>
        (((if y % 2 == 1 then x else 0) + r) % 65536, k + 1)

/-! ### 3. Integer square root by counting

```c
uint16_t isqrt(uint16_t n) {           // every n; the result is at most 255
  uint16_t r = 0;
  while ((uint16_t)((r + 1) * (r + 1) - 1) < n) r = r + 1;
  return r;
}
```

The test is `(r + 1)^2 <= n` written so that it is exact in 16 bits: for
`r <= 254`, `(r + 1)^2 - 1 <= 65024` does not wrap, and `(r + 1)^2 - 1 < n` is
`(r + 1)^2 <= n`.  At `r = 255`, `(r + 1)^2 = 65536` wraps to 0, and `0 - 1`
wraps to 65535, so the test is false for every `n` and the loop stops; 255 is
the square root of every `n >= 65025`.  So `r` never passes 255.  (In C the
product is computed in `int`, 65535, and the cast also gives 65535.)  (Testing
`(r + 1)^2 < n + 1` instead is wrong at `n = 65535`, where `n + 1` wraps to 0.) -/

def isqrtSeq (start : Signal defaultDomain Bool) (n0 : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain (BitVec 16) :=
  circuit seq do
    let n ← Signal.reg 0#16
    let r ← Signal.reg 0#16
    let result ← Signal.reg 65535#16
    waitUntil start
    step
      n <~ n0
      r <~ 0#16
    while Signal.ult (((r : Signal defaultDomain (BitVec 16)) + 1#16) * ((r : Signal defaultDomain (BitVec 16)) + 1#16) - 1#16) (n : Signal defaultDomain (BitVec 16)) do
      step
        r <~ r + 1#16
    step
      result <~ r
    return result

/-- The mathematical integer square root (no wrapping), by counting. -/
def isqrtC (n : Nat) (r : Nat := 0) (fuel : Nat := 300) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if (r + 1) * (r + 1) ≤ n then
      (isqrtC n (r + 1) f).map fun (q, k) => (q, k + 1)
    else some (r, 0)

/-! ### 4. Collatz step count

```c
uint16_t collatz(uint16_t n) {
  uint16_t c = 0;
  while (n > 1) {
    if (n & 1) n = (uint16_t)(3 * n + 1); else n = n >> 1;
    c = c + 1;
  }
  return c;
}
```

All arithmetic is 16-bit with wraparound: `3 * n + 1` is taken modulo 2^16
(so `n = 21845` gives `65536 = 0` and the loop ends), and so is the counter.
The true Collatz count is obtained only while `3 * n + 1` never reaches 2^16.
Not every 16-bit `n` is known here to end; the model's fuel bounds the run. -/

def collatzSeq (start : Signal defaultDomain Bool) (n0 : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain (BitVec 16) :=
  circuit seq do
    let n ← Signal.reg 0#16
    let c ← Signal.reg 0#16
    let result ← Signal.reg 65535#16
    waitUntil start
    step
      n <~ n0
      c <~ 0#16
    while Signal.ult (Signal.pure 1#16) (n : Signal defaultDomain (BitVec 16)) do
      step
        if ((n : Signal defaultDomain (BitVec 16)) &&& 1#16) === 1#16 then
          n <~ n * 3#16 + 1#16
        else
          n <~ (n : Signal defaultDomain (BitVec 16)) >>> 1#16
        c <~ c + 1#16
    step
      result <~ c
    return result

def collatzC (n : Nat) (fuel : Nat := 1000) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if n ≤ 1 then some (0, 0)
    else
      (collatzC (if n % 2 == 1 then (3 * n + 1) % 65536 else n / 2) f).map fun (c, k) =>
        ((c + 1) % 65536, k + 1)

section SynthesisChecks
#synthesizeVerilog gcdSeq
#synthesizeVerilog mulSeq
#synthesizeVerilog isqrtSeq
#synthesizeVerilog collatzSeq
end SynthesisChecks

/-! ### Simulation against the C models. -/

def startAt1 : Signal defaultDomain Bool := ⟨fun t => t == 1⟩

def konst {w : Nat} (v : Nat) : Signal defaultDomain (BitVec w) := ⟨fun _ => BitVec.ofNat w v⟩

/-- The model finished (`some (want, k)`); `want` is not the all-ones start value of `result`;
the result is all ones at cycle `4 + k` and `want` from cycle `5 + k` to `5 + k + 3`. -/
def checkRun (label : String) (out : Signal defaultDomain (BitVec w)) (model : Option (Nat × Nat)) :
    IO Bool := do
  let some (want, k) := model
    | IO.println s!"  FAIL {label}: the model ran out of fuel"; return false
  let ones := 2 ^ w - 1
  if want == ones then
    IO.println s!"  FAIL {label}: expected value {want} equals the start value; pick another case"
    return false
  let before := (out.val (4 + k)).toNat
  let after := (List.range 4).map (fun d => (out.val (5 + k + d)).toNat)
  if before == ones && after.all (· == want) then
    IO.println s!"  PASS {label} = {want} at cycle {5 + k} ({k} iterations)"
    return true
  IO.println s!"  FAIL {label}: want {want} at cycle {5 + k}; got {before} at {4 + k}, then {after}"
  return false

def main : IO Unit := do
  IO.println "--- circuit seq do: C-style programs ---"
  let mut ok := true
  for (a, b) in [(12, 18), (35, 14), (7, 7), (255, 1), (1, 255), (144, 96), (254, 127)] do
    ok := (← checkRun s!"gcd {a} {b}" (gcdSeq startAt1 (konst a) (konst b)) (gcdC a b)) && ok
  -- 256 * 256 and 65535 * 65535 wrap modulo 2^16 (to 0 and 1).
  for (x, y) in [(13, 11), (0, 9), (300, 0), (255, 255), (1234, 53), (256, 256), (65535, 65535)] do
    ok := (← checkRun s!"mul {x} {y}" (mulSeq startAt1 (konst x) (konst y)) (mulC x y)) && ok
  -- 65024 = 255^2 - 1, 65025 = 255^2, 65535 = the largest input.
  for n in [0, 1, 15, 16, 200, 1000, 65024, 65025, 65535] do
    ok := (← checkRun s!"isqrt {n}" (isqrtSeq startAt1 (konst n)) (isqrtC n)) && ok
  -- 21845: 3 * 21845 + 1 = 65536 wraps to 0 and the loop ends after one step.
  for n in [0, 1, 6, 7, 27, 21845] do
    ok := (← checkRun s!"collatz {n}" (collatzSeq startAt1 (konst n)) (collatzC n)) && ok
  unless ok do
    throw (IO.userError "circuit seq C-style tests failed")

end Sparkle.Tests.CircuitSeqCTest
