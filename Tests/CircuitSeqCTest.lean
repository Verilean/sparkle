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

  The program waits for `start`, runs, publishes the result, and waits again.
  Every example is checked against a Lean model of the C function: the value
  AND the cycle at which it appears.  With `start` high at cycle 1 and `k`
  loop iterations, the operands load at cycle 2, the loop runs on cycles
  3..2+k, the exit test is cycle 3+k, the publish is cycle 4+k, and the result
  is visible from cycle 5+k (it is still 0 at cycle 4+k).
-/

import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitSeq

open Sparkle.Core.Domain
open Sparkle.Core.Signal

namespace Sparkle.Tests.CircuitSeqCTest

/-! ### 1. Euclid's GCD by subtraction

```c
uint8_t gcd(uint8_t a, uint8_t b) {   // a, b > 0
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
    let result ← Signal.reg 0#8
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

/-- The C function, with its iteration count. -/
def gcdC (a b : Nat) (fuel : Nat := 1000) : Nat × Nat :=
  match fuel with
  | 0 => (a, 0)
  | f + 1 =>
    if a == b then (a, 0)
    else
      let (r, k) := if b < a then gcdC (a - b) b f else gcdC a (b - a) f
      (r, k + 1)

/-! ### 2. Shift-and-add multiplication

```c
uint16_t mul(uint16_t x, uint16_t y) {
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
    let result ← Signal.reg 0#16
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

def mulC (x y : Nat) (fuel : Nat := 64) : Nat × Nat :=
  match fuel with
  | 0 => (0, 0)
  | f + 1 =>
    if y == 0 then (0, 0)
    else
      let (r, k) := mulC ((2 * x) % 65536) (y / 2) f
      (((if y % 2 == 1 then x else 0) + r) % 65536, k + 1)

/-! ### 3. Integer square root by counting

```c
uint8_t isqrt(uint16_t n) {
  uint16_t r = 0;
  while ((r + 1) * (r + 1) <= n) r = r + 1;
  return r;
}
``` -/

def isqrtSeq (start : Signal defaultDomain Bool) (n0 : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain (BitVec 16) :=
  circuit seq do
    let n ← Signal.reg 0#16
    let r ← Signal.reg 0#16
    let result ← Signal.reg 0#16
    waitUntil start
    step
      n <~ n0
      r <~ 0#16
    while Signal.ult (((r : Signal defaultDomain (BitVec 16)) + 1#16) * ((r : Signal defaultDomain (BitVec 16)) + 1#16)) ((n : Signal defaultDomain (BitVec 16)) + 1#16) do
      step
        r <~ r + 1#16
    step
      result <~ r
    return result

def isqrtC (n : Nat) (r : Nat := 0) (fuel : Nat := 300) : Nat × Nat :=
  match fuel with
  | 0 => (r, 0)
  | f + 1 =>
    if (r + 1) * (r + 1) ≤ n then
      let (q, k) := isqrtC n (r + 1) f
      (q, k + 1)
    else (r, 0)

/-! ### 4. Collatz step count

```c
uint8_t collatz(uint16_t n) {   // n > 0
  uint8_t c = 0;
  while (n > 1) {
    if (n & 1) n = 3 * n + 1; else n = n >> 1;
    c = c + 1;
  }
  return c;
}
``` -/

def collatzSeq (start : Signal defaultDomain Bool) (n0 : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain (BitVec 16) :=
  circuit seq do
    let n ← Signal.reg 0#16
    let c ← Signal.reg 0#16
    let result ← Signal.reg 0#16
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

def collatzC (n : Nat) (fuel : Nat := 1000) : Nat × Nat :=
  match fuel with
  | 0 => (0, 0)
  | f + 1 =>
    if n ≤ 1 then (0, 0)
    else
      let (c, k) := collatzC (if n % 2 == 1 then (3 * n + 1) % 65536 else n / 2) f
      (c + 1, k + 1)

section SynthesisChecks
#synthesizeVerilog gcdSeq
#synthesizeVerilog mulSeq
#synthesizeVerilog isqrtSeq
#synthesizeVerilog collatzSeq
end SynthesisChecks

/-! ### Simulation against the C models. -/

def startAt1 : Signal defaultDomain Bool := ⟨fun t => t == 1⟩

def konst {w : Nat} (v : Nat) : Signal defaultDomain (BitVec w) := ⟨fun _ => BitVec.ofNat w v⟩

/-- The result is 0 at cycle `4 + k` and `want` from cycle `5 + k` to `5 + k + 3`. -/
def checkRun (label : String) (out : Signal defaultDomain (BitVec w)) (want k : Nat) : IO Bool := do
  let before := (out.val (4 + k)).toNat
  let after := (List.range 4).map (fun d => (out.val (5 + k + d)).toNat)
  if before == 0 && after.all (· == want) then
    IO.println s!"  PASS {label} = {want} at cycle {5 + k} ({k} iterations)"
    return true
  IO.println s!"  FAIL {label}: want {want} at cycle {5 + k}; got {before} at {4 + k}, then {after}"
  return false

def main : IO Unit := do
  IO.println "--- circuit seq do: C-style programs ---"
  let mut ok := true
  for (a, b) in [(12, 18), (35, 14), (7, 7), (255, 1), (144, 96)] do
    let (g, k) := gcdC a b
    ok := (← checkRun s!"gcd {a} {b}" (gcdSeq startAt1 (konst a) (konst b)) g k) && ok
  for (x, y) in [(13, 11), (0, 9), (300, 0), (255, 255), (1234, 53)] do
    let (p, k) := mulC x y
    ok := (← checkRun s!"mul {x} {y}" (mulSeq startAt1 (konst x) (konst y)) p k) && ok
  for n in [0, 1, 15, 16, 200, 1000] do
    let (q, k) := isqrtC n
    ok := (← checkRun s!"isqrt {n}" (isqrtSeq startAt1 (konst n)) q k) && ok
  for n in [1, 6, 7, 27] do
    let (c, k) := collatzC n
    ok := (← checkRun s!"collatz {n}" (collatzSeq startAt1 (konst n)) c k) && ok
  unless ok do
    throw (IO.userError "circuit seq C-style tests failed")

end Sparkle.Tests.CircuitSeqCTest
