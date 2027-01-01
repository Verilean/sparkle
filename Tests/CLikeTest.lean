/-
  Experimental C-like front end (`c_like_def`): circuits against the reference
  interpreter.  Design: notes/seq/c-like-frontend-design.md.

  Every circuit case compares, per invocation, the value, the cycle at which
  `done` rises and the interval in which `done` is low, with the interpreter's
  `Outcome.done value C`.  An interpreter run that is not `done` (out of fuel,
  bad arguments) makes its case fail.  This is a check on the listed inputs,
  not a proof.
-/
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.CLike.Lower

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.CLike

namespace Sparkle.Tests.CLikeTest

/-! ### Programs -/

c_like_def gcd "
uint8_t gcd(uint8_t a, uint8_t b) {
  while (a != b) {
    if (b < a) { a = a - b; } else { b = b - a; }
  }
  return a;
}"

c_like_def mul "
uint16_t mul(uint16_t x, uint16_t y) {
  uint16_t r = 0;
  while (y != 0) {
    if ((y & 1) == 1) { r = r + x; }
    x = x << 1;
    y = y >> 1;
  }
  return r;
}"

-- one statement in the loop body: the test and the statement share a cycle
c_like_def isqrt "
uint16_t isqrt(uint16_t n) {
  uint16_t r = 0;
  while ((r + 1) * (r + 1) - 1 < n) { r = r + 1; }
  return r;
}"

c_like_def collatz "
uint16_t collatz(uint16_t n) {
  uint16_t c = 0;
  while (n > 1) {
    if ((n & 1) == 1) { n = n * 3 + 1; } else { n = n >> 1; }
    c = c + 1;
  }
  return c;
}"

-- dependent assignments: each reads the value written by the one before
c_like_def dep "
uint8_t dep(uint8_t x) {
  x = x + 1;
  uint8_t y = x;
  y = y * 2;
  x = y + x;
  return x;
}"

-- nested branches of different costs; an `if` without `else`
c_like_def branch "
uint8_t branch(uint8_t x, uint8_t sel) {
  uint8_t r = 0;
  if (sel < 2) {
    if (sel == 0) { r = x; } else { r = x + 1; r = r + 1; }
  } else {
    r = 200;
  }
  if (x >= 100) { r = r ^ 0xff; }
  return r;
}"

-- an empty body: C = 0
c_like_def idf "
uint8_t idf(uint8_t x) {
  return x;
}"

-- a loop in a loop, a declaration in a re-entered block
c_like_def tri "
uint16_t tri(uint8_t n) {
  uint16_t s = 0;
  uint8_t i = 0;
  while (i < n) {
    uint8_t j = 0;
    while (j < i) { s = s + 1; j = j + 1; }
    i = i + 1;
  }
  return s;
}"

-- fixed-width arithmetic: `x + 1` wraps in 8 bits before the shift
c_like_def halfUp "
uint8_t halfUp(uint8_t x) {
  uint8_t y = (x + 1) >> 1;
  return y;
}"

-- casts: up after an 8-bit wrap, and down by truncation
c_like_def widen "
uint16_t widen(uint8_t x) {
  return (uint16_t)(x + 1);
}"

c_like_def narrow "
uint8_t narrow(uint16_t x) {
  return (uint8_t)x;
}"

c_like_def wide "
uint64_t wide(uint32_t a, uint64_t b) {
  uint64_t p = (uint64_t)a * (uint64_t)a;
  p = ~p + b;
  return p;
}"

/-! ### Verilog -/

section SynthesisChecks
#synthesizeVerilog gcd
#synthesizeVerilog tri
#synthesizeVerilog branch
end SynthesisChecks

/-! ### Refusals (checker messages) -/

/-- `src` is refused, and the message contains `frag`. -/
def refuses (src frag : String) : Bool :=
  match compile src with
  | .error m => (m.splitOn frag).length > 1
  | .ok _ => false

#guard refuses "uint16_t f(uint8_t x) { return x + 1; }" "the return value has type uint16_t but"
#guard (compile "uint16_t f(uint8_t x) { return (uint16_t)(x + 1); }").toOption.isSome
#guard refuses "uint16_t f(uint8_t x) { return (uint16_t)(255 + 1); }" "both operands are literals"
#guard refuses "uint8_t f(uint8_t x) { uint8_t y = y; return y; }" "`y` is not declared"
#guard refuses "uint8_t f(uint8_t x) { uint8_t y = y + 1; return y; }" "`y` is not declared"
#guard refuses "uint8_t f(uint8_t x) { if (x < 1) { uint8_t t = 1; } x = t; return x; }"
  "outside the block"
#guard refuses "uint8_t f(uint8_t x) { if (x < 1) { uint8_t t = 1; } else { t = 2; } return x; }"
  "outside the block"
#guard refuses "uint8_t f(uint8_t x) { uint8_t x = 1; return x; }" "declared twice"
#guard refuses "uint8_t f(uint8_t x) { while (x < 3) { } return x; }" "empty body"
#guard refuses "uint8_t f(uint8_t x) { while (x == x) { } return x; }" "empty body"
#guard refuses "uint8_t f(uint8_t x) { while (x != x) { } return x; }" "empty body"
#guard refuses "uint8_t f(uint8_t x) { int y = 1; return x; }" "`int` is not supported"
#guard refuses "uint8_t f(uint8_t x) { x++; return x; }" "`++`"
#guard refuses "uint8_t f(uint8_t x) { x += 1; return x; }" "compound assignment"
#guard refuses "uint8_t f(uint8_t x) { return x / 2; }" "division"
#guard refuses "uint8_t f(uint8_t x) { return x % 2; }" "remainder"
#guard refuses "uint8_t f(uint8_t x) { uint8_t a[4] = 0; return x; }" "arrays"
#guard refuses "uint8_t f(uint8_t *p) { return 0; }" "pointers"
#guard refuses "uint8_t f(uint8_t x) { return g(x); }" "function calls"
#guard refuses "uint8_t f(uint8_t x) { for (x = 0; x < 3; x = x + 1) { } return x; }" "`for`"
#guard refuses "uint8_t f(uint8_t x) { if (x < 1) { return 1; } return x; }" "last statement"
#guard refuses "uint8_t f(uint8_t x) { x = 1; }" "must end with `return"
#guard refuses "uint8_t f(uint8_t x) { if (x) { x = 1; } return x; }" "a value is used as a condition"
#guard refuses "uint8_t f(uint8_t x) { x = x < 1; return x; }" "used as a value"
#guard refuses "uint8_t f(uint8_t x, uint16_t y) { x = x + y; return x; }" "add a cast"
#guard refuses "uint8_t f(uint8_t x) { x = x + 256; return x; }" "does not fit in uint8_t"
#guard refuses "uint8_t f(uint8_t x) { x = x << 8; return x; }" "not below the width"
#guard refuses "uint8_t f(uint8_t x) { x = x << x; return x; }" "must be a literal"
#guard refuses "uint8_t f(uint8_t x) { x = -x; return x; }" "unary `-`"
#guard refuses "uint8_t f(uint8_t x) { x = ~1; return x; }" "`~` of a literal"
#guard refuses "uint8_t f(uint8_t x) { x = (uint8_t)1; return x; }" "a cast of a literal"
#guard refuses "uint8_t f(uint8_t x) { if (1 < 2) { x = 1; } return x; }" "compares two literals"
#guard refuses "uint8_t f(uint8_t x) { uint8_t y; return x; }" "without an initializer"
#guard refuses "uint7_t f(uint8_t x) { return x; }" "`uint7_t` is not supported"
#guard refuses "uint8_t f(uint8_t x) { if (x < 1) x = 1; return x; }" "must be a block"
#guard refuses "uint8_t f(uint8_t x) { return x; } uint8_t g(uint8_t y) { return y; }"
  "only one function"
-- literal on either side of an operator, and in parentheses, takes the other operand's type
#guard (compile "uint8_t f(uint8_t x) { x = 1 + x; x = x + (1); x = (2) * (x); return x; }").toOption.isSome
#guard refuses "uint8_t f(uint8_t x) { x = (1 + 2) * x; return x; }" "both operands are literals"

/-- error: c_like_def: `y` is not declared (a declaration's initializer cannot read the variable it declares) -/
#guard_msgs in
c_like_def selfInit "uint8_t selfInit(uint8_t x) { uint8_t y = y; return y; }"

/-! ### Interpreter controls -/

-- two iterations of a two-cycle body: (2 + 1) tests + 2 * 2 = 7
#guard run gcd.ast [12, 18] 1000 == .done 6 7
#guard run gcd.ast [12] 1000 == .badArgs "gcd takes 2 argument(s), got 1"
#guard run gcd.ast [256, 1] 1000 == .badArgs "argument `a` = 256 does not fit in uint8_t"
-- bad arguments take precedence over the fuel
#guard run gcd.ast [256, 1] 0 == .badArgs "argument `a` = 256 does not fit in uint8_t"
#guard run idf.ast [5] 0 == .outOfFuel
#guard run idf.ast [5] 1 == .done 5 0
-- gcd (1, 0) never ends
#guard run gcd.ast [1, 0] 100000 == .outOfFuel

/-! ### Simulation against the interpreter -/

/-- A Signal from a function of the cycle. -/
def sig {w : Nat} (f : Nat → Nat) : Signal defaultDomain (BitVec w) := ⟨fun t => BitVec.ofNat w (f t)⟩
def pulses (ts : List Nat) : Signal defaultDomain Bool := ⟨fun t => ts.contains t⟩

/-- `done` and `result` of the packed output at cycle `t` (result width `n`). -/
def parts {n : Nat} (out : Signal defaultDomain (BitVec (1 + n))) (t : Nat) : Bool × Nat :=
  let v := (out.val t).toNat
  (v / 2 ^ n % 2 == 1, v % 2 ^ n)

/-- One invocation with start seen at `s`, previous result `prev`, interpreter outcome `o`:
`done` low on `[s+2, s+2+C]` with the previous result, then `done` high with the value on
`hold` cycles from `s+3+C` (two when the next run starts at once: the next Capture clears it).  Returns the next cycle at which the program is back in Idle (`s+3+C`), or
`none` on a failure. -/
def checkInv (label : String) {n : Nat} (out : Signal defaultDomain (BitVec (1 + n)))
    (s prev : Nat) (o : Outcome) (hold : Nat := 4) : IO (Option (Nat × Nat)) := do
  let .done want c := o
    | IO.println s!"  FAIL {label}: the interpreter gave {repr o}"; return none
  let low := (List.range (c + 1)).map (fun d => parts out (s + 2 + d))
  let high := (List.range hold).map (fun d => parts out (s + 3 + c + d))
  if low.all (· == (false, prev)) && high.all (· == (true, want)) then
    IO.println s!"  PASS {label} = {want}, done at cycle {s + 3 + c} (C = {c})"
    return some (s + 3 + c, want)
  IO.println s!"  FAIL {label}: want done 0/{prev} on [{s+2},{s+2+c}] then 1/{want} from {s+3+c}; got {low} then {high}"
  return none

def ones (n : Nat) : Nat := 2 ^ n - 1

/-- One run from reset with `start` at cycle 1 and constant inputs. -/
def single (label : String) {n : Nat} (out : Signal defaultDomain (BitVec (1 + n))) (o : Outcome) :
    IO Bool := do
  return (← checkInv label out 1 (ones n) o).isSome

def fuel : Nat := 1000000

def main : IO Unit := do
  IO.println "--- c_like_def: circuits against the reference interpreter ---"
  let mut ok := true
  let st := pulses [1]
  -- gcd: 0 iterations (7,7), 1 iteration (2,1), many; (0,0) ends at once
  for (a, b) in [(7, 7), (2, 1), (12, 18), (35, 14), (255, 1), (1, 255), (144, 96), (0, 0)] do
    ok := (← single s!"gcd {a} {b}" (gcd st (sig fun _ => a) (sig fun _ => b)) (run gcd.ast [a, b] fuel)) && ok
  for (x, y) in [(13, 11), (0, 9), (300, 0), (255, 255), (1234, 53), (256, 256), (65535, 65535)] do
    ok := (← single s!"mul {x} {y}" (mul st (sig fun _ => x) (sig fun _ => y)) (run mul.ast [x, y] fuel)) && ok
  for n in [0, 1, 15, 16, 200, 65024, 65025, 65535] do
    ok := (← single s!"isqrt {n}" (isqrt st (sig fun _ => n)) (run isqrt.ast [n] fuel)) && ok
  for n in [0, 1, 6, 7, 27, 21845] do
    ok := (← single s!"collatz {n}" (collatz st (sig fun _ => n)) (run collatz.ast [n] fuel)) && ok
  for x in [0, 5, 254, 255] do
    ok := (← single s!"dep {x}" (dep st (sig fun _ => x)) (run dep.ast [x] fuel)) && ok
  for (x, sel) in [(5, 0), (5, 1), (5, 2), (150, 0), (150, 1), (150, 7), (255, 1)] do
    ok := (← single s!"branch {x} {sel}" (branch st (sig fun _ => x) (sig fun _ => sel))
      (run branch.ast [x, sel] fuel)) && ok
  for x in [0, 1, 255] do
    ok := (← single s!"idf {x}" (idf st (sig fun _ => x)) (run idf.ast [x] fuel)) && ok
  for n in [0, 1, 2, 5, 12] do
    ok := (← single s!"tri {n}" (tri st (sig fun _ => n)) (run tri.ast [n] fuel)) && ok
  for x in [0, 1, 254, 255] do
    ok := (← single s!"halfUp {x}" (halfUp st (sig fun _ => x)) (run halfUp.ast [x] fuel)) && ok
  for x in [0, 254, 255] do
    ok := (← single s!"widen {x}" (widen st (sig fun _ => x)) (run widen.ast [x] fuel)) && ok
  for x in [0, 0x1234, 0xffff] do
    ok := (← single s!"narrow {x}" (narrow st (sig fun _ => x)) (run narrow.ast [x] fuel)) && ok
  for (a, b) in [(0, 0), (0xffffffff, 0), (0xffffffff, 0xffffffffffffffff), (3, 5)] do
    ok := (← single s!"wide {a} {b}" (wide st (sig fun _ => a) (sig fun _ => b)) (run wide.ast [a, b] fuel)) && ok
  -- the interpreter values of the fixed-width examples
  ok := (run halfUp.ast [255] fuel == .done 0 1) && ok
  ok := (run widen.ast [255] fuel == .done 0 0) && ok

  -- invocations, on gcd.  `start` held high from cycle 1: the second run starts when the first
  -- is back in Idle; both return the same result, so the `done` low interval is what shows it.
  do
    let a := 12; let b := 18
    let o := run gcd.ast [a, b] fuel
    let out := gcd (pulses (List.range' 1 200)) (sig fun _ => a) (sig fun _ => b)
    match ← checkInv "gcd held start, run 1" out 1 (ones 8) o (hold := 2) with
    | some (idle, r) =>
      ok := (← checkInv "gcd held start, run 2" out idle r o (hold := 2)).isSome && ok
    | none => ok := false
  -- inputs change between `s` and `s+1` (the `s+1` value is used) and after `s+1` (ignored);
  -- a second `start` pulse during the body is ignored
  do
    let s := 3
    let a : Signal defaultDomain (BitVec 8) := sig fun t => if t ≤ s then 99 else if t == s + 1 then 12 else 7
    let b : Signal defaultDomain (BitVec 8) := sig fun t => if t ≤ s then 98 else if t == s + 1 then 18 else 5
    let out := gcd (pulses [s, s + 4]) a b
    ok := (← checkInv "gcd inputs read at s+1 only" out s (ones 8) (run gcd.ast [12, 18] fuel)).isSome && ok
  -- two calls with different inputs, the second started later
  do
    let out := gcd (pulses [1, 30]) (sig fun t => if t < 30 then 35 else 9) (sig fun t => if t < 30 then 14 else 6)
    match ← checkInv "gcd call 1" out 1 (ones 8) (run gcd.ast [35, 14] fuel) with
    | some (_, r) => ok := (← checkInv "gcd call 2" out 30 r (run gcd.ast [9, 6] fuel)).isSome && ok
    | none => ok := false
  -- control: a case whose interpreter run is out of fuel fails
  do
    let r ← checkInv "control (this FAIL line is expected): out of fuel" (gcd st (sig fun _ => 1) (sig fun _ => 0)) 1 (ones 8)
      (run gcd.ast [1, 0] 1000)
    if r.isSome then ok := false else IO.println "  PASS control: an out-of-fuel run is not a result"
  unless ok do
    throw (IO.userError "c_like_def tests failed")

end Sparkle.Tests.CLikeTest
