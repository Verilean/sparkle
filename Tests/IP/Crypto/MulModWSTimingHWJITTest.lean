/-
  JIT co-sim of `wMulModWS`, the word-serial modular multiplier of
  `EcdsaSignSmall`.  Ports after `#sim`: inputs start = 0, aIn = 1..8,
  bIn = 9..16, modBv = 17..25; outputs result = 0..7, done = 8.

  For 28 operand pairs mod p and mod n (zeros, ones, m - 1 and fixed
  pseudo-random values) checks that the result is a·b mod m and that `done`
  comes the same number of cycles after `start` for all of them.  This is a
  check of the multiplier on these 28 products; it is not a statement about the
  whole signer (see Tests/IP/Crypto/SignCoreSmallE2EJIT.lean for signatures).

  The wait for `done` is bounded (`maxCycles`); a product that does not finish
  within it fails the test.  A control runs the multiplier without `start` and
  checks that the bounded wait reports "no done".
-/
import IP.Crypto.EcdsaSignSmall
import IP.Crypto.Proof.Secp256k1Field
import IP.Crypto.Proof.Secp256k1ECDSA
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.EcdsaSignSmall

namespace Sparkle.Tests.IP.Crypto.MulModWSTimingHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def mulWSTop
    (start : Signal defaultDomain Bool) (aIn bIn : Signal defaultDomain (BitVec 256))
    (modBv : Signal defaultDomain (BitVec 258)) :
    Sparkle.IP.Crypto.Secp256k1FieldHW.MulOut defaultDomain :=
  wMulModWS start aIn bIn modBv

#sim mulWSTop

def p : Nat := Sparkle.IP.Crypto.Secp256k1Field.p
def n : Nat := Sparkle.IP.Crypto.Secp256k1ECDSA.n

/-- Far above the 22,016 cycles of one product; a run that reaches it has failed. -/
def maxCycles : Nat := 100000

def main : IO Unit := do
  IO.println "=== wMulModWS — correctness and constant time, JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← mulWSTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let si (idx : Nat) (v : Nat) : IO Unit := JIT.setInput h idx.toUInt32 (UInt64.ofNat v)
  let setWords (base words v : Nat) : IO Unit := do
    for j in [0:words] do si (base + j) ((v >>> (32 * j)) &&& 0xFFFFFFFF)
  -- cycles until `done`, or `none` if it does not come within `maxCycles`
  let waitDone : IO (Option Nat) := do
    let mut cyc := 0
    let mut seen := false
    while cyc < maxCycles do
      JIT.eval h
      if (← JIT.getOutput h 8) != 0 then seen := true; break
      JIT.evalTick h; cyc := cyc + 1
    pure (if seen then some cyc else none)
  let mul (m a b : Nat) : IO (Option (Nat × Nat)) := do
    setWords 1 8 a; setWords 9 8 b; setWords 17 9 m
    si 0 1; JIT.evalTick h; si 0 0
    let some cyc ← waitDone | pure none
    let mut acc := 0
    for j in [0:8] do acc := acc ||| ((← JIT.getOutput h j.toUInt32).toNat <<< (32 * j))
    JIT.evalTick h
    pure (some (cyc, acc))

  -- control: without `start`, `done` never comes and the bounded wait says so
  let control ← waitDone
  if control.isSome then
    IO.println s!"  ✗ control: done without start after {control} cycles"
    JIT.destroy h
    IO.Process.exit 1
  IO.println s!"  ✓ control: no done within {maxCycles} cycles without start"

  -- operands that hit the most and the fewest borrows, plus fixed pseudo-random ones
  let ops : List (Nat × Nat) :=
    [(0, 0), (1, 1), (2, 3), (1, 0), (0, 1)] ++
    (List.range 6).map (fun i => ((0x9e3779b97f4a7c15 * (i + 1)) ^ 5 % 2 ^ 256,
                                  (0xc2b2ae3d27d4eb4f * (i + 7)) ^ 5 % 2 ^ 256))
  let mut cycles : List Nat := []
  let mut ok := true
  for m in [p, n] do
    let edge := [(m - 1, m - 1), (m - 1, 1), (2 ^ 255, m - 1)]
    for (a0, b0) in ops ++ edge do
      let a := a0 % m; let b := b0 % m
      let some (cyc, got) ← mul m a b
        | IO.println s!"  ✗ m={m} a={a} b={b}: no done within {maxCycles} cycles"
          JIT.destroy h
          IO.Process.exit 1
      cycles := cyc :: cycles
      if got != a * b % m then
        IO.println s!"  ✗ m={m} a={a} b={b}: got={got} exp={a * b % m}"; ok := false
  let distinct := cycles.eraseDups
  IO.println s!"  {cycles.length} products, cycles to done: {distinct}"
  JIT.destroy h
  if !ok || distinct.length != 1 then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.MulModWSTimingHWJITTest
