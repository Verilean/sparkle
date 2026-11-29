/-
  Done-once-per-request JIT co-sim of the bit-serial / word-serial modular multipliers of the
  curve cores (generic harness `DoneHWJITHarness`): the base-field multiplier `mulHW` and the
  group-order multiplier (`mulModNHW` / `mulModLHW`) of secp256k1, P-256 and Ed25519, and the
  BLS12-381 Fp Montgomery multiplier `montMulHW` (the latter only in the probe, see below).  Ports after `#sim` (values are consecutive
  32-bit words, low word first): inputs start = 0, a = 1.., b = after a; outputs result = 0..,
  done = after result (256-bit: a 1..8, b 9..16, result 0..7, done 8; 384-bit Montgomery: a 1..12,
  b 13..24, result 0..11, done 12).

  Reference: (a * b) mod m for m = the field prime / the group order (the pure `Field.mul`
  agrees; asserted), and a * b * R^-1 mod p with R = 2^384 for the Montgomery core (R * R^-1 = 1
  is asserted).  Requests: canonical operands (< m): 0, 1, 2, m-1, m-2, 2^k-1 style patterns, the
  largest power of two below m, squares, and seeded random pairs; back to back with three gap
  schedules (operands held while busy for two, garbage for the third).  Checked per request:
  `done` exactly once at a single fixed latency (the generic window is 1..lat+20 and only
  requires the same latency for every request; the exact value is checked separately: the
  six curve multipliers must complete at +258 on every request, with the windows [257, 257]
  and [259, 259] as controls that must reject; 14 is the Montgomery core's expected value,
  only used by the probe), result = reference at `done`, unchanged until the next start, nothing
  before the first start / after the last request.  Controls: the harness' live controls.
  NOT checked: operands >= m (outside the field-element domain; the cores do one conditional
  subtract per step).  Start while busy: `curve-mul-busy-start-probe`.

  `montMulHW` is NOT covered by `curve-mul-hw-jit-test`: the JIT backend cannot simulate it.  Its
  CIOS step multiplies the 384-bit operand a by a 32-bit word (a 448-bit product), but the C backend's
  wide multiply (`Sparkle/Backend/CSim.lean`, the `.mul` arm: "project both wide operands to int64_t (low
  64 bits) ... multiply via __int128") only uses the LOW 64 BITS of each operand, so the product is wrong
  and the core returns 0 for every non-trivial operand pair (`fp381-mont-hw-jit-probe`, NOT in CI:
  (1, 1) expected R^-1 mod p = 0x14fec701..., observed 0 at the `done` cycle, +14).  This is a JIT
  limitation, not a design defect: the Signal-level `fp381-mont-hw-test` (interpreter) passes.
-/
import IP.Crypto.Proof.Secp256k1Field
import IP.Crypto.Proof.Secp256k1ECDSA
import IP.Crypto.Proof.P256Field
import IP.Crypto.Proof.P256ECDSA
import IP.Crypto.Proof.Ed25519Field
import IP.Crypto.Proof.Ed25519Sign
import IP.Crypto.Proof.BLS12_381
import IP.Crypto.Secp256k1FieldHW
import IP.Crypto.Secp256k1OrderHW
import IP.Crypto.P256FieldHW
import IP.Crypto.P256OrderHW
import IP.Crypto.Ed25519FieldHW
import IP.Crypto.Ed25519OrderHW
import IP.Crypto.Fp381MontMulHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.FieldMulHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def secpField (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.Secp256k1FieldHW.mulHW s a b
def secpOrder (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.Secp256k1OrderHW.mulModNHW s a b
def p256Field (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.P256FieldHW.mulHW s a b
def p256Order (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.P256OrderHW.mulModNHW s a b
def edField (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.Ed25519FieldHW.mulHW s a b
def edOrder (s : Signal D Bool) (a b : Signal D (BitVec 256)) := Sparkle.IP.Crypto.Ed25519OrderHW.mulModLHW s a b
def blsMont (s : Signal D Bool) (a b : Signal D (BitVec 384)) := Sparkle.IP.Crypto.Fp381MontMulHW.montMulHW s a b

#sim secpField
#sim secpOrder
#sim p256Field
#sim p256Order
#sim edField
#sim edOrder
#sim blsMont

/-- A multiplier under test: the loader, its operand width in 32-bit words, model, latency. -/
structure Core where
  name : String
  load : IO JITHandle
  words : Nat
  bits : Nat
  /-- the modulus (for operand generation) -/
  m : Nat
  /-- reference product -/
  ref : Nat → Nat → Nat
  lat : Nat

def rMont : Nat := 2 ^ 384
def rInv : Nat :=
  0x14fec701e8fb0ce9ed5e64273c4f538b1797ab1458a88de9343ea97914956dc87fe11274d898fafbf4d38259380b4820

def cores : Array Core := #[
  { name := "secp256k1 field mulHW", load := do pure (← secpField.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.Secp256k1Field.p, ref := fun a b => a * b % Sparkle.IP.Crypto.Secp256k1Field.p, lat := 258 },
  { name := "secp256k1 order mulModNHW", load := do pure (← secpOrder.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.Secp256k1ECDSA.n, ref := fun a b => a * b % Sparkle.IP.Crypto.Secp256k1ECDSA.n, lat := 258 },
  { name := "P-256 field mulHW", load := do pure (← p256Field.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.P256Field.p, ref := fun a b => a * b % Sparkle.IP.Crypto.P256Field.p, lat := 258 },
  { name := "P-256 order mulModNHW", load := do pure (← p256Order.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.P256ECDSA.n, ref := fun a b => a * b % Sparkle.IP.Crypto.P256ECDSA.n, lat := 258 },
  { name := "Ed25519 field mulHW", load := do pure (← edField.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.Ed25519Field.p, ref := fun a b => a * b % Sparkle.IP.Crypto.Ed25519Field.p, lat := 258 },
  { name := "Ed25519 order mulModLHW", load := do pure (← edOrder.Sim.load).handle, words := 8, bits := 256,
    m := Sparkle.IP.Crypto.Ed25519Sign.curveOrderL, ref := fun a b => a * b % Sparkle.IP.Crypto.Ed25519Sign.curveOrderL, lat := 258 }
  ]

/-- The Montgomery core: simulated by the JIT with a truncating wide multiply (see the header). -/
def montCore : Core :=
  { name := "BLS12-381 Fp montMulHW", load := do pure (← blsMont.Sim.load).handle, words := 12, bits := 384,
    m := Sparkle.IP.Crypto.BLS12_381.Fp.p, ref := fun a b => a * b * rInv % Sparkle.IP.Crypto.BLS12_381.Fp.p, lat := 14 }

def mkDut (c : Core) (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    setWords h 1 c.words ins[0]!
    setWords h (1 + c.words) c.words ins[1]!
  junk := fun seed => do
    JIT.setInput h 0 0
    setWords h 1 c.words (garbage seed 1 c.bits)
    setWords h (1 + c.words) c.words (garbage seed 2 c.bits)
  read := do
    let r ← getWords h 0 c.words
    let done := (← JIT.getOutput h c.words.toUInt32) != 0
    pure { done, outs := #[r] }

def spec (c : Core) : Spec :=
  { name := c.name, minLat := 1, maxLat := c.lat + 20, fixedLatency := true }

def request (c : Core) (a b : Nat) : Req :=
  { inputs := #[a, b], expect := some #[c.ref a b] }

def pairs (c : Core) : Array (Nat × Nat) := Id.run do
  let m := c.m
  let top := 2 ^ (Nat.log2 m)          -- the largest power of two <= m
  let mut ps : Array (Nat × Nat) :=
    #[(0, 0), (1, 1), (0, m - 1), (m - 1, 0), (1, m - 1), (m - 1, 1), (m - 1, m - 1), (2, m - 1), (m - 2, m - 2),
      (top, top), (top - 1, top - 1), (top % m, 3), (7, 11), (m / 2, 2), (m / 2 + 1, 2)]
  let mut x := 90210
  for _ in [0:12] do
    x := lcg x
    let a := garbage x 3 c.bits % m
    x := lcg x
    ps := ps.push (a, garbage x 4 c.bits % m)
  return ps

def main : IO Unit := do
  IO.println "=== curve-core modular multipliers — done-once-per-request JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok := true
  ok := (← check "reference: R * R^-1 = 1 mod p (BLS12-381), and pure Field.mul agrees with a*b mod p"
    ((rMont * rInv) % Sparkle.IP.Crypto.BLS12_381.Fp.p == 1 &&
     Sparkle.IP.Crypto.Secp256k1Field.mul 12345 67890 == 12345 * 67890 % Sparkle.IP.Crypto.Secp256k1Field.p &&
     Sparkle.IP.Crypto.P256Field.mul 12345 67890 == 12345 * 67890 % Sparkle.IP.Crypto.P256Field.p &&
     Sparkle.IP.Crypto.Ed25519Field.mul 12345 67890 == 12345 * 67890 % Sparkle.IP.Crypto.Ed25519Field.p)) && ok
  for c in cores do
    let h ← c.load
    let reqs := (pairs c).map fun (a, b) => request c a b
    for (gaps, hold) in [(#[0], true), (#[1, 4, 0, 7], false), (#[20], true)] do
      ok := (← runCase (mkDut c h hold) (spec c) reqs gaps) && ok
    ok := (← liveControls (mkDut c h true) (spec c) reqs) && ok
    -- exact latency (the generic spec window is 1..lat+20): every request completes at +lat
    let ex : Spec := { spec c with minLat := c.lat, maxLat := c.lat }
    let exps := reqs.map (·.expect)
    let (tr, starts) ← run (mkDut c h true) ex reqs #[3]
    ok := (← check s!"{c.name}: done exactly at +{c.lat} on all {reqs.size} requests (window [{c.lat}, {c.lat}])"
      (doneErrors ex tr starts exps).isEmpty) && ok
    for d in [c.lat - 1, c.lat + 1] do
      ok := (← check s!"{c.name}: control: the exact window [{d}, {d}] is rejected"
        (!(doneErrors { ex with minLat := d, maxLat := d } tr starts exps).isEmpty)) && ok
    JIT.destroy h
  ok := (← busyVerdictControls { name := "x", maxLat := 20 }) && ok
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a multiply is running must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== curve-core modular multipliers — start while busy ==="
  (← IO.getStdout).flush
  let mut ok := true
  for c in cores do
    let h ← c.load
    let a := request c 5 7
    let b := request c 9 11
    ok := (← busyStartCase (mkDut c h true) (spec c) a b [1, 2, c.lat / 2, c.lat - 2, c.lat - 1]) && ok
    JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: the Montgomery multiplier through the JIT (fails because of the backend's wide-multiply truncation). -/
def montMain : IO Unit := do
  IO.println "=== BLS12-381 Fp montMulHW — JIT co-sim (expected to fail: JIT wide multiply) ==="
  (← IO.getStdout).flush
  let c := montCore
  let h ← c.load
  let reqs := (pairs c).map fun (a, b) => request c a b
  let mut ok ← runCase (mkDut c h true) (spec c) reqs #[3]
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.FieldMulHWJITTest
