/-
  End-to-end JIT run of the small signer core `signCoreSmall`
  (start, d, k, z) → (r, s, done) on fixed public test vectors.

  The expected (r, s) were computed by an independent pure-Python reference,
  `python3 -I scripts/crypto/secp256k1_sign_ref.py`, and are written below as
  constants.  The test also checks them against the Lean specification
  `Secp256k1ECDSA.sign`.  s is the raw k⁻¹(z + r·d) mod n (no low-s step).

  For each vector it reports the cycles from `start` to `done`; the wait is
  bounded by `maxCycles`, and a run that reaches it fails.  It also checks that
  the four runs take the same number of cycles; that is a statement about these
  four vectors only.

  One signature is about 1.5·10⁸ cycles, so this is not in the per-PR IP Tests;
  it runs as `lake exe sign-core-small-e2e-jit` from the manual/weekly workflow
  `.github/workflows/signer-e2e.yml`, whose log is kept as an artifact of the
  run (named with the commit).

  Ports after `#sim`: inputs start = 0, d = 1..8, k = 9..16, z = 17..24 (32-bit
  words, least significant first); outputs r = 0..7, s = 8..15, done = 16.
-/
import IP.Crypto.EcdsaSignSmallDemo
import IP.Crypto.Proof.Secp256k1ECDSA
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.EcdsaSignSmallDemo

namespace Sparkle.Tests.IP.Crypto.SignCoreSmallE2EJIT

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def signTop (start : Signal defaultDomain Bool) (d k z : Signal defaultDomain (BitVec 256)) :
    SignSmallOut defaultDomain :=
  signCoreSmall start d k z

#sim signTop

/-- (d, k, z, r, s) from scripts/crypto/secp256k1_sign_ref.py. -/
def vectors : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (0x1, 0x2, 0x3,
     0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5,
     0x63023FCA20F6BEB69822A0374AE03E6C2E3BC725C6779E53D5D604DCAE384F74),
    (0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF, 0x1, 0xC0FFEE,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x72A0B200BC3B45F80C86F759104B3E825BF7907422A4E04DD0B41B2657D0441E),
    (0x1D, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364140,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x356E639DB1FEBD7A4CD4D5079AB3C021A4934CB014E6C2E10CDAE2EE99132698),
    (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364140,
     0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0x5A5A,
     0x370EBFED473178159FD08C3F7BC07E12301792FBD251554A80298EFC666C651D,
     0x6CE17390CA37F7D489CF7AA83F4AD3E069F5148AD8EF9044BD74BD87EE7A4DF7) ]

/-- Above the about 1.51·10⁸ cycles of one signature; reaching it is a failure. -/
def maxCycles : Nat := 200000000

def main (args : List String) : IO Unit := do
  -- optional argument: how many vectors to run (default all)
  let count := (args.head? >>= String.toNat?).getD vectors.length
  IO.println s!"=== signCoreSmall end to end, JIT, {count} vector(s) ==="
  let mut ok := true
  -- the constants agree with the Lean specification
  for (d, k, z, r, s) in vectors do
    if Sparkle.IP.Crypto.Secp256k1ECDSA.sign d k z != some (r, s) then
      IO.println s!"  ✗ reference constants disagree with Secp256k1ECDSA.sign for d={d} k={k} z={z}"
      ok := false
  (← IO.getStdout).flush
  let sim ← signTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let si (idx : Nat) (v : Nat) : IO Unit := JIT.setInput h idx.toUInt32 (UInt64.ofNat v)
  let setWords (base v : Nat) : IO Unit := do
    for j in [0:8] do si (base + j) ((v >>> (32 * j)) &&& 0xFFFFFFFF)
  let getWords (base : Nat) : IO Nat := do
    let mut acc := 0
    for j in [0:8] do acc := acc ||| ((← JIT.getOutput h (base + j).toUInt32).toNat <<< (32 * j))
    pure acc
  let mut cycles : List Nat := []
  for (d, k, z, r, s) in vectors.take count do
    setWords 1 d; setWords 9 k; setWords 17 z
    si 0 1; JIT.evalTick h; si 0 0
    let t0 ← IO.monoMsNow
    let mut cyc := 0
    let mut seen := false
    while cyc < maxCycles do
      JIT.eval h
      if (← JIT.getOutput h 16) != 0 then seen := true; break
      JIT.evalTick h; cyc := cyc + 1
    let t1 ← IO.monoMsNow
    if !seen then
      IO.println s!"  ✗ d={d}: no done within {maxCycles} cycles"
      JIT.destroy h
      IO.Process.exit 1
    let gr ← getWords 0
    let gs ← getWords 8
    cycles := cyc :: cycles
    let good := gr == r && gs == s
    IO.println s!"  {if good then "✓" else "✗"} d={d} k={k} z={z}: {cyc} cycles ({t1 - t0} ms)"
    unless good do
      IO.println s!"      got r={gr} s={gs}\n      exp r={r} s={s}"
      ok := false
    -- let `done` drop before the next start
    for _ in [0:4] do JIT.evalTick h
  JIT.destroy h
  let distinct := cycles.eraseDups
  IO.println s!"  cycles to done: {distinct}"
  if !ok || distinct.length > 1 then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.SignCoreSmallE2EJIT
