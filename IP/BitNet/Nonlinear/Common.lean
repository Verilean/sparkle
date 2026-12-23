/-
  BitNet nonlinear units — shared Signal DSL helpers (simulation-oriented, synthesizable).

  Rounding everywhere is the reference's `rshr`: round half up, `(x + 2^(n-1)) >>s n`, and `x` for `n = 0`.
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import IP.BitNet.SignalHelpers

namespace Sparkle.IP.BitNet.Nonlinear

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.IP.BitNet.SignalHelpers

variable {dom : DomainConfig}

/-- Constant signal. -/
def cst (w : Nat) (v : Nat) : Signal dom (BitVec w) := Signal.pure (BitVec.ofNat w v)

def c64 (v : Nat) : Signal dom (BitVec 64) := cst 64 v
def c6 (v : Nat) : Signal dom (BitVec 6) := cst 6 v

/-- Zero-extend (or truncate) to `w` bits. -/
def zx (w : Nat) (x : Signal dom (BitVec n)) : Signal dom (BitVec w) := Signal.map (BitVec.zeroExtend w ·) x

/-- Sign-extend (or truncate) to `w` bits. -/
def sx (w : Nat) (x : Signal dom (BitVec n)) : Signal dom (BitVec w) := Signal.map (BitVec.signExtend w ·) x

/-- Bit `k` of `x`. -/
def bitOf (k : Nat) (x : Signal dom (BitVec n)) : Signal dom Bool :=
  (Signal.map (BitVec.extractLsb' k 1 ·) x) === (Signal.pure 1#1 : Signal dom (BitVec 1))

/-- Index of the highest set bit of `x` (0 when `x = 0`), `nb`-bit result.  Priority chain. -/
def hiBit (nb : Nat) (W : Nat) (x : Signal dom (BitVec W)) : Signal dom (BitVec nb) :=
  (List.range W).foldl (fun acc k => Signal.mux (bitOf k x) (cst nb k) acc) (cst nb 0)

/-- `rshr` on 64-bit values with a run-time shift `n` (0 <= n < 64): `(x + 2^(n-1)) >>s n`, `x` when `n = 0`. -/
def rshr64 (x : Signal dom (BitVec 64)) (n : Signal dom (BitVec 64)) : Signal dom (BitVec 64) :=
  let one : Signal dom (BitVec 64) := (c64 1 : Signal dom (BitVec 64))
  let half : Signal dom (BitVec 64) :=
    Signal.mux (n === (c64 0 : Signal dom (BitVec 64))) (cst 64 0) (one <<< (n - one))
  Signal.ashr (x + half) n

/-- Saturate a signed 64-bit value to `w` signed bits (result sign-extended in 64 bits). -/
def clamp64 (w : Nat) (x : Signal dom (BitVec 64)) : Signal dom (BitVec 64) :=
  let hi : Signal dom (BitVec 64) := cst 64 (2 ^ (w - 1) - 1)
  let lo : Signal dom (BitVec 64) := Signal.pure (BitVec.ofInt 64 (-(2 ^ (w - 1) : Int)))
  Signal.mux (Signal.slt hi x) hi (Signal.mux (Signal.slt x lo) lo x)

/-- Constant table (list of naturals) as a linear mux chain on the index; unlisted indices give 0. -/
@[reducible] def lutList (w : Nat) {k : Nat} (idx : Signal dom (BitVec k)) : Nat → List Nat → Signal dom (BitVec w)
  | _, [] => Signal.pure (BitVec.ofNat w 0)
  | i, v :: rest =>
    Signal.mux (idx === (Signal.pure (BitVec.ofNat k i) : Signal dom (BitVec k)))
      (Signal.pure (BitVec.ofNat w v)) (lutList w idx (i + 1) rest)

/-- Large constant table as a balanced mux tree on the `bits` low index bits: leaf `i` = `f i` (0 when `i >= n`). -/
@[reducible] def romTree (w : Nat) {k : Nat} (f : Nat → Nat) (n : Nat) (idx : Signal dom (BitVec k))
    : Nat → Nat → Signal dom (BitVec w)
  | 0, base => Signal.pure (BitVec.ofNat w (if base < n then f base else 0))
  | b + 1, base =>
    Signal.mux (bitOf b idx) (romTree w f n idx b (base + 2 ^ b)) (romTree w f n idx b base)

end Sparkle.IP.BitNet.Nonlinear
