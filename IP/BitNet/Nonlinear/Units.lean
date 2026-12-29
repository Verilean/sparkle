/-
  BitNet nonlinear units (simulation): reciprocal, rsqrt, exp, squared ReLU.
  Bit-exact against `notes/bitnet-tang20k/fixedpoint/fxref.py` (`rec_cfg()`); see notes/bitnet-tang20k/nonlinear.md
  for interfaces, widths, domain and latency.  Table contents: `Tables.lean` (generated from fxref).
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import Sparkle.Core.StateMacro
import Sparkle.Core.CircuitMonad
import IP.BitNet.SignalHelpers
import IP.BitNet.Nonlinear.Common
import IP.BitNet.Nonlinear.Tables

namespace Sparkle.IP.BitNet.Nonlinear

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.Core.StateMacro
open Sparkle.IP.BitNet.SignalHelpers

variable {dom : DomainConfig}

/- Outputs of the nonlinear units, by name (`valid` = the output registers hold a result). -/
/- `normInterp` / `recipUnit` / `rsqrtUnit`: `n` = exponent (recip: n 0..21; rsqrt: e = n &&& ~1, even), `r` = 13-bit table interpolation. -/
declare_signal_state NormInterpOut
  | valid : Bool := false
  | n : BitVec 6 := 0#6
  | r : BitVec 13 := 0#13

declare_signal_state ExpOut
  | valid : Bool := false
  | e : BitVec 14 := 0#14

declare_signal_state ReluOut
  | valid : Bool := false
  | y : BitVec 19 := 0#19

/- RoPE pair rotation result: the rotated pair `o1` / `o2` (15 bit signed). -/
declare_signal_state RopeOut
  | valid : Bool := false
  | o1 : BitVec 15 := 0#15
  | o2 : BitVec 15 := 0#15


/-- Normalise + interpolate core shared by `recip` (nmask 63) and `rsqrt` (nmask 62).

    `x` (W bit unsigned, >= 1).  n = floor(log2 x); `ne` = n &&& nmask (63: n, 62: bit 0 cleared).
    T = 4 index bits: if ne >= 4 then mi = x >> (ne-4), fb = ne-4, low = x mod 2^fb else mi = x << (4-ne), fb = 0, low = 0.
    i = mi - 16 (table index), r = t0 - rshr((t0 - t1) * low, fb) with t0 = tab[i], t1 = tab[i+1].
    Two register stages: (ne, i, low, fb) then (r).  Outputs `ne` (6 bit) and `r` (13 bit). -/
def normInterp (W : Nat) (nmask : Nat) (tab : List Nat) (idxOff shDelta : Nat)
    (inV : Signal dom Bool) (x : Signal dom (BitVec W))
    : Signal dom NormInterpOut :=
  let n : Signal dom (BitVec 6) := hiBit 6 W x
  let ne : Signal dom (BitVec 6) := n &&& (c6 nmask : Signal dom (BitVec 6))
  let ne64 : Signal dom (BitVec 64) := zx 64 ne
  let x64 : Signal dom (BitVec 64) := zx 64 x
  let four : Signal dom (BitVec 64) := (c64 4 : Signal dom (BitVec 64))
  let ge : Signal dom Bool := Signal.ule four ne64
  let sh1 : Signal dom (BitVec 64) := ne64 - four
  let shl : Signal dom (BitVec 64) := four - ne64
  let mi : Signal dom (BitVec 64) := Signal.mux ge (x64 >>> sh1) (x64 <<< shl)
  let idx : Signal dom (BitVec 6) := Signal.map (BitVec.extractLsb' 0 6 ·) (mi - (c64 16 : Signal dom (BitVec 64)))
  let fb : Signal dom (BitVec 64) := Signal.mux ge sh1 ((c64 0 : Signal dom (BitVec 64)))
  let lowMask : Signal dom (BitVec 64) := ((c64 1 : Signal dom (BitVec 64)) <<< fb) - (c64 1 : Signal dom (BitVec 64))
  let low : Signal dom (BitVec 64) := Signal.mux ge (x64 &&& lowMask) ((c64 0 : Signal dom (BitVec 64)))
  -- stage 1 registers
  let v1 := Signal.register false inV
  let ne1 := Signal.register 0#6 ne
  let idx1 := Signal.register 0#6 idx
  let lowW : Signal dom (BitVec W) := Signal.map (BitVec.extractLsb' 0 W ·) low   -- low < 2^fb <= 2^(W-4): W bits are plenty
  let low1 := Signal.register 0#W lowW
  let fb1 := Signal.register 0#64 fb
  -- stage 2: table + interpolation
  let t0 : Signal dom (BitVec 13) := lutList 13 (idx1 + (c6 idxOff : Signal dom (BitVec 6))) 0 tab
  let t1 : Signal dom (BitVec 13) := lutList 13 (idx1 + (c6 (idxOff + 1) : Signal dom (BitVec 6))) 0 tab
  let t064 : Signal dom (BitVec 64) := zx 64 t0
  let t164 : Signal dom (BitVec 64) := zx 64 t1
  -- (t0 - t1) is a 14-bit signed difference, low1 an unsigned W-bit value: exact (14+W)-bit product (equal to the old 64-bit product)
  let dT : Signal dom (BitVec 14) := zx 14 t0 - zx 14 t1
  let prod : Signal dom (BitVec 64) := sx 64 (mulSU dT low1)
  let sub : Signal dom (BitVec 64) := rshr64 prod (fb1 + (c64 shDelta : Signal dom (BitVec 64)))
  let r : Signal dom (BitVec 64) := t064 - sub
  let r13 : Signal dom (BitVec 13) := Signal.map (BitVec.extractLsb' 0 13 ·) r
  NormInterpOut.mk (valid := Signal.register false v1) (n := Signal.register 0#6 ne1) (r := Signal.register 0#13 r13)

/-- Reciprocal unit: input a (22 bit unsigned, 1 <= a < 2^22); output (valid, n, r) with
    1/a ~ r * 2^-(12+n), r 13 bit (<= 4096), n 6 bit (0..21).  Latency 2 cycles (input -> output valid). -/
def recipUnit (inV : Signal dom Bool) (a : Signal dom (BitVec 22)) (idxOff shDelta : Nat := 0)
    : Signal dom NormInterpOut :=
  normInterp 22 63 Tables.recipL.toList idxOff shDelta inV a

/-- rsqrt unit: input ss (48 bit unsigned, 1 <= ss < 2^48); output (valid, e, r) with e = n & ~1 (6 bit, even, <= 46):
    1/sqrt(ss) ~ r * 2^-(12 + e/2), r 13 bit (<= 4096).  Latency 2 cycles. -/
def rsqrtUnit (inV : Signal dom Bool) (ss : Signal dom (BitVec 48)) (idxOff shDelta : Nat := 0)
    : Signal dom NormInterpOut :=
  normInterp 48 62 Tables.rsqrtL.toList idxOff shDelta inV ss

/-- exp unit: input d = max - score (15 bit unsigned, 0 <= d < 2^15); output (valid, e), e 14 bit (<= 2^12):
    x2 = d * L2E (L2E = 47274), n = x2 >> 23, f = x2 mod 2^23, idx = f >> 19 (4 bit), low = f mod 2^19,
    e0 = t0 - rshr((t0 - t1) * low, 19) with t0 = expL[idx], t1 = expL[idx+1], e = 0 if n > 13 else rshr(e0, n).
    Two register stages: latency 2. -/
def expUnit (inV : Signal dom Bool) (d : Signal dom (BitVec 15)) (idxOff shDelta : Nat := 0)
    : Signal dom ExpOut :=
  let d64 : Signal dom (BitVec 64) := zx 64 d
  let x2 : Signal dom (BitVec 64) := d64 * (c64 Tables.l2e : Signal dom (BitVec 64))
  let nn : Signal dom (BitVec 64) := x2 >>> (c64 23 : Signal dom (BitVec 64))
  let f : Signal dom (BitVec 64) := x2 &&& (c64 8388607 : Signal dom (BitVec 64))
  let idx : Signal dom (BitVec 6) := Signal.map (BitVec.extractLsb' 0 6 ·) (f >>> (c64 19 : Signal dom (BitVec 64)))
  let low : Signal dom (BitVec 64) := f &&& (c64 524287 : Signal dom (BitVec 64))
  let v1 := Signal.register false inV
  let nn1 := Signal.register 0#64 nn
  let idx1 := Signal.register 0#6 idx
  let low1 := Signal.register 0#19 (Signal.map (BitVec.extractLsb' 0 19 ·) low)   -- low < 2^19
  let tab := Tables.expL.toList
  let t0 : Signal dom (BitVec 13) := lutList 13 (idx1 + (c6 idxOff : Signal dom (BitVec 6))) 0 tab
  let t1 : Signal dom (BitVec 13) := lutList 13 (idx1 + (c6 (idxOff + 1) : Signal dom (BitVec 6))) 0 tab
  let t064 : Signal dom (BitVec 64) := zx 64 t0
  let t164 : Signal dom (BitVec 64) := zx 64 t1
  let e0 : Signal dom (BitVec 64) :=
    t064 - rshr64 (sx 64 (mulSU (zx 14 t0 - zx 14 t1) low1)) (c64 (19 + shDelta) : Signal dom (BitVec 64))
  let big : Signal dom Bool := Signal.ult (c64 13 : Signal dom (BitVec 64)) nn1
  let e : Signal dom (BitVec 64) :=
    Signal.mux big (c64 0 : Signal dom (BitVec 64)) (rshr64 e0 nn1)
  let e14 : Signal dom (BitVec 14) := Signal.map (BitVec.extractLsb' 0 14 ·) e
  ExpOut.mk (valid := Signal.register false v1) (e := Signal.register 0#14 e14)

/-- Squared ReLU: input u (17 bit signed); output (valid, u2), u2 19 bit signed = clamp19(rshr(max(u,0)^2, 12)).
    One register stage: latency 1. -/
def reluSqUnit (inV : Signal dom Bool) (u : Signal dom (BitVec 17)) (shDelta : Nat := 0)
    : Signal dom ReluOut :=
  let u64 : Signal dom (BitVec 64) := sx 64 u
  let neg : Signal dom Bool := Signal.slt u64 (c64 0 : Signal dom (BitVec 64))
  let up : Signal dom (BitVec 64) := Signal.mux neg (c64 0 : Signal dom (BitVec 64)) u64
  let sq : Signal dom (BitVec 64) := up * up
  let r : Signal dom (BitVec 64) := rshr64 sq (c64 (12 + shDelta) : Signal dom (BitVec 64))
  let c : Signal dom (BitVec 64) := clamp64 19 r
  let c19 : Signal dom (BitVec 19) := Signal.map (BitVec.extractLsb' 0 19 ·) c
  ReluOut.mk (valid := Signal.register false inV) (y := Signal.register 0#19 c19)

/-- RoPE cos from the internal ROM (mux tree), registered: value of ROM[t*20 + j] one cycle later. -/
def ropeRomCos (t : Signal dom (BitVec 8)) (j : Signal dom (BitVec 5)) : Signal dom (BitVec 14) :=
  let t16 : Signal dom (BitVec 16) := zx 16 t
  let addr : Signal dom (BitVec 16) := t16 * (Signal.pure 20#16 : Signal dom (BitVec 16)) + zx 16 j
  let cosF : Nat → Nat := fun i => (Tables.cosPack >>> (Tables.ropeBits * i)) % (2 ^ Tables.ropeBits)
  Signal.register 0#14 (romTree 14 cosF Tables.ropeEntries addr 13 0)

/-- RoPE sin, as `ropeRomCos`. -/
def ropeRomSin (t : Signal dom (BitVec 8)) (j : Signal dom (BitVec 5)) : Signal dom (BitVec 14) :=
  let t16 : Signal dom (BitVec 16) := zx 16 t
  let addr : Signal dom (BitVec 16) := t16 * (Signal.pure 20#16 : Signal dom (BitVec 16)) + zx 16 j
  let sinF : Nat → Nat := fun i => (Tables.sinPack >>> (Tables.ropeBits * i)) % (2 ^ Tables.ropeBits)
  Signal.register 0#14 (romTree 14 sinF Tables.ropeEntries addr 13 0)

/-- RoPE rotation core: `co1` / `sn1` are the (already registered) cos / sin of the pair, valid with the registered `a1` / `a2`.
    Two register stages from `inV` / `a1` / `a2`: latency 2.  Shared by `ropeUnit` (internal ROM) and the sequencer's RAM-row mode. -/
def ropeCore (inV : Signal dom Bool) (a1 : Signal dom (BitVec 15)) (a2 : Signal dom (BitVec 15))
    (co1 sn1 : Signal dom (BitVec 14)) (shDelta : Nat := 0)
    : Signal dom RopeOut :=
  let v1 := Signal.register false inV
  let a11 := Signal.register 0#15 a1
  let a21 := Signal.register 0#15 a2
  let c64s : Signal dom (BitVec 64) := sx 64 co1
  let s64s : Signal dom (BitVec 64) := sx 64 sn1
  let x1 : Signal dom (BitVec 64) := sx 64 a11
  let x2 : Signal dom (BitVec 64) := sx 64 a21
  let o1 : Signal dom (BitVec 64) := clamp64 15 (rshr64 (x1 * c64s - x2 * s64s) (c64 (12 + shDelta) : Signal dom (BitVec 64)))
  let o2 : Signal dom (BitVec 64) := clamp64 15 (rshr64 (x2 * c64s + x1 * s64s) (c64 (12 + shDelta) : Signal dom (BitVec 64)))
  RopeOut.mk (valid := Signal.register false v1) (o1 := Signal.register 0#15 (Signal.map (BitVec.extractLsb' 0 15 ·) o1))
    (o2 := Signal.register 0#15 (Signal.map (BitVec.extractLsb' 0 15 ·) o2))

/-- RoPE pair rotation.  Inputs: position t (8 bit, < 256), pair index j (5 bit, < 20), a1 = a[j], a2 = a[j+20] (15 bit signed).
    cos/sin = ROM[t*20 + j] (14 bit signed, CB = 12).  Outputs (valid, o1, o2), 15 bit signed:
    o1 = clamp15(rshr(a1*cos - a2*sin, 12)), o2 = clamp15(rshr(a2*cos + a1*sin, 12)).  Two register stages: latency 2. -/
def ropeUnit (inV : Signal dom Bool) (t : Signal dom (BitVec 8)) (j : Signal dom (BitVec 5))
    (a1 : Signal dom (BitVec 15)) (a2 : Signal dom (BitVec 15)) (idxOff shDelta : Nat := 0)
    : Signal dom RopeOut :=
  let t16 : Signal dom (BitVec 16) := zx 16 t
  let addr : Signal dom (BitVec 16) := t16 * (Signal.pure 20#16 : Signal dom (BitVec 16)) + zx 16 j + (Signal.pure (BitVec.ofNat 16 idxOff) : Signal dom (BitVec 16))
  let cosF : Nat → Nat := fun i => (Tables.cosPack >>> (Tables.ropeBits * i)) % (2 ^ Tables.ropeBits)
  let sinF : Nat → Nat := fun i => (Tables.sinPack >>> (Tables.ropeBits * i)) % (2 ^ Tables.ropeBits)
  let co : Signal dom (BitVec 14) := romTree 14 cosF Tables.ropeEntries addr 13 0
  let sn : Signal dom (BitVec 14) := romTree 14 sinF Tables.ropeEntries addr 13 0
  let v1 := Signal.register false inV
  let co1 := Signal.register 0#14 co
  let sn1 := Signal.register 0#14 sn
  let a11 := Signal.register 0#15 a1
  let a21 := Signal.register 0#15 a2
  let c64s : Signal dom (BitVec 64) := sx 64 co1
  let s64s : Signal dom (BitVec 64) := sx 64 sn1
  let x1 : Signal dom (BitVec 64) := sx 64 a11
  let x2 : Signal dom (BitVec 64) := sx 64 a21
  let o1 : Signal dom (BitVec 64) := clamp64 15 (rshr64 (x1 * c64s - x2 * s64s) (c64 (12 + shDelta) : Signal dom (BitVec 64)))
  let o2 : Signal dom (BitVec 64) := clamp64 15 (rshr64 (x2 * c64s + x1 * s64s) (c64 (12 + shDelta) : Signal dom (BitVec 64)))
  RopeOut.mk (valid := Signal.register false v1) (o1 := Signal.register 0#15 (Signal.map (BitVec.extractLsb' 0 15 ·) o1))
    (o2 := Signal.register 0#15 (Signal.map (BitVec.extractLsb' 0 15 ·) o2))

/-- `NormInterpOut` as module ports. -/
structure NormInterpPins (dom : DomainConfig) where
  valid : Signal dom Bool
  n : Signal dom (BitVec 6)
  r : Signal dom (BitVec 13)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (NormInterpPins dom) dom := ⟨⟩

def normInterpPins {dom : DomainConfig} (o : Signal dom NormInterpOut) : NormInterpPins dom :=
  { valid := NormInterpOut.valid o, n := NormInterpOut.n o, r := NormInterpOut.r o }

/-- `ExpOut` as module ports. -/
structure ExpPins (dom : DomainConfig) where
  valid : Signal dom Bool
  e : Signal dom (BitVec 14)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (ExpPins dom) dom := ⟨⟩

def expPins {dom : DomainConfig} (o : Signal dom ExpOut) : ExpPins dom :=
  { valid := ExpOut.valid o, e := ExpOut.e o }

/-- `ReluOut` as module ports. -/
structure ReluPins (dom : DomainConfig) where
  valid : Signal dom Bool
  y : Signal dom (BitVec 19)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (ReluPins dom) dom := ⟨⟩

def reluPins {dom : DomainConfig} (o : Signal dom ReluOut) : ReluPins dom :=
  { valid := ReluOut.valid o, y := ReluOut.y o }

/-- `RopeOut` as module ports. -/
structure RopePins (dom : DomainConfig) where
  valid : Signal dom Bool
  o1 : Signal dom (BitVec 15)
  o2 : Signal dom (BitVec 15)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (RopePins dom) dom := ⟨⟩

def ropePins {dom : DomainConfig} (o : Signal dom RopeOut) : RopePins dom :=
  { valid := RopeOut.valid o, o1 := RopeOut.o1 o, o2 := RopeOut.o2 o }

end Sparkle.IP.BitNet.Nonlinear
