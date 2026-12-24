/-
  BitNet nonlinear units — RMSNorm over a vector (simulation), bit-exact against `fxref.FX.rms` (`rec_cfg()`).

  Sequential, two passes over a BSRAM-style buffer:
    load : D elements x_i (inW-bit signed, one per cycle, `inV`; `inLast` marks the last one) are written to the buffer
           and ss = sum x_i^2 accumulates (ssW-bit unsigned register).  eps (run-time input, held during the load) is
           added at the last element: ss' = ss + eps  (eps = round(1e-6 * D * 2^(2 F_in)), computed by the caller).
    wait : ss' goes through `rsqrtUnit` (2 cycles): r (13 bit), e = n & ~1 -> e2 = e/2.
    emit : element i is read at cycle c (`wAddr` = i, outputs are registers only), x_i is available at c+1 together with
           the norm weight wq_i that the caller supplies at c+1 (BSRAM read latency 1).  Then
             c+1: p = x_i * r        c+2: z = rshr(p, 12 + e2 - 16)  (left shift if e2 < 4)
             c+3: y = clamp18(rshr(z * wq_i, 16 + 12 - 10))        output registered: visible at c+4.
  Outputs: ready (accepts a new vector's first element; high in `load`), wAddr (11 bit), outV, y (18 bit signed), outLast.
  The unit is idle again (ready) once the last element has been issued; the output pipeline drains independently.
  Domain: 1 <= D <= 2048 (buffer 2^11), x_i in [-2^(inW-1), 2^(inW-1)-1], wq_i 19-bit signed,
          1 <= ss + eps (actual value, so a zero vector needs eps >= 1; rsqrt is undefined at 0) and ss + eps < 2^(ssW-1) (ssW chosen so that D * 4^(inW-1) + eps <= 2^(ssW-1) - 1), eps < 2^24,
          inputs `inV`/`inLast` only while `ready`.  Latency from the last input element to the first output: see notes.
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import IP.BitNet.SignalHelpers
import IP.BitNet.Nonlinear.Common
import Sparkle.Core.StateMacro
import Sparkle.Core.CircuitMonad
import IP.BitNet.Nonlinear.Units

namespace Sparkle.IP.BitNet.Nonlinear

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.Core.StateMacro
open Sparkle.IP.BitNet.SignalHelpers

variable {dom : DomainConfig}

/- What `rmsNormUnit` drives: `ready` (accepts input), `wAddr` = index of the weight word `wq` it wants, the normalised stream (`outValid`, `outY`, `outLast`). -/
declare_signal_state RmsOut
  | ready : Bool := false
  | wAddr : BitVec 11 := 0#11
  | outValid : Bool := false
  | outY : BitVec 18 := 0#18
  | outLast : Bool := false

def rmsNormUnit (inW ssW : Nat)
    (inV : Signal dom Bool) (x : Signal dom (BitVec inW)) (inLast : Signal dom Bool)
    (eps : Signal dom (BitVec 24)) (wq : Signal dom (BitVec 19)) (idxOff shDelta : Nat := 0)
    : Signal dom RmsOut :=
  let st := Signal.loop (dom := dom)
    (α := BitVec 2 × (BitVec 11 × (BitVec 11 × (BitVec ssW × (BitVec 13 × (BitVec 5 × (BitVec 11 × (Bool × (Bool × (BitVec 40 × (Bool × (Bool × (BitVec 19 × (BitVec 18 × (Bool × (Bool × (BitVec 19 × (Bool × (BitVec 18 × Bool)))))))))))))))))))
    fun self =>
    let ph := Signal.fst self
    let _rest0 := Signal.snd self
    let cnt := Signal.fst _rest0
    let _rest1 := Signal.snd _rest0
    let nLast := Signal.fst _rest1
    let _rest2 := Signal.snd _rest1
    let ss := Signal.fst _rest2
    let _rest3 := Signal.snd _rest2
    let rr := Signal.fst _rest3
    let _rest4 := Signal.snd _rest3
    let e2 := Signal.fst _rest4
    let _rest5 := Signal.snd _rest4
    let eIdx := Signal.fst _rest5
    let _rest6 := Signal.snd _rest5
    let s1v := Signal.fst _rest6
    let _rest7 := Signal.snd _rest6
    let s1l := Signal.fst _rest7
    let _rest8 := Signal.snd _rest7
    let p2 := Signal.fst _rest8
    let _rest9 := Signal.snd _rest8
    let v2 := Signal.fst _rest9
    let _rest10 := Signal.snd _rest9
    let l2 := Signal.fst _rest10
    let _rest11 := Signal.snd _rest10
    let wqD1 := Signal.fst _rest11
    let _rest12 := Signal.snd _rest11
    let z3 := Signal.fst _rest12
    let _rest13 := Signal.snd _rest12
    let v3 := Signal.fst _rest13
    let _rest14 := Signal.snd _rest13
    let l3 := Signal.fst _rest14
    let _rest15 := Signal.snd _rest14
    let wqD2 := Signal.fst _rest15
    let _rest16 := Signal.snd _rest15
    let ov := Signal.fst _rest16
    let _rest17 := Signal.snd _rest16
    let oy := Signal.fst _rest17
    let _rest18 := Signal.snd _rest17
    let ol := _rest18
    let tt : Signal dom Bool := Signal.pure true
    let ff : Signal dom Bool := Signal.pure false
    let ph0 : Signal dom Bool := ph === (Signal.pure 0#2 : Signal dom (BitVec 2))
    let ph1 : Signal dom Bool := ph === (Signal.pure 1#2 : Signal dom (BitVec 2))
    let ph2 : Signal dom Bool := ph === (Signal.pure 2#2 : Signal dom (BitVec 2))
    -- load
    let ldAcc : Signal dom Bool := inV &&& ph0
    let lastAcc : Signal dom Bool := ldAcc &&& inLast
    -- x^2 as the exact inW x inW signed product (< 2^(2 inW - 2) + 1 <= 2^(ssW - 1), so zero-extending it to ssW bits is exact)
    let sq : Signal dom (BitVec ssW) := zx ssW (mulSS x x)
    let ssAdd : Signal dom (BitVec ssW) := ss + sq
    let ssTot : Signal dom (BitVec ssW) := ssAdd + zx ssW eps
    let ss' : Signal dom (BitVec ssW) := Signal.mux ldAcc (Signal.mux inLast (Signal.pure (BitVec.ofNat ssW 0) : Signal dom (BitVec ssW)) ssAdd) ss
    let cnt' : Signal dom (BitVec 11) := Signal.mux ldAcc (Signal.mux inLast (Signal.pure 0#11 : Signal dom (BitVec 11)) (cnt + (Signal.pure 1#11 : Signal dom (BitVec 11)))) cnt
    let nLast' : Signal dom (BitVec 11) := Signal.mux lastAcc cnt nLast
    -- rsqrt
    let rs := rsqrtUnit lastAcc (zx 48 ssTot) idxOff shDelta
    let rv : Signal dom Bool := NormInterpOut.valid rs
    let re : Signal dom (BitVec 6) := NormInterpOut.n rs
    let rrv : Signal dom (BitVec 13) := NormInterpOut.r rs
    let rr' : Signal dom (BitVec 13) := Signal.mux rv rrv rr
    let e2n : Signal dom (BitVec 5) := Signal.map (BitVec.extractLsb' 1 5 ·) re
    let e2' : Signal dom (BitVec 5) := Signal.mux rv e2n e2
    -- phase
    let eLast : Signal dom Bool := eIdx === nLast
    let ph' : Signal dom (BitVec 2) :=
      Signal.mux ph0 (Signal.mux lastAcc (Signal.pure 1#2 : Signal dom (BitVec 2)) ph)
        (Signal.mux ph1 (Signal.mux rv (Signal.pure 2#2 : Signal dom (BitVec 2)) ph)
          (Signal.mux (ph2 &&& eLast) (Signal.pure 0#2 : Signal dom (BitVec 2)) ph))
    -- buffer (write during load, read during emit)
    let mem : Signal dom (BitVec inW) := Signal.memory (addrWidth := 11) (dataWidth := inW) cnt x ldAcc eIdx
    let eIdx' : Signal dom (BitVec 11) :=
      Signal.mux ph2 (Signal.mux eLast (Signal.pure 0#11 : Signal dom (BitVec 11)) (eIdx + (Signal.pure 1#11 : Signal dom (BitVec 11)))) eIdx
    let s1v' := ph2
    let s1l' := ph2 &&& eLast
    -- c+1: product
    let p : Signal dom (BitVec 64) := sx 64 mem * zx 64 rr
    let p2' : Signal dom (BitVec 40) := Signal.map (BitVec.extractLsb' 0 40 ·) p
    let wqD1' := wq
    -- c+2: normalised z
    let p2s : Signal dom (BitVec 64) := sx 64 p2
    let e264 : Signal dom (BitVec 64) := zx 64 e2
    let four : Signal dom (BitVec 64) := (c64 4 : Signal dom (BitVec 64))
    let sPos : Signal dom Bool := Signal.ule four e264
    let z : Signal dom (BitVec 64) :=
      Signal.mux sPos (rshr64 p2s (e264 - four)) (p2s <<< (four - e264))
    let z3' : Signal dom (BitVec 18) := Signal.map (BitVec.extractLsb' 0 18 ·) z
    let wqD2' := wqD1
    -- c+3: weighted output
    let yy : Signal dom (BitVec 64) := rshr64 (sx 64 z3 * sx 64 wqD2) (c64 (18 + shDelta) : Signal dom (BitVec 64))
    let oy' : Signal dom (BitVec 18) := Signal.map (BitVec.extractLsb' 0 18 ·) (clamp64 18 yy)
    let ov' := v3
    let ol' := l3
    let v2' := s1v
    let l2' := s1l
    let v3' := v2
    let l3' := l2
    bundle2 (Signal.register 0#2 ph')
     (bundle2 (Signal.register 0#11 cnt')
      (bundle2 (Signal.register 0#11 nLast')
       (bundle2 (Signal.register 0 ss')
        (bundle2 (Signal.register 0#13 rr')
         (bundle2 (Signal.register 0#5 e2')
          (bundle2 (Signal.register 0#11 eIdx')
           (bundle2 (Signal.register false s1v')
            (bundle2 (Signal.register false s1l')
             (bundle2 (Signal.register 0#40 p2')
              (bundle2 (Signal.register false v2')
               (bundle2 (Signal.register false l2')
                (bundle2 (Signal.register 0#19 wqD1')
                 (bundle2 (Signal.register 0#18 z3')
                  (bundle2 (Signal.register false v3')
                   (bundle2 (Signal.register false l3')
                    (bundle2 (Signal.register 0#19 wqD2')
                     (bundle2 (Signal.register false ov')
                      (bundle2 (Signal.register 0#18 oy')
                       ((Signal.register false ol'))))))))))))))))))))
  let tt : Signal dom Bool := Signal.pure true
  let ph := Signal.fst st
  let _rest0 := Signal.snd st
  let _rest1 := Signal.snd _rest0
  let _rest2 := Signal.snd _rest1
  let _rest3 := Signal.snd _rest2
  let _rest4 := Signal.snd _rest3
  let _rest5 := Signal.snd _rest4
  let eIdx := Signal.fst _rest5
  let _rest6 := Signal.snd _rest5
  let _rest7 := Signal.snd _rest6
  let _rest8 := Signal.snd _rest7
  let _rest9 := Signal.snd _rest8
  let _rest10 := Signal.snd _rest9
  let _rest11 := Signal.snd _rest10
  let _rest12 := Signal.snd _rest11
  let _rest13 := Signal.snd _rest12
  let _rest14 := Signal.snd _rest13
  let _rest15 := Signal.snd _rest14
  let _rest16 := Signal.snd _rest15
  let ov := Signal.fst _rest16
  let _rest17 := Signal.snd _rest16
  let oy := Signal.fst _rest17
  let _rest18 := Signal.snd _rest17
  let ol := _rest18
  let ph0 : Signal dom Bool := ph === (Signal.pure 0#2 : Signal dom (BitVec 2))
  RmsOut.mk (ready := ph0) (wAddr := eIdx) (outValid := ov) (outY := oy) (outLast := ol)

/-- `RmsOut` as module ports. -/
structure RmsPins (dom : DomainConfig) where
  ready : Signal dom Bool
  wAddr : Signal dom (BitVec 11)
  outValid : Signal dom Bool
  outY : Signal dom (BitVec 18)
  outLast : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (RmsPins dom) dom := ⟨⟩

def rmsPins {dom : DomainConfig} (o : Signal dom RmsOut) : RmsPins dom :=
  { ready := RmsOut.ready o, wAddr := RmsOut.wAddr o, outValid := RmsOut.outValid o, outY := RmsOut.outY o, outLast := RmsOut.outLast o }

end Sparkle.IP.BitNet.Nonlinear
