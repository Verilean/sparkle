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
import IP.BitNet.ParamState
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

/- Inputs of `rmsNormUnit`, by name.  `RmsIn inW`: the vector stream (`valid`, element `x`, `last` on the final element).
   `RmsAux`: `eps` (the 24-bit epsilon) and `wq` = the norm weight word read at `RmsOut.wAddr` (one cycle later). -/
declare_param_state RmsIn (inW : Nat)
  | valid : Bool
  | x : BitVec inW
  | last : Bool

declare_signal_state RmsAux
  | eps : BitVec 24 := 0#24
  | wq : BitVec 19 := 0#19

declare_param_state RmsState (ssW : Nat)
  | ph : BitVec 2
  | cnt : BitVec 11
  | nLast : BitVec 11
  | ss : BitVec ssW
  | rr : BitVec 13
  | e2 : BitVec 5
  | eIdx : BitVec 11
  | s1v : Bool
  | s1l : Bool
  | p2 : BitVec 40
  | v2 : Bool
  | l2 : Bool
  | wqD1 : BitVec 19
  | z3 : BitVec 18
  | v3 : Bool
  | l3 : Bool
  | wqD2 : BitVec 19
  | ov : Bool
  | oy : BitVec 18
  | ol : Bool

def rmsNormUnit (inW ssW : Nat)
    (inp : Signal dom (RmsIn inW)) (aux : Signal dom RmsAux) (idxOff shDelta : Nat := 0)
    : Signal dom RmsOut :=
  let inV := RmsIn.valid inp
  let x := RmsIn.x inp
  let inLast := RmsIn.last inp
  let eps := RmsAux.eps aux
  let wq := RmsAux.wq aux
  let st := Signal.loop (dom := dom)
    (α := RmsState ssW)
    fun self =>
    let ph := RmsState.ph self
    let cnt := RmsState.cnt self
    let nLast := RmsState.nLast self
    let ss := RmsState.ss self
    let rr := RmsState.rr self
    let e2 := RmsState.e2 self
    let eIdx := RmsState.eIdx self
    let s1v := RmsState.s1v self
    let s1l := RmsState.s1l self
    let p2 := RmsState.p2 self
    let v2 := RmsState.v2 self
    let l2 := RmsState.l2 self
    let wqD1 := RmsState.wqD1 self
    let z3 := RmsState.z3 self
    let v3 := RmsState.v3 self
    let l3 := RmsState.l3 self
    let wqD2 := RmsState.wqD2 self
    let ov := RmsState.ov self
    let oy := RmsState.oy self
    let ol := RmsState.ol self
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
    RmsState.mk
      (ph := Signal.register 0#2 ph')
      (cnt := Signal.register 0#11 cnt')
      (nLast := Signal.register 0#11 nLast')
      (ss := Signal.register 0 ss')
      (rr := Signal.register 0#13 rr')
      (e2 := Signal.register 0#5 e2')
      (eIdx := Signal.register 0#11 eIdx')
      (s1v := Signal.register false s1v')
      (s1l := Signal.register false s1l')
      (p2 := Signal.register 0#40 p2')
      (v2 := Signal.register false v2')
      (l2 := Signal.register false l2')
      (wqD1 := Signal.register 0#19 wqD1')
      (z3 := Signal.register 0#18 z3')
      (v3 := Signal.register false v3')
      (l3 := Signal.register false l3')
      (wqD2 := Signal.register 0#19 wqD2')
      (ov := Signal.register false ov')
      (oy := Signal.register 0#18 oy')
      (ol := Signal.register false ol')
  let tt : Signal dom Bool := Signal.pure true
  let ph := RmsState.ph st
  let eIdx := RmsState.eIdx st
  let ov := RmsState.ov st
  let oy := RmsState.oy st
  let ol := RmsState.ol st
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
