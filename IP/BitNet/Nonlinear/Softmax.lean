/-
  BitNet nonlinear units — softmax + weighted value sum for one attention head (simulation), bit-exact against the
  softmax / PV part of `fxref.FX.step` (`rec_cfg()`):

      d_t = max(score) - score_t ;  e_t = exp(d_t)  (`expUnit`) ;  Z = sum e_t ;  (r, n) = recip(Z)  (`recipUnit`)
      w_t = rshr(e_t * a_v_t, 12) ;  acc_d = sum_t w_t * vq[t][d] ;  y_d = clamp16(rshr(rshr(acc_d * r, 12) * CV, 6 + n))

  Sequential, per head, T = tLast+1 keys (1..256) and HD = nD1+1 value dimensions (1..64):
    load   : T scores (15-bit signed, one per cycle, `inV`, `inLast` on the last) -> buffer S, running signed max.
    exp    : T cycles: S[t] -> d_t -> expUnit (latency 2) -> e_t -> buffer E, Z accumulates; at the last e_t Z goes to recipUnit.
    pv     : HD x T cycles, order d outer, t inner: the unit presents (kvT, kvD) = (t, d) at cycle c (registers only); the caller
             returns a_v_t (15-bit unsigned) and vq[t][d] (8-bit signed) at cycle c+1 (BSRAM read latency 1); E[t] is read in step.
             c+1: w = rshr(e*a_v, 12)   c+2: acc += w*vq   c+3: t1 = rshr(acc*r, 12) (at the last t of d)
             c+4: y_d = clamp16(rshr(t1*CV, 6 + n)), registered, visible at c+5.
  Outputs: ready (load phase, accepts a new head), kvT (8 bit), kvD (6 bit), outV, y (16 bit signed), outLast (last dimension).
  Domain: 1 <= T <= 256, 1 <= HD <= 64, score in [-2^14, 2^14-1] (so d < 2^15), a_v in [0, 2^14] (15 bit unsigned),
          vq in [-128, 127], new scores only while `ready`; nD1 (6 bit) constant during a head.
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

/- What `softmaxPVUnit` drives: `ready` (accepts input), `kvT` / `kvD` = the V-cache position / dimension it reads next (`vq` / `va` are the data for them),
the normalised result stream (`outValid`, `outY`, `outLast`). -/
declare_signal_state SmOut
  | ready : Bool := false
  | kvT : BitVec 8 := 0#8
  | kvD : BitVec 6 := 0#6
  | outValid : Bool := false
  | outY : BitVec 16 := 0#16
  | outLast : Bool := false

def softmaxPVUnit
    (inV : Signal dom Bool) (score : Signal dom (BitVec 15)) (inLast : Signal dom Bool)
    (nD1 : Signal dom (BitVec 6))
    (vq : Signal dom (BitVec 8)) (va : Signal dom (BitVec 15)) (idxOff shDelta : Nat := 0)
    : Signal dom SmOut :=
  let st := Signal.loop (dom := dom)
    (α := BitVec 3 × (BitVec 8 × (BitVec 8 × (BitVec 15 × (BitVec 8 × (Bool × (BitVec 8 × (BitVec 22 × (BitVec 13 × (BitVec 6 × (BitVec 8 × (BitVec 6 × (Bool × (Bool × (Bool × (Bool × (BitVec 16 × (BitVec 8 × (Bool × (Bool × (Bool × (Bool × (BitVec 30 × (Bool × (Bool × (BitVec 32 × (Bool × (Bool × (Bool × (BitVec 16 × Bool))))))))))))))))))))))))))))))
    fun self =>
    let ph := Signal.fst self
    let _rest0 := Signal.snd self
    let cnt := Signal.fst _rest0
    let _rest1 := Signal.snd _rest0
    let tLast := Signal.fst _rest1
    let _rest2 := Signal.snd _rest1
    let mx := Signal.fst _rest2
    let _rest3 := Signal.snd _rest2
    let ei := Signal.fst _rest3
    let _rest4 := Signal.snd _rest3
    let x1v := Signal.fst _rest4
    let _rest5 := Signal.snd _rest4
    let wcnt := Signal.fst _rest5
    let _rest6 := Signal.snd _rest5
    let zz := Signal.fst _rest6
    let _rest7 := Signal.snd _rest6
    let rcp := Signal.fst _rest7
    let _rest8 := Signal.snd _rest7
    let rn := Signal.fst _rest8
    let _rest9 := Signal.snd _rest8
    let pt := Signal.fst _rest9
    let _rest10 := Signal.snd _rest9
    let pd := Signal.fst _rest10
    let _rest11 := Signal.snd _rest10
    let q1v := Signal.fst _rest11
    let _rest12 := Signal.snd _rest11
    let q1f := Signal.fst _rest12
    let _rest13 := Signal.snd _rest12
    let q1l := Signal.fst _rest13
    let _rest14 := Signal.snd _rest13
    let q1d := Signal.fst _rest14
    let _rest15 := Signal.snd _rest14
    let w2 := Signal.fst _rest15
    let _rest16 := Signal.snd _rest15
    let vq2 := Signal.fst _rest16
    let _rest17 := Signal.snd _rest16
    let v2 := Signal.fst _rest17
    let _rest18 := Signal.snd _rest17
    let f2 := Signal.fst _rest18
    let _rest19 := Signal.snd _rest18
    let l2 := Signal.fst _rest19
    let _rest20 := Signal.snd _rest19
    let d2 := Signal.fst _rest20
    let _rest21 := Signal.snd _rest20
    let acc := Signal.fst _rest21
    let _rest22 := Signal.snd _rest21
    let v3 := Signal.fst _rest22
    let _rest23 := Signal.snd _rest22
    let d3 := Signal.fst _rest23
    let _rest24 := Signal.snd _rest23
    let t4 := Signal.fst _rest24
    let _rest25 := Signal.snd _rest24
    let v4 := Signal.fst _rest25
    let _rest26 := Signal.snd _rest25
    let d4 := Signal.fst _rest26
    let _rest27 := Signal.snd _rest26
    let ov := Signal.fst _rest27
    let _rest28 := Signal.snd _rest27
    let oy := Signal.fst _rest28
    let _rest29 := Signal.snd _rest28
    let ol := _rest29
    let ph0 : Signal dom Bool := ph === (Signal.pure 0#3 : Signal dom (BitVec 3))
    let ph1 : Signal dom Bool := ph === (Signal.pure 1#3 : Signal dom (BitVec 3))
    let ph2 : Signal dom Bool := ph === (Signal.pure 2#3 : Signal dom (BitVec 3))
    let ph3 : Signal dom Bool := ph === (Signal.pure 3#3 : Signal dom (BitVec 3))
    let ph4 : Signal dom Bool := ph === (Signal.pure 4#3 : Signal dom (BitVec 3))
    -- load
    let ldAcc : Signal dom Bool := inV &&& ph0
    let lastAcc : Signal dom Bool := ldAcc &&& inLast
    let first : Signal dom Bool := cnt === (Signal.pure 0#8 : Signal dom (BitVec 8))
    let gt : Signal dom Bool := Signal.slt mx score
    let mx' : Signal dom (BitVec 15) :=
      Signal.mux ldAcc (Signal.mux (first ||| gt) score mx) mx
    let cnt' : Signal dom (BitVec 8) :=
      Signal.mux ldAcc (Signal.mux inLast (Signal.pure 0#8 : Signal dom (BitVec 8)) (cnt + (Signal.pure 1#8 : Signal dom (BitVec 8)))) cnt
    let tLast' : Signal dom (BitVec 8) := Signal.mux lastAcc cnt tLast
    let memS : Signal dom (BitVec 15) := Signal.memory (addrWidth := 8) (dataWidth := 15) cnt score ldAcc ei
    -- exp pass: issue S[ei]; data + max -> d -> expUnit
    let eiLast : Signal dom Bool := ei === tLast
    let ei' : Signal dom (BitVec 8) :=
      Signal.mux ph1 (Signal.mux eiLast (Signal.pure 0#8 : Signal dom (BitVec 8)) (ei + (Signal.pure 1#8 : Signal dom (BitVec 8)))) (Signal.pure 0#8 : Signal dom (BitVec 8))
    let x1v' := ph1
    let d16 : Signal dom (BitVec 16) := sx 16 mx - sx 16 memS
    let d15 : Signal dom (BitVec 15) := Signal.map (BitVec.extractLsb' 0 15 ·) d16
    let ex := expUnit x1v d15 idxOff shDelta
    let ev : Signal dom Bool := ExpOut.valid ex
    let e : Signal dom (BitVec 14) := ExpOut.e ex
    let lastE : Signal dom Bool := ev &&& (wcnt === tLast)
    let wcnt' : Signal dom (BitVec 8) :=
      Signal.mux ev (Signal.mux lastE (Signal.pure 0#8 : Signal dom (BitVec 8)) (wcnt + (Signal.pure 1#8 : Signal dom (BitVec 8)))) wcnt
    let zNext : Signal dom (BitVec 22) := zz + zx 22 e
    let zz' : Signal dom (BitVec 22) :=
      Signal.mux ev (Signal.mux lastE (Signal.pure 0#22 : Signal dom (BitVec 22)) zNext) zz
    let memE : Signal dom (BitVec 14) := Signal.memory (addrWidth := 8) (dataWidth := 14) wcnt e ev pt
    -- reciprocal of Z
    let rc := recipUnit lastE zNext
    let cv : Signal dom Bool := NormInterpOut.valid rc
    let rnv : Signal dom (BitVec 6) := NormInterpOut.n rc
    let rrv : Signal dom (BitVec 13) := NormInterpOut.r rc
    let rcp' : Signal dom (BitVec 13) := Signal.mux cv rrv rcp
    let rn' : Signal dom (BitVec 6) := Signal.mux cv rnv rn
    -- pv pass issue
    let ptLast : Signal dom Bool := pt === tLast
    let pdLast : Signal dom Bool := pd === nD1
    let pt' : Signal dom (BitVec 8) :=
      Signal.mux ph3 (Signal.mux ptLast (Signal.pure 0#8 : Signal dom (BitVec 8)) (pt + (Signal.pure 1#8 : Signal dom (BitVec 8)))) (Signal.pure 0#8 : Signal dom (BitVec 8))
    let pd' : Signal dom (BitVec 6) :=
      Signal.mux ph3 (Signal.mux ptLast (pd + (Signal.pure 1#6 : Signal dom (BitVec 6))) pd) (Signal.pure 0#6 : Signal dom (BitVec 6))
    let q1v' := ph3
    let q1f' : Signal dom Bool := pt === (Signal.pure 0#8 : Signal dom (BitVec 8))
    let q1l' := ptLast
    let q1d' := ptLast &&& pdLast
    -- phase
    let ph' : Signal dom (BitVec 3) :=
      Signal.mux ph0 (Signal.mux lastAcc (Signal.pure 1#3 : Signal dom (BitVec 3)) ph)
        (Signal.mux ph1 (Signal.mux eiLast (Signal.pure 2#3 : Signal dom (BitVec 3)) ph)
          (Signal.mux ph2 (Signal.mux cv (Signal.pure 3#3 : Signal dom (BitVec 3)) ph)
            (Signal.mux ph3 (Signal.mux (ptLast &&& pdLast) (Signal.pure 4#3 : Signal dom (BitVec 3)) ph)
              (Signal.mux (v4 &&& d4) (Signal.pure 0#3 : Signal dom (BitVec 3)) ph))))
    -- c+1: w = rshr(e * a_v, 12)
    let wfull : Signal dom (BitVec 64) := rshr64 (zx 64 memE * zx 64 va) (c64 (12 + shDelta) : Signal dom (BitVec 64))
    let w2' : Signal dom (BitVec 16) := Signal.map (BitVec.extractLsb' 0 16 ·) wfull
    let vq2' := vq
    let v2' := q1v
    let f2' := q1f
    let l2' := q1l
    let d2' := q1d
    -- c+2: accumulate
    let prod : Signal dom (BitVec 64) := sx 64 w2 * sx 64 vq2
    let base : Signal dom (BitVec 64) := Signal.mux f2 (c64 0 : Signal dom (BitVec 64)) (sx 64 acc)
    let accN : Signal dom (BitVec 64) := base + prod
    let acc' : Signal dom (BitVec 30) := Signal.mux v2 (Signal.map (BitVec.extractLsb' 0 30 ·) accN) acc
    let v3' := v2 &&& l2
    let d3' := d2
    -- c+3: acc * r >> 12
    let t1 : Signal dom (BitVec 64) := rshr64 (sx 64 acc * zx 64 rcp) (c64 12 : Signal dom (BitVec 64))
    let t4' : Signal dom (BitVec 32) := Signal.map (BitVec.extractLsb' 0 32 ·) t1
    let v4' := v3
    let d4' := d3
    -- c+4: * CV >> (6 + n), clamp
    let pcv : Signal dom (BitVec 64) := sx 64 t4 * (c64 Tables.cvConst : Signal dom (BitVec 64))
    let sh : Signal dom (BitVec 64) := zx 64 rn + (c64 6 : Signal dom (BitVec 64))
    let yy : Signal dom (BitVec 64) := clamp64 16 (rshr64 pcv sh)
    let oy' : Signal dom (BitVec 16) := Signal.map (BitVec.extractLsb' 0 16 ·) yy
    let ov' := v4
    let ol' := v4 &&& d4
    bundle2 (Signal.register 0#3 ph')
     (bundle2 (Signal.register 0#8 cnt')
      (bundle2 (Signal.register 0#8 tLast')
       (bundle2 (Signal.register 0#15 mx')
        (bundle2 (Signal.register 0#8 ei')
         (bundle2 (Signal.register false x1v')
          (bundle2 (Signal.register 0#8 wcnt')
           (bundle2 (Signal.register 0#22 zz')
            (bundle2 (Signal.register 0#13 rcp')
             (bundle2 (Signal.register 0#6 rn')
              (bundle2 (Signal.register 0#8 pt')
               (bundle2 (Signal.register 0#6 pd')
                (bundle2 (Signal.register false q1v')
                 (bundle2 (Signal.register false q1f')
                  (bundle2 (Signal.register false q1l')
                   (bundle2 (Signal.register false q1d')
                    (bundle2 (Signal.register 0#16 w2')
                     (bundle2 (Signal.register 0#8 vq2')
                      (bundle2 (Signal.register false v2')
                       (bundle2 (Signal.register false f2')
                        (bundle2 (Signal.register false l2')
                         (bundle2 (Signal.register false d2')
                          (bundle2 (Signal.register 0#30 acc')
                           (bundle2 (Signal.register false v3')
                            (bundle2 (Signal.register false d3')
                             (bundle2 (Signal.register 0#32 t4')
                              (bundle2 (Signal.register false v4')
                               (bundle2 (Signal.register false d4')
                                (bundle2 (Signal.register false ov')
                                 (bundle2 (Signal.register 0#16 oy')
                                  ((Signal.register false ol')))))))))))))))))))))))))))))))
  let ph := Signal.fst st
  let _rest0 := Signal.snd st
  let _rest1 := Signal.snd _rest0
  let _rest2 := Signal.snd _rest1
  let _rest3 := Signal.snd _rest2
  let _rest4 := Signal.snd _rest3
  let _rest5 := Signal.snd _rest4
  let _rest6 := Signal.snd _rest5
  let _rest7 := Signal.snd _rest6
  let _rest8 := Signal.snd _rest7
  let _rest9 := Signal.snd _rest8
  let pt := Signal.fst _rest9
  let _rest10 := Signal.snd _rest9
  let pd := Signal.fst _rest10
  let _rest11 := Signal.snd _rest10
  let _rest12 := Signal.snd _rest11
  let _rest13 := Signal.snd _rest12
  let _rest14 := Signal.snd _rest13
  let _rest15 := Signal.snd _rest14
  let _rest16 := Signal.snd _rest15
  let _rest17 := Signal.snd _rest16
  let _rest18 := Signal.snd _rest17
  let _rest19 := Signal.snd _rest18
  let _rest20 := Signal.snd _rest19
  let _rest21 := Signal.snd _rest20
  let _rest22 := Signal.snd _rest21
  let _rest23 := Signal.snd _rest22
  let _rest24 := Signal.snd _rest23
  let _rest25 := Signal.snd _rest24
  let _rest26 := Signal.snd _rest25
  let _rest27 := Signal.snd _rest26
  let ov := Signal.fst _rest27
  let _rest28 := Signal.snd _rest27
  let oy := Signal.fst _rest28
  let _rest29 := Signal.snd _rest28
  let ol := _rest29
  let ph0 : Signal dom Bool := ph === (Signal.pure 0#3 : Signal dom (BitVec 3))
  SmOut.mk (ready := ph0) (kvT := pt) (kvD := pd) (outValid := ov) (outY := oy) (outLast := ol)

/-- `SmOut` as module ports. -/
structure SmPins (dom : DomainConfig) where
  ready : Signal dom Bool
  kvT : Signal dom (BitVec 8)
  kvD : Signal dom (BitVec 6)
  outValid : Signal dom Bool
  outY : Signal dom (BitVec 16)
  outLast : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (SmPins dom) dom := ⟨⟩

def smPins {dom : DomainConfig} (o : Signal dom SmOut) : SmPins dom :=
  { ready := SmOut.ready o, kvT := SmOut.kvT o, kvD := SmOut.kvD o, outValid := SmOut.outValid o, outY := SmOut.outY o, outLast := SmOut.outLast o }

end Sparkle.IP.BitNet.Nonlinear
