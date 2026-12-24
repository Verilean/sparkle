/-
  BitNet head engine — tiled ternary matrix-vector product with WIDE activations (Signal DSL).

  The output head of the fixed-point reference (`fxref.FX.step`: `acc = mm('embed.weight', h)`, `logit = clamp19(rshr(acc*M, k))`)
  multiplies the ternary embedding table with the 18-bit norm output `h` (NOT the int8 quantised activation of `BitLinear`), so
  `TiledLinear.lean` (int8 lanes, 20-bit accumulator, `P = acc*a`) cannot be used.  This engine is the same datapath with
  `AW`-bit signed activations per lane, a 32-bit accumulator and no `a` multiplier:

      acc   = sum_k  w[n,k] * h[k]                    (AW-bit signed activations, ternary weights; |acc| <= K * 2^(AW-1))
      out   = clamp_outW( (acc * M + 2^(k-1)) >>s k )  (M: 16-bit mantissa, k: shift, round half up)

  Weight stream / packing / interface contract are those of `TiledLinear.lean` (2-bit codes, 16 per word, row-major, ready/valid with
  `wReady` a function of registers only), except: no `aIn` port, `actData` = `AW*L` bits (lane i in bits `[AW*i+AW-1 : AW*i]`).
  Domain: AW <= 24, K * 2^(AW-1) < 2^31 (AW = 18: K <= 8192), L in {16, 8, 4, 1}, M < 2^16, k in 1..62, outW in 2..32,
  N*K/16 < 2^24, configuration constant during a run.  |acc * M| < 2^47 << 2^63.
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import Sparkle.Core.StateMacro
import IP.BitNet.BitLinear.TiledLinear
import IP.BitNet.SignalHelpers

namespace Sparkle.IP.BitNet.BitLinear

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.IP.BitNet.SignalHelpers

variable {dom : DomainConfig}

/-- One lane: ternary code × AW-bit signed activation → 32-bit signed contribution. -/
def headLane (AW : Nat) (code : Signal dom (BitVec 2)) (act : Signal dom (BitVec AW))
    : Signal dom (BitVec 32) :=
  let a32 : Signal dom (BitVec 32) := Signal.map (BitVec.signExtend 32 ·) act
  Signal.mux (code === (Signal.pure 0b10#2 : Signal dom (BitVec 2))) a32
    (Signal.mux (code === (Signal.pure 0b00#2 : Signal dom (BitVec 2)))
      (-a32) (Signal.pure 0#32 : Signal dom (BitVec 32)))

/-- Sum of the first `n` lanes (list-recursive so it reduces at elaboration time). -/
def headLanes (L AW : Nat) (w : Signal dom (BitVec (2 * L))) (x : Signal dom (BitVec (AW * L)))
    : List (Signal dom (BitVec 32)) :=
  (List.range L).map fun i =>
    headLane AW (Signal.map (BitVec.extractLsb' (2 * i) 2 ·) w)
                (Signal.map (BitVec.extractLsb' (AW * i) AW ·) x)

/-- Tiled ternary linear engine with `AW`-bit activations (head).

    * `L` lanes (divides 16) is the only elaboration-time parameter.
    * Layer shape and format are run-time inputs, constant during a run:
      `nM1` = N-1, `kwM1` = K/16-1, `totalW` = N*K/16 (words in the stream),
      `hiB` = 2^(outW-1)-1 (positive saturation bound; lower bound is -hiB-1),
      `mIn`/`kIn` = 16-bit mantissa and shift of the head (fxref `HEADM`).

    Output: the named bundle `LinOut` (`wReady actAddr outValid outData outRow busy cycles`). -/
def headLinear (L AW : Nat)
    (start : Signal dom Bool)
    (wValid : Signal dom Bool) (wData : Signal dom (BitVec 32))
    (actData : Signal dom (BitVec (AW * L)))
    (mIn : Signal dom (BitVec 16)) (kIn : Signal dom (BitVec 6))
    (nM1 : Signal dom (BitVec 16)) (kwM1 : Signal dom (BitVec 16))
    (totalW : Signal dom (BitVec 24)) (hiB : Signal dom (BitVec 32))
    : Signal dom LinOut :=
  let SUBS : Nat := 16 / L          -- chunks per word
  let lgSubs : Nat := Nat.log2 SUBS
  -- state: run × hv × wreg × wIn × sub × acnt × s2v × s2w × s2first × s2last × acc × d1v × P × d2v × ovalid × odata × orow × cyc
  let st := Signal.loop (dom := dom)
    (α := Bool × (Bool × (BitVec 32 × (BitVec 16 × (BitVec 5 × (BitVec 24 ×
          (Bool × (BitVec (2 * L) × (Bool × (Bool × (BitVec 32 × (Bool × (BitVec 40 ×
          (Bool × (Bool × (BitVec 32 × (BitVec 16 × BitVec 32)))))))))))))))))
    fun self =>
    let run    := Signal.fst self
    let r1     := Signal.snd self
    let hv   := Signal.fst r1
    let r2     := Signal.snd r1
    let wreg   := Signal.fst r2
    let r3     := Signal.snd r2
    let wIn    := Signal.fst r3
    let r4     := Signal.snd r3
    let sub    := Signal.fst r4
    let r5     := Signal.snd r4
    let acnt   := Signal.fst r5
    let r6     := Signal.snd r5
    let s2v    := Signal.fst r6
    let r7     := Signal.snd r6
    let s2w    := Signal.fst r7
    let r8     := Signal.snd r7
    let s2first := Signal.fst r8
    let r9     := Signal.snd r8
    let s2last := Signal.fst r9
    let r10    := Signal.snd r9
    let acc    := Signal.fst r10
    let r11    := Signal.snd r10
    let d1v    := Signal.fst r11
    let r12    := Signal.snd r11
    let pReg   := Signal.fst r12
    let r13    := Signal.snd r12
    let d2v    := Signal.fst r13
    let r14    := Signal.snd r13
    let ovalid := Signal.fst r14
    let r15    := Signal.snd r14
    let odata  := Signal.fst r15
    let r16    := Signal.snd r15
    let orow   := Signal.fst r16
    let cyc    := Signal.snd r16

    let tt : Signal dom Bool := Signal.pure true
    let ff : Signal dom Bool := Signal.pure false
    let startRun : Signal dom Bool := start &&& (~~~run)
    let lastSub : Signal dom Bool := sub === (Signal.pure (BitVec.ofNat 5 (SUBS - 1)) : Signal dom (BitVec 5))
    let wInLast : Signal dom Bool := wIn === kwM1
    let wInZero : Signal dom Bool := wIn === (Signal.pure 0#16 : Signal dom (BitVec 16))
    let subZero : Signal dom Bool := sub === (Signal.pure 0#5 : Signal dom (BitVec 5))
    let moreWords : Signal dom Bool := Signal.ult acnt totalW
    -- stage 0: word acceptance (ready depends on registers only)
    let ready : Signal dom Bool := run &&& moreWords &&& ((~~~hv) ||| lastSub)
    let accept : Signal dom Bool := ready &&& wValid
    let hv' : Signal dom Bool :=
      Signal.mux startRun ff (Signal.mux accept tt (hv &&& (~~~lastSub)))
    let wreg' := Signal.mux accept wData wreg
    let wInNext : Signal dom (BitVec 16) :=
      Signal.mux wInLast (Signal.pure 0#16 : Signal dom (BitVec 16)) (wIn + (Signal.pure 1#16 : Signal dom (BitVec 16)))
    let wIn' := Signal.mux startRun kwM1
                  (Signal.mux accept wInNext wIn)
    let sub' : Signal dom (BitVec 5) :=
      Signal.mux startRun (Signal.pure 0#5 : Signal dom (BitVec 5))
        (Signal.mux accept (Signal.pure 0#5 : Signal dom (BitVec 5))
          (Signal.mux hv
            (Signal.mux lastSub (Signal.pure 0#5 : Signal dom (BitVec 5)) (sub + (Signal.pure 1#5 : Signal dom (BitVec 5))))
            sub))
    let acnt' : Signal dom (BitVec 24) :=
      Signal.mux startRun (Signal.pure 0#24 : Signal dom (BitVec 24))
        (Signal.mux accept (acnt + (Signal.pure 1#24 : Signal dom (BitVec 24))) acnt)
    -- stage 1: issue (activation address = wIn*SUBS + sub), slice 2L weight bits
    let sub32 : Signal dom (BitVec 32) := Signal.map (BitVec.zeroExtend 32 ·) sub
    let shamt : Signal dom (BitVec 32) := sub32 * (Signal.pure (BitVec.ofNat 32 (2 * L)) : Signal dom (BitVec 32))
    let wsl : Signal dom (BitVec (2 * L)) :=
      Signal.map (BitVec.extractLsb' 0 (2 * L) ·) (wreg >>> shamt)
    let s2v' := hv
    let s2w' := wsl
    let s2first' := wInZero &&& subZero
    let s2last' := wInLast &&& lastSub
    -- stage 2: lane tree + accumulate
    let lanes := headLanes L AW s2w actData
    let lsum : Signal dom (BitVec 32) := treeReduce (· + ·) (Signal.pure 0#32 : Signal dom (BitVec 32)) lanes
    let base : Signal dom (BitVec 32) := Signal.mux s2first (Signal.pure 0#32 : Signal dom (BitVec 32)) acc
    let acc' := Signal.mux s2v (base + lsum) acc
    let d1v' := s2v &&& s2last
    -- stage 3: P = acc (no `a` multiplier)
    let acc40 : Signal dom (BitVec 40) := Signal.map (BitVec.signExtend 40 ·) acc
    let pReg' := Signal.mux d1v acc40 pReg
    let d2v' := d1v
    -- stage 4: out = clamp(rshr(P * M, k))
    -- P is the 32-bit signed dot (|acc| < 2^31 by the domain); P * M is the exact 48-bit product; the rounding add, the shift
    -- and the clamp run in 64 bits (the C simulation backend sign-extends an arithmetic shift only for the widths 8/16/32/64)
    let p32 : Signal dom (BitVec 32) := Signal.map (BitVec.extractLsb' 0 32 ·) pReg
    let prod : Signal dom (BitVec 48) := mulSU p32 mIn
    let p64 : Signal dom (BitVec 64) := Signal.map (BitVec.signExtend 64 ·) prod
    let k64 : Signal dom (BitVec 64) := Signal.map (BitVec.zeroExtend 64 ·) kIn
    let half : Signal dom (BitVec 64) :=
      (Signal.pure 1#64 : Signal dom (BitVec 64)) <<< (k64 - (Signal.pure 1#64 : Signal dom (BitVec 64)))
    let rs : Signal dom (BitVec 64) := Signal.ashr (p64 + half) k64
    let hiV : Signal dom (BitVec 64) := Signal.map (BitVec.signExtend 64 ·) hiB
    let loV : Signal dom (BitVec 64) := (~~~hiV)          -- -hi-1 = -2^(outW-1)
    let tooBig : Signal dom Bool := Signal.slt hiV rs
    let tooSmall : Signal dom Bool := Signal.slt rs loV
    let clamped : Signal dom (BitVec 64) := Signal.mux tooBig hiV (Signal.mux tooSmall loV rs)
    let odata' : Signal dom (BitVec 32) :=
      Signal.mux d2v (Signal.map (BitVec.extractLsb' 0 32 ·) clamped) odata
    let ovalid' := d2v
    let orow' : Signal dom (BitVec 16) :=
      Signal.mux startRun (Signal.pure 0#16 : Signal dom (BitVec 16))
        (Signal.mux ovalid (orow + (Signal.pure 1#16 : Signal dom (BitVec 16))) orow)
    let lastOut : Signal dom Bool :=
      ovalid &&& (orow === nM1)
    let run' := startRun ||| (run &&& (~~~lastOut))
    let cyc' : Signal dom (BitVec 32) :=
      Signal.mux startRun (Signal.pure 0#32 : Signal dom (BitVec 32))
        (Signal.mux run (cyc + (Signal.pure 1#32 : Signal dom (BitVec 32))) cyc)
    bundle2 (Signal.register false run')
     (bundle2 (Signal.register false hv')
      (bundle2 (Signal.register 0#32 wreg')
       (bundle2 (Signal.register 0#16 wIn')
        (bundle2 (Signal.register 0#5 sub')
         (bundle2 (Signal.register 0#24 acnt')
          (bundle2 (Signal.register false s2v')
           (bundle2 (Signal.register (0 : BitVec (2 * L)) s2w')
            (bundle2 (Signal.register false s2first')
             (bundle2 (Signal.register false s2last')
              (bundle2 (Signal.register 0#32 acc')
               (bundle2 (Signal.register false d1v')
                (bundle2 (Signal.register 0#40 pReg')
                 (bundle2 (Signal.register false d2v')
                  (bundle2 (Signal.register false ovalid')
                   (bundle2 (Signal.register 0#32 odata')
                    (bundle2 (Signal.register 0#16 orow') (Signal.register 0#32 cyc')))))))))))))))))
  -- unpack outputs
  let run    := Signal.fst st
  let r1     := Signal.snd st
  let hv   := Signal.fst r1
  let r2     := Signal.snd r1
  let r3     := Signal.snd r2
  let wIn    := Signal.fst r3
  let r4     := Signal.snd r3
  let sub    := Signal.fst r4
  let r5     := Signal.snd r4
  let acnt   := Signal.fst r5
  let r6     := Signal.snd r5
  let r7     := Signal.snd r6
  let r8     := Signal.snd r7
  let r9     := Signal.snd r8
  let r10    := Signal.snd r9
  let r11    := Signal.snd r10
  let r12    := Signal.snd r11
  let r13    := Signal.snd r12
  let r14    := Signal.snd r13
  let ovalid := Signal.fst r14
  let r15    := Signal.snd r14
  let odata  := Signal.fst r15
  let r16    := Signal.snd r15
  let orow   := Signal.fst r16
  let cyc    := Signal.snd r16
  let lastSub : Signal dom Bool := sub === (Signal.pure (BitVec.ofNat 5 (SUBS - 1)) : Signal dom (BitVec 5))
  let moreWords : Signal dom Bool := Signal.ult acnt totalW
  let ready : Signal dom Bool := run &&& moreWords &&& ((~~~hv) ||| lastSub)
  let wInS : Signal dom (BitVec 16) := wIn <<< (Signal.pure (BitVec.ofNat 16 lgSubs) : Signal dom (BitVec 16))
  let actAddr : Signal dom (BitVec 16) :=
    wInS + (Signal.map (BitVec.zeroExtend 16 ·) sub : Signal dom (BitVec 16))
  LinOut.mk (wReady := ready) (actAddr := actAddr) (outValid := ovalid) (outData := odata) (outRow := orow) (busy := run) (cycles := cyc)

end Sparkle.IP.BitNet.BitLinear
