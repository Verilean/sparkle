/-
  BitNet BitLinear — Tiled Ternary Linear Engine — Signal DSL

  Streams 2-bit packed ternary weights (32-bit words, 16 weights per word) from a
  memory model and multiplies them with an int8 activation vector held in a
  BSRAM-style buffer, `L` lanes per cycle, then applies the integer dequant of the
  fixed-point reference (`notes/bitnet-tang20k/fixedpoint/fxref.py`, `FX.blin`):

      acc = sum_k  w[n,k] * xq[k]                    (int8 x ternary, 20-bit signed; see domain below)
      P   = acc * a                                  (a = absmax of the layer input, 20-bit unsigned)
      out = clamp_outW( (P * M + 2^(k-1)) >>s k )    (M: 16-bit mantissa, k: shift, round half up)

  Weight packing (row-major, one weight row = one output neuron n, K weights):
      word j of row n holds k = 16j .. 16j+15; weight k = 16j+i is in bits [2i+1 : 2i]
      code 10 = +1, 01 = 0, 00 = -1 (11 is treated as 0)      (same codes as `Types.lean`)
      row n starts at word n*K/16; the stream is N*K/16 words in total.

  Datapath (per cycle, `L` lanes, L | 16, SUBS = 16/L chunks per word):
      stage 1  : word register -> activation address (chunk index), slice of 2L weight bits
      stage 2  : act data (1-cycle BSRAM latency) * ternary -> lane adder tree -> accumulate
      stage 3  : P = acc * a            stage 4: out = clamp(rshr(P * M, k))
  Weight stream is ready/valid: `wReady` depends only on registers, so a memory model with
  waits can drive `wValid` freely (no word is dropped).  No SDRAM controller here.

  Supported numerical domain (the engine equals `FX.blin` ON THIS DOMAIN ONLY; it is not a generic
  int32 / generic `FX.blin` implementation):
      K in {320, 1280}; lane count L in {16, 8, 4, 1} (all tested); N in 1..65536 with
      totalW = N*K/16 exactly (stream length; < 2^24); activations int8 in [-128, 127]
      (fxref quantises to [-127, 127], -128 is still covered); a < 2^20 (20-bit unsigned);
      M < 2^16 (16-bit unsigned); shift k in 1..62 (k = 0 would shift by -1); outW in 2..32;
      aIn/mIn/kIn/nM1/kwM1/totalW/hiB constant during a run (never changed while busy).
  Why a 20-bit accumulator suffices: |acc| <= K * 128 <= 1280 * 128 = 163,840 < 2^18 = 262,144, so the
      range [-163,840, +163,840] (negative endpoint: 1280 * (-128) = -163,840 >= -2^18) fits a 19-bit
      signed value (range -262,144 .. 262,143); 20 bits keep one bit of margin.  Every lane value
      (+-128 = 8-bit sign-extended) and every partial sum is bounded by the same figure.
      P = acc * a: |P| <= 163,840 * (2^20 - 1) < 2^38, fits the 40-bit signed P register;
      P * M: |P*M| < 2^38 * 2^16 = 2^54, plus the rounding half 2^(k-1) <= 2^61, fits 64 bits signed.
  Outside this domain the result is not defined (the test's validator rejects such configurations).

  Interface contract (all outputs are functions of registers only):
      inputs : start, wValid, wData, actData (L*8 bit, = buffer[actAddr of the previous cycle]),
               aIn (20), mIn (16), kIn (6)   (held constant during a run)
      outputs: wReady, actAddr (16), outValid, outData (32, sign-extended clamped value),
               outRow (16, row of outData), busy, cycles (32, busy-cycle counter)
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import Sparkle.Core.StateMacro
import IP.BitNet.ParamState
import Sparkle.Core.CircuitMonad
import IP.BitNet.SignalHelpers

namespace Sparkle.IP.BitNet.BitLinear

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.Core.StateMacro
open Sparkle.IP.BitNet.SignalHelpers

variable {dom : DomainConfig}

/-- One lane: ternary code × int8 activation → 20-bit signed contribution. -/
def tiledLane (code : Signal dom (BitVec 2)) (act : Signal dom (BitVec 8))
    : Signal dom (BitVec 20) :=
  let a20 : Signal dom (BitVec 20) := Signal.map (BitVec.signExtend 20 ·) act
  Signal.mux (code === (Signal.pure 0b10#2 : Signal dom (BitVec 2))) a20
    (Signal.mux (code === (Signal.pure 0b00#2 : Signal dom (BitVec 2)))
      (-a20) (Signal.pure 0#20 : Signal dom (BitVec 20)))

/-- Sum of the first `n` lanes (list-recursive so it reduces at elaboration time). -/
def tiledLanes (L : Nat) (w : Signal dom (BitVec (2 * L))) (x : Signal dom (BitVec (8 * L)))
    : List (Signal dom (BitVec 20)) :=
  (List.range L).map fun i =>
    tiledLane (Signal.map (BitVec.extractLsb' (2 * i) 2 ·) w)
              (Signal.map (BitVec.extractLsb' (8 * i) 8 ·) x)

/- What `tiledLinear` / `headLinear` drive, by name: `wReady` (a weight word is taken this cycle), `actAddr` (activation read address, half rows), the result stream
(`outValid`, `outData`, `outRow`), `busy` (a layer is running) and `cycles` (since start). -/
declare_signal_state LinOut
  | wReady : Bool := false
  | actAddr : BitVec 16 := 0#16
  | outValid : Bool := false
  | outData : BitVec 32 := 0#32
  | outRow : BitVec 16 := 0#16
  | busy : Bool := false
  | cycles : BitVec 32 := 0#32

/- Inputs of `tiledLinear` / `headLinear`, by name.
   `LinCmd`: `start` (one-cycle pulse that begins a layer) and the layer's dequant mantissa `m` (16 bit) and shift `k`.
   `WordIn`: the weight stream, `valid` / `data` (one 32-bit word = 16 packed weights), taken when `LinOut.wReady`.
   `LinShape`: constant during a run: `nM1` = N-1, `kwM1` = K/16-1, `totalW` = N*K/16 (words in the stream), `hiB` = 2^(outW-1)-1.
   `TiledAct L`: the activation side of `tiledLinear`: `data` = L int8 lanes read at `LinOut.actAddr` (one cycle later), `absmax` = the
   layer input's absmax `a` (20-bit unsigned). -/
declare_signal_state LinCmd
  | start : Bool := false
  | m : BitVec 16 := 0#16
  | k : BitVec 6 := 0#6

declare_signal_state WordIn
  | valid : Bool := false
  | data : BitVec 32 := 0#32

declare_signal_state LinShape
  | nM1 : BitVec 16 := 0#16
  | kwM1 : BitVec 16 := 0#16
  | totalW : BitVec 24 := 0#24
  | hiB : BitVec 32 := 0#32

declare_param_state TiledAct (L : Nat)
  | data : BitVec (8 * L)
  | absmax : BitVec 20

declare_param_state TiledState (L : Nat)
  | run : Bool
  | hv : Bool
  | wreg : BitVec 32
  | wIn : BitVec 16
  | sub : BitVec 5
  | acnt : BitVec 24
  | s2v : Bool
  | s2w : BitVec (2 * L)
  | s2first : Bool
  | s2last : Bool
  | acc : BitVec 20
  | d1v : Bool
  | pReg : BitVec 40
  | d2v : Bool
  | ovalid : Bool
  | odata : BitVec 32
  | orow : BitVec 16
  | cyc : BitVec 32

/-- Tiled ternary linear engine.

    * `L` lanes (divides 16) is the only elaboration-time parameter.
    * Layer shape and format are run-time inputs, constant during a run (`LinShape`):
      `nM1` = N-1, `kwM1` = K/16-1, `totalW` = N*K/16 (words in the stream),
      `hiB` = 2^(outW-1)-1 (positive saturation bound; lower bound is -hiB-1);
      `TiledAct.absmax` / `LinCmd.m` / `LinCmd.k` = absmax, 16-bit mantissa, shift of the layer (fxref `blin`).

    Inputs: the named bundles `LinCmd`, `WordIn` (weight stream), `TiledAct L` (activations), `LinShape`.
    Output: the named bundle `LinOut` (`wReady actAddr outValid outData outRow busy cycles`). -/
def tiledLinear (L : Nat)
    (cmd : Signal dom LinCmd) (w : Signal dom WordIn) (act : Signal dom (TiledAct L)) (shape : Signal dom LinShape)
    : Signal dom LinOut :=
  let start := LinCmd.start cmd
  let mIn := LinCmd.m cmd
  let kIn := LinCmd.k cmd
  let wValid := WordIn.valid w
  let wData := WordIn.data w
  let actData := TiledAct.data act
  let aIn := TiledAct.absmax act
  let nM1 := LinShape.nM1 shape
  let kwM1 := LinShape.kwM1 shape
  let totalW := LinShape.totalW shape
  let hiB := LinShape.hiB shape
  let SUBS : Nat := 16 / L          -- chunks per word
  let lgSubs : Nat := Nat.log2 SUBS
  -- state: run × hv × wreg × wIn × sub × acnt × s2v × s2w × s2first × s2last × acc × d1v × P × d2v × ovalid × odata × orow × cyc
  let st := Signal.loop (dom := dom)
    (α := TiledState L)
    fun self =>
    let run := TiledState.run self
    let hv := TiledState.hv self
    let wreg := TiledState.wreg self
    let wIn := TiledState.wIn self
    let sub := TiledState.sub self
    let acnt := TiledState.acnt self
    let s2v := TiledState.s2v self
    let s2w := TiledState.s2w self
    let s2first := TiledState.s2first self
    let s2last := TiledState.s2last self
    let acc := TiledState.acc self
    let d1v := TiledState.d1v self
    let pReg := TiledState.pReg self
    let d2v := TiledState.d2v self
    let ovalid := TiledState.ovalid self
    let odata := TiledState.odata self
    let orow := TiledState.orow self
    let cyc := TiledState.cyc self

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
    let lanes := tiledLanes L s2w actData
    let lsum : Signal dom (BitVec 20) := treeReduce (· + ·) (Signal.pure 0#20 : Signal dom (BitVec 20)) lanes
    let base : Signal dom (BitVec 20) := Signal.mux s2first (Signal.pure 0#20 : Signal dom (BitVec 20)) acc
    let acc' := Signal.mux s2v (base + lsum) acc
    let d1v' := s2v &&& s2last
    -- stage 3: P = acc * a   (20-bit signed x 20-bit unsigned, exact 40-bit product)
    let pReg' := Signal.mux d1v (mulSU acc aIn) pReg
    let d2v' := d1v
    -- stage 4: out = clamp(rshr(P * M, k)).  P*M is the exact 56-bit product; the rounding add, the shift and the clamp
    -- run in 64 bits (k up to 62; the C simulation backend sign-extends an arithmetic shift only for the widths 8/16/32/64)
    let prod : Signal dom (BitVec 56) := mulSU pReg mIn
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
    TiledState.mk
      (run := Signal.register false run')
      (hv := Signal.register false hv')
      (wreg := Signal.register 0#32 wreg')
      (wIn := Signal.register 0#16 wIn')
      (sub := Signal.register 0#5 sub')
      (acnt := Signal.register 0#24 acnt')
      (s2v := Signal.register false s2v')
      (s2w := Signal.register (0 : BitVec (2 * L)) s2w')
      (s2first := Signal.register false s2first')
      (s2last := Signal.register false s2last')
      (acc := Signal.register 0#20 acc')
      (d1v := Signal.register false d1v')
      (pReg := Signal.register 0#40 pReg')
      (d2v := Signal.register false d2v')
      (ovalid := Signal.register false ovalid')
      (odata := Signal.register 0#32 odata')
      (orow := Signal.register 0#16 orow')
      (cyc := Signal.register 0#32 cyc')
  -- unpack outputs
  let run := TiledState.run st
  let hv := TiledState.hv st
  let wIn := TiledState.wIn st
  let sub := TiledState.sub st
  let acnt := TiledState.acnt st
  let ovalid := TiledState.ovalid st
  let odata := TiledState.odata st
  let orow := TiledState.orow st
  let cyc := TiledState.cyc st
  let lastSub : Signal dom Bool := sub === (Signal.pure (BitVec.ofNat 5 (SUBS - 1)) : Signal dom (BitVec 5))
  let moreWords : Signal dom Bool := Signal.ult acnt totalW
  let ready : Signal dom Bool := run &&& moreWords &&& ((~~~hv) ||| lastSub)
  let wInS : Signal dom (BitVec 16) := wIn <<< (Signal.pure (BitVec.ofNat 16 lgSubs) : Signal dom (BitVec 16))
  let actAddr : Signal dom (BitVec 16) :=
    wInS + (Signal.map (BitVec.zeroExtend 16 ·) sub : Signal dom (BitVec 16))
  LinOut.mk (wReady := ready) (actAddr := actAddr) (outValid := ovalid) (outData := odata) (outRow := orow) (busy := run) (cycles := cyc)

/-- `LinOut` as module ports (one port per field). -/
structure LinPins (dom : DomainConfig) where
  wReady : Signal dom Bool
  actAddr : Signal dom (BitVec 16)
  outValid : Signal dom Bool
  outData : Signal dom (BitVec 32)
  outRow : Signal dom (BitVec 16)
  busy : Signal dom Bool
  cycles : Signal dom (BitVec 32)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (LinPins dom) dom := ⟨⟩

def linPins {dom : DomainConfig} (o : Signal dom LinOut) : LinPins dom :=
  { wReady := LinOut.wReady o, actAddr := LinOut.actAddr o, outValid := LinOut.outValid o, outData := LinOut.outData o, outRow := LinOut.outRow o, busy := LinOut.busy o, cycles := LinOut.cycles o }

end Sparkle.IP.BitNet.BitLinear
