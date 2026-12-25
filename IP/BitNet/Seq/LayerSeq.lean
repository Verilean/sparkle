/-
  BitNet layer sequencer (Signal DSL, simulation): one transformer token as a program of ops over the approved units.

  For every token the sequencer executes (see `Config.lean : mkOps`):
      weights of the globals, embedding row -> X;  per layer:
      RMSNorm(attn_norm) -> quantise -> Q / K / V (TiledLinear) -> RoPE (q, k) -> per-head quantise -> KV-cache append ->
      attention (q.k, softmax, weighted V) -> RMSNorm(subln) -> quantise -> O (TiledLinear) -> residual ->
      RMSNorm(ffn_norm) -> quantise -> up (TiledLinear) -> squared ReLU -> RMSNorm(ffn_subln) -> quantise -> down -> residual;
      then final RMSNorm, output head (`HeadLinear`, 18-bit activations) and argmax (lowest index wins).
  Every operation is the corresponding `fxref.FX.step` operation; all memories are BSRAM style (1-cycle registered read,
  write port driven from registers).  The weights arrive through an abstract weight port (see `Config.lean`):
      out: reqValid, reqBase, reqLen   (held until `reqAck`)        in: wValid, wData   out: wReady   (ready/valid word stream)
  `trV/trLayer/trTag/trIdx/trVal` is a one-record-per-cycle trace tap of every intermediate vector (tags in `Config.lean`);
  the test compares it with the fxref trace.  `dbgFault` is a test hook (0 = off): 1 skip the attention residual, 2 skip the FFN
  residual, 3 suppress the KV-cache append (stale entries; with `kvExt`: no KV write requests), 4 (kvExt) the K row is written one row too far,
  5 (kvExt) the V row write is dropped.  Inputs: startTok / tokIn / selfFeed (use the previous argmax) / seqReset.
  Domain: positions < MAXPOS <= 256, 16-bit memory addresses (rowW etc. must stay < 65536), D % 16 = 0, FFN % 16 = 0, head size 40
  (the RoPE ROM of `Nonlinear/Units.lean`), softmax unit limits (T <= 256, HD <= 64).
-/

import Sparkle.Core.Signal
import Sparkle.Core.Domain
import Sparkle.Core.StateMacro
import Sparkle.Core.CircuitMonad
import IP.BitNet.SignalHelpers
import IP.BitNet.ParamState
import IP.BitNet.Nonlinear.Common
import IP.BitNet.Nonlinear.Units
import IP.BitNet.Nonlinear.RmsNorm
import IP.BitNet.Nonlinear.Softmax
import IP.BitNet.BitLinear.TiledLinear
import IP.BitNet.BitLinear.HeadLinear
import IP.BitNet.Seq.Config

set_option linter.unusedVariables false

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Signal
open Sparkle.Core.Domain
open Sparkle.Core.StateMacro
open Sparkle.IP.BitNet.SignalHelpers
open Sparkle.IP.BitNet.Nonlinear
open Sparkle.IP.BitNet.BitLinear

variable {dom : DomainConfig}


def K (w n : Nat) : Signal dom (BitVec w) := Signal.pure (BitVec.ofNat w n)
def sl (lo w : Nat) (x : Signal dom (BitVec n)) : Signal dom (BitVec w) := Signal.map (BitVec.extractLsb' lo w ·) x

/-- OR of lanes `x_i << (step*i)` (concatenation of equal-width banks). -/
@[reducible] def catAt {n : Nat} (W step : Nat) : Nat → List (Signal dom (BitVec n)) → Signal dom (BitVec W)
  | _, [] => K W 0
  | i, s :: rest => (zx W s <<< (K W (step * i) : Signal dom (BitVec W))) ||| catAt W step (i + 1) rest

/-- Memory of `words` words (2^(aw-1) < words <= 2^aw) of 32 bit as TWO memories: the lower 2^(aw-1) words and the rest (`awH` address bits), each with
    the address width it needs.  A single `aw`-bit-address memory would occupy a block RAM for every 2^aw / 16 words (the on-chip K / V head
    buffers: 2,560 words of 32 bit are 5 blocks of 512 words, not 8).  Same behaviour as one memory: the read data of address `ra` appears one cycle later. -/
def splitMem32 (aw awH : Nat) (wa : Signal dom (BitVec aw)) (wd : Signal dom (BitVec 32)) (we : Signal dom Bool)
    (ra : Signal dom (BitVec aw)) : Signal dom (BitVec 32) :=
  let wHi : Signal dom Bool := (sl (aw - 1) 1 wa) === (K 1 1 : Signal dom (BitVec 1))
  let rHi : Signal dom Bool := (sl (aw - 1) 1 ra) === (K 1 1 : Signal dom (BitVec 1))
  let lo : Signal dom (BitVec 32) := Signal.memory (addrWidth := aw - 1) (dataWidth := 32) (sl 0 (aw - 1) wa) wd (we &&& (~~~wHi)) (sl 0 (aw - 1) ra)
  let hi : Signal dom (BitVec 32) := Signal.memory (addrWidth := awH) (dataWidth := 32) (sl 0 awH wa) wd (we &&& wHi) (sl 0 awH ra)
  Signal.mux (Signal.register false rHi) hi lo

/-- Byte `lane` (little endian) of a 32-bit word. -/
def laneSel (w : Signal dom (BitVec 32)) (lane : Signal dom (BitVec 2)) : Signal dom (BitVec 8) :=
  Signal.mux (lane === (K 2 0 : Signal dom (BitVec 2))) (sl 0 8 w)
    (Signal.mux (lane === (K 2 1 : Signal dom (BitVec 2))) (sl 8 8 w)
      (Signal.mux (lane === (K 2 2 : Signal dom (BitVec 2))) (sl 16 8 w) (sl 24 8 w)))

/-- Priority mux over a list of conditions (first true wins). -/
@[reducible] def pickL {α : Type} : List (Signal dom Bool) → List (Signal dom α) → Signal dom α → Signal dom α
  | c :: cs, v :: vs, d => Signal.mux c v (pickL cs vs d)
  | _, _, d => d

@[reducible] def orL : List (Signal dom Bool) → Signal dom Bool
  | [] => Signal.pure false
  | c :: cs => c ||| orL cs


-- State of the local loops in `layerSeqKV` (carried through `Signal.loop` as one named bundle each).
declare_param_state BanksLoop
  | bankData : BitVec 288
  | tl : LinOut
  | hd : LinOut
  | selHi : Bool

declare_param_state RmsLoop
  | wq : BitVec 19
  | unit : RmsOut

declare_param_state SmLoop
  | vq : BitVec 8
  | va : BitVec 15
  | unit : SmOut

declare_signal_state SeqState
  | pc : BitVec 6 := 0#6
  | layer : BitVec 4 := 0#4
  | pos : BitVec 8 := 0#8
  | lwb : BitVec 24 := 0#24
  | tokReg : BitVec 16 := 0#16
  | busy : Bool := false
  | go : Bool := false
  | doneP : Bool := false
  | cyc : BitVec 32 := 0#32
  | tokV : Bool := false
  | wlSt : BitVec 2 := 0#2
  | wlCnt : BitVec 24 := 0#24
  | wlLen : BitVec 24 := 0#24
  | wlBase : BitVec 24 := 0#24
  | hdrPend : Bool := false
  | mvStart : Bool := false
  | hdStart : Bool := false
  | mReg : BitVec 16 := 0#16
  | kReg : BitVec 6 := 0#6
  | embs : BitVec 32 := 0#32
  | headM : BitVec 16 := 0#16
  | headK : BitVec 6 := 0#6
  | ew : BitVec 32 := 0#32
  | ewN : BitVec 5 := 0#5
  | eIdx : BitVec 16 := 0#16
  | aX : BitVec 20 := 0#20
  | xwE : Bool := false
  | xwA : BitVec 16 := 0#16
  | xwD : BitVec 19 := 0#19
  | ywE : Bool := false
  | ywA : BitVec 16 := 0#16
  | ywD : BitVec 16 := 0#16
  | rv1 : Bool := false
  | rrow1 : BitVec 16 := 0#16
  | rdat1 : BitVec 32 := 0#32
  | rfAct : Bool := false
  | rfI : BitVec 16 := 0#16
  | fv1 : Bool := false
  | fl1 : Bool := false
  | rmsOi : BitVec 16 := 0#16
  | rmsFin : Bool := false
  | rcnt : BitVec 16 := 0#16
  | bwE : Bool := false
  | bwA : BitVec 16 := 0#16
  | bwD : BitVec 18 := 0#18
  | xqE : Bool := false
  | xqA : BitVec 16 := 0#16
  | xqB : BitVec 4 := 0#4
  | xqD : BitVec 18 := 0#18
  | qqE : Bool := false
  | qqA : BitVec 16 := 0#16
  | qqD : BitVec 8 := 0#8
  | kqE : Bool := false
  | vqE : Bool := false
  | kvA : BitVec 16 := 0#16
  | kvD : BitVec 8 := 0#8
  | saE : Bool := false
  | kaE : Bool := false
  | vaE : Bool := false
  | sAq : BitVec 16 := 0#16
  | sAkv : BitVec 16 := 0#16
  | sD : BitVec 15 := 0#15
  | qSt : BitVec 3 := 0#3
  | qI : BitVec 16 := 0#16
  | qGi : BitVec 8 := 0#8
  | qBase : BitVec 16 := 0#16
  | qMax : BitVec 20 := 0#20
  | qR : BitVec 13 := 0#13
  | qN : BitVec 6 := 0#6
  | p1v : Bool := false
  | p2v : Bool := false
  | p2l : Bool := false
  | p2i : BitVec 16 := 0#16
  | rpSt : BitVec 3 := 0#3
  | rpH : BitVec 8 := 0#8
  | rpBase : BitVec 16 := 0#16
  | rpJ : BitVec 8 := 0#8
  | ra1 : BitVec 15 := 0#15
  | ro2 : BitVec 15 := 0#15
  | atSt : BitVec 4 := 0#4
  | atH : BitVec 8 := 0#8
  | atT : BitVec 8 := 0#8
  | atD : BitVec 8 := 0#8
  | acc : BitVec 32 := 0#32
  | aq : BitVec 15 := 0#15
  | ka : BitVec 15 := 0#15
  | dv1 : Bool := false
  | yi : BitVec 16 := 0#16
  | bestV : BitVec 32 := 0#32
  | bestI : BitVec 16 := 0#16
  | tokOutR : BitVec 16 := 0#16
  | trV : Bool := false
  | trLayer : BitVec 4 := 0#4
  | trTag : BitVec 6 := 0#6
  | trIdx : BitVec 16 := 0#16
  | trVal : BitVec 32 := 0#32
  | wReadyO : Bool := false
  | rmsReadyO : Bool := false
  | kvGo : Bool := false
  | kvBusy : Bool := false
  | kvJob : BitVec 2 := 0#2
  | kvPh : BitVec 2 := 0#2
  | kvCnt : BitVec 24 := 0#24
  | kvFin : Bool := false
  | ldW : BitVec 5 := 0#5
  | ldRow : BitVec 8 := 0#8
  | ldAddr : BitVec 12 := 0#12
  | kbE : Bool := false
  | vbE : Bool := false
  | kaBE : Bool := false
  | vaBE : Bool := false
  | ldWA : BitVec 12 := 0#12
  | ldWD : BitVec 32 := 0#32
  | ldSA : BitVec 8 := 0#8
  | ldSD : BitVec 15 := 0#15
  | kvStat : BitVec 3 := 0#3
  | kLn : BitVec 2 := 0#2
  | kvReqVO : Bool := false
  | kvReqWO : Bool := false
  | kvReqAO : BitVec 24 := 0#24
  | kvReqLO : BitVec 24 := 0#24
  | kvRRdyO : Bool := false
  | kvWVO : Bool := false
  | kvWDO : BitVec 32 := 0#32

/- Everything the layer sequencer drives, by name.
   Weight port (to `weightBind`): `reqValid` with `reqBase` / `reqLen` (32-bit words) and for a matrix-vector tensor `reqHasHdr` / `reqHdr` (the scale-record word of the
   header); `wReady` = the sequencer takes a stream word.
   Trace port: `trV` with `trLayer trTag trIdx trVal`; token port: `tokV` with `tokOut`; `busy`, `pc`, `layer`, `cycles` (since the token start), `rmsReady`.
   KV port (to `kvPort`; idle when `cfg.kvExt = false`): `kvReqValid` / `kvReqWrite` with `kvAddr` / `kvLen` (words), `kvRReady` (read stream accepted), `kvWValid` / `kvWData`
   (write word, taken when `kvWReady`), `kvStatus` (3 bit; bit 0: context full, the KV write was skipped). -/
declare_signal_state SeqOut
  | reqHasHdr : Bool := false
  | reqHdr : BitVec 24 := 0#24
  | reqValid : Bool := false
  | reqBase : BitVec 24 := 0#24
  | reqLen : BitVec 24 := 0#24
  | wReady : Bool := false
  | trV : Bool := false
  | trLayer : BitVec 4 := 0#4
  | trTag : BitVec 6 := 0#6
  | trIdx : BitVec 16 := 0#16
  | trVal : BitVec 32 := 0#32
  | tokV : Bool := false
  | tokOut : BitVec 16 := 0#16
  | busy : Bool := false
  | pc : BitVec 6 := 0#6
  | layer : BitVec 4 := 0#4
  | cycles : BitVec 32 := 0#32
  | rmsReady : Bool := false
  | kvReqValid : Bool := false
  | kvReqWrite : Bool := false
  | kvAddr : BitVec 24 := 0#24
  | kvLen : BitVec 24 := 0#24
  | kvRReady : Bool := false
  | kvWValid : Bool := false
  | kvWData : BitVec 32 := 0#32
  | kvStatus : BitVec 3 := 0#3

/- The host's command to the sequencer: `startTok` (start one token), `tokIn` (its id unless `selfFeed`: then the last generated token),
   `seqReset` (back to position 0), `dbgFault` (fault injection for the tests; 0 = none). -/
declare_signal_state HostCmd
  | startTok : Bool := false
  | tokIn : BitVec 16 := 0#16
  | selfFeed : Bool := false
  | seqReset : Bool := false
  | dbgFault : BitVec 3 := 0#3

/- The weight stream into the sequencer (from `weightBind`): `ack` = the request was taken, `valid` / `data` = a stream word (taken when `SeqOut.wReady`). -/
declare_signal_state SeqWeightIn
  | ack : Bool := false
  | valid : Bool := false
  | data : BitVec 32 := 0#32

/- The KV port's response (from `kvPort` / the SDRAM controller): `ack` = the KV request was taken, `rValid` / `rData` = a read word (taken when
   `SeqOut.kvRReady`), `wReady` = write FIFO space (a word is taken when `SeqOut.kvWValid && wReady`). -/
declare_signal_state SeqKvIn
  | ack : Bool := false
  | rValid : Bool := false
  | rData : BitVec 32 := 0#32
  | wReady : Bool := false

set_option maxRecDepth 100000 in
/-- The layer sequencer with the KV port.  Output: the named bundle `SeqOut` (weight port, trace / token / status, KV port).
    Inputs: the named bundles `HostCmd` (host command), `SeqWeightIn` (weight stream) and `SeqKvIn` (KV port response).
    With `cfg.kvExt = false` the KV port is idle and the KV cache is the sequencer's internal memory (the old behaviour). -/
def layerSeqKV (cfg : SeqCfg)
    (host : Signal dom HostCmd) (w : Signal dom SeqWeightIn) (kv : Signal dom SeqKvIn)
    : Signal dom SeqOut :=
  let startTok := HostCmd.startTok host
  let tokIn := HostCmd.tokIn host
  let selfFeed := HostCmd.selfFeed host
  let seqReset := HostCmd.seqReset host
  let dbgFault := HostCmd.dbgFault host
  let reqAck := SeqWeightIn.ack w
  let wValid := SeqWeightIn.valid w
  let wData := SeqWeightIn.data w
  let kvAck := SeqKvIn.ack kv
  let kvRValid := SeqKvIn.rValid kv
  let kvRData := SeqKvIn.rData kv
  let kvWReady := SeqKvIn.wReady kv
  let ops := mkOps cfg
  let st := Signal.loop (dom := dom) (α := SeqState) fun self =>
    let pc := SeqState.pc self
    let layer := SeqState.layer self
    let pos := SeqState.pos self
    let lwb := SeqState.lwb self
    let tokReg := SeqState.tokReg self
    let busy := SeqState.busy self
    let go := SeqState.go self
    let doneP := SeqState.doneP self
    let cyc := SeqState.cyc self
    let tokV := SeqState.tokV self
    let wlSt := SeqState.wlSt self
    let wlCnt := SeqState.wlCnt self
    let wlLen := SeqState.wlLen self
    let wlBase := SeqState.wlBase self
    let hdrPend := SeqState.hdrPend self
    let mvStart := SeqState.mvStart self
    let hdStart := SeqState.hdStart self
    let mReg := SeqState.mReg self
    let kReg := SeqState.kReg self
    let embs := SeqState.embs self
    let headM := SeqState.headM self
    let headK := SeqState.headK self
    let ew := SeqState.ew self
    let ewN := SeqState.ewN self
    let eIdx := SeqState.eIdx self
    let aX := SeqState.aX self
    let xwE := SeqState.xwE self
    let xwA := SeqState.xwA self
    let xwD := SeqState.xwD self
    let ywE := SeqState.ywE self
    let ywA := SeqState.ywA self
    let ywD := SeqState.ywD self
    let rv1 := SeqState.rv1 self
    let rrow1 := SeqState.rrow1 self
    let rdat1 := SeqState.rdat1 self
    let rfAct := SeqState.rfAct self
    let rfI := SeqState.rfI self
    let fv1 := SeqState.fv1 self
    let fl1 := SeqState.fl1 self
    let rmsOi := SeqState.rmsOi self
    let rmsFin := SeqState.rmsFin self
    let rcnt := SeqState.rcnt self
    let bwE := SeqState.bwE self
    let bwA := SeqState.bwA self
    let bwD := SeqState.bwD self
    let xqE := SeqState.xqE self
    let xqA := SeqState.xqA self
    let xqB := SeqState.xqB self
    let xqD := SeqState.xqD self
    let qqE := SeqState.qqE self
    let qqA := SeqState.qqA self
    let qqD := SeqState.qqD self
    let kqE := SeqState.kqE self
    let vqE := SeqState.vqE self
    let kvA := SeqState.kvA self
    let kvD := SeqState.kvD self
    let saE := SeqState.saE self
    let kaE := SeqState.kaE self
    let vaE := SeqState.vaE self
    let sAq := SeqState.sAq self
    let sAkv := SeqState.sAkv self
    let sD := SeqState.sD self
    let qSt := SeqState.qSt self
    let qI := SeqState.qI self
    let qGi := SeqState.qGi self
    let qBase := SeqState.qBase self
    let qMax := SeqState.qMax self
    let qR := SeqState.qR self
    let qN := SeqState.qN self
    let p1v := SeqState.p1v self
    let p2v := SeqState.p2v self
    let p2l := SeqState.p2l self
    let p2i := SeqState.p2i self
    let rpSt := SeqState.rpSt self
    let rpH := SeqState.rpH self
    let rpBase := SeqState.rpBase self
    let rpJ := SeqState.rpJ self
    let ra1 := SeqState.ra1 self
    let ro2 := SeqState.ro2 self
    let atSt := SeqState.atSt self
    let atH := SeqState.atH self
    let atT := SeqState.atT self
    let atD := SeqState.atD self
    let acc := SeqState.acc self
    let aq := SeqState.aq self
    let ka := SeqState.ka self
    let dv1 := SeqState.dv1 self
    let yi := SeqState.yi self
    let bestV := SeqState.bestV self
    let bestI := SeqState.bestI self
    let tokOutR := SeqState.tokOutR self
    let trV := SeqState.trV self
    let trLayer := SeqState.trLayer self
    let trTag := SeqState.trTag self
    let trIdx := SeqState.trIdx self
    let trVal := SeqState.trVal self
    let wReadyO := SeqState.wReadyO self
    let rmsReadyO := SeqState.rmsReadyO self
    let kvGo := SeqState.kvGo self
    let kvBusy := SeqState.kvBusy self
    let kvJob := SeqState.kvJob self
    let kvPh := SeqState.kvPh self
    let kvCnt := SeqState.kvCnt self
    let kvFin := SeqState.kvFin self
    let ldW := SeqState.ldW self
    let ldRow := SeqState.ldRow self
    let ldAddr := SeqState.ldAddr self
    let kbE := SeqState.kbE self
    let vbE := SeqState.vbE self
    let kaBE := SeqState.kaBE self
    let vaBE := SeqState.vaBE self
    let ldWA := SeqState.ldWA self
    let ldWD := SeqState.ldWD self
    let ldSA := SeqState.ldSA self
    let ldSD := SeqState.ldSD self
    let kvStat := SeqState.kvStat self
    let kLn := SeqState.kLn self
    let pc' := pc
    let layer' := layer
    let pos' := pos
    let lwb' := lwb
    let tokReg' := tokReg
    let busy' := busy
    let go' := go
    let doneP' := doneP
    let cyc' := cyc
    let tokV' := tokV
    let wlSt' := wlSt
    let wlCnt' := wlCnt
    let wlLen' := wlLen
    let wlBase' := wlBase
    let hdrPend' := hdrPend
    let mvStart' := mvStart
    let hdStart' := hdStart
    let mReg' := mReg
    let kReg' := kReg
    let embs' := embs
    let headM' := headM
    let headK' := headK
    let ew' := ew
    let ewN' := ewN
    let eIdx' := eIdx
    let aX' := aX
    let xwE' := xwE
    let xwA' := xwA
    let xwD' := xwD
    let ywE' := ywE
    let ywA' := ywA
    let ywD' := ywD
    let rv1' := rv1
    let rrow1' := rrow1
    let rdat1' := rdat1
    let rfAct' := rfAct
    let rfI' := rfI
    let fv1' := fv1
    let fl1' := fl1
    let rmsOi' := rmsOi
    let rmsFin' := rmsFin
    let rcnt' := rcnt
    let bwE' := bwE
    let bwA' := bwA
    let bwD' := bwD
    let xqE' := xqE
    let xqA' := xqA
    let xqB' := xqB
    let xqD' := xqD
    let qqE' := qqE
    let qqA' := qqA
    let qqD' := qqD
    let kqE' := kqE
    let vqE' := vqE
    let kvA' := kvA
    let kvD' := kvD
    let saE' := saE
    let kaE' := kaE
    let vaE' := vaE
    let sAq' := sAq
    let sAkv' := sAkv
    let sD' := sD
    let qSt' := qSt
    let qI' := qI
    let qGi' := qGi
    let qBase' := qBase
    let qMax' := qMax
    let qR' := qR
    let qN' := qN
    let p1v' := p1v
    let p2v' := p2v
    let p2l' := p2l
    let p2i' := p2i
    let rpSt' := rpSt
    let rpH' := rpH
    let rpBase' := rpBase
    let rpJ' := rpJ
    let ra1' := ra1
    let ro2' := ro2
    let atSt' := atSt
    let atH' := atH
    let atT' := atT
    let atD' := atD
    let acc' := acc
    let aq' := aq
    let ka' := ka
    let dv1' := dv1
    let yi' := yi
    let bestV' := bestV
    let bestI' := bestI
    let tokOutR' := tokOutR
    let trV' := trV
    let trLayer' := trLayer
    let trTag' := trTag
    let trIdx' := trIdx
    let trVal' := trVal
    let kvGo' := kvGo
    let kvBusy' := kvBusy
    let kvJob' := kvJob
    let kvPh' := kvPh
    let kvCnt' := kvCnt
    let kvFin' := kvFin
    let ldW' := ldW
    let ldRow' := ldRow
    let ldAddr' := ldAddr
    let kbE' := kbE
    let vbE' := vbE
    let kaBE' := kaBE
    let vaBE' := vaBE
    let ldWA' := ldWA
    let ldWD' := ldWD
    let ldSA' := ldSA
    let ldSD' := ldSD
    let kvStat' := kvStat
    let tt : Signal dom Bool := Signal.pure true
    let ff : Signal dom Bool := Signal.pure false
    let HD := cfg.HD
    let half := cfg.HD / 2
    let HD4 := cfg.HD / 4
    -- KV cache through SDRAM (`cfg.kvExt`): a constant select between the internal-memory path (old) and the SDRAM / head-buffer path
    let extC : Signal dom Bool := Signal.pure cfg.kvExt
    -- ---------------------------------------------------------------------------------------------
    -- op decode (ROM indexed by pc)
    -- ---------------------------------------------------------------------------------------------
    let opKind : Signal dom (BitVec 4) := lutList 4 pc 0 (ops.map (·.kind))
    let opBase : Signal dom (BitVec 24) := lutList 24 pc 0 (ops.map (·.base))
    let opRel : Signal dom Bool := (lutList 1 pc 0 (ops.map (·.rel))) === (K 1 1 : Signal dom (BitVec 1))
    let opLen : Signal dom (BitVec 24) := lutList 24 pc 0 (ops.map (·.len))
    let opNM1 : Signal dom (BitVec 16) := lutList 16 pc 0 (ops.map (·.nM1))
    let opKwM1 : Signal dom (BitVec 16) := lutList 16 pc 0 (ops.map (·.kwM1))
    let opTotalW : Signal dom (BitVec 24) := lutList 24 pc 0 (ops.map (·.totalW))
    let opHiB : Signal dom (BitVec 32) := lutList 32 pc 0 (ops.map (·.hiB))
    let opN : Signal dom (BitVec 16) := lutList 16 pc 0 (ops.map (·.n))
    let opEps : Signal dom (BitVec 24) := lutList 24 pc 0 (ops.map (·.eps))
    let opTag : Signal dom (BitVec 6) := lutList 6 pc 0 (ops.map (·.tag))
    let opArg : Signal dom (BitVec 4) := lutList 4 pc 0 (ops.map (·.arg))
    let isK : Nat → Signal dom Bool := fun n => opKind === (K 4 n : Signal dom (BitVec 4))
    let argIs : Nat → Signal dom Bool := fun n => opArg === (K 4 n : Signal dom (BitVec 4))
    let isMV := isK kMV
    let faultIs : Nat → Signal dom Bool := fun n => dbgFault === (K 3 n : Signal dom (BitVec 3))
    -- ---------------------------------------------------------------------------------------------
    -- master: token start, op advance, layer loop
    -- ---------------------------------------------------------------------------------------------
    let isLastLpc : Signal dom Bool := pc === (K 6 cfg.pcLastLayer : Signal dom (BitVec 6))
    let isLastPc : Signal dom Bool := pc === (K 6 cfg.pcLast : Signal dom (BitVec 6))
    let layerLast : Signal dom Bool := (layer + (K 4 1 : Signal dom (BitVec 4))) === (K 4 cfg.L : Signal dom (BitVec 4))
    let startAcc : Signal dom Bool := startTok &&& (~~~busy)
    let advance : Signal dom Bool := doneP &&& (~~~isLastPc)
    let tokEnd : Signal dom Bool := doneP &&& isLastPc
    let pc' := Signal.mux startAcc ((K 6 0 : Signal dom (BitVec 6)))
                (Signal.mux (doneP &&& (~~~isLastPc))
                  (Signal.mux isLastLpc (Signal.mux layerLast ((K 6 cfg.pcFirstFinal : Signal dom (BitVec 6))) ((K 6 cfg.pcFirstLayer : Signal dom (BitVec 6)))) (pc + (K 6 1 : Signal dom (BitVec 6)))) pc)
    let layer' := Signal.mux startAcc ((K 4 0 : Signal dom (BitVec 4))) (Signal.mux (doneP &&& isLastLpc) (layer + (K 4 1 : Signal dom (BitVec 4))) layer)
    let lwb' := Signal.mux startAcc ((K 24 0 : Signal dom (BitVec 24))) (Signal.mux (doneP &&& isLastLpc) (lwb + (K 24 cfg.stride : Signal dom (BitVec 24))) lwb)
    let busy' := Signal.mux startAcc tt (Signal.mux tokEnd ff busy)
    let go' := startAcc ||| advance
    let pos' := Signal.mux seqReset ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux tokEnd (pos + (K 8 1 : Signal dom (BitVec 8))) pos)
    let tokReg' := Signal.mux startAcc (Signal.mux selfFeed tokOutR tokIn) tokReg
    let cyc' := Signal.mux startAcc ((K 32 0 : Signal dom (BitVec 32))) (Signal.mux busy (cyc + (K 32 1 : Signal dom (BitVec 32))) cyc)
    let tokV' := tokEnd
    -- ---------------------------------------------------------------------------------------------
    -- weight port: request, header, routing of the word stream
    -- ---------------------------------------------------------------------------------------------
    let isWl : Signal dom Bool := isK kGLOB ||| isK kEMB ||| isK kNORMW ||| isMV ||| isK kHEAD ||| isK kROPELD
    let goWl : Signal dom Bool := go &&& isWl
    let embOff : Signal dom (BitVec 24) := zx 24 tokReg * (K 24 (cfg.D / 16) : Signal dom (BitVec 24))
    let ropeOff : Signal dom (BitVec 24) := zx 24 pos * (K 24 cfg.ropeRowWords : Signal dom (BitVec 24))
    let reqBaseV : Signal dom (BitVec 24) :=
      opBase + Signal.mux opRel (lwb + (K 24 cfg.relBase : Signal dom (BitVec 24))) ((K 24 0 : Signal dom (BitVec 24))) + Signal.mux (isK kEMB) embOff ((K 24 0 : Signal dom (BitVec 24))) + Signal.mux (isK kROPELD) ropeOff ((K 24 0 : Signal dom (BitVec 24)))
    let dataPhase : Signal dom Bool := wlSt === (K 2 2 : Signal dom (BitVec 2))
    let ackNow : Signal dom Bool := (wlSt === (K 2 1 : Signal dom (BitVec 2))) &&& reqAck
    let wlBase' := Signal.mux goWl reqBaseV wlBase
    let wlLen' := Signal.mux goWl opLen wlLen
    -- NORMW: words -> WN
    let nwReady : Signal dom Bool := dataPhase &&& isK kNORMW &&& Signal.ult wlCnt wlLen
    let nwAcc : Signal dom Bool := nwReady &&& wValid
    let nwLast : Signal dom Bool := nwAcc &&& ((wlCnt + (K 24 1 : Signal dom (BitVec 24))) === wlLen)
    -- ROPELD (`cfg.ropeExt`): the 20 words of the RoPE row of position `pos` -> cos RAM (words 0..half/2-1), sin RAM (the rest)
    let rdReady : Signal dom Bool := dataPhase &&& isK kROPELD &&& Signal.ult wlCnt wlLen
    let rdAcc : Signal dom Bool := rdReady &&& wValid
    let rdLast : Signal dom Bool := rdAcc &&& ((wlCnt + (K 24 1 : Signal dom (BitVec 24))) === wlLen)
    let rdIsCos : Signal dom Bool := Signal.ult wlCnt (K 24 (half / 2) : Signal dom (BitVec 24))
    -- GLOB: EMBS, head header
    let gReady : Signal dom Bool := dataPhase &&& isK kGLOB &&& Signal.ult wlCnt wlLen
    let gAcc : Signal dom Bool := gReady &&& wValid
    let gFirst : Signal dom Bool := wlCnt === (K 24 0 : Signal dom (BitVec 24))
    let gLast : Signal dom Bool := gAcc &&& ((wlCnt + (K 24 1 : Signal dom (BitVec 24))) === wlLen)
    let embs' := Signal.mux (gAcc &&& gFirst) wData embs
    let headM' := Signal.mux (gAcc &&& (~~~gFirst)) (sl 0 16 wData) headM
    let headK' := Signal.mux (gAcc &&& (~~~gFirst)) (sl 16 6 wData) headK
    -- EMB: one word = 16 ternary codes -> X (x = t * EMBS)
    let ewBusy : Signal dom Bool := ~~~(ewN === (K 5 0 : Signal dom (BitVec 5)))
    let eReady : Signal dom Bool := dataPhase &&& isK kEMB &&& Signal.ult wlCnt wlLen &&& (~~~ewBusy)
    let eAcc : Signal dom Bool := eReady &&& wValid
    let embEmit : Signal dom Bool := dataPhase &&& isK kEMB &&& ewBusy
    let embFin : Signal dom Bool := dataPhase &&& isK kEMB &&& (wlCnt === wlLen) &&& (~~~ewBusy)
    let ew' := Signal.mux eAcc wData (Signal.mux ewBusy (ew >>> (K 32 2 : Signal dom (BitVec 32))) ew)
    let ewN' := Signal.mux eAcc ((K 5 16 : Signal dom (BitVec 5))) (Signal.mux ewBusy (ewN - (K 5 1 : Signal dom (BitVec 5))) ewN)
    let ecode : Signal dom (BitVec 2) := sl 0 2 ew
    let embs64 : Signal dom (BitVec 64) := sx 64 embs
    let xv64 : Signal dom (BitVec 64) :=
      Signal.mux (ecode === (K 2 2 : Signal dom (BitVec 2))) embs64 (Signal.mux (ecode === (K 2 0 : Signal dom (BitVec 2))) ((K 64 0 : Signal dom (BitVec 64)) - embs64) ((K 64 0 : Signal dom (BitVec 64))))
    let xv19 : Signal dom (BitVec 19) := sl 0 19 xv64
    let eIdx' := Signal.mux (go &&& isK kEMB) ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux embEmit (eIdx + (K 16 1 : Signal dom (BitVec 16))) eIdx)
    -- MV / HEAD header
    let hdrAcc : Signal dom Bool := dataPhase &&& isMV &&& hdrPend &&& wValid
    let hdrPend' := Signal.mux (go &&& isMV) tt (Signal.mux hdrAcc ff hdrPend)
    let mReg' := Signal.mux hdrAcc (sl 0 16 wData) mReg
    let kReg' := Signal.mux hdrAcc (sl 16 6 wData) kReg
    let mvStart' := hdrAcc
    let hdStart' := ackNow &&& isK kHEAD
    let tlWValid : Signal dom Bool := wValid &&& dataPhase &&& isMV &&& (~~~hdrPend)
    let headWValid : Signal dom Bool := wValid &&& dataPhase &&& isK kHEAD
    -- ---------------------------------------------------------------------------------------------
    -- engines with the activation banks: tiledLinear (int8 xq) and headLinear (18-bit h) share 16 banks x 18 bit
    -- ---------------------------------------------------------------------------------------------
    let xqOdd : Signal dom Bool := xqE &&& ((sl 0 1 xqB) === (K 1 1 : Signal dom (BitVec 1)))
    let xqEven : Signal dom Bool := xqE &&& ((sl 0 1 xqB) === (K 1 0 : Signal dom (BitVec 1)))
    let xqHold : Signal dom (BitVec 18) := Signal.loop (dom := dom) (α := BitVec 18) fun h => Signal.register 0#18 (Signal.mux xqEven xqD h)
    let banksLoop := Signal.loop (dom := dom) (α := BanksLoop) fun bself =>
      let bd := BanksLoop.bankData bself
      -- the engines have 8 lanes (half the 16-lane weight word per cycle): they address the banks in half rows (address = 2 * row + half),
      -- the bank row is the address >> 1 and the half selects the bank group 0..7 / 8..15 of the registered (one cycle later) read data
      let selHi : Signal dom Bool := BanksLoop.selHi bself
      let act64 : Signal dom (BitVec 64) :=
        Signal.mux selHi
          (catAt 64 8 0 ((List.range 8).map fun i => (sl (18 * (i + 8)) 8 bd : Signal dom (BitVec 8))))
          (catAt 64 8 0 ((List.range 8).map fun i => (sl (18 * i) 8 bd : Signal dom (BitVec 8))))
      let hAct : Signal dom (BitVec 144) :=
        Signal.mux selHi
          (catAt 144 18 0 ((List.range 8).map fun i => (sl (18 * (i + 8)) 18 bd : Signal dom (BitVec 18))))
          (catAt 144 18 0 ((List.range 8).map fun i => (sl (18 * i) 18 bd : Signal dom (BitVec 18))))
      let linShape := LinShape.mk (nM1 := opNM1) (kwM1 := opKwM1) (totalW := opTotalW) (hiB := opHiB)
      let tl := tiledLinear 8 (LinCmd.mk (start := mvStart) (m := mReg) (k := kReg)) (WordIn.mk (valid := tlWValid) (data := wData))
        (TiledAct.mk (data := act64) (absmax := aX)) linShape
      let hd := headLinear 8 18 (LinCmd.mk (start := hdStart) (m := headM) (k := headK)) (WordIn.mk (valid := headWValid) (data := wData))
        hAct linShape
      let raRaw : Signal dom (BitVec 16) := Signal.mux (isK kHEAD) (LinOut.actAddr hd) (LinOut.actAddr tl)
      let selNext : Signal dom Bool := Signal.register false ((sl 0 1 raRaw) === (K 1 1 : Signal dom (BitVec 1)))
      let ra : Signal dom (BitVec 16) := Signal.map (BitVec.zeroExtend 16 ·) (sl 1 15 raRaw)
      -- 8 memories of 36 bit, each holding the two lanes 2j (bits 0..17) and 2j+1 (bits 18..35): the elements of a vector are written in
      -- index order, so the even lane is held for one write and stored together with its odd neighbour (8 block RAMs instead of 16)
      let bankW : List (Signal dom (BitVec 36)) := (List.range 8).map fun j =>
        Signal.memory (addrWidth := cfg.awBank) (dataWidth := 36) (sl 0 cfg.awBank xqA) (catAt 36 18 0 [xqHold, xqD])
          (xqOdd &&& ((sl 1 3 xqB) === (K 3 j : Signal dom (BitVec 3)))) (sl 0 cfg.awBank ra)
      let banks : List (Signal dom (BitVec 18)) := bankW.flatMap fun w => [sl 0 18 w, sl 18 18 w]
      BanksLoop.mk (bankData := catAt 288 18 0 banks) (tl := tl) (hd := hd) (selHi := selNext)
    let tl := BanksLoop.tl banksLoop
    let hd := BanksLoop.hd banksLoop
    let tlReady := LinOut.wReady tl
    let tlV := LinOut.outValid tl
    let tlRow := LinOut.outRow tl
    let tlData := LinOut.outData tl
    let hV := LinOut.outValid hd
    let hRow := LinOut.outRow hd
    let hData := LinOut.outData hd
    let headReady := LinOut.wReady hd
    let wReadyC : Signal dom Bool :=
      nwReady ||| gReady ||| eReady ||| (dataPhase &&& isMV &&& (hdrPend ||| tlReady)) ||| (dataPhase &&& isK kHEAD &&& headReady) ||| rdReady
    -- MV destinations
    let destBuf := isMV &&& argIs 0
    let destResA := isMV &&& argIs 1
    let destResF := isMV &&& argIs 2
    let destRelu := isMV &&& argIs 3
    let destRes := destResA ||| destResF
    let tlLastRow : Signal dom Bool := tlV &&& (tlRow === opNM1)
    let tlBufWr : Signal dom Bool := tlV &&& destBuf
    let resV : Signal dom Bool := tlV &&& destRes
    -- squared ReLU on the up output, streamed into the RMSNorm
    let rl := reluSqUnit (tlV &&& destRelu) (sl 0 17 tlData)
    let rlV : Signal dom Bool := ReluOut.valid rl
    let rlU2 : Signal dom (BitVec 19) := ReluOut.y rl
    let rlLast : Signal dom Bool := rlV &&& (rcnt === opNM1)
    let rcnt' := Signal.mux (go &&& destRelu) ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux rlV (rcnt + (K 16 1 : Signal dom (BitVec 16))) rcnt)
    -- ---------------------------------------------------------------------------------------------
    -- X (residual), Y (attention output) memories; RMSNorm source feed
    -- ---------------------------------------------------------------------------------------------
    let xrA : Signal dom (BitVec 16) := Signal.mux resV tlRow rfI
    let xRd : Signal dom (BitVec 19) := Signal.memory (addrWidth := cfg.awD) (dataWidth := 19) (sl 0 cfg.awD xwA) xwD xwE (sl 0 cfg.awD xrA)
    let yRd : Signal dom (BitVec 16) := Signal.memory (addrWidth := cfg.awD) (dataWidth := 16) (sl 0 cfg.awD ywA) ywD ywE (sl 0 cfg.awD rfI)
    let sum64 : Signal dom (BitVec 64) := sx 64 xRd + sx 64 rdat1
    let sumC : Signal dom (BitVec 64) := clamp64 19 sum64
    let skipRes : Signal dom Bool := isMV &&& ((argIs 1 &&& faultIs 1) ||| (argIs 2 &&& faultIs 2))
    let sum19 : Signal dom (BitVec 19) := sl 0 19 (Signal.mux skipRes (sx 64 xRd) sumC)
    let rv1' := resV
    let rrow1' := tlRow
    let rdat1' := tlData
    let resFin : Signal dom Bool := rv1 &&& (rrow1 === opNM1)
    let xwE' := embEmit ||| rv1
    let xwA' := Signal.mux rv1 rrow1 eIdx
    let xwD' := Signal.mux rv1 sum19 xv19
    let goRms : Signal dom Bool := go &&& isK kRMS
    let rfLast : Signal dom Bool := rfI === (opN - (K 16 1 : Signal dom (BitVec 16)))
    let rfAct' := Signal.mux goRms tt (Signal.mux (rfAct &&& rfLast) ff rfAct)
    let rfI' := Signal.mux goRms ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux rfAct (rfI + (K 16 1 : Signal dom (BitVec 16))) rfI)
    let fv1' := rfAct
    let fl1' := rfAct &&& rfLast
    let rmsSrcY : Signal dom Bool := isK kRMS &&& ((opArg &&& (K 4 1 : Signal dom (BitVec 4))) === (K 4 1 : Signal dom (BitVec 4)))
    let rmsToX : Signal dom Bool := isK kRMS &&& ((opArg &&& (K 4 2 : Signal dom (BitVec 4))) === (K 4 2 : Signal dom (BitVec 4)))
    let feedX : Signal dom (BitVec 19) := Signal.mux rmsSrcY (sx 19 yRd) xRd
    let rmsInV : Signal dom Bool := fv1 ||| rlV
    let rmsXin : Signal dom (BitVec 19) := Signal.mux fv1 feedX rlU2
    let rmsLastIn : Signal dom Bool := fl1 ||| rlLast
    let rmsLoop := Signal.loop (dom := dom) (α := RmsLoop) fun rs =>
      let wq := RmsLoop.wq rs
      let r := rmsNormUnit 19 48 (RmsIn.mk (valid := rmsInV) (x := rmsXin) (last := rmsLastIn)) (RmsAux.mk (eps := opEps) (wq := wq))
      let wAddr : Signal dom (BitVec 16) := zx 16 (RmsOut.wAddr r)
      let rd : Signal dom (BitVec 19) :=
        Signal.memory (addrWidth := cfg.awDF) (dataWidth := 19) (sl 0 cfg.awDF wlCnt) (sl 0 19 wData) nwAcc (sl 0 cfg.awDF wAddr)
      RmsLoop.mk (wq := rd) (unit := r)
    let rmsO := RmsLoop.unit rmsLoop
    let rmsReady : Signal dom Bool := RmsOut.ready rmsO
    let ov : Signal dom Bool := RmsOut.outValid rmsO
    let oy : Signal dom (BitVec 18) := RmsOut.outY rmsO
    let ol : Signal dom Bool := RmsOut.outLast rmsO
    let rmsBufWr : Signal dom Bool := ov &&& (~~~rmsToX)
    let rmsXqWr : Signal dom Bool := ov &&& rmsToX
    let rmsOi' := Signal.mux ov (Signal.mux ol ((K 16 0 : Signal dom (BitVec 16))) (rmsOi + (K 16 1 : Signal dom (BitVec 16)))) rmsOi
    let rmsFinEv : Signal dom Bool := rmsFin &&& (~~~go) &&& (isK kRMS ||| isK kRMSWAIT)
    let rmsFin' := Signal.mux (goRms ||| (go &&& destRelu) ||| rmsFinEv) ff (Signal.mux ol tt rmsFin)
    -- ---------------------------------------------------------------------------------------------
    -- quantiser (xq for the BitLinear input, per-head q / k / v quantisation); reads BUF
    -- ---------------------------------------------------------------------------------------------
    let isQX := isK kQUANTX
    let isQH := isK kQH
    let goQ : Signal dom Bool := go &&& (isQX ||| isQH)
    let gLen : Signal dom (BitVec 16) := Signal.mux isQX opN ((K 16 HD : Signal dom (BitVec 16)))
    let gLastI : Signal dom Bool := qI === (gLen - (K 16 1 : Signal dom (BitVec 16)))
    let qs : Nat → Signal dom Bool := fun n => qSt === (K 3 n : Signal dom (BitVec 3))
    let ngLast : Signal dom Bool := (qGi + (K 8 1 : Signal dom (BitVec 8))) === Signal.mux isQX ((K 8 1 : Signal dom (BitVec 8))) ((K 8 cfg.NH : Signal dom (BitVec 8)))
    let qBusy : Signal dom Bool := qs 1 ||| qs 5
    let ropeRA : Signal dom (BitVec 16) :=
      Signal.mux (rpSt === (K 3 1 : Signal dom (BitVec 3))) (rpBase + zx 16 rpJ) (rpBase + zx 16 rpJ + (K 16 half : Signal dom (BitVec 16)))
    let bufRA : Signal dom (BitVec 16) := Signal.mux qBusy (qBase + qI) ropeRA
    let bufRd : Signal dom (BitVec 18) := Signal.memory (addrWidth := cfg.awDF) (dataWidth := 18) (sl 0 cfg.awDF bwA) bwD bwE (sl 0 cfg.awDF bufRA)
    let grpEnd : Signal dom Bool := p2v &&& p2l
    let grpNext : Signal dom Bool := grpEnd &&& (~~~ngLast)
    let quantFinEv : Signal dom Bool := grpEnd &&& ngLast
    let v64 : Signal dom (BitVec 64) := sx 64 bufRd
    let absRd : Signal dom (BitVec 20) := sl 0 20 (Signal.mux (Signal.slt v64 ((K 64 0 : Signal dom (BitVec 64)))) ((K 64 0 : Signal dom (BitVec 64)) - v64) v64)
    let maxNew : Signal dom (BitVec 20) := Signal.mux (Signal.ult qMax absRd) absRd qMax
    let aVal : Signal dom (BitVec 20) := Signal.mux (qMax === (K 20 0 : Signal dom (BitVec 20))) ((K 20 1 : Signal dom (BitVec 20))) qMax
    let rc := recipUnit (qs 3) (zx 22 aVal)
    let rcV : Signal dom Bool := NormInterpOut.valid rc
    let rcN : Signal dom (BitVec 6) := NormInterpOut.n rc
    let rcR : Signal dom (BitVec 13) := NormInterpOut.r rc
    let qSt' :=
      Signal.mux goQ ((K 3 1 : Signal dom (BitVec 3)))
        (Signal.mux (qs 1 &&& gLastI) ((K 3 2 : Signal dom (BitVec 3)))
          (Signal.mux (qs 2) ((K 3 3 : Signal dom (BitVec 3)))
            (Signal.mux (qs 3) ((K 3 4 : Signal dom (BitVec 3)))
              (Signal.mux (qs 4 &&& rcV) ((K 3 5 : Signal dom (BitVec 3)))
                (Signal.mux (qs 5 &&& gLastI) ((K 3 6 : Signal dom (BitVec 3)))
                  (Signal.mux grpEnd (Signal.mux ngLast ((K 3 0 : Signal dom (BitVec 3))) ((K 3 1 : Signal dom (BitVec 3)))) qSt))))))
    let qI' := Signal.mux goQ ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux qBusy (Signal.mux gLastI ((K 16 0 : Signal dom (BitVec 16))) (qI + (K 16 1 : Signal dom (BitVec 16)))) qI)
    let qGi' := Signal.mux goQ ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux grpNext (qGi + (K 8 1 : Signal dom (BitVec 8))) qGi)
    let qBase' := Signal.mux goQ ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux grpNext (qBase + gLen) qBase)
    let qMax' := Signal.mux (goQ ||| grpNext) ((K 20 0 : Signal dom (BitVec 20))) (Signal.mux p1v maxNew qMax)
    let p1v' := qs 1
    let qR' := Signal.mux rcV (zx 13 rcR) qR
    let qN' := Signal.mux rcV rcN qN
    let p2v' := qs 5
    let p2l' := qs 5 &&& gLastI
    let p2i' := qBase + qI
    let qprod : Signal dom (BitVec 64) := v64 * (K 64 127 : Signal dom (BitVec 64)) * zx 64 qR
    let qv : Signal dom (BitVec 64) := rshr64 qprod ((K 64 12 : Signal dom (BitVec 64)) + zx 64 qN)
    let qneg : Signal dom (BitVec 64) := Signal.pure (BitVec.ofInt 64 (-127))
    let q64 : Signal dom (BitVec 64) :=
      Signal.mux (Signal.slt ((K 64 127 : Signal dom (BitVec 64))) qv) ((K 64 127 : Signal dom (BitVec 64))) (Signal.mux (Signal.slt qv qneg) qneg qv)
    let q8 : Signal dom (BitVec 8) := sl 0 8 q64
    let rowW : Signal dom (BitVec 16) := (zx 16 layer * (K 16 cfg.MAXPOS : Signal dom (BitVec 16)) + zx 16 pos) * (K 16 cfg.D : Signal dom (BitVec 16))
    let rowS : Signal dom (BitVec 16) := (zx 16 layer * (K 16 cfg.MAXPOS : Signal dom (BitVec 16)) + zx 16 pos) * (K 16 cfg.NH : Signal dom (BitVec 16))
    let aX' := Signal.mux (qs 3 &&& isQX) aVal aX
    let xqE' := (p2v &&& isQX) ||| rmsXqWr
    let xqIdx : Signal dom (BitVec 16) := Signal.mux rmsXqWr rmsOi p2i
    let xqA' : Signal dom (BitVec 16) := zx 16 (sl 4 12 xqIdx)
    let xqB' := sl 0 4 xqIdx
    let xqD' := Signal.mux rmsXqWr oy (sl 0 18 q64)
    let qqE' := p2v &&& isQH &&& argIs 0
    let qqA' := p2i
    let qqD' := q8
    let kqE' := p2v &&& isQH &&& argIs 1 &&& (extC ||| (~~~faultIs 3))
    let vqE' := p2v &&& isQH &&& argIs 2 &&& (extC ||| (~~~faultIs 3))
    let kvA' := Signal.mux extC p2i (rowW + p2i)
    let kvD' := q8
    let scal : Signal dom Bool := qs 3 &&& isQH
    let saE' := scal &&& argIs 0
    let kaE' := scal &&& argIs 1 &&& (extC ||| (~~~faultIs 3))
    let vaE' := scal &&& argIs 2 &&& (extC ||| (~~~faultIs 3))
    let sAq' := zx 16 qGi
    let sAkv' := Signal.mux extC (zx 16 qGi) (rowS + zx 16 qGi)
    let sD' : Signal dom (BitVec 15) := sl 0 15 aVal
    -- ---------------------------------------------------------------------------------------------
    -- RoPE (in place on BUF, two reads / two writes per pair)
    -- ---------------------------------------------------------------------------------------------
    let goRope : Signal dom Bool := go &&& isK kROPE
    let rs : Nat → Signal dom Bool := fun n => rpSt === (K 3 n : Signal dom (BitVec 3))
    -- cos / sin: internal ROM (default) or the two RAMs loaded from the SDRAM row (`cfg.ropeExt`); both give the value of pair `rpJ` one cycle after
    let ropeExtC : Signal dom Bool := Signal.pure cfg.ropeExt
    let ropeRdA : Signal dom (BitVec 4) := sl 1 4 rpJ
    let cosWd : Signal dom (BitVec 32) := Signal.memory (addrWidth := 4) (dataWidth := 32) (sl 0 4 wlCnt) wData (rdAcc &&& rdIsCos) ropeRdA
    let sinWd : Signal dom (BitVec 32) := Signal.memory (addrWidth := 4) (dataWidth := 32) (sl 0 4 (wlCnt - (K 24 (half / 2) : Signal dom (BitVec 24)))) wData (rdAcc &&& (~~~rdIsCos)) ropeRdA
    let ropeLn : Signal dom Bool := Signal.register false ((sl 0 1 rpJ) === (K 1 1 : Signal dom (BitVec 1)))
    let ropeHalf : Signal dom (BitVec 32) → Signal dom (BitVec 14) := fun w => sl 0 14 (Signal.mux ropeLn (sl 16 16 w) (sl 0 16 w))
    let ropeCo : Signal dom (BitVec 14) := Signal.mux ropeExtC (ropeHalf cosWd) (ropeRomCos (sl 0 8 pos) (sl 0 5 rpJ))
    let ropeSn : Signal dom (BitVec 14) := Signal.mux ropeExtC (ropeHalf sinWd) (ropeRomSin (sl 0 8 pos) (sl 0 5 rpJ))
    let ru := ropeCore (rs 3) ra1 (sl 0 15 bufRd) ropeCo ropeSn
    let ropeOv : Signal dom Bool := RopeOut.valid ru
    let ropeO1 : Signal dom (BitVec 15) := RopeOut.o1 ru
    let ropeO2 : Signal dom (BitVec 15) := RopeOut.o2 ru
    let ropeW1 : Signal dom Bool := rs 4 &&& ropeOv
    let ropeW2 : Signal dom Bool := rs 5
    let lastJ : Signal dom Bool := rpJ === (K 8 (half - 1) : Signal dom (BitVec 8))
    let lastPair : Signal dom Bool := lastJ &&& (rpH === (K 8 (cfg.NH - 1) : Signal dom (BitVec 8)))
    let rpSt' :=
      Signal.mux goRope ((K 3 1 : Signal dom (BitVec 3)))
        (Signal.mux (rs 1) ((K 3 2 : Signal dom (BitVec 3))) (Signal.mux (rs 2) ((K 3 3 : Signal dom (BitVec 3))) (Signal.mux (rs 3) ((K 3 4 : Signal dom (BitVec 3)))
          (Signal.mux ropeW1 ((K 3 5 : Signal dom (BitVec 3))) (Signal.mux ropeW2 (Signal.mux lastPair ((K 3 0 : Signal dom (BitVec 3))) ((K 3 1 : Signal dom (BitVec 3)))) rpSt)))))
    let ra1' := Signal.mux (rs 2) (sl 0 15 bufRd) ra1
    let ro2' := Signal.mux ropeW1 ropeO2 ro2
    let rpJ' := Signal.mux goRope ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux ropeW2 (Signal.mux lastJ ((K 8 0 : Signal dom (BitVec 8))) (rpJ + (K 8 1 : Signal dom (BitVec 8)))) rpJ)
    let rpH' := Signal.mux goRope ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux (ropeW2 &&& lastJ) (rpH + (K 8 1 : Signal dom (BitVec 8))) rpH)
    let rpBase' := Signal.mux goRope ((K 16 0 : Signal dom (BitVec 16))) (Signal.mux (ropeW2 &&& lastJ) (rpBase + (K 16 HD : Signal dom (BitVec 16))) rpBase)
    let ropeFinEv : Signal dom Bool := ropeW2 &&& lastPair
    let bwE' := rmsBufWr ||| tlBufWr ||| ropeW1 ||| ropeW2
    let bwA' := Signal.mux rmsBufWr rmsOi
                  (Signal.mux tlBufWr tlRow (Signal.mux ropeW1 (rpBase + zx 16 rpJ) (rpBase + zx 16 rpJ + (K 16 half : Signal dom (BitVec 16)))))
    let bwD' := Signal.mux rmsBufWr (sx 18 oy)
                  (Signal.mux tlBufWr (sl 0 18 tlData) (Signal.mux ropeW1 (sx 18 ropeO1) (sx 18 ro2)))
    -- ---------------------------------------------------------------------------------------------
    -- attention: q.k dot product per (head, position), score, softmax + weighted V
    -- ---------------------------------------------------------------------------------------------
    let goAttn : Signal dom Bool := go &&& isK kATTN
    let atHB : Signal dom (BitVec 16) := zx 16 atH * (K 16 HD : Signal dom (BitVec 16))
    let layRow : Signal dom (BitVec 16) := zx 16 layer * (K 16 cfg.MAXPOS : Signal dom (BitVec 16)) + zx 16 atT
    let qqRA : Signal dom (BitVec 16) := atHB + zx 16 atD
    let kqRA : Signal dom (BitVec 16) := layRow * (K 16 cfg.D : Signal dom (BitVec 16)) + qqRA
    let kaRA : Signal dom (BitVec 16) := layRow * (K 16 cfg.NH : Signal dom (BitVec 16)) + zx 16 atH
    let qqRd : Signal dom (BitVec 8) := Signal.memory (addrWidth := cfg.awD) (dataWidth := 8) (sl 0 cfg.awD qqA) qqD qqE (sl 0 cfg.awD qqRA)
    let kqRdOld : Signal dom (BitVec 8) := Signal.memory (addrWidth := cfg.awKV) (dataWidth := 8) (sl 0 cfg.awKV kvA) kvD kqE (sl 0 cfg.awKV kqRA)
    let qaRd : Signal dom (BitVec 15) := Signal.memory (addrWidth := cfg.awNH) (dataWidth := 15) (sl 0 cfg.awNH sAq) sD saE (sl 0 cfg.awNH atH)
    let kaRdOld : Signal dom (BitVec 15) := Signal.memory (addrWidth := cfg.awKS) (dataWidth := 15) (sl 0 cfg.awKS sAkv) sD kaE (sl 0 cfg.awKS kaRA)
    -- head buffers read by the attention loop
    let kbufRd : Signal dom (BitVec 32) :=
      splitMem32 cfg.awHB cfg.awHBhi (sl 0 cfg.awHB ldWA) ldWD kbE (sl 0 cfg.awHB (zx 12 atT * (K 12 HD4 : Signal dom (BitVec 12)) + zx 12 (sl 2 6 atD)))
    let kLn' := sl 0 2 atD
    let kqRd : Signal dom (BitVec 8) := Signal.mux extC (laneSel kbufRd kLn) kqRdOld
    let kaRd : Signal dom (BitVec 15) := Signal.mux extC (Signal.memory (addrWidth := cfg.awMP) (dataWidth := 15) (sl 0 cfg.awMP ldSA) ldSD kaBE (sl 0 cfg.awMP atT)) kaRdOld
    let as_ : Nat → Signal dom Bool := fun n => atSt === (K 4 n : Signal dom (BitVec 4))
    let atDLast : Signal dom Bool := atD === (K 8 (HD - 1) : Signal dom (BitVec 8))
    let atTLast : Signal dom Bool := atT === pos
    let atHLast : Signal dom Bool := atH === (K 8 (cfg.NH - 1) : Signal dom (BitVec 8))
    let g64 : Signal dom (BitVec 64) := rshr64 (zx 64 aq * zx 64 ka * (K 64 cfg.cs : Signal dom (BitVec 64))) ((K 64 30 : Signal dom (BitVec 64)))
    -- g = aq*ka*CS >> 30 with aq, ka < 2^15 and CS < 2^18: g < 2^18 (unsigned), so acc (32 bit signed) * g is an exact 32 x 18 product
    let g18 : Signal dom (BitVec 18) := sl 0 18 g64
    let scv : Signal dom (BitVec 64) := clamp64 15 (rshr64 (sx 64 (mulSU acc g18)) ((K 64 16 : Signal dom (BitVec 64))))
    let score15 : Signal dom (BitVec 15) := sl 0 15 scv
    let smInV : Signal dom Bool := as_ 6
    let smLastIn : Signal dom Bool := as_ 6 &&& atTLast
    let smLoop := Signal.loop (dom := dom) (α := SmLoop) fun sm =>
      let vq := SmLoop.vq sm
      let va := SmLoop.va sm
      let r := softmaxPVUnit (SmIn.mk (valid := smInV) (score := score15) (last := smLastIn) (nD1 := (K 6 (HD - 1) : Signal dom (BitVec 6))))
        (SmV.mk (vq := vq) (va := va))
      let kvT : Signal dom (BitVec 8) := SmOut.kvT r
      let kvDd : Signal dom (BitVec 6) := SmOut.kvD r
      let vRow : Signal dom (BitVec 16) := zx 16 layer * (K 16 cfg.MAXPOS : Signal dom (BitVec 16)) + zx 16 kvT
      let vqRdOld : Signal dom (BitVec 8) :=
        Signal.memory (addrWidth := cfg.awKV) (dataWidth := 8) (sl 0 cfg.awKV kvA) kvD vqE (sl 0 cfg.awKV (vRow * (K 16 cfg.D : Signal dom (BitVec 16)) + atHB + zx 16 kvDd))
      let vaRdOld : Signal dom (BitVec 15) :=
        Signal.memory (addrWidth := cfg.awKS) (dataWidth := 15) (sl 0 cfg.awKS sAkv) sD vaE (sl 0 cfg.awKS (vRow * (K 16 cfg.NH : Signal dom (BitVec 16)) + zx 16 atH))
      -- SDRAM mode: head buffers (word = 4 int8, lane selected one cycle later)
      let vbufRd : Signal dom (BitVec 32) :=
        splitMem32 cfg.awHB cfg.awHBhi (sl 0 cfg.awHB ldWA) ldWD vbE (sl 0 cfg.awHB (zx 12 kvT * (K 12 HD4 : Signal dom (BitVec 12)) + zx 12 (sl 2 4 kvDd)))
      let vLn : Signal dom (BitVec 2) := Signal.register 0#2 (sl 0 2 kvDd)
      let vqRd : Signal dom (BitVec 8) := Signal.mux extC (laneSel vbufRd vLn) vqRdOld
      let vaRd : Signal dom (BitVec 15) :=
        Signal.mux extC (Signal.memory (addrWidth := cfg.awMP) (dataWidth := 15) (sl 0 cfg.awMP ldSA) ldSD vaBE (sl 0 cfg.awMP kvT)) vaRdOld
      SmLoop.mk (vq := vqRd) (va := vaRd) (unit := r)
    let smO := SmLoop.unit smLoop
    let smOv : Signal dom Bool := SmOut.outValid smO
    let smY : Signal dom (BitVec 16) := SmOut.outY smO
    let smOl : Signal dom Bool := SmOut.outLast smO
    let smDoneEv : Signal dom Bool := smOv &&& smOl
    let atFirst : Signal dom (BitVec 4) := Signal.mux extC (K 4 8 : Signal dom (BitVec 4)) (K 4 1 : Signal dom (BitVec 4))
    let atSt' :=
      Signal.mux goAttn atFirst
        (Signal.mux (as_ 1) ((K 4 2 : Signal dom (BitVec 4))) (Signal.mux (as_ 2) ((K 4 3 : Signal dom (BitVec 4))) (Signal.mux (as_ 3) ((K 4 4 : Signal dom (BitVec 4)))
          (Signal.mux (as_ 4 &&& atDLast) ((K 4 5 : Signal dom (BitVec 4))) (Signal.mux (as_ 5) ((K 4 6 : Signal dom (BitVec 4)))
            (Signal.mux (as_ 6) (Signal.mux atTLast ((K 4 7 : Signal dom (BitVec 4))) ((K 4 3 : Signal dom (BitVec 4))))
              (Signal.mux (as_ 7 &&& smDoneEv) (Signal.mux atHLast ((K 4 0 : Signal dom (BitVec 4))) atFirst) (Signal.mux (as_ 8 &&& kvFin) ((K 4 1 : Signal dom (BitVec 4))) atSt))))))))
    let atD' := Signal.mux (as_ 3) ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux (as_ 4) (atD + (K 8 1 : Signal dom (BitVec 8))) atD)
    let atT' := Signal.mux goAttn ((K 8 0 : Signal dom (BitVec 8)))
                  (Signal.mux (as_ 6 &&& (~~~atTLast)) (atT + (K 8 1 : Signal dom (BitVec 8)))
                    (Signal.mux (as_ 7 &&& smDoneEv &&& (~~~atHLast)) ((K 8 0 : Signal dom (BitVec 8))) atT))
    let atH' := Signal.mux goAttn ((K 8 0 : Signal dom (BitVec 8))) (Signal.mux (as_ 7 &&& smDoneEv &&& (~~~atHLast)) (atH + (K 8 1 : Signal dom (BitVec 8))) atH)
    let acc' := Signal.mux (as_ 3) ((K 32 0 : Signal dom (BitVec 32))) (Signal.mux dv1 (acc + sx 32 qqRd * sx 32 kqRd) acc)
    let dv1' := as_ 4
    let aq' := Signal.mux (as_ 2) qaRd aq
    let ka' := Signal.mux (as_ 5) kaRd ka
    let yi' := Signal.mux smOv (Signal.mux smOl ((K 16 0 : Signal dom (BitVec 16))) (yi + (K 16 1 : Signal dom (BitVec 16)))) yi
    let ywE' := smOv
    let ywA' := atHB + yi
    let ywD' := smY
    let attnFinEv : Signal dom Bool := as_ 7 &&& smDoneEv &&& atHLast
    -- ---------------------------------------------------------------------------------------------
    -- KV cache through SDRAM (cfg.kvExt).  Rows are written / read through the KV port; on chip there are only
    --   * staging memories for the new K / V of the token (4 byte lanes each, read as one 32-bit word) and their per-head absmax,
    --   * the head buffers (K / V of ONE head for positions 0..pos, 4 int8 per word, and the absmax per position),
    -- The attention datapath is unchanged: it reads the head buffers instead of the cache memories.
    -- Per head (state 8 of the attention FSM) the KV engine runs four transfers in order: write K row, write V row (16 words each,
    -- through the controller's write FIFO), read K prefix, read V prefix (pos+1 rows of 16 words each, into the head buffers).
    -- Row = [HD/4 words of int8][scale word (absmax)][zero padding to 16 words]; see `memmap.py`.
    -- ---------------------------------------------------------------------------------------------
    let kvPhReq : Signal dom Bool := kvPh === (K 2 0 : Signal dom (BitVec 2))
    let kvPhData : Signal dom Bool := kvPh === (K 2 1 : Signal dom (BitVec 2))
    let kvIsWr : Signal dom Bool := (sl 1 1 kvJob) === (K 1 0 : Signal dom (BitVec 1))
    let kvIsV : Signal dom Bool := (sl 0 1 kvJob) === (K 1 1 : Signal dom (BitVec 1))
    let kvJobLast : Signal dom Bool := kvJob === (K 2 3 : Signal dom (BitVec 2))
    let ctxFull : Signal dom Bool := ~~~(Signal.ult (zx 9 pos) (K 9 cfg.MAXPOS : Signal dom (BitVec 9)))
    let kvSkipW : Signal dom Bool := faultIs 3 ||| ctxFull
    -- write source: word index = kvCnt (pushes so far); the memory output is the word at the address of the previous cycle
    let kvWValid : Signal dom Bool := kvBusy &&& kvPhData &&& kvIsWr &&& Signal.ult kvCnt (K 24 16 : Signal dom (BitVec 24))
    let kvPush : Signal dom Bool := kvWValid &&& kvWReady
    let stBase : Signal dom (BitVec 8) := atH * (K 8 HD4 : Signal dom (BitVec 8))
    let stAddrN : Signal dom (BitVec 8) := stBase + zx 8 (sl 0 5 (kvCnt + Signal.mux kvPush (K 24 1 : Signal dom (BitVec 24)) (K 24 0 : Signal dom (BitVec 24))))
    let kvWordA : Signal dom (BitVec 8) := sl 2 8 kvA
    let kvLaneW : Signal dom (BitVec 2) := sl 0 2 kvA
    let mkStage : Signal dom Bool → Signal dom (BitVec 32) := fun en =>
      catAt 32 8 0 ((List.range 4).map fun i =>
        (Signal.memory (addrWidth := cfg.awSt) (dataWidth := 8) (sl 0 cfg.awSt kvWordA) kvD (en &&& (kvLaneW === (K 2 i : Signal dom (BitVec 2)))) (sl 0 cfg.awSt stAddrN) : Signal dom (BitVec 8)))
    let kStW : Signal dom (BitVec 32) := mkStage kqE
    let vStW : Signal dom (BitVec 32) := mkStage vqE
    let kStSc : Signal dom (BitVec 15) := Signal.memory (addrWidth := cfg.awNH) (dataWidth := 15) (sl 0 cfg.awNH sAkv) sD kaE (sl 0 cfg.awNH atH)
    let vStSc : Signal dom (BitVec 15) := Signal.memory (addrWidth := cfg.awNH) (dataWidth := 15) (sl 0 cfg.awNH sAkv) sD vaE (sl 0 cfg.awNH atH)
    let wIdxNow : Signal dom (BitVec 5) := sl 0 5 kvCnt
    let wWord : Signal dom (BitVec 32) :=
      Signal.mux (Signal.ult wIdxNow (K 5 HD4 : Signal dom (BitVec 5))) (Signal.mux kvIsV vStW kStW)
        (Signal.mux (wIdxNow === (K 5 HD4 : Signal dom (BitVec 5))) (zx 32 (Signal.mux kvIsV vStSc kStSc)) (K 32 0 : Signal dom (BitVec 32)))
    -- read sink: the stream words of a read job go to the head buffer of K or V
    let kvRRdy : Signal dom Bool := kvBusy &&& kvPhData &&& (~~~kvIsWr)
    let kvRAcc : Signal dom Bool := kvRRdy &&& kvRValid
    let ldIsData : Signal dom Bool := Signal.ult ldW (K 5 HD4 : Signal dom (BitVec 5))
    let ldIsSc : Signal dom Bool := ldW === (K 5 HD4 : Signal dom (BitVec 5))
    let kvLenC : Signal dom (BitVec 24) := Signal.mux kvIsWr (K 24 16 : Signal dom (BitVec 24)) ((zx 24 pos + (K 24 1 : Signal dom (BitVec 24))) * (K 24 16 : Signal dom (BitVec 24)))
    let kvDoneJob : Signal dom Bool :=
      kvBusy &&& kvPhData &&& Signal.mux kvIsWr (kvPush &&& (kvCnt === (K 24 15 : Signal dom (BitVec 24)))) (kvRAcc &&& ((kvCnt + (K 24 1 : Signal dom (BitVec 24))) === kvLenC))
    let kvAckEv : Signal dom Bool := kvBusy &&& kvPhReq &&& kvAck
    let kvStartEv : Signal dom Bool := kvGo
    let kvAny : Signal dom Bool := kvStartEv ||| kvAckEv ||| kvDoneJob
    let kvGo' := extC &&& (goAttn ||| (as_ 7 &&& smDoneEv &&& (~~~atHLast)))
    let kvBusy' := Signal.mux kvStartEv tt (Signal.mux (kvDoneJob &&& kvJobLast) ff kvBusy)
    let kvJob' := Signal.mux kvStartEv (Signal.mux kvSkipW (K 2 2 : Signal dom (BitVec 2)) (K 2 0 : Signal dom (BitVec 2)))
                    (Signal.mux kvDoneJob (Signal.mux (faultIs 5 &&& (kvJob === (K 2 0 : Signal dom (BitVec 2)))) (K 2 2 : Signal dom (BitVec 2)) (kvJob + (K 2 1 : Signal dom (BitVec 2)))) kvJob)
    let kvPh' := Signal.mux kvStartEv (K 2 0 : Signal dom (BitVec 2))
                   (Signal.mux kvAckEv (K 2 1 : Signal dom (BitVec 2)) (Signal.mux kvDoneJob (K 2 0 : Signal dom (BitVec 2)) kvPh))
    let kvCnt' := Signal.mux kvAny (K 24 0 : Signal dom (BitVec 24)) (Signal.mux (kvPush ||| kvRAcc) (kvCnt + (K 24 1 : Signal dom (BitVec 24))) kvCnt)
    let kvFin' := kvDoneJob &&& kvJobLast
    let kvStat' := Signal.mux seqReset (K 3 0 : Signal dom (BitVec 3))
                     (kvStat ||| Signal.mux (kvStartEv &&& ctxFull) (K 3 1 : Signal dom (BitVec 3)) (K 3 0 : Signal dom (BitVec 3)))
    -- loader (stream word -> head buffer write, registered one cycle)
    let ldRst : Signal dom Bool := kvPhReq ||| (~~~kvBusy)
    let kbE' := kvRAcc &&& ldIsData &&& (~~~kvIsV)
    let vbE' := kvRAcc &&& ldIsData &&& kvIsV
    let kaBE' := kvRAcc &&& ldIsSc &&& (~~~kvIsV)
    let vaBE' := kvRAcc &&& ldIsSc &&& kvIsV
    let ldWA' := ldAddr
    let ldWD' := kvRData
    let ldSA' := ldRow
    let ldSD' := sl 0 15 kvRData
    let ldW' := Signal.mux ldRst (K 5 0 : Signal dom (BitVec 5))
                  (Signal.mux kvRAcc (Signal.mux (ldW === (K 5 15 : Signal dom (BitVec 5))) (K 5 0 : Signal dom (BitVec 5)) (ldW + (K 5 1 : Signal dom (BitVec 5)))) ldW)
    let ldRow' := Signal.mux ldRst (K 8 0 : Signal dom (BitVec 8))
                    (Signal.mux (kvRAcc &&& (ldW === (K 5 15 : Signal dom (BitVec 5)))) (ldRow + (K 8 1 : Signal dom (BitVec 8))) ldRow)
    let ldAddr' := Signal.mux ldRst (K 12 0 : Signal dom (BitVec 12))
                     (Signal.mux (kvRAcc &&& ldIsData) (ldAddr + (K 12 1 : Signal dom (BitVec 12))) ldAddr)
    -- request fields (functions of registers)
    let kvBaseA : Signal dom (BitVec 24) := Signal.mux kvIsV (K 24 cfg.kvV : Signal dom (BitVec 24)) (K 24 cfg.kvK : Signal dom (BitVec 24))
    let kvAddrC : Signal dom (BitVec 24) :=
      kvBaseA + zx 24 layer * (K 24 cfg.kvStrideL : Signal dom (BitVec 24)) + zx 24 atH * (K 24 (cfg.MAXPOS * kvRowWords) : Signal dom (BitVec 24))
        + Signal.mux kvIsWr (zx 24 pos * (K 24 kvRowWords : Signal dom (BitVec 24))) (K 24 0 : Signal dom (BitVec 24))
        + Signal.mux (faultIs 4 &&& (kvJob === (K 2 0 : Signal dom (BitVec 2)))) (K 24 kvRowWords : Signal dom (BitVec 24)) (K 24 0 : Signal dom (BitVec 24))
    let kvReqVO' := kvBusy &&& kvPhReq
    let kvReqWO' := kvIsWr
    let kvReqAO' := kvAddrC
    let kvReqLO' := kvLenC
    let kvRRdyO' := kvRRdy
    let kvWVO' := kvWValid
    let kvWDO' := wWord
    -- ---------------------------------------------------------------------------------------------
    -- head: logits -> argmax (lowest index wins ties)
    -- ---------------------------------------------------------------------------------------------
    let hLast : Signal dom Bool := hV &&& (hRow === opNM1)
    let hFirst : Signal dom Bool := hRow === (K 16 0 : Signal dom (BitVec 16))
    let hGt : Signal dom Bool := Signal.slt bestV hData
    let hUpd : Signal dom Bool := hV &&& (hFirst ||| hGt)
    let bestV' := Signal.mux hUpd hData bestV
    let bestI' := Signal.mux hUpd hRow bestI
    let tokNew : Signal dom (BitVec 16) := Signal.mux (hFirst ||| hGt) hRow bestI
    let tokOutR' := Signal.mux hLast tokNew tokOutR
    -- ---------------------------------------------------------------------------------------------
    -- completion events
    -- ---------------------------------------------------------------------------------------------
    let mvDone : Signal dom Bool := (tlLastRow &&& destBuf) ||| resFin ||| rlLast
    let wlFin : Signal dom Bool := nwLast ||| gLast ||| embFin ||| mvDone ||| hLast ||| rdLast
    let doneP' := wlFin ||| rmsFinEv ||| quantFinEv ||| ropeFinEv ||| attnFinEv
    let wlSt' := Signal.mux goWl ((K 2 1 : Signal dom (BitVec 2))) (Signal.mux ackNow ((K 2 2 : Signal dom (BitVec 2))) (Signal.mux wlFin ((K 2 0 : Signal dom (BitVec 2))) wlSt))
    let wlCnt' := Signal.mux goWl ((K 24 0 : Signal dom (BitVec 24))) (Signal.mux (nwAcc ||| gAcc ||| eAcc ||| rdAcc) (wlCnt + (K 24 1 : Signal dom (BitVec 24))) wlCnt)
    -- ---------------------------------------------------------------------------------------------
    -- trace tap (one record per cycle; event sources are mutually exclusive in time)
    -- ---------------------------------------------------------------------------------------------
    let trConds : List (Signal dom Bool) :=
      [ embEmit, ov, qs 3 &&& (isQX ||| isQH), p2v, tlBufWr, rv1, rlV, ropeW1, ropeW2, as_ 6, smOv, hV, tokEnd ]
    let trTags : List (Signal dom (BitVec 6)) :=
      [ (K 6 tEMB : Signal dom (BitVec 6)), opTag, opTag, opTag + ((K 6 1 : Signal dom (BitVec 6)) : Signal dom (BitVec 6)), opTag, opTag, opTag, opTag, opTag, (K 6 tSC : Signal dom (BitVec 6)), (K 6 tY : Signal dom (BitVec 6)), opTag, (K 6 tTOK : Signal dom (BitVec 6)) ]
    let trIdxs : List (Signal dom (BitVec 16)) :=
      [ eIdx, rmsOi, zx 16 qGi, p2i, tlRow, rrow1, rcnt, rpBase + zx 16 rpJ, rpBase + zx 16 rpJ + (K 16 half : Signal dom (BitVec 16)),
        zx 16 atH * (K 16 256 : Signal dom (BitVec 16)) + zx 16 atT, atHB + yi, hRow, (K 16 0 : Signal dom (BitVec 16)) ]
    let trVals : List (Signal dom (BitVec 32)) :=
      [ sx 32 xv19, sx 32 oy, zx 32 aVal, sl 0 32 q64, tlData, sx 32 sum19, sx 32 rlU2, sx 32 ropeO1, sx 32 ro2,
        sx 32 score15, sx 32 smY, hData, zx 32 tokOutR ]
    let trV' := orL trConds
    let trTag' := pickL trConds trTags ((K 6 0 : Signal dom (BitVec 6)))
    let trIdx' := pickL trConds trIdxs ((K 16 0 : Signal dom (BitVec 16)))
    let trVal' := pickL trConds trVals ((K 32 0 : Signal dom (BitVec 32)))
    let trLayer' := layer
    let wReadyO' := wReadyC
    let rmsReadyO' := rmsReady
    SeqState.mk
      (pc := Signal.register 0#6 pc')
      (layer := Signal.register 0#4 layer')
      (pos := Signal.register 0#8 pos')
      (lwb := Signal.register 0#24 lwb')
      (tokReg := Signal.register 0#16 tokReg')
      (busy := Signal.register false busy')
      (go := Signal.register false go')
      (doneP := Signal.register false doneP')
      (cyc := Signal.register 0#32 cyc')
      (tokV := Signal.register false tokV')
      (wlSt := Signal.register 0#2 wlSt')
      (wlCnt := Signal.register 0#24 wlCnt')
      (wlLen := Signal.register 0#24 wlLen')
      (wlBase := Signal.register 0#24 wlBase')
      (hdrPend := Signal.register false hdrPend')
      (mvStart := Signal.register false mvStart')
      (hdStart := Signal.register false hdStart')
      (mReg := Signal.register 0#16 mReg')
      (kReg := Signal.register 0#6 kReg')
      (embs := Signal.register 0#32 embs')
      (headM := Signal.register 0#16 headM')
      (headK := Signal.register 0#6 headK')
      (ew := Signal.register 0#32 ew')
      (ewN := Signal.register 0#5 ewN')
      (eIdx := Signal.register 0#16 eIdx')
      (aX := Signal.register 0#20 aX')
      (xwE := Signal.register false xwE')
      (xwA := Signal.register 0#16 xwA')
      (xwD := Signal.register 0#19 xwD')
      (ywE := Signal.register false ywE')
      (ywA := Signal.register 0#16 ywA')
      (ywD := Signal.register 0#16 ywD')
      (rv1 := Signal.register false rv1')
      (rrow1 := Signal.register 0#16 rrow1')
      (rdat1 := Signal.register 0#32 rdat1')
      (rfAct := Signal.register false rfAct')
      (rfI := Signal.register 0#16 rfI')
      (fv1 := Signal.register false fv1')
      (fl1 := Signal.register false fl1')
      (rmsOi := Signal.register 0#16 rmsOi')
      (rmsFin := Signal.register false rmsFin')
      (rcnt := Signal.register 0#16 rcnt')
      (bwE := Signal.register false bwE')
      (bwA := Signal.register 0#16 bwA')
      (bwD := Signal.register 0#18 bwD')
      (xqE := Signal.register false xqE')
      (xqA := Signal.register 0#16 xqA')
      (xqB := Signal.register 0#4 xqB')
      (xqD := Signal.register 0#18 xqD')
      (qqE := Signal.register false qqE')
      (qqA := Signal.register 0#16 qqA')
      (qqD := Signal.register 0#8 qqD')
      (kqE := Signal.register false kqE')
      (vqE := Signal.register false vqE')
      (kvA := Signal.register 0#16 kvA')
      (kvD := Signal.register 0#8 kvD')
      (saE := Signal.register false saE')
      (kaE := Signal.register false kaE')
      (vaE := Signal.register false vaE')
      (sAq := Signal.register 0#16 sAq')
      (sAkv := Signal.register 0#16 sAkv')
      (sD := Signal.register 0#15 sD')
      (qSt := Signal.register 0#3 qSt')
      (qI := Signal.register 0#16 qI')
      (qGi := Signal.register 0#8 qGi')
      (qBase := Signal.register 0#16 qBase')
      (qMax := Signal.register 0#20 qMax')
      (qR := Signal.register 0#13 qR')
      (qN := Signal.register 0#6 qN')
      (p1v := Signal.register false p1v')
      (p2v := Signal.register false p2v')
      (p2l := Signal.register false p2l')
      (p2i := Signal.register 0#16 p2i')
      (rpSt := Signal.register 0#3 rpSt')
      (rpH := Signal.register 0#8 rpH')
      (rpBase := Signal.register 0#16 rpBase')
      (rpJ := Signal.register 0#8 rpJ')
      (ra1 := Signal.register 0#15 ra1')
      (ro2 := Signal.register 0#15 ro2')
      (atSt := Signal.register 0#4 atSt')
      (atH := Signal.register 0#8 atH')
      (atT := Signal.register 0#8 atT')
      (atD := Signal.register 0#8 atD')
      (acc := Signal.register 0#32 acc')
      (aq := Signal.register 0#15 aq')
      (ka := Signal.register 0#15 ka')
      (dv1 := Signal.register false dv1')
      (yi := Signal.register 0#16 yi')
      (bestV := Signal.register 0#32 bestV')
      (bestI := Signal.register 0#16 bestI')
      (tokOutR := Signal.register 0#16 tokOutR')
      (trV := Signal.register false trV')
      (trLayer := Signal.register 0#4 trLayer')
      (trTag := Signal.register 0#6 trTag')
      (trIdx := Signal.register 0#16 trIdx')
      (trVal := Signal.register 0#32 trVal')
      (wReadyO := wReadyO')
      (rmsReadyO := rmsReadyO')
      (kvGo := Signal.register false kvGo')
      (kvBusy := Signal.register false kvBusy')
      (kvJob := Signal.register 0#2 kvJob')
      (kvPh := Signal.register 0#2 kvPh')
      (kvCnt := Signal.register 0#24 kvCnt')
      (kvFin := Signal.register false kvFin')
      (ldW := Signal.register 0#5 ldW')
      (ldRow := Signal.register 0#8 ldRow')
      (ldAddr := Signal.register 0#12 ldAddr')
      (kbE := Signal.register false kbE')
      (vbE := Signal.register false vbE')
      (kaBE := Signal.register false kaBE')
      (vaBE := Signal.register false vaBE')
      (ldWA := Signal.register 0#12 ldWA')
      (ldWD := Signal.register 0#32 ldWD')
      (ldSA := Signal.register 0#8 ldSA')
      (ldSD := Signal.register 0#15 ldSD')
      (kvStat := Signal.register 0#3 kvStat')
      (kLn := Signal.register 0#2 kLn')
      (kvReqVO := kvReqVO')
      (kvReqWO := kvReqWO')
      (kvReqAO := kvReqAO')
      (kvReqLO := kvReqLO')
      (kvRRdyO := kvRRdyO')
      (kvWVO := kvWVO')
      (kvWDO := kvWDO')
  -- placement-table mode: the header word of an MV is the scale-record word `reqHdr` (valid with `reqHasHdr` while `reqValid`); the
  -- request itself (`reqBase`, `reqLen`) still counts that header word in `reqLen`, and the stream still delivers it first
  let opHasHdrO : Signal dom Bool := (lutList 1 (SeqState.pc st) 0 (ops.map (·.hasHdr))) === (K 1 1 : Signal dom (BitVec 1))
  let reqHdrO : Signal dom (BitVec 24) := lutList 24 (SeqState.pc st) 0 (ops.map (·.hdr)) + SeqState.lwb st
  SeqOut.mk (reqHasHdr := opHasHdrO) (reqHdr := reqHdrO) (reqValid := SeqState.wlSt st === (K 2 1 : Signal dom (BitVec 2)))
    (reqBase := SeqState.wlBase st) (reqLen := SeqState.wlLen st) (wReady := SeqState.wReadyO st)
    (trV := SeqState.trV st) (trLayer := SeqState.trLayer st) (trTag := SeqState.trTag st) (trIdx := SeqState.trIdx st) (trVal := SeqState.trVal st)
    (tokV := SeqState.tokV st) (tokOut := SeqState.tokOutR st) (busy := SeqState.busy st) (pc := SeqState.pc st) (layer := SeqState.layer st)
    (cycles := SeqState.cyc st) (rmsReady := SeqState.rmsReadyO st)
    (kvReqValid := SeqState.kvReqVO st) (kvReqWrite := SeqState.kvReqWO st) (kvAddr := SeqState.kvReqAO st) (kvLen := SeqState.kvReqLO st)
    (kvRReady := SeqState.kvRRdyO st) (kvWValid := SeqState.kvWVO st) (kvWData := SeqState.kvWDO st) (kvStatus := SeqState.kvStat st)

/-- The layer sequencer with the internal KV cache and no KV port (the interface of the earlier tests): the KV response is tied off. -/
def layerSeq (cfg : SeqCfg) (host : Signal dom HostCmd) (w : Signal dom SeqWeightIn) : Signal dom SeqOut :=
  layerSeqKV cfg host w (SeqKvIn.mk (ack := Signal.pure false) (rValid := Signal.pure false) (rData := Signal.pure 0#32) (wReady := Signal.pure false))

/-- The sequencer as module ports: one port per `SeqOut` field (name = field name); the module-port adapter of `SeqOut`. -/
structure SeqPins (dom : DomainConfig) where
  reqHasHdr : Signal dom Bool
  reqHdr : Signal dom (BitVec 24)
  reqValid : Signal dom Bool
  reqBase : Signal dom (BitVec 24)
  reqLen : Signal dom (BitVec 24)
  wReady : Signal dom Bool
  trV : Signal dom Bool
  trLayer : Signal dom (BitVec 4)
  trTag : Signal dom (BitVec 6)
  trIdx : Signal dom (BitVec 16)
  trVal : Signal dom (BitVec 32)
  tokV : Signal dom Bool
  tokOut : Signal dom (BitVec 16)
  busy : Signal dom Bool
  pc : Signal dom (BitVec 6)
  layer : Signal dom (BitVec 4)
  cycles : Signal dom (BitVec 32)
  rmsReady : Signal dom Bool
  kvReqValid : Signal dom Bool
  kvReqWrite : Signal dom Bool
  kvAddr : Signal dom (BitVec 24)
  kvLen : Signal dom (BitVec 24)
  kvRReady : Signal dom Bool
  kvWValid : Signal dom Bool
  kvWData : Signal dom (BitVec 32)
  kvStatus : Signal dom (BitVec 3)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (SeqPins dom) dom := ⟨⟩

def seqPins {dom : DomainConfig} (o : Signal dom SeqOut) : SeqPins dom :=
  { reqHasHdr := SeqOut.reqHasHdr o,
    reqHdr := SeqOut.reqHdr o,
    reqValid := SeqOut.reqValid o,
    reqBase := SeqOut.reqBase o,
    reqLen := SeqOut.reqLen o,
    wReady := SeqOut.wReady o,
    trV := SeqOut.trV o,
    trLayer := SeqOut.trLayer o,
    trTag := SeqOut.trTag o,
    trIdx := SeqOut.trIdx o,
    trVal := SeqOut.trVal o,
    tokV := SeqOut.tokV o,
    tokOut := SeqOut.tokOut o,
    busy := SeqOut.busy o,
    pc := SeqOut.pc o,
    layer := SeqOut.layer o,
    cycles := SeqOut.cycles o,
    rmsReady := SeqOut.rmsReady o,
    kvReqValid := SeqOut.kvReqValid o,
    kvReqWrite := SeqOut.kvReqWrite o,
    kvAddr := SeqOut.kvAddr o,
    kvLen := SeqOut.kvLen o,
    kvRReady := SeqOut.kvRReady o,
    kvWValid := SeqOut.kvWValid o,
    kvWData := SeqOut.kvWData o,
    kvStatus := SeqOut.kvStatus o }

end Sparkle.IP.BitNet.Seq
