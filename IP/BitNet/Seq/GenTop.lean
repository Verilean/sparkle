import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import IP.BitNet.Seq.LayerSeq
import IP.BitNet.Seq.Placed
import IP.BitNet.Seq.WeightBind
import IP.BitNet.Seq.KvPort
import IP.BitNet.SDRAM.Controller

/-!
  Generation top (simulation): layer sequencer + weight binding + SDRAM controller / stream reader, one module.

  Inputs : startTok tokIn selfFeed seqReset dbgFault (sequencer), dqIn (SDRAM data pins, driven by the behavioural model).
  Output (LSB first): the sequencer bundle (195 bits, see `layerSeq`), then the `sdramTop` bundle (88 bits, see `Controller.lean`),
  then the binding bundle (82 bits, see `WeightBind.lean`), the KV arbiter bundle (5 bits, `KvPort.lean`) and the sequencer's KV port bundle
  (87 bits, `layerSeqKV`).  Offsets: sequencer 0, SDRAM 195, binding 283, KV arbiter 365, KV port 370.
  With `cfg.kvExt` the KV cache goes through the SDRAM: the KV port requests are multiplexed onto the controller by `kvPort` (the SDRAM
  controller must be built with `wFifo := true`); without it the SDRAM is only read and the KV cache is internal.  The image is placed in the
  model by the test bench.
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.IP.BitNet.SDRAM

abbrev SeqOutT := Bool × (BitVec 24 × (Bool × (BitVec 24 × (BitVec 24 × (Bool × (Bool × (BitVec 4 × (BitVec 6 × (BitVec 16 × (BitVec 32 ×
        (Bool × (BitVec 16 × (Bool × (BitVec 6 × (BitVec 4 × (BitVec 32 × Bool))))))))))))))))

set_option linter.unusedVariables false in
/-- `genTop` with a LOADER port on the SDRAM controller (model loader of the board link, LOAD / CHECK / READBACK frames): while `ldSel` is high the
controller's request / write data / stream-ready inputs come from `ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady` instead of the weight binding
and the KV port (both are idle then: the link selects the loader only while no generation is running).  In `wFifo` mode the loader pushes a word
into the write FIFO on `ldWValid && wReady` (the link gates `ldWValid` to the words of the burst sequence); in the legacy mode the word is taken on
`wReady`.  The controller's `wReady` output is bundle bit 195 + 37. -/
def genTopL (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel : Signal defaultDomain Bool) (ldReqV : Signal defaultDomain Bool) (ldWrite : Signal defaultDomain Bool)
    (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22)) (ldWValid : Signal defaultDomain Bool)
    (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool)
    : Signal defaultDomain (BitVec 87 × (BitVec 5 × (BitVec 82 × (BitVec 88 × SeqOutT)))) :=
  let lp := Signal.loop (dom := defaultDomain) (α := (BitVec 87 × SeqOutT) × (BitVec 88 × (BitVec 82 × BitVec 5))) fun self =>
    let seqAll := Signal.fst self
    let kvO := Signal.fst seqAll
    let seqO := Signal.snd seqAll
    let sdO := Signal.fst (Signal.snd self)
    let bnO := Signal.fst (Signal.snd (Signal.snd self))
    let kpO := Signal.snd (Signal.snd (Signal.snd self))
    -- binding outputs
    let bWData : Signal defaultDomain (BitVec 32) := Signal.map (BitVec.extractLsb' 0 32 ·) bnO
    let bWValid : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 32 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bAck : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 33 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bSReady : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 34 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bReqV : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 35 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bAddr : Signal defaultDomain (BitVec 21) := Signal.map (BitVec.extractLsb' 36 21 ·) bnO
    let bLen : Signal defaultDomain (BitVec 22) := Signal.map (BitVec.extractLsb' 57 22 ·) bnO
    let bIdle : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 81 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    -- KV arbiter outputs: ack bit 0, driveReq bit 1, owns bit 2
    let kAck : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 0 1 ·) kpO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kDrive : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 1 1 ·) kpO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kOwns : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 2 1 ·) kpO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    -- sequencer KV port fields (see `layerSeqKV`): reqValid 86, reqWrite 85, addr 61..84, len 37..60, rReady 36, wValid 35, wData 3..34, status 0..2
    let kReqV : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 86 1 ·) kvO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kReqW : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 85 1 ·) kvO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kAddr : Signal defaultDomain (BitVec 24) := Signal.map (BitVec.extractLsb' 61 24 ·) kvO
    let kLen : Signal defaultDomain (BitVec 24) := Signal.map (BitVec.extractLsb' 37 24 ·) kvO
    let kRRdy : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 36 1 ·) kvO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kWV : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 35 1 ·) kvO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let kWD : Signal defaultDomain (BitVec 32) := Signal.map (BitVec.extractLsb' 3 32 ·) kvO
    -- sequencer port fields (see the output bundle of `layerSeq`)
    let sqHasHdr := Signal.fst seqO
    let sqHdr := Signal.fst (Signal.snd seqO)
    let sqValid := Signal.fst (Signal.snd (Signal.snd seqO))
    let sqBase := Signal.fst (Signal.snd (Signal.snd (Signal.snd seqO)))
    let sqLen := Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd seqO))))
    let sqWReady := Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd (Signal.snd seqO)))))
    -- SDRAM controller outputs: reqReady bit 38 (of its 88), sValid bit 33, sData bits 1..32, wReady bit 37, done bit 0
    let sdReqReady : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 38 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdValid : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 33 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdWReady : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 37 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdDone : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 0 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdData : Signal defaultDomain (BitVec 32) := Signal.map (BitVec.extractLsb' 1 32 ·) sdO
    -- sequencer (weight port + KV port)
    let seqN := layerSeqKV cfg startTok tokIn selfFeed seqReset bAck bWValid bWData dbgFault kAck (sdValid &&& kOwns) sdData sdWReady
    -- weight binding: sees no request / no stream while the KV port owns the controller
    let bnN := weightBind (sqValid &&& (~~~kOwns)) sqBase sqLen sqHdr sqHasHdr sqWReady (sdReqReady &&& (~~~kOwns)) (sdValid &&& (~~~kOwns)) sdData
    let kpN := kvPort kReqV kAddr kLen sqValid bIdle sdReqReady sdDone
    -- controller request: the KV port's while it drives, else the weight binding's
    let rqV : Signal defaultDomain Bool := Signal.mux kDrive kReqV bReqV
    let rqW : Signal defaultDomain Bool := Signal.mux kDrive kReqW (Signal.pure false)
    let rqA : Signal defaultDomain (BitVec 21) := Signal.mux kDrive (Signal.map (BitVec.extractLsb' 0 21 ·) kAddr) bAddr
    let rqL : Signal defaultDomain (BitVec 22) := Signal.mux kDrive (Signal.map (BitVec.extractLsb' 0 22 ·) kLen) bLen
    let rqS : Signal defaultDomain Bool := Signal.mux kOwns kRRdy bSReady
    let sdN := sdramTop p (kk 3 cACT) (Signal.mux ldSel ldReqV rqV) (Signal.mux ldSel ldWrite rqW) (Signal.mux ldSel ldAddr rqA)
      (Signal.mux ldSel ldLen rqL) (Signal.mux ldSel ldWValid kWV) (Signal.mux ldSel ldWData kWD) (Signal.mux ldSel ldSReady rqS) dqIn (kk 1 0)
    bundle2 seqN (bundle2 sdN (bundle2 bnN kpN))
  bundle2 (Signal.fst (Signal.fst lp)) (bundle2 (Signal.snd (Signal.snd (Signal.snd lp))) (bundle2 (Signal.fst (Signal.snd (Signal.snd lp))) (bundle2 (Signal.fst (Signal.snd lp)) (Signal.snd (Signal.fst lp)))))

/-- The generation top without a loader (the loader inputs tied off): the simulation tests' top. -/
def genTop (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    : Signal defaultDomain (BitVec 87 × (BitVec 5 × (BitVec 82 × (BitVec 88 × SeqOutT)))) :=
  genTopL cfg p startTok tokIn selfFeed seqReset dbgFault dqIn (Signal.pure false) (Signal.pure false) (Signal.pure false)
    (Signal.pure 0#21) (Signal.pure 0#22) (Signal.pure false) (Signal.pure 0#32) (Signal.pure false)

end Sparkle.IP.BitNet.Seq
