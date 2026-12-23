import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import IP.BitNet.Seq.LayerSeq
import IP.BitNet.Seq.Placed
import IP.BitNet.Seq.WeightBind
import IP.BitNet.SDRAM.Controller

/-!
  Generation top (simulation): layer sequencer + weight binding + SDRAM controller / stream reader, one module.

  Inputs : startTok tokIn selfFeed seqReset dbgFault (sequencer), dqIn (SDRAM data pins, driven by the behavioural model).
  Output (LSB first): the sequencer bundle (195 bits, see `layerSeq`), then the `sdramTop` bundle (88 bits, see `Controller.lean`),
  then the binding bundle (81 bits, see `WeightBind.lean`).  Offsets: sequencer 0, SDRAM 195, binding 283.
  `genTop`: the SDRAM is only read (reqWrite = 0); the image is placed in the model by the test bench.  `genTopL` adds a loader port (writes / reads
  of the SDRAM through the controller's own request path, for the board link's LOAD / CHECKSUM / READBACK frames).
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.IP.BitNet.SDRAM

abbrev SeqOutT := Bool × (BitVec 24 × (Bool × (BitVec 24 × (BitVec 24 × (Bool × (Bool × (BitVec 4 × (BitVec 6 × (BitVec 16 × (BitVec 32 ×
        (Bool × (BitVec 16 × (Bool × (BitVec 6 × (BitVec 4 × (BitVec 32 × Bool))))))))))))))))

set_option linter.unusedVariables false in
/-- `genTop` with a LOADER port on the SDRAM controller (model loader of the board link): while `ldSel` is high the controller's request / write
data / stream-ready inputs come from `ldReqV ldWrite ldAddr ldLen ldWData ldSReady` instead of the weight binding (which is idle then, the link
only selects the loader while no generation is running).  The write data is consumed on the cycles where the controller's `wReady` output
(bundle bit 195 + 37) is high, the cycle in which the first beat of a burst is accepted included. -/
def genTopL (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel : Signal defaultDomain Bool) (ldReqV : Signal defaultDomain Bool) (ldWrite : Signal defaultDomain Bool)
    (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22)) (ldWData : Signal defaultDomain (BitVec 32))
    (ldSReady : Signal defaultDomain Bool)
    : Signal defaultDomain (BitVec 81 × (BitVec 88 × SeqOutT)) :=
  let lp := Signal.loop (dom := defaultDomain) (α := SeqOutT × (BitVec 88 × BitVec 81)) fun self =>
    let seqO := Signal.fst self
    let sdO := Signal.fst (Signal.snd self)
    let bnO := Signal.snd (Signal.snd self)
    -- binding outputs
    let bWData : Signal defaultDomain (BitVec 32) := Signal.map (BitVec.extractLsb' 0 32 ·) bnO
    let bWValid : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 32 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bAck : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 33 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bSReady : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 34 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bReqV : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 35 1 ·) bnO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let bAddr : Signal defaultDomain (BitVec 21) := Signal.map (BitVec.extractLsb' 36 21 ·) bnO
    let bLen : Signal defaultDomain (BitVec 22) := Signal.map (BitVec.extractLsb' 57 22 ·) bnO
    -- sequencer
    let seqN := layerSeq cfg startTok tokIn selfFeed seqReset bAck bWValid bWData dbgFault
    -- sequencer port fields (see the output bundle of `layerSeq`)
    let sqHasHdr := Signal.fst seqO
    let sqHdr := Signal.fst (Signal.snd seqO)
    let sqValid := Signal.fst (Signal.snd (Signal.snd seqO))
    let sqBase := Signal.fst (Signal.snd (Signal.snd (Signal.snd seqO)))
    let sqLen := Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd seqO))))
    let sqWReady := Signal.fst (Signal.snd (Signal.snd (Signal.snd (Signal.snd (Signal.snd seqO)))))
    -- SDRAM controller outputs: reqReady bit 38 (of its 88), sValid bit 33, sData bits 1..32
    let sdReqReady : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 38 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdValid : Signal defaultDomain Bool := (Signal.map (BitVec.extractLsb' 33 1 ·) sdO === (Signal.pure 1#1 : Signal defaultDomain (BitVec 1)))
    let sdData : Signal defaultDomain (BitVec 32) := Signal.map (BitVec.extractLsb' 1 32 ·) sdO
    let bnN := weightBind sqValid sqBase sqLen sqHdr sqHasHdr sqWReady sdReqReady sdValid sdData
    let sdN := sdramTop p (kk 3 cACT) (Signal.mux ldSel ldReqV bReqV) (Signal.mux ldSel ldWrite (Signal.pure false)) (Signal.mux ldSel ldAddr bAddr)
      (Signal.mux ldSel ldLen bLen) (Signal.pure false) (Signal.mux ldSel ldWData (Signal.pure 0#32)) (Signal.mux ldSel ldSReady bSReady) dqIn (kk 1 0)
    bundle2 seqN (bundle2 sdN bnN)
  bundle2 (Signal.snd (Signal.snd lp)) (bundle2 (Signal.fst (Signal.snd lp)) (Signal.fst lp))

/-- The generation top without a loader (the loader inputs tied off): the simulation tests' top. -/
def genTop (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    : Signal defaultDomain (BitVec 81 × (BitVec 88 × SeqOutT)) :=
  genTopL cfg p startTok tokIn selfFeed seqReset dbgFault dqIn (Signal.pure false) (Signal.pure false) (Signal.pure false)
    (Signal.pure 0#21) (Signal.pure 0#22) (Signal.pure 0#32) (Signal.pure false)

end Sparkle.IP.BitNet.Seq
