import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import IP.BitNet.Seq.LayerSeq
import IP.BitNet.Seq.Placed
import IP.BitNet.Seq.WeightBind
import IP.BitNet.Seq.KvPort
import IP.BitNet.SDRAM.Controller

/-!
  Generation top (simulation and board): layer sequencer + weight binding + SDRAM controller / stream reader, one module.

  Every connection between the four units is a named bundle (`SeqOut`, `WeightReq`, `BindSdramIn`, `WeightBindOut`, `KvArbReq`, `KvArbWatch`, `KvArbOut`, `SdramReq`,
  `SdramWriteData`, `SdramOut`); the module's own ports are named too:
    inputs  `startTok tokIn selfFeed seqReset dbgFault` (host command, `HostCmd`), `dqIn` (SDRAM data pins, driven by the behavioural model or the board),
            the loader port `ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady` (`LoaderReq`);
    outputs `GenPins`: `seq_*` (the sequencer: weight port, trace, token, status, KV port), `sdram_*` (controller: stream, handshakes, SDRAM pins), `bind_*` (weight binding),
            `kvArb_*` (KV arbiter); one Verilog port per field, named `<unit>_<field>`.
  With `cfg.kvExt` the KV cache goes through the SDRAM: the KV port requests are multiplexed onto the controller by `kvPort` (the SDRAM
  controller must be built with `wFifo := true`); without it the SDRAM is only read and the KV cache is internal.  The image is placed in the
  model by the test bench.

  The four units feed each other (`Signal.loop`), and a loop carries ONE signal: `genTopCore` packs the four unit bundles into one `Signal` for the loop and unpacks
  them again right at the loop (two local lets, the only place where the order of the four bundles matters; the types of the four are all different, so a mix-up
  does not type-check).  Nothing inside the bundles is addressed by position or bit offset.
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Core.StateMacro
open Sparkle.IP.BitNet.SDRAM

/- The host's command to the sequencer. -/
declare_signal_state HostCmd
  | startTok : Bool := false
  | tokIn : BitVec 16 := 0#16
  | selfFeed : Bool := false
  | seqReset : Bool := false
  | dbgFault : BitVec 3 := 0#3

/- The loader port of the SDRAM controller (model loader of the board link; LOAD / CHECK / READBACK frames): while `sel` is high the controller's request / write-data /
   stream-ready inputs come from the loader instead of the weight binding and the KV port (both are idle then: the link selects the loader only while no generation is running).
   In `wFifo` mode the loader pushes a word into the write FIFO on `wValid && SdramOut.wReady` (the link gates `wValid` to the words of the burst sequence); in the legacy
   mode the word is taken on `wReady`. -/
declare_signal_state LoaderReq
  | sel : Bool := false
  | reqValid : Bool := false
  | write : Bool := false
  | addr : BitVec 21 := 0#21
  | len : BitVec 22 := 0#22
  | wValid : Bool := false
  | wData : BitVec 32 := 0#32
  | sReady : Bool := false

/-- The module ports of the generation top: the unit bundles by name (port `<unit>_<field>`). -/
structure GenPins (dom : DomainConfig) where
  seq : SeqPins dom
  sdram : SdramPins dom
  bind : WeightBindPins dom
  kvArb : KvArbPins dom

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (GenPins dom) dom := ⟨⟩

-- The loop state of the generation top: the four unit bundles, by unit name.
declare_param_state GenUnits
  | seq : SeqOut
  | sdram : SdramOut
  | bind : WeightBindOut
  | kvArb : KvArbOut

set_option linter.unusedVariables false in
/-- The four units wired by name.  Returns the four unit bundles packed in one signal (see the module comment). -/
def genTopCore (cfg : SeqCfg) (p : SdramParams)
    (host : Signal defaultDomain HostCmd) (ld : Signal defaultDomain LoaderReq) (dqIn : Signal defaultDomain (BitVec 32))
    : Signal defaultDomain GenUnits :=
  Signal.loop (dom := defaultDomain) (α := GenUnits) fun self =>
    -- the one place where the loop's single signal is split into the four unit bundles
    let seqO := GenUnits.seq self
    let sdO := GenUnits.sdram self
    let bnO := GenUnits.bind self
    let kpO := GenUnits.kvArb self
    -- sequencer -> binding (weight request) and -> KV arbiter (KV request)
    let kOwns := KvArbOut.owns kpO
    let kDrive := KvArbOut.driveReq kpO
    let sdValid := SdramOut.sValid sdO
    let sdReqReady := SdramOut.reqReady sdO
    let sdData := SdramOut.sData sdO
    let seqN := layerSeqKV cfg (HostCmd.startTok host) (HostCmd.tokIn host) (HostCmd.selfFeed host) (HostCmd.seqReset host)
      (WeightBindOut.ack bnO) (WeightBindOut.wValid bnO) (WeightBindOut.wData bnO) (HostCmd.dbgFault host)
      (KvArbOut.ack kpO) (sdValid &&& kOwns) sdData (SdramOut.wReady sdO)
    -- weight binding: sees no request / no stream while the KV port owns the controller
    let bnN := weightBind
      (WeightReq.mk (valid := SeqOut.reqValid seqO &&& (~~~kOwns)) (base := SeqOut.reqBase seqO) (len := SeqOut.reqLen seqO)
        (hdr := SeqOut.reqHdr seqO) (hasHdr := SeqOut.reqHasHdr seqO) (wReady := SeqOut.wReady seqO))
      (BindSdramIn.mk (reqReady := sdReqReady &&& (~~~kOwns)) (sValid := sdValid &&& (~~~kOwns)) (sData := sdData))
    let kpN := kvPort
      (KvArbReq.mk (valid := SeqOut.kvReqValid seqO) (addr := SeqOut.kvAddr seqO) (len := SeqOut.kvLen seqO))
      (KvArbWatch.mk (weightReq := SeqOut.reqValid seqO) (wbIdle := WeightBindOut.idle bnO) (sdReqReady := sdReqReady) (sdDone := SdramOut.done sdO))
    -- controller request: the KV port's while it drives, else the weight binding's; the loader overrides both while `sel`
    let sel := LoaderReq.sel ld
    let rqV := Signal.mux kDrive (SeqOut.kvReqValid seqO) (WeightBindOut.reqValid bnO)
    let rqW := Signal.mux kDrive (SeqOut.kvReqWrite seqO) (Signal.pure false)
    let rqA : Signal defaultDomain (BitVec 21) := Signal.mux kDrive (Signal.map (BitVec.extractLsb' 0 21 ·) (SeqOut.kvAddr seqO)) (WeightBindOut.addr bnO)
    let rqL : Signal defaultDomain (BitVec 22) := Signal.mux kDrive (Signal.map (BitVec.extractLsb' 0 22 ·) (SeqOut.kvLen seqO)) (WeightBindOut.len bnO)
    let rqS := Signal.mux kOwns (SeqOut.kvRReady seqO) (WeightBindOut.sReady bnO)
    let sdReq := SdramReq.mk (valid := Signal.mux sel (LoaderReq.reqValid ld) rqV) (write := Signal.mux sel (LoaderReq.write ld) rqW)
      (addr := Signal.mux sel (LoaderReq.addr ld) rqA) (len := Signal.mux sel (LoaderReq.len ld) rqL)
    let sdWr := SdramWriteData.mk (valid := Signal.mux sel (LoaderReq.wValid ld) (SeqOut.kvWValid seqO))
      (data := Signal.mux sel (LoaderReq.wData ld) (SeqOut.kvWData seqO))
    let sdN := sdramTop p (kk 3 cACT) sdReq sdWr (Signal.mux sel (LoaderReq.sReady ld) rqS) dqIn (kk 1 0)
    GenUnits.mk (seq := seqN) (sdram := sdN) (bind := bnN) (kvArb := kpN)

/-- `genTopCore` as a Verilog top, ports named by unit and field (the external-ABI adapter: bundles -> `GenPins`). -/
def genTopL (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel : Signal defaultDomain Bool) (ldReqV : Signal defaultDomain Bool) (ldWrite : Signal defaultDomain Bool)
    (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22)) (ldWValid : Signal defaultDomain Bool)
    (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool)
    : GenPins defaultDomain :=
  let u := genTopCore cfg p
    (HostCmd.mk (startTok := startTok) (tokIn := tokIn) (selfFeed := selfFeed) (seqReset := seqReset) (dbgFault := dbgFault))
    (LoaderReq.mk (sel := ldSel) (reqValid := ldReqV) (write := ldWrite) (addr := ldAddr) (len := ldLen) (wValid := ldWValid)
      (wData := ldWData) (sReady := ldSReady))
    dqIn
  { seq := seqPins (GenUnits.seq u), sdram := sdramPins (GenUnits.sdram u),
    bind := weightBindPins (GenUnits.bind u), kvArb := kvArbPins (GenUnits.kvArb u) }

/-- The generation top without a loader (the loader inputs tied off): the simulation tests' top. -/
def genTop (cfg : SeqCfg) (p : SdramParams)
    (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    : GenPins defaultDomain :=
  genTopL cfg p startTok tokIn selfFeed seqReset dbgFault dqIn (Signal.pure false) (Signal.pure false) (Signal.pure false)
    (Signal.pure 0#21) (Signal.pure 0#22) (Signal.pure false) (Signal.pure 0#32) (Signal.pure false)

end Sparkle.IP.BitNet.Seq
