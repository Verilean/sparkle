import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import Sparkle.Core.StateMacro
import IP.BitNet.SDRAM.Controller

/-!
  Weight-port binding: the layer sequencer's abstract weight port  <->  the SDRAM controller's request / stream interface.

  Sequencer side (`layerSeq`): a request (`reqBase`, `reqLen` in 32-bit WORDS, plus for a matrix-vector tensor `reqHasHdr` / `reqHdr`),
  acknowledged by `reqAck`; the word stream then carries exactly `reqLen` words (ready/valid), the first of a matrix being the header
  word `M | k<<16`.  Addresses come from the generated placement table (byte address / 4), see `Placed` in `Seq/Config.lean`.

  SDRAM side (`sdramTop`): a read request needs a word address and a length that are multiples of the burst length BL = 8 words.

  What this module does, per sequencer request:
    * with `reqHasHdr`: first one SDRAM read covering the scale-record word `reqHdr`, of which only that word is forwarded (the
      stream header of the tensor); then the matrix read for `reqLen - 1` words from `reqBase`;
    * without it: one read of `reqLen` words from `reqBase`;
    * every read is widened to the enclosing BL-aligned span (`addr & ~7` ... rounded up): the words before the wanted ones and after
      them are popped from the stream reader and dropped.  The placement table pads every tensor to a 32-byte burst, so the widened
      read never leaves the tensor's allocation; the widening is what makes an embedding row (kD words at `tok * kD`, not aligned)
      and the 2-word global record readable.
  Sticky status bits: bit 0 = a request of length zero (undefined; also a header tensor of length 1, whose body would be empty, and a
  header tensor of length 0), bit 1 = a read whose BL-aligned span does not lie entirely within the 2^21-word address space of the
  controller (start and rounded end are computed in 26 bits, so neither the 24-bit request fields nor the rounding can wrap; checked for
  the header read and the body read separately).  An invalid request is NOT suppressed: it is still driven to the controller with
  truncated address / length fields and streamed, but the sticky status makes the whole run invalid, so no consumer may use its data
  (the generation drivers reject a run with non-zero status).  (A request that arrives while the previous read's dropped tail words are still being
  popped is NOT an error: the sequencer holds its request until acknowledged, and the binding takes it when it is idle again.)

  Output `WeightBindOut`, by name: the word stream to the sequencer (`wValid`, `wData`), the request acknowledge `ack`, the request / stream-ready channels to the
  controller (`reqValid`, `addr`, `len`, `sReady`), the sticky `status` and `idle`.
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.IP.BitNet.SDRAM
open Sparkle.Core.StateMacro

/- The sequencer's weight request and its stream-ready, as seen by the binding.  `reqLen` / `reqBase` count 32-bit words; `hasHdr` / `hdr` as above. -/
declare_signal_state WeightReq
  | valid : Bool := false
  | base : BitVec 24 := 0#24
  | len : BitVec 24 := 0#24
  | hdr : BitVec 24 := 0#24
  | hasHdr : Bool := false
  | wReady : Bool := false

/- The controller's response, as seen by the binding: request taken, a stream word valid, the word. -/
declare_signal_state BindSdramIn
  | reqReady : Bool := false
  | sValid : Bool := false
  | sData : BitVec 32 := 0#32

/- What the binding drives. -/
declare_signal_state WeightBindOut
  | wData : BitVec 32 := 0#32
  | wValid : Bool := false
  | ack : Bool := false
  | sReady : Bool := false
  | reqValid : Bool := false
  | addr : BitVec 21 := 0#21
  | len : BitVec 22 := 0#22
  | status : BitVec 2 := 0#2
  | idle : Bool := false

set_option linter.unusedVariables false in
def weightBind (sq : Signal defaultDomain WeightReq) (sd : Signal defaultDomain BindSdramIn) : Signal defaultDomain WeightBindOut :=
  let sqValid := WeightReq.valid sq
  let sqBase := WeightReq.base sq
  let sqLen := WeightReq.len sq
  let sqHdr := WeightReq.hdr sq
  let sqHasHdr := WeightReq.hasHdr sq
  let sqWReady := WeightReq.wReady sq
  let sdReqReady := BindSdramIn.reqReady sd
  let sdValid := BindSdramIn.sValid sd
  let sdData := BindSdramIn.sData sd
  circuit do
    let rSt ← Signal.reg (BitVec.ofNat 2 0)          -- 0 idle, 1 ack, 2 request to the controller, 3 stream
    let rHdrPh ← Signal.reg (BitVec.ofNat 1 0)       -- the current read is the header read
    let rBase ← Signal.reg (BitVec.ofNat 24 0)
    let rLen ← Signal.reg (BitVec.ofNat 24 0)
    let rAddr ← Signal.reg (BitVec.ofNat 21 0)
    let rSpan ← Signal.reg (BitVec.ofNat 22 0)
    let rSkip ← Signal.reg (BitVec.ofNat 3 0)
    let rFwd ← Signal.reg (BitVec.ofNat 24 0)
    let rLeft ← Signal.reg (BitVec.ofNat 22 0)
    let rViol ← Signal.reg (BitVec.ofNat 2 0)
    let st := (rSt : Signal defaultDomain (BitVec 2))
    let hdrPh := (rHdrPh : Signal defaultDomain (BitVec 1))
    let baseR := (rBase : Signal defaultDomain (BitVec 24))
    let lenR := (rLen : Signal defaultDomain (BitVec 24))
    let addrR := (rAddr : Signal defaultDomain (BitVec 21))
    let spanR := (rSpan : Signal defaultDomain (BitVec 22))
    let skipL := (rSkip : Signal defaultDomain (BitVec 3))
    let fwdL := (rFwd : Signal defaultDomain (BitVec 24))
    let leftL := (rLeft : Signal defaultDomain (BitVec 22))
    let viol := (rViol : Signal defaultDomain (BitVec 2))
    let isIdle := (st === kk 2 0 : Signal defaultDomain Bool)
    let isAck := (st === kk 2 1 : Signal defaultDomain Bool)
    let isReq := (st === kk 2 2 : Signal defaultDomain Bool)
    let isStr := (st === kk 2 3 : Signal defaultDomain Bool)
    -- word classification inside a stream
    let skipPh := (isStr &&& ~~~(isZ 3 skipL) : Signal defaultDomain Bool)
    let fwdPh := (isStr &&& isZ 3 skipL &&& ~~~(isZ 24 fwdL) : Signal defaultDomain Bool)
    let dropPh := (isStr &&& ~~~skipPh &&& ~~~fwdPh : Signal defaultDomain Bool)
    let sdReady := (skipPh ||| dropPh ||| (fwdPh &&& sqWReady) : Signal defaultDomain Bool)
    let pop := (isStr &&& sdValid &&& sdReady : Signal defaultDomain Bool)
    let wValid := (fwdPh &&& sdValid : Signal defaultDomain Bool)
    let phDone := (pop &&& (leftL === kk 22 1) : Signal defaultDomain Bool)
    let idleGo := (isIdle &&& sqValid : Signal defaultDomain Bool)
    let hdrDone := (phDone &&& (hdrPh === kk 1 1) : Signal defaultDomain Bool)
    let load := (idleGo ||| hdrDone : Signal defaultDomain Bool)
    -- phase setup: wanted words [a, a+n); widened to the BL-aligned span
    let selA := Signal.mux isIdle (Signal.mux sqHasHdr sqHdr sqBase) baseR
    let selN := Signal.mux isIdle (Signal.mux sqHasHdr (kk 24 1) sqLen) (lenR - kk 24 1)
    -- the range check is done in 26 bits (no wrap): start of the BL-aligned span + its rounded length must lie within the 2^21-word
    -- address space, for every read (header read and body read alike)
    let a3 := (kk 23 0 ++ sl 0 3 selA : Signal defaultDomain (BitVec 26))
    let n26 := (kk 2 0 ++ selN : Signal defaultDomain (BitVec 26))
    let span26 := ((a3 + n26 + kk 26 7) &&& kk 26 67108856 : Signal defaultDomain (BitVec 26))
    let start26 := (kk 2 0 ++ (selA &&& kk 24 16777208) : Signal defaultDomain (BitVec 26))
    let end26 := (start26 + span26 : Signal defaultDomain (BitVec 26))
    let endHi := (sl 21 5 end26 : Signal defaultDomain (BitVec 5))
    let endLo := (sl 0 21 end26 : Signal defaultDomain (BitVec 21))
    -- end > 2^21  (end = 2^21 exactly is the last legal span)
    let ovf := (~~~(isZ 5 endHi) &&& ~~~((endHi === kk 5 1) &&& isZ 21 endLo) : Signal defaultDomain Bool)
    let addrN := (sl 0 21 (selA &&& kk 24 16777208) : Signal defaultDomain (BitVec 21))
    -- state
    let stN := Signal.mux isIdle (Signal.mux sqValid (kk 2 1) (kk 2 0))
      (Signal.mux isAck (kk 2 2)
        (Signal.mux isReq (Signal.mux sdReqReady (kk 2 3) (kk 2 2))
          (Signal.mux phDone (Signal.mux (hdrPh === kk 1 1) (kk 2 2) (kk 2 0)) (kk 2 3))))
    rSt <~ stN
    rHdrPh <~ (Signal.mux idleGo (b1 sqHasHdr) (Signal.mux hdrDone (kk 1 0) hdrPh) : Signal defaultDomain (BitVec 1))
    rBase <~ (Signal.mux idleGo sqBase baseR : Signal defaultDomain (BitVec 24))
    rLen <~ (Signal.mux idleGo sqLen lenR : Signal defaultDomain (BitVec 24))
    rAddr <~ (Signal.mux load addrN addrR : Signal defaultDomain (BitVec 21))
    rSpan <~ (Signal.mux load (sl 0 22 span26) spanR : Signal defaultDomain (BitVec 22))
    rSkip <~ (Signal.mux load (sl 0 3 selA) (Signal.mux (pop &&& skipPh) (skipL - kk 3 1) skipL) : Signal defaultDomain (BitVec 3))
    rFwd <~ (Signal.mux load selN (Signal.mux (pop &&& fwdPh) (fwdL - kk 24 1) fwdL) : Signal defaultDomain (BitVec 24))
    rLeft <~ (Signal.mux load (sl 0 22 span26) (Signal.mux pop (leftL - kk 22 1) leftL) : Signal defaultDomain (BitVec 22))
    let zeroLen := ((load &&& isZ 24 selN) ||| (idleGo &&& isZ 24 sqLen) : Signal defaultDomain Bool)
    rViol <~ (viol ||| (kk 1 0 ++ b1 zeroLen) ||| (b1 (load &&& ovf) ++ kk 1 0) : Signal defaultDomain (BitVec 2))
    return WeightBindOut.mk (wData := sdData) (wValid := wValid) (ack := isAck) (sReady := sdReady) (reqValid := isReq) (addr := addrR)
      (len := spanR) (status := viol) (idle := isIdle)

/-- The weight binding as module ports: one port per `WeightBindOut` field. -/
structure WeightBindPins (dom : DomainConfig) where
  wData : Signal dom (BitVec 32)
  wValid : Signal dom Bool
  ack : Signal dom Bool
  sReady : Signal dom Bool
  reqValid : Signal dom Bool
  addr : Signal dom (BitVec 21)
  len : Signal dom (BitVec 22)
  status : Signal dom (BitVec 2)
  idle : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (WeightBindPins dom) dom := ⟨⟩

def weightBindPins {dom : DomainConfig} (o : Signal dom WeightBindOut) : WeightBindPins dom :=
  { wData := WeightBindOut.wData o,
    wValid := WeightBindOut.wValid o,
    ack := WeightBindOut.ack o,
    sReady := WeightBindOut.sReady o,
    reqValid := WeightBindOut.reqValid o,
    addr := WeightBindOut.addr o,
    len := WeightBindOut.len o,
    status := WeightBindOut.status o,
    idle := WeightBindOut.idle o }

end Sparkle.IP.BitNet.Seq
