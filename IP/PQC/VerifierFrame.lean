/-
  IP.PQC.VerifierFrame — the framed byte-stream layer (notes/pqc/contract.md §5.1), VERIFY only,
  around `IP.PQC.VerifierHW.verifierHW`.

  request:  cmd (1) || len (2, BE) || payload (len)      response: status (1) || len (2, BE) || payload
  cmd 0x01 VERIFY (len 6852) -> status 0, len 1, 0x01 accept / 0x00 reject.
  Wrong len -> status 1, unknown cmd (incl. 0x02 KEYGEN / 0x03 SIGN, not in hardware yet) -> status 2;
  both still consume exactly len payload bytes, skip Compute, answer len 0.

  Phases (phaseR): 0 Idle, 1 Receive, 2 Compute, 3 Respond, 4 Clear.
  Receive sub-state (subR): 0 len hi, 1 len lo, 2 payload.
-/
import Sparkle
import IP.PQC.VerifierHW

namespace Sparkle.IP.PQC.VerifierFrame

open Sparkle.Core.Domain
open Sparkle.Core.Signal

structure FrameOut (dom : DomainConfig) where
  inReady  : Signal dom Bool
  outValid : Signal dom Bool
  outData  : Signal dom (BitVec 8)
  busy     : Signal dom Bool
  done     : Signal dom Bool
  phase    : Signal dom (BitVec 3)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (FrameOut dom) dom := ⟨⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
def verifierFrame {dom : DomainConfig}
    (inValid : Signal dom Bool) (inData : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : FrameOut dom :=
  circuit do
    let phaseR ← Signal.reg (0#3)
    let subR ← Signal.reg (0#2)
    let cmdR ← Signal.reg (0#8)
    let lenHiR ← Signal.reg (0#8)
    let remR ← Signal.reg (0#16)
    let statR ← Signal.reg (0#8)
    let addrR ← Signal.reg (0#13)
    let startedR ← Signal.reg false
    let rIdxR ← Signal.reg (0#2)
    let resR ← Signal.reg false

    let isIdle := ((phaseR : Signal dom (BitVec 3)) === (0#3 : BitVec 3) : Signal dom Bool)
    let isRx := ((phaseR : Signal dom (BitVec 3)) === (1#3 : BitVec 3) : Signal dom Bool)
    let isCmp := ((phaseR : Signal dom (BitVec 3)) === (2#3 : BitVec 3) : Signal dom Bool)
    let isRsp := ((phaseR : Signal dom (BitVec 3)) === (3#3 : BitVec 3) : Signal dom Bool)
    let isClr := ((phaseR : Signal dom (BitVec 3)) === (4#3 : BitVec 3) : Signal dom Bool)
    let inReady := (isIdle ||| isRx : Signal dom Bool)
    let take := (inValid &&& inReady : Signal dom Bool)
    let sub0 := ((subR : Signal dom (BitVec 2)) === (0#2 : BitVec 2) : Signal dom Bool)
    let sub1 := ((subR : Signal dom (BitVec 2)) === (1#2 : BitVec 2) : Signal dom Bool)
    let sub2 := ((subR : Signal dom (BitVec 2)) === (2#2 : BitVec 2) : Signal dom Bool)
    let rxLenHi := ((isRx &&& sub0 : Signal dom Bool) &&& take : Signal dom Bool)
    let rxLenLo := ((isRx &&& sub1 : Signal dom Bool) &&& take : Signal dom Bool)
    let rxPay := ((isRx &&& sub2 : Signal dom Bool) &&& take : Signal dom Bool)
    let fullLen := (((lenHiR : Signal dom (BitVec 8)) ++ inData) : Signal dom (BitVec 16))
    let lenZero := (fullLen === (0#16 : BitVec 16) : Signal dom Bool)
    let lenOk := (fullLen === (6852#16 : BitVec 16) : Signal dom Bool)
    let cmdIsV := ((cmdR : Signal dom (BitVec 8)) === (1#8 : BitVec 8) : Signal dom Bool)
    let newStat := (Signal.mux cmdIsV (Signal.mux lenOk (Signal.pure 0#8 : Signal dom (BitVec 8)) (Signal.pure 1#8 : Signal dom (BitVec 8))) (Signal.pure 2#8 : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    let statOk := ((statR : Signal dom (BitVec 8)) === (0#8 : BitVec 8) : Signal dom Bool)
    let remOne := ((remR : Signal dom (BitVec 16)) === (1#16 : BitVec 16) : Signal dom Bool)
    let lastPay := (rxPay &&& remOne : Signal dom Bool)

    let startPulse := (((isCmp &&& (~~~(startedR : Signal dom Bool)) : Signal dom Bool)) &&& statOk : Signal dom Bool)
    let loadEn := (rxPay &&& statOk : Signal dom Bool)
    let core := Sparkle.IP.PQC.VerifierHW.verifierHW startPulse loadEn (addrR : Signal dom (BitVec 13)) inData

    let coreDone := (((isCmp &&& (startedR : Signal dom Bool)) &&& core.done) : Signal dom Bool)
    let cmpDone := ((~~~statOk : Signal dom Bool) &&& isCmp ||| coreDone : Signal dom Bool)

    let rLast := (((rIdxR : Signal dom (BitVec 2)) === (Signal.mux statOk (Signal.pure 3#2 : Signal dom (BitVec 2)) (Signal.pure 2#2 : Signal dom (BitVec 2))) : Signal dom Bool))
    let hs := (isRsp &&& outReady : Signal dom Bool)
    let lastHs := (hs &&& rLast : Signal dom Bool)
    let outData := (Signal.mux ((rIdxR : Signal dom (BitVec 2)) === (0#2 : BitVec 2) : Signal dom Bool) (statR : Signal dom (BitVec 8))
      (Signal.mux ((rIdxR : Signal dom (BitVec 2)) === (1#2 : BitVec 2) : Signal dom Bool) (Signal.pure 0#8 : Signal dom (BitVec 8))
        (Signal.mux ((rIdxR : Signal dom (BitVec 2)) === (2#2 : BitVec 2) : Signal dom Bool)
          (Signal.mux statOk (Signal.pure 1#8 : Signal dom (BitVec 8)) (Signal.pure 0#8 : Signal dom (BitVec 8)))
          (Signal.mux (resR : Signal dom Bool) (Signal.pure 1#8 : Signal dom (BitVec 8)) (Signal.pure 0#8 : Signal dom (BitVec 8))))) : Signal dom (BitVec 8))

    phaseR <~ (Signal.mux (isIdle &&& take : Signal dom Bool) (Signal.pure 1#3 : Signal dom (BitVec 3))
      (Signal.mux ((rxLenLo &&& lenZero : Signal dom Bool) ||| lastPay : Signal dom Bool) (Signal.pure 2#3 : Signal dom (BitVec 3))
        (Signal.mux cmpDone (Signal.pure 3#3 : Signal dom (BitVec 3))
          (Signal.mux lastHs (Signal.pure 4#3 : Signal dom (BitVec 3))
            (Signal.mux (isClr &&& (~~~core.busy : Signal dom Bool) : Signal dom Bool) (Signal.pure 0#3 : Signal dom (BitVec 3))
              (phaseR : Signal dom (BitVec 3)))))) : Signal dom (BitVec 3))
    subR <~ (Signal.mux rxLenHi (Signal.pure 1#2 : Signal dom (BitVec 2))
      (Signal.mux rxLenLo (Signal.mux lenZero (Signal.pure 0#2 : Signal dom (BitVec 2)) (Signal.pure 2#2 : Signal dom (BitVec 2)))
        (Signal.mux lastPay (Signal.pure 0#2 : Signal dom (BitVec 2)) (subR : Signal dom (BitVec 2)))) : Signal dom (BitVec 2))
    cmdR <~ (Signal.mux (isIdle &&& take : Signal dom Bool) inData (cmdR : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    lenHiR <~ (Signal.mux rxLenHi inData (lenHiR : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    remR <~ (Signal.mux rxLenLo fullLen (Signal.mux rxPay ((remR : Signal dom (BitVec 16)) - (Signal.pure 1#16 : Signal dom (BitVec 16)) : Signal dom (BitVec 16)) (remR : Signal dom (BitVec 16))) : Signal dom (BitVec 16))
    statR <~ (Signal.mux rxLenLo newStat (Signal.mux isClr (Signal.pure 0#8 : Signal dom (BitVec 8)) (statR : Signal dom (BitVec 8))) : Signal dom (BitVec 8))
    addrR <~ (Signal.mux isClr (Signal.pure 0#13 : Signal dom (BitVec 13)) (Signal.mux loadEn ((addrR : Signal dom (BitVec 13)) + (Signal.pure 1#13 : Signal dom (BitVec 13)) : Signal dom (BitVec 13)) (addrR : Signal dom (BitVec 13))) : Signal dom (BitVec 13))
    startedR <~ (Signal.mux isClr (Signal.pure false : Signal dom Bool) (Signal.mux startPulse (Signal.pure true : Signal dom Bool) (startedR : Signal dom Bool)) : Signal dom Bool)
    rIdxR <~ (Signal.mux isClr (Signal.pure 0#2 : Signal dom (BitVec 2)) (Signal.mux hs ((rIdxR : Signal dom (BitVec 2)) + (Signal.pure 1#2 : Signal dom (BitVec 2)) : Signal dom (BitVec 2)) (rIdxR : Signal dom (BitVec 2))) : Signal dom (BitVec 2))
    resR <~ (Signal.mux coreDone core.accept (Signal.mux isClr (Signal.pure false : Signal dom Bool) (resR : Signal dom Bool)) : Signal dom Bool)

    return ({ inReady := inReady
            , outValid := isRsp
            , outData := outData
            , busy := (~~~isIdle : Signal dom Bool)
            , done := lastHs
            , phase := (phaseR : Signal dom (BitVec 3)) } : FrameOut dom)

end Sparkle.IP.PQC.VerifierFrame
