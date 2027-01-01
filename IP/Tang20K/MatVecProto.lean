/-
  Tang Nano 20K ternary matrix–vector unit: the frame protocol over UART bytes.
  Contract: notes/tang20k/bitlinear-plan.md §4 (frozen at 71c8e3f6).

  Byte level: `rxByte`/`rxValid` from `uartRxHW`, `txByte`/`txValid` to
  `uartTxHW` (a byte is taken when `txValid ∧ txReady`).  One transaction at a
  time: Hunt → header → payload → sum → Check → (Drain on error) → Execute →
  Send → Hunt.  Bytes that arrive outside Hunt/header/payload/sum are dropped
  (Drain only uses them to restart its idle timer).

  `idleLimit` is the 2 ms idle time in cycles (27,000 at 13.5 MHz; tests use a
  small value).

  States:
    0 Hunt   1 Cmd   2 LenLo   3 LenHi   4 Payload   5 Sum   6 Check
    7 Drain  8 CommitW (64 weight writes)   9 CopyX (64 x writes)
    10 Start  11 RunWait   12 Send   13 SendLast (wait for the last byte)
-/
import Sparkle
import Sparkle.Compiler.Elab
import IP.Tang20K.MatVecCore
import IP.Net.UART

namespace Sparkle.IP.Tang20K.MatVec

open Sparkle.Core.Domain
open Sparkle.Core.Signal

structure ProtoOut (dom : DomainConfig) where
  txByte : Signal dom (BitVec 8)
  txValid : Signal dom Bool
  state : Signal dom (BitVec 4)
  weightsValid : Signal dom Bool
  resultValid : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (ProtoOut dom) dom := ⟨⟩

@[hardware_module] def matVecProto {dom : DomainConfig}
    (rxByte : Signal dom (BitVec 8)) (rxValid : Signal dom Bool) (txReady : Signal dom Bool)
    (idleLimit : Signal dom (BitVec 16)) : ProtoOut dom :=
  circuit do
    let stR ← Signal.reg (0#4)
    let cmdR ← Signal.reg (0#8)
    let lenLoR ← Signal.reg (0#8)
    let sumR ← Signal.reg (0#8)          -- running sum of the received frame
    let idxR ← Signal.reg (0#7)          -- payload index
    let offLoR ← Signal.reg (0#8)        -- LOAD_W offset, captured from payload bytes 0, 1
    let offHiR ← Signal.reg (0#8)
    let idleR ← Signal.reg (0#16)        -- cycles since the last received byte
    let kR ← Signal.reg (0#7)            -- commit / copy counter
    let statusR ← Signal.reg (0#8)
    let respLenR ← Signal.reg (0#8)      -- response payload length (0, 2, 6, 132)
    let sR ← Signal.reg (0#8)            -- index of the byte to send
    let txSumR ← Signal.reg (0#8)
    let wValidR ← Signal.reg false
    let rValidR ← Signal.reg false
    let loadActR ← Signal.reg false
    let loadNextR ← Signal.reg (0#10)    -- next expected offset while a load is in progress
    let justSentR ← Signal.reg false     -- a byte was handed to the TX in the previous cycle

    let st := (stR : Signal dom (BitVec 4))
    let cmd := (cmdR : Signal dom (BitVec 8))
    let sum := (sumR : Signal dom (BitVec 8))
    let idx := (idxR : Signal dom (BitVec 7))
    let offLo := (offLoR : Signal dom (BitVec 8))
    let offHi := (offHiR : Signal dom (BitVec 8))
    let idle := (idleR : Signal dom (BitVec 16))
    let k := (kR : Signal dom (BitVec 7))
    let status := (statusR : Signal dom (BitVec 8))
    let respLen := (respLenR : Signal dom (BitVec 8))
    let s := (sR : Signal dom (BitVec 8))
    let txSum := (txSumR : Signal dom (BitVec 8))
    let wValid := (wValidR : Signal dom Bool)
    let rValid := (rValidR : Signal dom Bool)
    let loadAct := (loadActR : Signal dom Bool)
    let loadNext := (loadNextR : Signal dom (BitVec 10))

    let sHunt := st === 0#4
    let sCmd := st === 1#4
    let sLenLo := st === 2#4
    let sLenHi := st === 3#4
    let sPay := st === 4#4
    let sSum := st === 5#4
    let sCheck := st === 6#4
    let sDrain := st === 7#4
    let sCommit := st === 8#4
    let sCopy := st === 9#4
    let sStart := st === 10#4
    let sRunWait := st === 11#4
    let sSend := st === 12#4
    let sLast := st === 13#4
    let inFrame := sCmd ||| sLenLo ||| sLenHi ||| sPay ||| sSum

    -- header checks (in LenHi, on the length high byte)
    let isId := cmd === 1#8
    let isLoad := cmd === 2#8
    let isRun := cmd === 3#8
    let isRead := cmd === 4#8
    let known := isId ||| isLoad ||| isRun ||| isRead
    let lenLo := (lenLoR : Signal dom (BitVec 8))
    let fixedLo := Signal.mux isLoad (Signal.pure 66#8)
      (Signal.mux isRun (Signal.pure 64#8) (Signal.pure 0#8))
    let lenOk := (rxByte === 0#8) &&& (lenLo === fixedLo)
    let lenZero := lenLo === 0#8

    -- the payload buffer: 66 bytes, written in Payload, read in Commit/Copy
    let bufWe := sPay &&& rxValid
    let bufRdAddr := Signal.mux sCommit (k + 2#7) k
    let bufData := Signal.memoryComboRead idx rxByte bufWe bufRdAddr

    -- LOAD_W offset checks (in Check)
    let off10 := (Signal.map (fun v => BitVec.setWidth 10 v) offHi <<< 8#10) |||
      Signal.map (fun v => BitVec.setWidth 10 v) offLo
    let offAligned := (Signal.map (fun v => BitVec.extractLsb' 0 6 v) offLo === 0#6) &&&
      (Signal.map (fun v => BitVec.extractLsb' 2 6 v) offHi === 0#6)
    let offZero := (offLo === 0#8) &&& (offHi === 0#8)
    let offOk := offAligned &&& (offZero ||| (loadAct &&& (off10 === loadNext)))
    let offLast := off10 === 960#10

    -- the core
    let kLast := k === 63#7
    let k6 := Signal.map (fun v => BitVec.extractLsb' 0 6 v) k
    let wAddr := off10 + Signal.map (fun v => BitVec.setWidth 10 v) k6
    let yIdx := Signal.map (fun v => BitVec.extractLsb' 1 6 v) (s - 5#8)
    let core := matVecCore wAddr bufData sCommit k6 bufData sCopy sStart yIdx
    let coreIdle := ~~~ core.busy

    -- Check outcome
    let chkLoadOk := isLoad &&& offOk
    let chkRunOk := isRun &&& wValid
    let chkReadOk := isRead &&& rValid
    let chkOk := isId ||| chkLoadOk ||| chkRunOk ||| chkReadOk
    let chkStatus := Signal.mux isLoad (Signal.pure 3#8)
      (Signal.mux isRun (Signal.pure 5#8) (Signal.pure 6#8))

    -- response bytes
    let p := s - 5#8                                   -- payload index
    let lastIdx := respLen + 5#8                       -- index of the sum byte
    let isSumByte := s === lastIdx
    let yData := core.yData
    let cyc := core.cycles
    let yByte := Signal.mux (Signal.map (fun v => BitVec.extractLsb' 0 1 v) p === 0#1)
      (Signal.map (fun v => BitVec.extractLsb' 0 8 v) yData)
      (Signal.map (fun v => BitVec.extractLsb' 8 8 v) yData)
    let cycByte := Signal.mux (p === 128#8) (Signal.map (fun v => BitVec.extractLsb' 0 8 v) cyc)
      (Signal.mux (p === 129#8) (Signal.map (fun v => BitVec.extractLsb' 8 8 v) cyc)
        (Signal.mux (p === 130#8) (Signal.map (fun v => BitVec.extractLsb' 16 8 v) cyc)
          (Signal.map (fun v => BitVec.extractLsb' 24 8 v) cyc)))
    let ln16 := Signal.mux loadAct (Signal.map (fun v => BitVec.setWidth 16 v) loadNext)
      (Signal.pure 0xFFFF#16)
    let loadByte := Signal.mux (p === 0#8) (Signal.map (fun v => BitVec.extractLsb' 0 8 v) ln16)
      (Signal.map (fun v => BitVec.extractLsb' 8 8 v) ln16)
    let idByte := Signal.mux (p === 0#8) (Signal.pure 0xB1#8)
      (Signal.mux (p === 1#8) (Signal.pure 0x7A#8)
        (Signal.mux (p === 2#8) (Signal.pure 1#8) (Signal.pure 64#8)))
    let payByte := Signal.mux isId idByte
      (Signal.mux isLoad loadByte (Signal.mux (Signal.ult p (Signal.pure 128#8)) yByte cycByte))
    let txByte := Signal.mux (s === 0#8) (Signal.pure 0x5A#8)
      (Signal.mux (s === 1#8) status
        (Signal.mux (s === 2#8) cmd
          (Signal.mux (s === 3#8) respLen
            (Signal.mux (s === 4#8) (Signal.pure 0#8)
              (Signal.mux isSumByte txSum payByte)))))
    -- `txReady` may lag the TX by a cycle (it is registered at the top); after handing over a
    -- byte, wait one cycle before looking at it again
    let justSent := (justSentR : Signal dom Bool)
    let txOk := txReady &&& (~~~ justSent)
    let txValid := sSend &&& txOk
    let sentLast := txValid &&& isSumByte

    -- timeout / drain
    let idleHit := idle === idleLimit
    let toHunt := inFrame &&& (~~~ rxValid) &&& idleHit

    -- next state
    let afterLenHi := Signal.mux (~~~ known) (Signal.pure 7#4)
      (Signal.mux (~~~ lenOk) (Signal.pure 7#4)
        (Signal.mux lenZero (Signal.pure 5#4) (Signal.pure 4#4)))
    let payEnd := idx + 1#7 === Signal.map (fun v => BitVec.setWidth 7 v) lenLo
    let afterCheck := Signal.mux (~~~ chkOk) (Signal.pure 7#4)
      (Signal.mux isId (Signal.pure 12#4)
        (Signal.mux isLoad (Signal.pure 8#4)
          (Signal.mux isRun (Signal.pure 9#4) (Signal.pure 12#4))))
    let stNext :=
      Signal.mux toHunt (Signal.pure 0#4)
      (Signal.mux (sHunt &&& rxValid &&& (rxByte === 0xA5#8)) (Signal.pure 1#4)
      (Signal.mux (sCmd &&& rxValid) (Signal.pure 2#4)
      (Signal.mux (sLenLo &&& rxValid) (Signal.pure 3#4)
      (Signal.mux (sLenHi &&& rxValid) afterLenHi
      (Signal.mux (sPay &&& rxValid &&& payEnd) (Signal.pure 5#4)
      (Signal.mux (sSum &&& rxValid) (Signal.mux (rxByte === sum) (Signal.pure 6#4) (Signal.pure 7#4))
      (Signal.mux sCheck afterCheck
      (Signal.mux (sDrain &&& (~~~ rxValid) &&& idleHit) (Signal.pure 12#4)
      (Signal.mux (sCommit &&& kLast) (Signal.pure 12#4)
      (Signal.mux (sCopy &&& kLast) (Signal.pure 10#4)
      (Signal.mux sStart (Signal.pure 11#4)
      (Signal.mux (sRunWait &&& coreIdle) (Signal.pure 12#4)
      (Signal.mux sentLast (Signal.pure 13#4)
      (Signal.mux (sLast &&& txOk) (Signal.pure 0#4) st))))))))))))))

    stR <~ stNext
    cmdR <~ Signal.mux (sCmd &&& rxValid) rxByte cmd
    lenLoR <~ Signal.mux (sLenLo &&& rxValid) rxByte lenLo
    sumR <~ Signal.mux (sCmd &&& rxValid) rxByte
      (Signal.mux ((sLenLo ||| sLenHi ||| sPay) &&& rxValid) (sum + rxByte) sum)
    idxR <~ Signal.mux sLenHi (Signal.pure 0#7) (Signal.mux (sPay &&& rxValid) (idx + 1#7) idx)
    offLoR <~ Signal.mux (sPay &&& rxValid &&& (idx === 0#7)) rxByte offLo
    offHiR <~ Signal.mux (sPay &&& rxValid &&& (idx === 1#7)) rxByte offHi
    idleR <~ Signal.mux (rxValid ||| sHunt) (Signal.pure 0#16)
      (Signal.mux idleHit idle (idle + 1#16))
    kR <~ Signal.mux (sCommit ||| sCopy) (k + 1#7) (Signal.pure 0#7)
    -- status and response length: set on the way to Drain or Send
    let errHdr := sLenHi &&& rxValid &&& ((~~~ known) ||| (~~~ lenOk))
    let hdrStatus := Signal.mux (~~~ known) (Signal.pure 4#8) (Signal.pure 2#8)
    let errSum := sSum &&& rxValid &&& (~~~ (rxByte === sum))
    let errChk := sCheck &&& (~~~ chkOk)
    statusR <~ Signal.mux errHdr hdrStatus
      (Signal.mux errSum (Signal.pure 1#8)
        (Signal.mux errChk chkStatus
          (Signal.mux sCheck (Signal.pure 0#8) status)))
    -- error: only LOAD_W carries a payload (loadNext); success: 6 / 2 / 132 / 132
    let errLen := Signal.mux isLoad (Signal.pure 2#8) (Signal.pure 0#8)
    let okLen := Signal.mux isId (Signal.pure 6#8)
      (Signal.mux isLoad (Signal.pure 2#8) (Signal.pure 132#8))
    respLenR <~ Signal.mux (errHdr ||| errSum ||| errChk) errLen
      (Signal.mux sCheck okLen respLen)
    sR <~ Signal.mux (sSend &&& txValid) (s + 1#8)
      (Signal.mux sSend s (Signal.pure 0#8))
    txSumR <~ Signal.mux (sSend &&& txValid)
      (Signal.mux (s === 0#8) (Signal.pure 0#8) (txSum + txByte))
      (Signal.mux sSend txSum (Signal.pure 0#8))
    -- flags
    let startLoad := sCheck &&& chkLoadOk &&& offZero
    let endLoad := sCommit &&& kLast &&& offLast
    wValidR <~ Signal.mux startLoad (Signal.pure false) (Signal.mux endLoad (Signal.pure true) wValid)
    rValidR <~ Signal.mux startLoad (Signal.pure false)
      (Signal.mux (sRunWait &&& coreIdle) (Signal.pure true) rValid)
    loadActR <~ Signal.mux (sCommit &&& kLast) (~~~ offLast) loadAct
    loadNextR <~ Signal.mux (sCommit &&& kLast) (off10 + 64#10) loadNext
    justSentR <~ txValid
    return ({ txByte := txByte, txValid := txValid, state := st,
              weightsValid := wValid, resultValid := rValid } : ProtoOut dom)

/-- The UART blocks as sub-modules.  Inlining `uartTxHW` with a byte that comes from the
`matVecProto` instance leaves undeclared wires in the parent (DRC004, JIT C does not compile);
as separate modules they connect through ports, as in the board-proven signer. -/
@[hardware_module] def uartRxMod {dom : DomainConfig}
    (rxLine : Signal dom Bool) (bitDiv : Signal dom (BitVec 16)) : Sparkle.IP.Net.UART.RxOut dom :=
  Sparkle.IP.Net.UART.uartRxHW rxLine bitDiv

@[hardware_module] def uartTxMod {dom : DomainConfig}
    (txByte : Signal dom (BitVec 8)) (txValid : Signal dom Bool)
    (bitDiv : Signal dom (BitVec 16)) : Sparkle.IP.Net.UART.TxOut dom :=
  Sparkle.IP.Net.UART.uartTxHW txByte txValid bitDiv

end Sparkle.IP.Tang20K.MatVec
