import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import Sparkle.Core.StateMacro
import IP.BitNet.SDRAM.Params

/-!
  Embedded SDR SDRAM controller + weight stream reader (Signal DSL, `circuit do`).

  One module `sdramTop`: power-up init, periodic auto refresh (priority), single-open-row
  open-page policy, burst read / write, and a word FIFO with credit-based back-pressure that
  presents the stream as ready/valid 32-bit words (the TiledLinear weight stream).  Every
  output is a function of registers only (the SDRAM command pins are registered).

  Cycle convention of the JIT: in cycle `t` the outputs are read after `step`; outputs depend on
  the state at the start of cycle `t`, the inputs of cycle `t` are sampled at its end.

  Interface (see `notes/bitnet-tang20k/sdram.md`):
    inputs : reqValid reqWrite reqAddr(21 words) reqLen(22 words)   request, handshake with reqReady
             wValid wData(32)         write data, consumed on cycles where wReady is high
             sReady                   consumer of the read stream
             dqIn(32)                 SDRAM data pins (input side)
    outputs: cmd(3 = RAS,CAS,WE active low) ba(2) addr(11) dqOe dqOut(32)   SDRAM pins
             reqReady wReady rdValid rdLast initDone sValid sData(32) done
-/

namespace Sparkle.IP.BitNet.SDRAM

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Core.StateMacro

/-- Syntactic helpers (macros, so the synthesis elaborator only ever sees literal widths). -/
macro "kk " w:term:max n:term:max : term =>
  `((Signal.pure (BitVec.ofNat $w $n) : Signal Sparkle.Core.Domain.defaultDomain (BitVec $w)))
macro "isZ " w:term:max x:term:max : term => `(($x === kk $w 0))
macro "decv " w:term:max x:term:max : term =>
  `(Signal.mux (isZ $w $x) $x ($x - kk $w 1))
macro "maxv " a:term:max b:term:max : term =>
  `(Signal.mux (Signal.ult $a $b) $b $a)
macro "b1 " c:term:max : term => `(Signal.mux $c (kk 1 1) (kk 1 0))
macro "sl " lo:term:max n:term:max x:term:max : term =>
  `(((fun v => BitVec.extractLsb' $lo $n v) <$> $x : Signal Sparkle.Core.Domain.defaultDomain (BitVec $n)))

/-- SDRAM command codes {RAS#, CAS#, WE#}. -/
def cNOP : Nat := 7
def cACT : Nat := 3
def cRD : Nat := 5
def cWR : Nat := 4
def cPRE : Nat := 2
def cREF : Nat := 1
def cMRS : Nat := 0

/- Request channel of the controller (handshake `valid` / `SdramOut.reqReady`): a read or write of `len` 32-bit words at word address `addr`. -/
declare_signal_state SdramReq
  | valid : Bool := false
  | write : Bool := false
  | addr : BitVec 21 := 0#21
  | len : BitVec 22 := 0#22

/- Write-data channel of the controller: a word is taken on the cycles where `SdramOut.wReady` is high (write FIFO mode: pushed when `valid`). -/
declare_signal_state SdramWriteData
  | valid : Bool := false
  | data : BitVec 32 := 0#32

/- Everything the controller drives, by name: the read stream (`sValid` / `sData`, consumed with `sReady`), the request / write handshakes, the status
(`initDone`, `done`, `rdValid`, `rdLast`) and the SDRAM pins (`cmd` = {RAS#, CAS#, WE#}, `ba`, `addr`, `dqOe`, `dqOut`). One declaration: the named accessors
`SdramOut.<field>` and the named constructor `SdramOut.mk (<field> := …)` are generated from it, nothing is addressed by bit offset. -/
declare_signal_state SdramOut
  | done : Bool := false
  | sData : BitVec 32 := 0#32
  | sValid : Bool := false
  | initDone : Bool := false
  | rdLast : Bool := false
  | rdValid : Bool := false
  | wReady : Bool := false
  | reqReady : Bool := false
  | dqOut : BitVec 32 := 0#32
  | dqOe : Bool := false
  | addr : BitVec 11 := 0#11
  | ba : BitVec 2 := 0#2
  | cmd : BitVec 3 := 0#3

/-- The controller as a Verilog top: the same signals as module ports with the field names (the external-ABI adapter of the controller). -/
structure SdramPins (dom : DomainConfig) where
  done : Signal dom Bool
  sData : Signal dom (BitVec 32)
  sValid : Signal dom Bool
  initDone : Signal dom Bool
  rdLast : Signal dom Bool
  rdValid : Signal dom Bool
  wReady : Signal dom Bool
  reqReady : Signal dom Bool
  dqOut : Signal dom (BitVec 32)
  dqOe : Signal dom Bool
  addr : Signal dom (BitVec 11)
  ba : Signal dom (BitVec 2)
  cmd : Signal dom (BitVec 3)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (SdramPins dom) dom := ⟨⟩

def sdramPins {dom : DomainConfig} (o : Signal dom SdramOut) : SdramPins dom :=
  { done := SdramOut.done o, sData := SdramOut.sData o, sValid := SdramOut.sValid o, initDone := SdramOut.initDone o,
    rdLast := SdramOut.rdLast o, rdValid := SdramOut.rdValid o, wReady := SdramOut.wReady o, reqReady := SdramOut.reqReady o,
    dqOut := SdramOut.dqOut o, dqOe := SdramOut.dqOe o, addr := SdramOut.addr o, ba := SdramOut.ba o, cmd := SdramOut.cmd o }

set_option linter.unusedVariables false in
/-- Geometry (column 8 / bank 2 / row 11 bits, 32-bit data) is fixed in the types of this
generator; timings, burst length, init counts and refresh come from `SdramParams`.
`actCmd` is the command driven for ACTIVATE (`kk 3 cACT`); a NOP there is the broken-controller
negative control. `legacyDone` selects the superseded completion condition (negative control only;
a constant input of the generator, not a port). -/
def sdramTop (p : SdramParams) (actCmd : Signal defaultDomain (BitVec 3))
    (req : Signal defaultDomain SdramReq) (wr : Signal defaultDomain SdramWriteData) (sReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) (legacyDone : Signal defaultDomain (BitVec 1)) : Signal defaultDomain SdramOut :=
  let reqValid := SdramReq.valid req
  let reqWriteIn := SdramReq.write req
  let reqAddrIn := SdramReq.addr req
  let reqLenIn := SdramReq.len req
  let wValid := SdramWriteData.valid wr
  let wData := SdramWriteData.data wr
  circuit do
    let rSt ← Signal.reg (BitVec.ofNat 3 0)
    let rCtr ← Signal.reg (BitVec.ofNat 16 p.initWait)
    let rInitRef ← Signal.reg (BitVec.ofNat 5 0)
    let rOpenV ← Signal.reg (BitVec.ofNat 1 0)
    let rOpenBank ← Signal.reg (BitVec.ofNat 2 0)
    let rOpenRow ← Signal.reg (BitVec.ofNat 11 0)
    let rActLock ← Signal.reg (BitVec.ofNat 6 0)
    let rRwLock ← Signal.reg (BitVec.ofNat 6 0)
    let rPreLock ← Signal.reg (BitVec.ofNat 6 0)
    let rWrLock ← Signal.reg (BitVec.ofNat 6 0)
    let rAnyLock ← Signal.reg (BitVec.ofNat 6 0)
    let rRefT ← Signal.reg (BitVec.ofNat 16 0)
    let rReqAct ← Signal.reg (BitVec.ofNat 1 0)
    let rReqWr ← Signal.reg (BitVec.ofNat 1 0)
    let rReqAddr ← Signal.reg (BitVec.ofNat 21 0)
    let rReqLeft ← Signal.reg (BitVec.ofNat 22 0)
    let rWBeat ← Signal.reg (BitVec.ofNat 4 0)
    let rRdPipe ← Signal.reg (BitVec.ofNat 8 0)
    let rLastPipe ← Signal.reg (BitVec.ofNat 8 0)
    let rBeatLeft ← Signal.reg (BitVec.ofNat 4 0)
    let rLastPend ← Signal.reg (BitVec.ofNat 1 0)
    let rCmd ← Signal.reg (BitVec.ofNat 3 7)
    let rBa ← Signal.reg (BitVec.ofNat 2 0)
    let rAddr ← Signal.reg (BitVec.ofNat 11 0)
    let rDqOut ← Signal.reg (BitVec.ofNat 32 0)
    let rDqOe ← Signal.reg (BitVec.ofNat 1 0)
    let rRdV ← Signal.reg (BitVec.ofNat 1 0)
    let rRdLast ← Signal.reg (BitVec.ofNat 1 0)
    let rRdData ← Signal.reg (BitVec.ofNat 32 0)
    let rIssue ← Signal.reg (BitVec.ofNat 1 0)
    let rWrPtr ← Signal.reg (BitVec.ofNat 5 0)
    let rRdPtr ← Signal.reg (BitVec.ofNat 5 0)
    let rOcc ← Signal.reg (BitVec.ofNat 6 0)
    let rRsv ← Signal.reg (BitVec.ofNat 6 0)
    let rWfWr ← Signal.reg (BitVec.ofNat 4 0)
    let rWfRd ← Signal.reg (BitVec.ofNat 4 0)
    let rWfOcc ← Signal.reg (BitVec.ofNat 5 0)
    let st := (rSt : Signal defaultDomain (BitVec 3))
    let ctr := (rCtr : Signal defaultDomain (BitVec 16))
    let initRef := (rInitRef : Signal defaultDomain (BitVec 5))
    let openV := (rOpenV : Signal defaultDomain (BitVec 1))
    let openBank := (rOpenBank : Signal defaultDomain (BitVec 2))
    let openRow := (rOpenRow : Signal defaultDomain (BitVec 11))
    let actLock := (rActLock : Signal defaultDomain (BitVec 6))
    let rwLock := (rRwLock : Signal defaultDomain (BitVec 6))
    let preLock := (rPreLock : Signal defaultDomain (BitVec 6))
    let wrLock := (rWrLock : Signal defaultDomain (BitVec 6))
    let anyLock := (rAnyLock : Signal defaultDomain (BitVec 6))
    let refT := (rRefT : Signal defaultDomain (BitVec 16))
    let reqAct := (rReqAct : Signal defaultDomain (BitVec 1))
    let reqWr := (rReqWr : Signal defaultDomain (BitVec 1))
    let reqAddr := (rReqAddr : Signal defaultDomain (BitVec 21))
    let reqLeft := (rReqLeft : Signal defaultDomain (BitVec 22))
    let wBeat := (rWBeat : Signal defaultDomain (BitVec 4))
    let rdPipe := (rRdPipe : Signal defaultDomain (BitVec 8))
    let lastPipe := (rLastPipe : Signal defaultDomain (BitVec 8))
    let beatLeft := (rBeatLeft : Signal defaultDomain (BitVec 4))
    let lastPend := (rLastPend : Signal defaultDomain (BitVec 1))
    let cmdR := (rCmd : Signal defaultDomain (BitVec 3))
    let baR := (rBa : Signal defaultDomain (BitVec 2))
    let addrR := (rAddr : Signal defaultDomain (BitVec 11))
    let dqOutR := (rDqOut : Signal defaultDomain (BitVec 32))
    let dqOeR := (rDqOe : Signal defaultDomain (BitVec 1))
    let rdVR := (rRdV : Signal defaultDomain (BitVec 1))
    let rdLastR := (rRdLast : Signal defaultDomain (BitVec 1))
    let rdDataR := (rRdData : Signal defaultDomain (BitVec 32))
    let issueR := (rIssue : Signal defaultDomain (BitVec 1))
    let wrPtr := (rWrPtr : Signal defaultDomain (BitVec 5))
    let rdPtr := (rRdPtr : Signal defaultDomain (BitVec 5))
    let occ := (rOcc : Signal defaultDomain (BitVec 6))
    let rsv := (rRsv : Signal defaultDomain (BitVec 6))
    let wfWr := (rWfWr : Signal defaultDomain (BitVec 4))
    let wfRd := (rWfRd : Signal defaultDomain (BitVec 4))
    let wfOcc := (rWfOcc : Signal defaultDomain (BitVec 5))
    -- decoded request address: {row(11), bank(2), col(8)}
    let colX := sl 0 8 reqAddr
    let bankX := sl 8 2 reqAddr
    let rowX := sl 10 11 reqAddr
    -- phase decode
    let s0 := (st === kk 3 0 : Signal defaultDomain Bool)
    let s1 := (st === kk 3 1 : Signal defaultDomain Bool)
    let s2 := (st === kk 3 2 : Signal defaultDomain Bool)
    let s3 := (st === kk 3 3 : Signal defaultDomain Bool)
    let run := (st === kk 3 4 : Signal defaultDomain Bool)
    let anyOk := isZ 6 anyLock
    let actOk := isZ 6 actLock
    let preOk := isZ 6 preLock
    let rwOk := isZ 6 rwLock
    let wrOk := isZ 6 wrLock
    let wCont := (run &&& ~~~(isZ 4 wBeat) : Signal defaultDomain Bool)
    let initPre := (s1 : Signal defaultDomain Bool)
    let initRefGo := (s2 &&& actOk : Signal defaultDomain Bool)
    let initRefLast := (initRefGo &&& (initRef === kk 5 (p.initRefreshes - 1)) : Signal defaultDomain Bool)
    let mrsGo := (s3 &&& actOk : Signal defaultDomain Bool)
    let refPend := (run &&& ~~~wCont &&& Signal.ule (kk 16 p.refInterval) refT : Signal defaultDomain Bool)
    let openB := (openV === kk 1 1 : Signal defaultDomain Bool)
    let aPre1 := (refPend &&& openB &&& preOk &&& anyOk : Signal defaultDomain Bool)
    let aRef := (refPend &&& ~~~openB &&& actOk &&& anyOk : Signal defaultDomain Bool)
    let reqGo := (run &&& ~~~wCont &&& ~~~refPend &&& (reqAct === kk 1 1) : Signal defaultDomain Bool)
    let hit := (openB &&& (openBank === bankX) &&& (openRow === rowX) : Signal defaultDomain Bool)
    let isWr := (reqWr === kk 1 1 : Signal defaultDomain Bool)
    let rwReady := (reqGo &&& hit &&& rwOk &&& anyOk : Signal defaultDomain Bool)
    -- credit: a read burst may be issued only if the stream buffer can take it
    let rdAllow := Signal.ult rsv (kk 6 (32 - p.burstLen + 1))
    let aRd := (rwReady &&& ~~~isWr &&& rdAllow : Signal defaultDomain Bool)
    -- write FIFO mode: a WRITE burst needs a whole burst of data in the FIFO already (so the source can stall at will)
    let fifoM := (Signal.pure p.wFifo : Signal defaultDomain Bool)
    let wfHave := (Signal.mux fifoM (Signal.ule (kk 5 p.burstLen) wfOcc) (Signal.pure true) : Signal defaultDomain Bool)
    let aWr := (rwReady &&& isWr &&& wrOk &&& wfHave : Signal defaultDomain Bool)
    let aPre2 := (reqGo &&& openB &&& ~~~hit &&& preOk &&& anyOk : Signal defaultDomain Bool)
    let aAct := (reqGo &&& ~~~openB &&& actOk &&& anyOk : Signal defaultDomain Bool)
    let aRw := (aRd ||| aWr : Signal defaultDomain Bool)
    let aPre := (aPre1 ||| aPre2 ||| initPre : Signal defaultDomain Bool)
    let aRefAny := (aRef ||| initRefGo : Signal defaultDomain Bool)
    let wTake := (aWr ||| wCont : Signal defaultDomain Bool)
    -- request handshake
    let reqReadyS := (run &&& (reqAct === kk 1 0) : Signal defaultDomain Bool)
    let reqAcc := (reqValid &&& reqReadyS : Signal defaultDomain Bool)
    let lastBurst := (reqLeft === kk 22 p.burstLen : Signal defaultDomain Bool)
    -- command register
    let cmdN := Signal.mux aPre (kk 3 cPRE)
      (Signal.mux aRefAny (kk 3 cREF)
        (Signal.mux aRd (kk 3 cRD)
          (Signal.mux aWr (kk 3 cWR)
            (Signal.mux aAct actCmd
              (Signal.mux mrsGo (kk 3 cMRS) (kk 3 cNOP))))))
    let baN := Signal.mux (aAct ||| aRw) bankX (Signal.mux aPre2 openBank (kk 2 0))
    let addrN := Signal.mux aAct rowX
      (Signal.mux aRw (kk 3 0 ++ colX)
        (Signal.mux (aPre1 ||| initPre) (kk 11 1024)
          (Signal.mux mrsGo (kk 11 p.modeWord) (kk 11 0))))
    -- state / init
    let stN := Signal.mux (s0 &&& isZ 16 ctr) (kk 3 1)
      (Signal.mux s1 (kk 3 2)
        (Signal.mux initRefLast (kk 3 3)
          (Signal.mux mrsGo (kk 3 4) st)))
    rSt <~ stN
    rCtr <~ (Signal.mux (s0 &&& ~~~(isZ 16 ctr)) (ctr - kk 16 1) ctr : Signal defaultDomain (BitVec 16))
    rInitRef <~ (Signal.mux initRefGo (initRef + kk 5 1) initRef : Signal defaultDomain (BitVec 5))
    -- open row
    rOpenV <~ (Signal.mux aPre (kk 1 0) (Signal.mux aAct (kk 1 1) openV) : Signal defaultDomain (BitVec 1))
    rOpenBank <~ (Signal.mux aAct bankX openBank : Signal defaultDomain (BitVec 2))
    rOpenRow <~ (Signal.mux aAct rowX openRow : Signal defaultDomain (BitVec 11))
    -- locks (value T-1 set at the decision gives a gap of T command cycles)
    rActLock <~ (Signal.mux aAct (kk 6 (p.tRC - 1))
      (Signal.mux aRefAny (kk 6 (p.tRFC - 1))
        (Signal.mux aPre (maxv (decv 6 actLock) (kk 6 (p.tRP - 1))) (decv 6 actLock))) : Signal defaultDomain (BitVec 6))
    rRwLock <~ (Signal.mux aAct (kk 6 (p.tRCD - 1))
      (Signal.mux aRw (kk 6 (p.burstLen - 1)) (decv 6 rwLock)) : Signal defaultDomain (BitVec 6))
    rPreLock <~ (Signal.mux aAct (kk 6 (p.tRAS - 1))
      (Signal.mux aRd (maxv (decv 6 preLock) (kk 6 (p.burstLen - 1)))
        (Signal.mux aWr (maxv (decv 6 preLock) (kk 6 (p.burstLen + p.tWR - 2))) (decv 6 preLock))) : Signal defaultDomain (BitVec 6))
    rWrLock <~ (Signal.mux aRd (maxv (decv 6 wrLock) (kk 6 (p.cl + p.burstLen - 1))) (decv 6 wrLock) : Signal defaultDomain (BitVec 6))
    rAnyLock <~ (Signal.mux mrsGo (kk 6 (p.tMRD - 1)) (decv 6 anyLock) : Signal defaultDomain (BitVec 6))
    rRefT <~ (Signal.mux aRefAny (kk 16 0) (Signal.mux (refT === kk 16 65535) refT (refT + kk 16 1)) : Signal defaultDomain (BitVec 16))
    -- request registers
    rReqAct <~ (Signal.mux reqAcc (Signal.mux (isZ 22 reqLenIn) (kk 1 0) (kk 1 1))
      (Signal.mux (aRw &&& lastBurst) (kk 1 0) reqAct) : Signal defaultDomain (BitVec 1))
    rReqWr <~ (Signal.mux reqAcc (b1 reqWriteIn) reqWr : Signal defaultDomain (BitVec 1))
    rReqAddr <~ (Signal.mux reqAcc reqAddrIn (Signal.mux aRw (reqAddr + kk 21 p.burstLen) reqAddr) : Signal defaultDomain (BitVec 21))
    rReqLeft <~ (Signal.mux reqAcc reqLenIn (Signal.mux aRw (reqLeft - kk 22 p.burstLen) reqLeft) : Signal defaultDomain (BitVec 22))
    rWBeat <~ (Signal.mux aWr (kk 4 (p.burstLen - 1)) (Signal.mux wCont (wBeat - kk 4 1) wBeat) : Signal defaultDomain (BitVec 4))
    -- pins
    rCmd <~ cmdN
    rBa <~ baN
    rAddr <~ addrN
    let wfSpace := (Signal.ult wfOcc (kk 5 16) : Signal defaultDomain Bool)
    let wfPush := (Signal.mux fifoM (wValid &&& wfSpace) (Signal.pure false) : Signal defaultDomain Bool)
    let wfData := (Signal.memoryComboRead wfWr wData wfPush wfRd : Signal defaultDomain (BitVec 32))
    let wSrc := (Signal.mux fifoM wfData wData : Signal defaultDomain (BitVec 32))
    rWfWr <~ (Signal.mux wfPush (wfWr + kk 4 1) wfWr : Signal defaultDomain (BitVec 4))
    rWfRd <~ (Signal.mux (fifoM &&& wTake) (wfRd + kk 4 1) wfRd : Signal defaultDomain (BitVec 4))
    rWfOcc <~ (Signal.mux fifoM
      (Signal.mux wfPush (Signal.mux wTake wfOcc (wfOcc + kk 5 1)) (Signal.mux wTake (wfOcc - kk 5 1) wfOcc)) wfOcc : Signal defaultDomain (BitVec 5))
    let wRdyOut := (Signal.mux fifoM wfSpace wTake : Signal defaultDomain Bool)
    rDqOut <~ (Signal.mux wTake wSrc (kk 32 0) : Signal defaultDomain (BitVec 32))
    rDqOe <~ b1 wTake
    -- read data path: pulse delay line, sample at bit CL
    let sB := (sl p.cl 1 rdPipe === kk 1 1 : Signal defaultDomain Bool)
    let lastB := (sl p.cl 1 lastPipe : Signal defaultDomain (BitVec 1))
    rRdPipe <~ ((rdPipe <<< kk 8 1) ||| (kk 7 0 ++ b1 aRd) : Signal defaultDomain (BitVec 8))
    rLastPipe <~ ((lastPipe <<< kk 8 1) ||| (kk 7 0 ++ b1 (aRd &&& lastBurst)) : Signal defaultDomain (BitVec 8))
    let busy := (~~~(isZ 4 beatLeft) : Signal defaultDomain Bool)
    let vNow := (sB ||| busy : Signal defaultDomain Bool)
    rBeatLeft <~ (Signal.mux sB (kk 4 (p.burstLen - 1)) (Signal.mux busy (beatLeft - kk 4 1) beatLeft) : Signal defaultDomain (BitVec 4))
    rLastPend <~ (Signal.mux sB lastB lastPend : Signal defaultDomain (BitVec 1))
    let lastNow := (busy &&& (beatLeft === kk 4 1) &&& (lastPend === kk 1 1) : Signal defaultDomain Bool)
    rRdV <~ b1 vNow
    rRdLast <~ b1 lastNow
    rRdData <~ (Signal.mux vNow dqIn rdDataR : Signal defaultDomain (BitVec 32))
    rIssue <~ b1 aRd
    -- stream FIFO (32 words): write on rdValid, read combinationally at rdPtr
    let wrEn := (rdVR === kk 1 1 : Signal defaultDomain Bool)
    let sValid := (~~~(isZ 6 occ) : Signal defaultDomain Bool)
    let pop := (sValid &&& sReady : Signal defaultDomain Bool)
    let sData := Signal.memoryComboRead wrPtr rdDataR wrEn rdPtr
    rWrPtr <~ (Signal.mux wrEn (wrPtr + kk 5 1) wrPtr : Signal defaultDomain (BitVec 5))
    rRdPtr <~ (Signal.mux pop (rdPtr + kk 5 1) rdPtr : Signal defaultDomain (BitVec 5))
    rOcc <~ (Signal.mux wrEn (Signal.mux pop occ (occ + kk 6 1)) (Signal.mux pop (occ - kk 6 1) occ) : Signal defaultDomain (BitVec 6))
    rRsv <~ (Signal.mux (issueR === kk 1 1) (Signal.mux pop (rsv + kk 6 (p.burstLen - 1)) (rsv + kk 6 p.burstLen))
      (Signal.mux pop (rsv - kk 6 1) rsv) : Signal defaultDomain (BitVec 6))
    -- done: no request active, no READ issued last cycle whose reservation is not yet in `rsv`,
    -- no reserved / buffered read word left, no write beats still to take (`wBeat`) or on the DQ pins (`dqOeR`),
    -- and (write FIFO mode) no word left in the write FIFO (`wfOcc`)
    let doneNew := (run &&& (reqAct === kk 1 0) &&& (issueR === kk 1 0) &&& isZ 6 rsv &&& isZ 6 occ
      &&& isZ 4 wBeat &&& (dqOeR === kk 1 0) &&& isZ 5 wfOcc : Signal defaultDomain Bool)
    let doneOld := (run &&& (reqAct === kk 1 0) &&& isZ 6 rsv &&& isZ 6 occ : Signal defaultDomain Bool)
    let doneS := Signal.mux (legacyDone === kk 1 1) doneOld doneNew
    return SdramOut.mk (done := doneS) (sData := sData) (sValid := sValid) (initDone := run) (rdLast := rdLastR === kk 1 1)
      (rdValid := rdVR === kk 1 1) (wReady := wRdyOut) (reqReady := reqReadyS) (dqOut := dqOutR) (dqOe := dqOeR === kk 1 1)
      (addr := addrR) (ba := baR) (cmd := cmdR)

/-- The default instance (monomorphic, for synthesis and the JIT).  The four wrappers are Verilog tops with the same ports: the request, write-data and
    stream-ready channels and the data pins come in as ports named like the structure fields (`req*`, `wr*`, `sReady`, `dqIn`), the outputs go out as
    `SdramPins` (port names = field names).  The named bundles `SdramReq` / `SdramWriteData` are built from the ports by name inside the module. -/
def sdramTopD (reqValid reqWrite : Signal defaultDomain Bool) (reqAddr : Signal defaultDomain (BitVec 21)) (reqLen : Signal defaultDomain (BitVec 22))
    (wrValid : Signal defaultDomain Bool) (wrData : Signal defaultDomain (BitVec 32)) (sReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) : SdramPins defaultDomain :=
  sdramPins (sdramTop defaultParams (kk 3 cACT) (SdramReq.mk (valid := reqValid) (write := reqWrite) (addr := reqAddr) (len := reqLen))
    (SdramWriteData.mk (valid := wrValid) (data := wrData)) sReady dqIn (kk 1 0))

/-- Write-FIFO instance (source pushes with ready/valid, back-pressure; see `SdramParams.wFifo`). -/
def sdramTopW (reqValid reqWrite : Signal defaultDomain Bool) (reqAddr : Signal defaultDomain (BitVec 21)) (reqLen : Signal defaultDomain (BitVec 22))
    (wrValid : Signal defaultDomain Bool) (wrData : Signal defaultDomain (BitVec 32)) (sReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) : SdramPins defaultDomain :=
  sdramPins (sdramTop { defaultParams with wFifo := true } (kk 3 cACT) (SdramReq.mk (valid := reqValid) (write := reqWrite) (addr := reqAddr) (len := reqLen))
    (SdramWriteData.mk (valid := wrValid) (data := wrData)) sReady dqIn (kk 1 0))

/-- Negative control: a controller that never issues ACTIVATE (marks the row open and reads). -/
def sdramTopNoAct (reqValid reqWrite : Signal defaultDomain Bool) (reqAddr : Signal defaultDomain (BitVec 21)) (reqLen : Signal defaultDomain (BitVec 22))
    (wrValid : Signal defaultDomain Bool) (wrData : Signal defaultDomain (BitVec 32)) (sReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) : SdramPins defaultDomain :=
  sdramPins (sdramTop defaultParams (kk 3 cNOP) (SdramReq.mk (valid := reqValid) (write := reqWrite) (addr := reqAddr) (len := reqLen))
    (SdramWriteData.mk (valid := wrValid) (data := wrData)) sReady dqIn (kk 1 0))

/-- Negative control: the superseded `done` (request inactive, nothing reserved / buffered only). -/
def sdramTopOldDone (reqValid reqWrite : Signal defaultDomain Bool) (reqAddr : Signal defaultDomain (BitVec 21)) (reqLen : Signal defaultDomain (BitVec 22))
    (wrValid : Signal defaultDomain Bool) (wrData : Signal defaultDomain (BitVec 32)) (sReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) : SdramPins defaultDomain :=
  sdramPins (sdramTop defaultParams (kk 3 cACT) (SdramReq.mk (valid := reqValid) (write := reqWrite) (addr := reqAddr) (len := reqLen))
    (SdramWriteData.mk (valid := wrValid) (data := wrData)) sReady dqIn (kk 1 1))

#synthesizeVerilog sdramTopD
#sim sdramTopD
#sim sdramTopW
#sim sdramTopNoAct
#sim sdramTopOldDone

end Sparkle.IP.BitNet.SDRAM
