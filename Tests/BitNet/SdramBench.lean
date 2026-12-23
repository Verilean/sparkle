import Sparkle
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped
import IP.BitNet.SDRAM.Controller
import IP.BitNet.SDRAM.Model

/-!
  Test bench: the JIT-simulated controller (`sdramTopD` / `sdramTopNoAct`) wired to the
  behavioural SDRAM model `Model`, one clock cycle per loop iteration.
-/

open Sparkle.Core.JIT
open Sparkle.IP.BitNet.SDRAM

namespace Tests.BitNet.Sdram

def bit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

/-- A controller under simulation: one call = one clock cycle (inputs → packed outputs). -/
structure Dut where
  step : (reqValid reqWrite : Bool) → (reqAddr reqLen : Nat) → (wValid : Bool) → (wData : Nat) →
         (sReady : Bool) → (dqIn : Nat) → IO Nat
  destroy : IO Unit

def mkDutGood : IO Dut := do
  let sim ← sdramTopD.Sim.load
  return { step := fun rv rw ra rl wv wd sr dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_reqValid := bit rv, _gen_reqWriteIn := bit rw,
                  _gen_reqAddrIn := BitVec.ofNat 21 ra, _gen_reqLenIn := BitVec.ofNat 22 rl,
                  _gen_wValid := bit wv, _gen_wData := BitVec.ofNat 32 wd,
                  _gen_sReady := bit sr, _gen_dqIn := BitVec.ofNat 32 dq } : sdramTopD.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

def mkDutNoAct : IO Dut := do
  let sim ← sdramTopNoAct.Sim.load
  return { step := fun rv rw ra rl wv wd sr dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_reqValid := bit rv, _gen_reqWriteIn := bit rw,
                  _gen_reqAddrIn := BitVec.ofNat 21 ra, _gen_reqLenIn := BitVec.ofNat 22 rl,
                  _gen_wValid := bit wv, _gen_wData := BitVec.ofNat 32 wd,
                  _gen_sReady := bit sr, _gen_dqIn := BitVec.ofNat 32 dq } : sdramTopNoAct.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

def mkDutOldDone : IO Dut := do
  let sim ← sdramTopOldDone.Sim.load
  return { step := fun rv rw ra rl wv wd sr dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_reqValid := bit rv, _gen_reqWriteIn := bit rw,
                  _gen_reqAddrIn := BitVec.ofNat 21 ra, _gen_reqLenIn := BitVec.ofNat 22 rl,
                  _gen_wValid := bit wv, _gen_wData := BitVec.ofNat 32 wd,
                  _gen_sReady := bit sr, _gen_dqIn := BitVec.ofNat 32 dq } : sdramTopOldDone.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

/-- Packed output fields (see `sdramTop`). -/
def fld (o lo w : Nat) : Nat := o / 2 ^ lo % 2 ^ w
def oDone (o : Nat) : Bool := fld o 0 1 == 1
def oSData (o : Nat) : Nat := fld o 1 32
def oSValid (o : Nat) : Bool := fld o 33 1 == 1
def oInit (o : Nat) : Bool := fld o 34 1 == 1
def oRdLast (o : Nat) : Bool := fld o 35 1 == 1
def oRdValid (o : Nat) : Bool := fld o 36 1 == 1
def oWReady (o : Nat) : Bool := fld o 37 1 == 1
def oReqReady (o : Nat) : Bool := fld o 38 1 == 1
def oDqOut (o : Nat) : Nat := fld o 39 32
def oOe (o : Nat) : Bool := fld o 71 1 == 1
def oAddr (o : Nat) : Nat := fld o 72 11
def oBa (o : Nat) : Nat := fld o 83 2
def oCmd (o : Nat) : Nat := fld o 85 3

/-- A request: write (with its data) or read of `len` words at word address `addr`. -/
structure Req where
  write : Bool
  addr : Nat
  len : Nat
  data : Array UInt32 := #[]
  deriving Inhabited

structure RunResult where
  words : Array UInt32 := #[]
  /-- cycle of each popped word -/
  wordCyc : Array Nat := #[]
  cycles : Nat := 0
  timeout : Bool := false
  initDoneCyc : Nat := 0
  acceptCyc : Array Nat := #[]
  rdLastSeen : Nat := 0
  rdValidSeen : Nat := 0
  viols : Array (Nat × Viol) := #[]
  nAct : Nat := 0
  nPre : Nat := 0
  nRef : Nat := 0
  nRd : Nat := 0
  nWr : Nat := 0
  /-- read commands seen by the model, per cycle (for stall analysis) -/
  rdCmdCyc : Array Nat := #[]
  /-- cycles in which a read word entered the stream buffer (`rdValid`) -/
  rdValidCyc : Array Nat := #[]
  /-- cycles where `done` was high while accepted work was outstanding (requests accepted in earlier
  cycles: read words not all consumed, or write DQ beats not all driven) -/
  earlyDone : Array Nat := #[]
  /-- cycle of the last consumed stream word and of the last driven DQ beat; first `done` cycle after both -/
  lastWordCyc : Nat := 0
  lastBeatCyc : Nat := 0
  /-- first cycle at which `done` was high after the last request was accepted -/
  firstDoneAfter : Nat := 0

/-- Run `reqs` in order. `ready t` is the consumer's `sReady` in cycle `t`. Stops `drain` cycles
after everything is accepted and `done`, or at `maxCycles` (timeout). -/
def run (dut : Dut) (m : Model) (reqs : Array Req) (ready : Nat → Bool) (maxCycles : Nat)
    (minCycles : Nat := 0) (drain : Nat := 24) : IO RunResult := do
  let mut res : RunResult := {}
  let mut ri := 0
  let mut wIdx := 0
  let mut wsrc : Array UInt32 := #[]
  let mut dq : Nat := 0
  let mut quiet := 0
  let mut sawInit := false
  let mut t := 0
  let mut finished := false
  let mut rdOut := 0      -- read words requested by requests accepted in earlier cycles
  let mut wrOut := 0      -- write words of requests accepted in earlier cycles
  let mut beats := 0      -- DQ beats driven so far (including this cycle)
  let mut consumed := 0
  let mut fda := false
  while t < maxCycles do
    let hasReq := ri < reqs.size
    let rq : Req := if hasReq then reqs[ri]! else { write := false, addr := 0, len := 0 }
    let wd : Nat := if wIdx < wsrc.size then (wsrc[wIdx]!).toNat else 0
    let dqv := (← m.dq).toNat
    let sr := ready t
    let reqV := hasReq && (!rq.write || wIdx ≥ wsrc.size)
    let o ← dut.step reqV rq.write rq.addr rq.len true wd sr dqv
    let rdPrev := rdOut
    let wrPrev := wrOut
    let allAccPrev := ri ≥ reqs.size
    -- handshakes of this cycle (all outputs are register-only)
    if oWReady o then wIdx := wIdx + 1
    if reqV && oReqReady o then
      res := { res with acceptCyc := res.acceptCyc.push t }
      ri := ri + 1
      if rq.write then wrOut := wrOut + rq.len else rdOut := rdOut + rq.len
      if rq.write then
        wIdx := 0
        wsrc := rq.data
    if allAccPrev && !fda && oDone o && sawInit then
      fda := true
      res := { res with firstDoneAfter := t }
    if oOe o then
      beats := beats + 1
      res := { res with lastBeatCyc := t }
    -- completion must never precede the outstanding work (checked on every cycle)
    if oDone o && sawInit && (consumed < rdPrev || beats < wrPrev) then
      res := { res with earlyDone := res.earlyDone.push t }
    if oSValid o && sr then
      consumed := consumed + 1
      res := { res with lastWordCyc := t }
      res := { res with words := res.words.push (UInt32.ofNat (oSData o)), wordCyc := res.wordCyc.push t }
    if oInit o && !sawInit then
      sawInit := true
      res := { res with initDoneCyc := t }
    if oRdValid o then res := { res with rdValidSeen := res.rdValidSeen + 1, rdValidCyc := res.rdValidCyc.push t }
    if oRdLast o then res := { res with rdLastSeen := res.rdLastSeen + 1 }
    if oCmd o == 5 then res := { res with rdCmdCyc := res.rdCmdCyc.push t }
    m.step { cmd := oCmd o, ba := oBa o, addr := oAddr o, oe := oOe o, dq := oDqOut o }
    t := t + 1
    if ri ≥ reqs.size && oDone o && t ≥ minCycles then
      quiet := quiet + 1
      if quiet ≥ drain then
        finished := true
        break
    else quiet := 0
  let st ← m.st.get
  return { res with cycles := t, timeout := !finished, viols := st.viols,
                    nAct := st.nAct, nPre := st.nPre, nRef := st.nRef, nRd := st.nRd, nWr := st.nWr }

end Tests.BitNet.Sdram
