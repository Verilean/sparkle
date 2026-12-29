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

/-- Inputs of one clock cycle, by channel and field name (request, write data, stream-ready, data pins). -/
structure In where
  reqValid : Bool
  reqWrite : Bool
  reqAddr : Nat
  reqLen : Nat
  wrValid : Bool
  wrData : Nat
  sReady : Bool
  dqIn : Nat

/-- What the controller drives in one cycle, by name (the fields of `SdramPins`). -/
structure Obs where
  done : Bool
  sData : Nat
  sValid : Bool
  initDone : Bool
  rdLast : Bool
  rdValid : Bool
  wReady : Bool
  reqReady : Bool
  dqOut : Nat
  dqOe : Bool
  addr : Nat
  ba : Nat
  cmd : Nat

/-- The named output ports of a JIT simulation of `sdramTop*` as an `Obs` (a macro: the four simulations have four distinct `SimOutput` types with the same field names). -/
macro "sdramObs! " o:term:max : term =>
  `(({ done := ($o).done.toNat == 1, sData := ($o).sData.toNat, sValid := ($o).sValid.toNat == 1, initDone := ($o).initDone.toNat == 1,
       rdLast := ($o).rdLast.toNat == 1, rdValid := ($o).rdValid.toNat == 1, wReady := ($o).wReady.toNat == 1,
       reqReady := ($o).reqReady.toNat == 1, dqOut := ($o).dqOut.toNat, dqOe := ($o).dqOe.toNat == 1, addr := ($o).addr.toNat,
       ba := ($o).ba.toNat, cmd := ($o).cmd.toNat } : Obs))

/-- A controller under simulation: one call = one clock cycle. -/
structure Dut where
  step : In → IO Obs
  destroy : IO Unit

macro "sdramStep! " sim:term:max i:term:max ty:term:max : term =>
  `(do
      Sparkle.Core.Sim.Sim.step $sim
        ({ _gen_reqValid := bit ($i).reqValid, _gen_reqWrite := bit ($i).reqWrite,
           _gen_reqAddr := BitVec.ofNat 21 ($i).reqAddr, _gen_reqLen := BitVec.ofNat 22 ($i).reqLen,
           _gen_wrValid := bit ($i).wrValid, _gen_wrData := BitVec.ofNat 32 ($i).wrData,
           _gen_sReady := bit ($i).sReady, _gen_dqIn := BitVec.ofNat 32 ($i).dqIn } : $ty)
      let o ← Sparkle.Core.Sim.Sim.read $sim
      return sdramObs! o)

def mkDutGood : IO Dut := do
  let sim ← sdramTopD.Sim.load
  return { step := fun i => sdramStep! sim i sdramTopD.Sim.SimInput, destroy := sim.destroy }

def mkDutNoAct : IO Dut := do
  let sim ← sdramTopNoAct.Sim.load
  return { step := fun i => sdramStep! sim i sdramTopNoAct.Sim.SimInput, destroy := sim.destroy }

def mkDutOldDone : IO Dut := do
  let sim ← sdramTopOldDone.Sim.load
  return { step := fun i => sdramStep! sim i sdramTopOldDone.Sim.SimInput, destroy := sim.destroy }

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
    let o ← dut.step { reqValid := reqV, reqWrite := rq.write, reqAddr := rq.addr, reqLen := rq.len, wrValid := true, wrData := wd, sReady := sr, dqIn := dqv }
    let rdPrev := rdOut
    let wrPrev := wrOut
    let allAccPrev := ri ≥ reqs.size
    -- handshakes of this cycle (all outputs are register-only)
    if o.wReady then wIdx := wIdx + 1
    if reqV && o.reqReady then
      res := { res with acceptCyc := res.acceptCyc.push t }
      ri := ri + 1
      if rq.write then wrOut := wrOut + rq.len else rdOut := rdOut + rq.len
      if rq.write then
        wIdx := 0
        wsrc := rq.data
    if allAccPrev && !fda && o.done && sawInit then
      fda := true
      res := { res with firstDoneAfter := t }
    if o.dqOe then
      beats := beats + 1
      res := { res with lastBeatCyc := t }
    -- completion must never precede the outstanding work (checked on every cycle)
    if o.done && sawInit && (consumed < rdPrev || beats < wrPrev) then
      res := { res with earlyDone := res.earlyDone.push t }
    if o.sValid && sr then
      consumed := consumed + 1
      res := { res with lastWordCyc := t }
      res := { res with words := res.words.push (UInt32.ofNat (o.sData)), wordCyc := res.wordCyc.push t }
    if o.initDone && !sawInit then
      sawInit := true
      res := { res with initDoneCyc := t }
    if o.rdValid then res := { res with rdValidSeen := res.rdValidSeen + 1, rdValidCyc := res.rdValidCyc.push t }
    if o.rdLast then res := { res with rdLastSeen := res.rdLastSeen + 1 }
    if o.cmd == 5 then res := { res with rdCmdCyc := res.rdCmdCyc.push t }
    m.step { cmd := o.cmd, ba := o.ba, addr := o.addr, oe := o.dqOe, dq := o.dqOut }
    t := t + 1
    if ri ≥ reqs.size && o.done && t ≥ minCycles then
      quiet := quiet + 1
      if quiet ≥ drain then
        finished := true
        break
    else quiet := 0
  let st ← m.st.get
  return { res with cycles := t, timeout := !finished, viols := st.viols,
                    nAct := st.nAct, nPre := st.nPre, nRef := st.nRef, nRd := st.nRd, nWr := st.nWr }

end Tests.BitNet.Sdram
