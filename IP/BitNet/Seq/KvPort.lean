import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
import Sparkle.Core.StateMacro
import IP.BitNet.SDRAM.Controller

/-!
  Arbitration between the weight binding and the KV port of the sequencer for the single SDRAM controller.

  Policy (see `notes/bitnet-tang20k/kv-sdram.md`):
    * one owner at a time, non-preemptive: an owner keeps the controller from the grant until its transaction is complete (the controller
      is `done`: request finished, read FIFO drained);
    * the grant is taken only when the weight binding is idle and no weight request is waiting (the weight request, which the sequencer holds, goes
      first); while the KV port owns the controller the weight request is held off (the binding sees no request, its stream sees no data);
    * the sequencer's op program never has both outstanding (the KV transfers run inside the attention op, the weight requests in the other ops);
      the arbiter is the hardware guard.  Status bit 1 records the one event that would be an arbitration wait (KV request while the weight side
      is busy or has a request waiting) — expected 0; bit 0 records a KV address or length that does not fit the controller (21 / 22 bits).

  Inputs: `KvArbReq` = the KV request (valid, address and length in words, 24 bit); `KvArbWatch` = what the arbiter observes of the other users:
  `weightReq` (the sequencer's weight request is valid), `wbIdle` (weight binding idle), `sdReqReady` (controller takes a request), `sdDone` (controller idle
  and drained).
  Output `KvArbOut` (all by name): `driveReq`: the KV request is presented to the controller (state 1); `owns`: the KV port owns the controller
  (states 1 and 2); `ack`: the controller takes the KV request in this cycle; `status` (2 bit, see above).
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.IP.BitNet.SDRAM
open Sparkle.Core.StateMacro

/- The KV request of the sequencer as seen by the arbiter. -/
declare_signal_state KvArbReq
  | valid : Bool := false
  | addr : BitVec 24 := 0#24
  | len : BitVec 24 := 0#24

/- The state of the other users of the controller, observed by the arbiter. -/
declare_signal_state KvArbWatch
  | weightReq : Bool := false
  | wbIdle : Bool := false
  | sdReqReady : Bool := false
  | sdDone : Bool := false

/- What the arbiter drives. -/
declare_signal_state KvArbOut
  | ack : Bool := false
  | driveReq : Bool := false
  | owns : Bool := false
  | status : BitVec 2 := 0#2

set_option linter.unusedVariables false in
def kvPort (req : Signal defaultDomain KvArbReq) (watch : Signal defaultDomain KvArbWatch) : Signal defaultDomain KvArbOut :=
  let kvReqV := KvArbReq.valid req
  let kvAddr := KvArbReq.addr req
  let kvLen := KvArbReq.len req
  let weightReq := KvArbWatch.weightReq watch
  let wbIdle := KvArbWatch.wbIdle watch
  let sdReqReady := KvArbWatch.sdReqReady watch
  let sdDone := KvArbWatch.sdDone watch
  circuit do
    let rSt ← Signal.reg (BitVec.ofNat 2 0)          -- 0 idle, 1 request presented to the controller, 2 transaction running
    let rStat ← Signal.reg (BitVec.ofNat 2 0)
    let st := (rSt : Signal defaultDomain (BitVec 2))
    let stat := (rStat : Signal defaultDomain (BitVec 2))
    let isIdle := (st === kk 2 0 : Signal defaultDomain Bool)
    let isReq := (st === kk 2 1 : Signal defaultDomain Bool)
    let isRun := (st === kk 2 2 : Signal defaultDomain Bool)
    let weightBusy := (weightReq ||| ~~~wbIdle : Signal defaultDomain Bool)
    let want := (isIdle &&& kvReqV : Signal defaultDomain Bool)
    let grant := (want &&& ~~~weightBusy : Signal defaultDomain Bool)
    let ack := (isReq &&& sdReqReady : Signal defaultDomain Bool)
    let stN := Signal.mux grant (kk 2 1)
      (Signal.mux ack (kk 2 2)
        (Signal.mux (isRun &&& sdDone) (kk 2 0) st))
    rSt <~ stN
    let ovf := (~~~(isZ 3 (sl 21 3 kvAddr)) ||| ~~~(isZ 2 (sl 22 2 kvLen)) ||| ~~~(isZ 3 (sl 21 3 (kvAddr + kvLen))) : Signal defaultDomain Bool)
    rStat <~ (stat ||| (b1 (want &&& weightBusy) ++ b1 (grant &&& ovf)) : Signal defaultDomain (BitVec 2))
    return KvArbOut.mk (ack := ack) (driveReq := isReq) (owns := isReq ||| isRun) (status := stat)

/-- The KV arbiter as module ports: one port per `KvArbOut` field. -/
structure KvArbPins (dom : DomainConfig) where
  ack : Signal dom Bool
  driveReq : Signal dom Bool
  owns : Signal dom Bool
  status : Signal dom (BitVec 2)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (KvArbPins dom) dom := ⟨⟩

def kvArbPins {dom : DomainConfig} (o : Signal dom KvArbOut) : KvArbPins dom :=
  { ack := KvArbOut.ack o,
    driveReq := KvArbOut.driveReq o,
    owns := KvArbOut.owns o,
    status := KvArbOut.status o }

end Sparkle.IP.BitNet.Seq
