import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo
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

  Inputs: the KV request (valid, address and length in words, 24 bit), `weightReq` (the sequencer's weight request is valid), `wbIdle` (weight binding idle),
  `sdReqReady` (controller takes a request), `sdDone` (controller idle and drained).
  Output (MSB first): status(2) owns(1) driveReq(1) ack(1) = 5 bits.  `driveReq`: the KV request is presented to the controller (state 1);
  `owns`: the KV port owns the controller (states 1 and 2); `ack`: the controller takes the KV request in this cycle.
-/

namespace Sparkle.IP.BitNet.Seq

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.IP.BitNet.SDRAM

set_option linter.unusedVariables false in
def kvPort (kvReqV : Signal defaultDomain Bool) (kvAddr kvLen : Signal defaultDomain (BitVec 24))
    (weightReq wbIdle sdReqReady sdDone : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 5) :=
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
    return (stat ++ (b1 (isReq ||| isRun) ++ (b1 isReq ++ b1 ack)) : Signal defaultDomain (BitVec 5))

end Sparkle.IP.BitNet.Seq
