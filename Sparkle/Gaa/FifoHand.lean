import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Core.CircuitDo

/-!
  Baseline (ii) of `notes/gaa/ports-design.md` §7: the pipeline FIFO written by hand as a
  `circuit do` register FIFO.  Same depth 4, 32-bit data, initial state (empty, all zero) and
  pipeline boundary behaviour as the generated `fifoSig` (`FifoCircuit.lean`): dequeue before
  enqueue, full + deq + enq accepted in one cycle, empty + enq + deq not accepted (no bypass);
  the same registers `head`, `count`, `d0 .. d3`; the same 34-bit output
  `enq_ok ++ deq_ok ++ first` on the cycle-start state.

  It is written directly from the specification: the event signals `deq_ok`, `enq_ok` are shared
  and the post-dequeue head / count are computed once; there is no rule list, flag chain or
  port-1 bypass multiplexer.
-/

namespace Sparkle.Gaa.FifoHand

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core

def handFifo (enqValid : Signal defaultDomain Bool) (enqData : Signal defaultDomain (BitVec 32)) (deqReady : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 34) :=
  circuit do
    let hH ← Signal.reg (BitVec.ofNat 2 0)
    let hC ← Signal.reg (BitVec.ofNat 3 0)
    let hD0 ← Signal.reg (BitVec.ofNat 32 0)
    let hD1 ← Signal.reg (BitVec.ofNat 32 0)
    let hD2 ← Signal.reg (BitVec.ofNat 32 0)
    let hD3 ← Signal.reg (BitVec.ofNat 32 0)
    let head := (hH : Signal defaultDomain (BitVec 2))
    let count := (hC : Signal defaultDomain (BitVec 3))
    let d0 := (hD0 : Signal defaultDomain (BitVec 32))
    let d1 := (hD1 : Signal defaultDomain (BitVec 32))
    let d2 := (hD2 : Signal defaultDomain (BitVec 32))
    let d3 := (hD3 : Signal defaultDomain (BitVec 32))
    let deqOk := (deqReady &&& ~~~(count === (Signal.pure (BitVec.ofNat 3 0) : Signal defaultDomain (BitVec 3))) : Signal defaultDomain Bool)
    let enqOk := (enqValid &&& (~~~(count === (Signal.pure (BitVec.ofNat 3 4) : Signal defaultDomain (BitVec 3))) ||| deqReady) : Signal defaultDomain Bool)
    let head1 := (Signal.mux deqOk (head + (Signal.pure (BitVec.ofNat 2 1) : Signal defaultDomain (BitVec 2))) head : Signal defaultDomain (BitVec 2))
    let count1 := (Signal.mux deqOk (count - (Signal.pure (BitVec.ofNat 3 1) : Signal defaultDomain (BitVec 3))) count : Signal defaultDomain (BitVec 3))
    let cnt2 := ((fun v => BitVec.extractLsb' 0 2 v) <$> count1 : Signal defaultDomain (BitVec 2))
    let slot := (head1 + cnt2 : Signal defaultDomain (BitVec 2))
    let wr0 := (enqOk &&& (slot === (Signal.pure (BitVec.ofNat 2 0) : Signal defaultDomain (BitVec 2))) : Signal defaultDomain Bool)
    let wr1 := (enqOk &&& (slot === (Signal.pure (BitVec.ofNat 2 1) : Signal defaultDomain (BitVec 2))) : Signal defaultDomain Bool)
    let wr2 := (enqOk &&& (slot === (Signal.pure (BitVec.ofNat 2 2) : Signal defaultDomain (BitVec 2))) : Signal defaultDomain Bool)
    let wr3 := (enqOk &&& (slot === (Signal.pure (BitVec.ofNat 2 3) : Signal defaultDomain (BitVec 2))) : Signal defaultDomain Bool)
    hH <~ head1
    hC <~ (Signal.mux enqOk (count1 + (Signal.pure (BitVec.ofNat 3 1) : Signal defaultDomain (BitVec 3))) count1 : Signal defaultDomain (BitVec 3))
    hD0 <~ (Signal.mux wr0 enqData d0 : Signal defaultDomain (BitVec 32))
    hD1 <~ (Signal.mux wr1 enqData d1 : Signal defaultDomain (BitVec 32))
    hD2 <~ (Signal.mux wr2 enqData d2 : Signal defaultDomain (BitVec 32))
    hD3 <~ (Signal.mux wr3 enqData d3 : Signal defaultDomain (BitVec 32))
    let first := (Signal.mux (head === (Signal.pure (BitVec.ofNat 2 0) : Signal defaultDomain (BitVec 2))) d0
      (Signal.mux (head === (Signal.pure (BitVec.ofNat 2 1) : Signal defaultDomain (BitVec 2))) d1
        (Signal.mux (head === (Signal.pure (BitVec.ofNat 2 2) : Signal defaultDomain (BitVec 2))) d2 d3)) : Signal defaultDomain (BitVec 32))
    return ((Signal.mux enqOk ((Signal.pure (BitVec.ofNat 1 1) : Signal defaultDomain (BitVec 1))) ((Signal.pure (BitVec.ofNat 1 0) : Signal defaultDomain (BitVec 1))) : Signal defaultDomain (BitVec 1)) ++
      ((Signal.mux deqOk ((Signal.pure (BitVec.ofNat 1 1) : Signal defaultDomain (BitVec 1))) ((Signal.pure (BitVec.ofNat 1 0) : Signal defaultDomain (BitVec 1))) : Signal defaultDomain (BitVec 1)) ++ first) : Signal defaultDomain (BitVec 34))

#synthesizeVerilog handFifo

end Sparkle.Gaa.FifoHand
