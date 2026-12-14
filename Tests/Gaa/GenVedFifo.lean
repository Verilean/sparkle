import Tools.VedU1Deep
import Sparkle.Gaa.FifoCircuit
import Sparkle.Gaa.AxiomCheck

/-!
  `fifoSig` through `#verify_elab_deep` + `#ved_u1_deep` + the endpoint theorem `T4 ∧ U1Stmt`.  The returned-IR check closes with
  the three-call output simp of `Tools/VedU1Deep.lean` (`outSimp`; one call gave a proof the kernel rejects with `deep recursion
  detected`, see `notes/gaa/u1-fanout-report.md`, Round 2).
-/

namespace Tests.Gaa.GenVedFifo

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.FifoCircuit

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepFanOut true in
set_option sparkle.deepNoNative true in
#verify_elab_deep fifoSig

#ved_u1_deep fifoSig

theorem fifo_endpoint :
    (∀ enqValid enqData deqReady,
      SysP.T4 fifoSys (InsT.get _ (enqValid, (enqData, (deqReady, ())))) (fifoSig enqValid enqData deqReady)) ∧
      U1Stmt fifoSig.ved_contract fifoSig.ved_mod fifoSig :=
  ⟨fifoSig.T4, fifoSig.ved_u1⟩

#gaa_assert_axioms fifoSig.eq_toSignal fifoSig.T4 fifoSig.ved_u1 fifo_endpoint

end Tests.Gaa.GenVedFifo
