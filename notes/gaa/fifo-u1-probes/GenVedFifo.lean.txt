import Tools.VedU1Deep
import Sparkle.Gaa.FifoCircuit
import Sparkle.Gaa.AxiomCheck

/-!
  The generated pipeline FIFO `fifoSig` (`gaa_circuitP`, port-annotated rules) through the returned-IR
  check `#verify_elab_deep` + `#ved_u1_deep` (U1Stmt), joined with the general T4P in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedFifo

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.FifoCircuit

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep fifoSig

#ved_u1_deep fifoSig

/-- IR output = `fifoSig` (U1Stmt); `fifoSig` = the `cycleP` iterate (general T4P). -/
theorem fifo_endpoint :
    (∀ enqValid enqData deqReady,
      SysP.T4 fifoSys (InsT.get _ (enqValid, (enqData, (deqReady, ())))) (fifoSig enqValid enqData deqReady)) ∧
      U1Stmt fifoSig.ved_contract fifoSig.ved_mod fifoSig :=
  ⟨fifoSig.T4, fifoSig.ved_u1⟩

#gaa_assert_axioms fifoSig.eq_toSignal fifoSig.T4 fifoSig.ved_u1 fifo_endpoint

end Tests.Gaa.GenVedFifo
