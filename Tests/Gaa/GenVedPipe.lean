import Tools.VedU1Deep
import Sparkle.Gaa.MethodsPipeGen
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `pipeSig` (the flattened two-stage pipeline, `gaa_circuitP`: twelve registers, three ports) through
  `#verify_elab_deep` + `#ved_u1_deep` in cone mode (option `sparkle.vedConeSplit`, off by default) and the endpoint theorem
  `T4 ∧ U1Stmt`.  Cone mode evaluates one cycle of the body one statement at a time and reads the packed register word through
  per-register slot lemmas; the default script (one `simp` over the whole 65-statement body, then the closers) does not fit the
  8 000 000-heartbeat budget of `ved.u1.proofHeartbeats` (which is not changed here).  See `notes/gaa/u1-fanout-report.md`,
  rounds 3 and 4.
-/

namespace Tests.Gaa.GenVedPipe

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.Pipe

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

-- the deep-embedding bundle of the 65-statement body (the cone-fidelity step theorems need more than the 200 000 default)
set_option maxHeartbeats 4000000 in
set_option sparkle.deepNoNative true in
set_option sparkle.deepFanOut true in
#verify_elab_deep pipeSig

set_option sparkle.vedConeSplit true in
#ved_u1_deep pipeSig

/-- IR output = `pipeSig` (U1Stmt); `pipeSig` = the `cycleP` iterate of the flattened schedule (general T4P). -/
theorem pipe_endpoint :
    (∀ iv id rdy, SysP.T4 sys (InsT.get _ (iv, (id, (rdy, ())))) (pipeSig iv id rdy)) ∧
      U1Stmt pipeSig.ved_contract pipeSig.ved_mod pipeSig :=
  ⟨pipeSig.T4, pipeSig.ved_u1⟩

#gaa_assert_axioms pipeSig.eq_toSignal pipeSig.T4 pipeSig.ved_u1 pipe_endpoint

end Tests.Gaa.GenVedPipe
