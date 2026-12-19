import Tools.VedU1Deep
import Sparkle.Gaa.MethodsPipeGen
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `pipeSig` (the flattened two-stage pipeline, `gaa_circuitP`) through the
  returned-IR check: `#verify_elab_deep` + `#ved_u1_deep` (U1Stmt), joined with the general T4P in
  one endpoint theorem.

  This file is the attempt with the default script: `#verify_elab_deep` stops at 200 000 heartbeats and `#ved_u1_deep` at the
  8 000 000-heartbeat budget.  It does not build.  `Tests/Gaa/GenVedPipe.lean` is the same circuit with `sparkle.deepFanOut`,
  `maxHeartbeats 4000000` for the deep bundle and cone mode (`sparkle.vedConeSplit`) for the U1 script: it builds.
-/

namespace Tests.Gaa.MethodsVedPipe

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.Methods.Pipe

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pipeSig

#ved_u1_deep pipeSig

/-- IR output = `pipeSig` (U1Stmt); `pipeSig` = the `cycleP` iterate of the flattened schedule
(general T4P). -/
theorem pipe_endpoint :
    (∀ iv id rdy, SysP.T4 sys (InsT.get _ (iv, (id, (rdy, ())))) (pipeSig iv id rdy)) ∧
      U1Stmt pipeSig.ved_contract pipeSig.ved_mod pipeSig :=
  ⟨pipeSig.T4, pipeSig.ved_u1⟩

#gaa_assert_axioms pipeSig.eq_toSignal pipeSig.T4 pipeSig.ved_u1 pipe_endpoint

end Tests.Gaa.MethodsVedPipe
