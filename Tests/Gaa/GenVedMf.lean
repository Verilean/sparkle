import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `mfSig` (two compatible rules that fire in the same cycle) through the returned-IR check: `#verify_elab_deep` +
  `#ved_u1_deep` (U1Stmt), joined with the general T4 in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedMf

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

/- The non-native closers meet `BitVec.ult x y = true` against `x < y`; these two lemmas
let their `simp_all` join the two. -/
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep mfSig

#ved_u1_deep mfSig

/-- IR output = `mfSig` (U1Stmt); `mfSig` = the `cycle` iterate (general T4). -/
theorem mf_endpoint :
    (∀ ea eb, Sys.T4 mfSys (InsT.get _ (ea, (eb, ()))) (mfSig ea eb)) ∧
      U1Stmt mfSig.ved_contract mfSig.ved_mod mfSig :=
  ⟨mfSig.T4, mfSig.ved_u1⟩

#gaa_assert_axioms mfSig.eq_toSignal mfSig.T4 mfSig.ved_u1 mf_endpoint

end Tests.Gaa.GenVedMf
