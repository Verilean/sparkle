import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `counterSig` through the returned-IR check: `#verify_elab_deep` +
  `#ved_u1_deep` (U1Stmt), joined with the general T4 in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedCounter

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

/- The non-native closers meet `BitVec.ult x y = true` against `x < y`; these two lemmas
let their `simp_all` join the two. -/
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep counterSig

#ved_u1_deep counterSig

/-- IR output = `counterSig` (U1Stmt); `counterSig` = the `cycle` iterate (general T4). -/
theorem counter_endpoint :
    (∀ inc dec, Sys.T4 counterSys (InsT.get _ (inc, (dec, ()))) (counterSig inc dec)) ∧
      U1Stmt counterSig.ved_contract counterSig.ved_mod counterSig :=
  ⟨counterSig.T4, counterSig.ved_u1⟩

#gaa_assert_axioms counterSig.eq_toSignal counterSig.T4 counterSig.ved_u1 counter_endpoint

end Tests.Gaa.GenVedCounter
