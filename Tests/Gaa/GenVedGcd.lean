import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.AxiomCheck

/-!
  The generated `gcdSig` through the returned-IR check: `#verify_elab_deep` +
  `#ved_u1_deep` (U1Stmt), joined with the general T4 in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedGcd

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

/- The non-native closers meet `BitVec.ult x y = true` against `x < y`; these two lemmas
let their `simp_all` join the two. -/
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep gcdSig

#ved_u1_deep gcdSig

/-- IR output = `gcdSig` (U1Stmt); `gcdSig` = the `cycle` iterate (general T4). -/
theorem gcd_endpoint :
    (∀ load ia ib, Sys.T4 gcdSys (InsT.get _ (load, (ia, (ib, ())))) (gcdSig load ia ib)) ∧
      U1Stmt gcdSig.ved_contract gcdSig.ved_mod gcdSig :=
  ⟨gcdSig.T4, gcdSig.ved_u1⟩

#gaa_assert_axioms gcdSig.eq_toSignal gcdSig.T4 gcdSig.ved_u1 gcd_endpoint

end Tests.Gaa.GenVedGcd
