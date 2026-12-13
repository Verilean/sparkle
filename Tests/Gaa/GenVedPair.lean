import Tools.VedU1Deep
import Sparkle.Gaa.GenExamples

/-!
  The generated `pairSig` through the returned-IR check: `#verify_elab_deep` +
  `#ved_u1_deep` (U1Stmt), joined with the general T4 in one endpoint theorem.
-/

namespace Tests.Gaa.GenVedPair

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Gen Sparkle.Gaa.GenExamples

/- The non-native closers meet `BitVec.ult x y = true` against `x < y`; these two lemmas
let their `simp_all` join the two. -/
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

set_option sparkle.deepNoNative true in
#verify_elab_deep pairSig

#ved_u1_deep pairSig

/-- IR output = `pairSig` (U1Stmt); `pairSig` = the `cycle` iterate (general T4). -/
theorem pair_endpoint :
    (∀ ea eb ec d, Sys.T4 pairSys (InsT.get _ (ea, (eb, (ec, (d, ()))))) (pairSig ea eb ec d)) ∧
      U1Stmt pairSig.ved_contract pairSig.ved_mod pairSig :=
  ⟨pairSig.T4, pairSig.ved_u1⟩

#print axioms pairSig.T4
#print axioms pairSig.ved_u1
#print axioms pair_endpoint

end Tests.Gaa.GenVedPair
