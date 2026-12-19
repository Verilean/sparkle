import Tools.VedU1Deep
import Sparkle.Gaa.RulesDoExamples
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit B, round 2: the returned-IR check (`#verify_elab_deep` + `#ved_u1_deep`, U1Stmt) on
  `rules do` circuits that now contain `let gaa_s{n}` bindings (a `let` of the rules used twice), a
  `Sys` and a `SysP`, each with sharing on and off, and on the `rules do` versions of the examples
  that have U1 (counter, mf, fwd, ow; GCD is not repeated here: its 8 minute U1 has no `let`).
  The shared value is built from registers (`r + s`), the inputs are `Bool`: with a 4-bit input
  vector in the shared value (`a * b`, `a ^^^ b`) the U1 proof step is refused with and without the
  sharing alike (`simp` max recursion depth / `omega`), so that is a limit of the U1 closers on input
  vectors, not a sharing question; see `notes/gaa/syntax-report.md`.
-/

namespace Tests.Gaa.RulesDoShareVed

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

/-! ### `Sys` with a shared `let` -/

set_option gaa.shareLets false in
rules lOff (go : Bool) do
  reg r : BitVec 4 := 0#4
  reg s : BitVec 4 := 0#4
  let t := r + s
  rule x when go => r <~ t + 1; s <~ t - 1
  return r ++ s

rules lOn (go : Bool) do
  reg r : BitVec 4 := 0#4
  reg s : BitVec 4 := 0#4
  let t := r + s
  rule x when go => r <~ t + 1; s <~ t - 1
  return r ++ s

set_option sparkle.deepNoNative true in
#verify_elab_deep lOff
#ved_u1_deep lOff

set_option sparkle.deepNoNative true in
#verify_elab_deep lOn
#ved_u1_deep lOn

theorem l_endpoint :
    (∀ go, Sys.T4 lOn.sys (InsT.get _ (go, ())) (lOn go)) ∧
      U1Stmt lOn.ved_contract lOn.ved_mod lOn :=
  ⟨lOn.T4, lOn.ved_u1⟩

#gaa_assert_axioms lOff.eq_toSignal lOff.T4 lOff.ved_u1 lOn.eq_toSignal lOn.T4 lOn.ved_u1 l_endpoint

/-! ### `SysP` with a shared `let` over a port-1 read -/

set_option gaa.shareLets false in
rules lpOff (go : Bool) do
  reg r : BitVec 4 := 0#4
  reg s : BitVec 4 := 0#4
  rule w when go => r <~ r + 1
  rule v =>
    let u := r@1 + s@0
    s <~@1 u + u
  return r ++ s

rules lpOn (go : Bool) do
  reg r : BitVec 4 := 0#4
  reg s : BitVec 4 := 0#4
  rule w when go => r <~ r + 1
  rule v =>
    let u := r@1 + s@0
    s <~@1 u + u
  return r ++ s

set_option sparkle.deepNoNative true in
#verify_elab_deep lpOff
#ved_u1_deep lpOff

set_option sparkle.deepNoNative true in
#verify_elab_deep lpOn
#ved_u1_deep lpOn

theorem lp_endpoint :
    (∀ go, SysP.T4 lpOn.sys (InsT.get _ (go, ())) (lpOn go)) ∧
      U1Stmt lpOn.ved_contract lpOn.ved_mod lpOn :=
  ⟨lpOn.T4, lpOn.ved_u1⟩

#gaa_assert_axioms lpOff.eq_toSignal lpOff.T4 lpOff.ved_u1 lpOn.eq_toSignal lpOn.T4 lpOn.ved_u1 lp_endpoint

/-! ### The `rules do` versions of the examples that have U1 -/

open Sparkle.Gaa.RulesDoExamples

set_option sparkle.deepNoNative true in
#verify_elab_deep counter
#ved_u1_deep counter

set_option sparkle.deepNoNative true in
#verify_elab_deep mf
#ved_u1_deep mf

set_option sparkle.deepNoNative true in
#verify_elab_deep fwd
#ved_u1_deep fwd

set_option sparkle.deepNoNative true in
#verify_elab_deep ow
#ved_u1_deep ow

#gaa_assert_axioms counter.ved_u1 mf.ved_u1 fwd.ved_u1 ow.ved_u1

end Tests.Gaa.RulesDoShareVed
