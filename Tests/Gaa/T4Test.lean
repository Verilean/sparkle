import Tools.VedU1Deep
import Sparkle.Gaa.Lower
import Sparkle.Gaa.LowerGcd

namespace Tests.Gaa.T4Test

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa.Lower

#guard_msgs (drop info) in
#verify_elab_deep counterSig

#guard_msgs (drop info) in
#ved_u1_deep counterSig

set_option sparkle.deepNoNative true in
#guard_msgs (drop info) in
#verify_elab_deep gcdSig

#guard_msgs (drop info) in
#ved_u1_deep gcdSig

/-! ## Endpoint theorems: the GAA semantics, the generated Signal, the returned IR

`U1Stmt c m f`: the module `m` that the compiler returned for the declaration `f`
produces, at every cycle, the declaration's output on the same inputs.
`CounterT4` / `GcdT4`: that output is the stage (a) `cycle` iterate. -/

theorem counter_endpoint :
    (∀ inc dec, CounterT4 inc dec) ∧
      U1Stmt counterSig.ved_contract counterSig.ved_mod counterSig :=
  ⟨counter_T4, counterSig.ved_u1⟩

theorem gcd_endpoint :
    (∀ load ia ib, GcdT4 load ia ib) ∧
      U1Stmt gcdSig.ved_contract gcdSig.ved_mod gcdSig :=
  ⟨gcd_T4, gcdSig.ved_u1⟩

run_cmd liftTermElabM do
  for n in [``counterSig, ``gcdSig] do
    let ti ← getConstInfo (n ++ `ved_u1)
    let expected := mkAppN (mkConst ``U1Stmt)
      #[mkConst (n ++ `ved_contract), mkConst (n ++ `ved_mod), mkConst n]
    unless ti.type == expected do throwError "type of {n}.ved_u1 is not the expected statement"
  logInfo "ved_u1 types are U1Stmt contract mod decl for counterSig, gcdSig"

#check @counterSig.ved_u1
#check @gcdSig.ved_u1
#check @counter_endpoint
#check @gcd_endpoint
#print axioms counter_T4
#print axioms gcd_T4
#print axioms counterSig.ved_u1
#print axioms gcdSig.ved_u1
#print axioms counter_endpoint
#print axioms gcd_endpoint

end Tests.Gaa.T4Test
