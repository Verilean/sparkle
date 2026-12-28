/-
  IP.PQC.Proof.SpArbiterCausal — the strict causality `hc` of the generated 7-client signer top
  (`signerTopHWSharedAllKept3Tm`), and the bridge theorems of IP/PQC/Proof/SpArbiterTop.lean WITHOUT `hc`
  (notes/pqc/shared-sponge.md, section 15).

  WHAT IS PROVED (kernel-checked, no `sorry`, no new axiom; `#print axioms` at the end):
  * (IP/PQC/Proof/CausalUnits.lean) one causality lemma per hardware definition of the top, built by the walker
    (IP/PQC/Proof/CausalWalk.lean) from the ELABORATED definitions and checked by the kernel;
  * `top_body_causal` / `top_hc`: the top's next-state function `nextOf (tI x) (tB x)` is strictly causal
    (`StrictlyCausal`): this is the hypothesis `hc` of section 14, now a theorem;
  * `top_loop_fix`: the top's `Signal.loop` is a fixpoint of its register equations;
  * `top_spec'`, `top_sel'`, `top_transparency'`, `top_client_transparency'`, `top_digest'`: the theorems of
    SpArbiterTop.lean with `hc` discharged.
-/
import IP.PQC.Proof.SpArbiterTop
import IP.PQC.Proof.CausalUnits

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SpArbiterCausal

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiter
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.Causal

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

/-! ## 1. The top's next-state function is strictly causal (`hc`) -/

variable {dom : DomainConfig}

/-- Every feedback path of the top's next-state function passes through a register: two state signals that agree
    strictly before `t` give the same next-state value at `t`. Proof term built by `causal_body` over the
    elaborated top (`topBody`, read by `#cdo_body` in SpArbiterTop.lean), checked by the kernel. -/
theorem top_body_causal (x : TIn dom) :
    ∀ s1 s2 : Signal dom (HList TS),
      J dom (RL dom (fun _ => True) (HList TS) s1 s2) (HList TS) (nextOf (tI x) (tB x) s1) (nextOf (tI x) (tB x) s2) := by
  causal_body

/-- `hc` of section 14: the top's next-state function is strictly causal. -/
theorem top_hc (x : TIn dom) : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x)) :=
  strict_of_J dom (HList TS) _ (top_body_causal x)

/-- The top's own state loop is a fixpoint of its register equations. -/
theorem top_loop_fix (x : TIn dom) (t : Nat) :
    (Signal.loop (nextOf (tI x) (tB x))).val t = (nextOf (tI x) (tB x) (Signal.loop (nextOf (tI x) (tB x)))).val t :=
  top_fix x (top_hc x) t

/-! ## 2. The bridge theorems of section 14 without `hc` -/

/-- THE BRIDGE, no `hc`: the arbiter of the generated 7-client signer top satisfies `Arb.Spec` (w = 3). -/
theorem top_spec' (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    (tArb (tInt x) busy F).Spec :=
  top_spec x (top_hc x) busy F

theorem top_sel' (x : TIn dom) busy F (t : Nat) :
    (tArb (tInt x) busy F).sel.val t =
      BitVec.ofNat 3 (Arb.prioAux (fun j => ((tArb (tInt x) busy F).req (BitVec.ofNat 3 j)).val t) 0 (7 - 1)) :=
  top_sel x (top_hc x) busy F t

/-- `Arb.transparency_N` for the signer top (n = 7, w = 3), no `hc`. Remaining hypotheses: `hS` (the abstract sponge
    contract) and the per-request premises. -/
theorem top_transparency' (x : TIn dom)
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK)
    (g d : Nat) (hg : (tArb (tInt x) busy F).cg.val g = true) (hclean : (tArb (tInt x) busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb (tInt x) busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb (tInt x) busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb (tInt x) busy F).cIns ((tArb (tInt x) busy F).sel.val g) (g + 1) (d - g))) :
    let A := tArb (tInt x) busy F
    (A.req (A.sel.val g)).val g = true ∧
    (∀ j : BitVec 3, j.toNat < (A.sel.val g).toNat → (A.req j).val g = false) ∧
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false :=
  top_transparency x (top_hc x) busy F hS g d hg hclean hge hd hfirst hwf

/-- Per client `k` (0 keygen, 1 digest, 2 FORS, 3..6 layer e/s/p/l), no `hc`. -/
theorem top_client_transparency' (x : TIn dom)
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK)
    (k : BitVec 3) (g d : Nat) (hg : (tArb (tInt x) busy F).cg.val g = true) (hk : (tArb (tInt x) busy F).sel.val g = k)
    (hclean : (tArb (tInt x) busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb (tInt x) busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb (tInt x) busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb (tInt x) busy F).cIns k (g + 1) (d - g))) :
    let A := tArb (tInt x) busy F
    (A.req k).val g = true ∧
    A.cOuts k (g + 1) (d - g) = F ((A.cDs k).val g) ((A.cLen k).val g) (A.cIns k (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns k (g + 1) (d - g) ∧
    (∀ (S' : Svc dom) (t0 d' : Nat), S'.OK → S'.F = F → S'.start.val t0 = true → S'.busy t0 = false → t0 ≤ d' →
      S'.done.val d' = true → (∀ t, t0 ≤ t → t < d' → S'.done.val t = false) →
      S'.ds.val t0 = (A.cDs k).val g → S'.len.val t0 = (A.cLen k).val g →
      S'.ins t0 (d' + 1 - t0) = A.cIns k (g + 1) (d - g) →
      S'.outs t0 (d' + 1 - t0) = A.cOuts k (g + 1) (d - g)) :=
  top_client_transparency x (top_hc x) busy F hS k g d hg hk hclean hge hd hfirst hwf

end Sparkle.IP.PQC.Proof.SpArbiterCausal

#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_body_causal
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_hc
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_loop_fix
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_spec'
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_sel'
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_transparency'
#print axioms Sparkle.IP.PQC.Proof.SpArbiterCausal.top_client_transparency'
