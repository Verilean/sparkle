/-
  IP.PQC.Proof.DigestCompose — the digest against a DEDICATED sponge and against its SLICE OF THE SHARED ARBITER, the
  same contract on both sides (notes/pqc/shared-sponge.md, section 15.5). Replaces H1 of `digest_stutter`.

  `two_envs` (model level): a digest run wired to a dedicated sponge `S'` (`Svc.OK`, `SvcOrdered`) and a digest run
  wired to client `k` of an arbiter whose shared sponge satisfies `Svc.OK`, `SvcOrdered` (same `F`): if they are in
  the same waiting state at the start of a request (`t0`, resp. the cycle after the grant), they accept the same pairs,
  receive the same bytes (`F ds len ins`), and are in the same state after the request's `done`.
  `top_digest_two_envs`: the same for the digest instance INSIDE the generated top (client 1 of its arbiter; the
  arbiter's `Spec` from `top_spec'`, no `hc`) against any dedicated sponge wired to a digest instance.
-/
import IP.PQC.Proof.DigestRequest
import IP.PQC.Proof.ArbClientOK
import IP.PQC.Proof.DigestStutter
import IP.PQC.Proof.SpArbiterCausal

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestCompose

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)

variable {dom : DomainConfig}

/-- The port of a sponge wired straight to a client (its request side drives the sponge's inputs). -/
def svcPort (S : Svc dom) : Port :=
  ⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
   fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩

/-- TWO ENVIRONMENTS, THE SAME CONTRACT (model level; see the header). `hP1`/`hP2` say how the digest runs are wired. -/
theorem two_envs {w : Nat} (x1 x2 : Nat → DInV)
    (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (t0 d1 : Nat) (hst : S'.start.val t0 = true)
    (hidle : S'.busy t0 = false) (hle : t0 ≤ d1) (hd1 : S'.done.val d1 = true)
    (hfirst1 : ∀ t, t0 ≤ t → t < d1 → S'.done.val t = false) (hP1 : svcPort S' = dPort x1)
    (A : Arb dom w) (hA : A.Spec) (hS : A.S.OK) (hO : SvcOrdered A.S) (g d2 : Nat) (hg : A.cg.val g = true)
    (hclean : A.bufV.val g = false) (hge : g + 1 ≤ d2) (hd2 : A.S.done.val d2 = true)
    (hfirst2 : ∀ t, g + 1 ≤ t → t < d2 → A.S.done.val t = false) (hP2 : cPort A (A.sel.val g) = dPort x2)
    (hF : S'.F = A.S.F) (hds : S'.ds.val t0 = (A.cDs (A.sel.val g)).val g)
    (hlen : S'.len.val t0 = (A.cLen (A.sel.val g)).val g)
    (hwait : dWaitR (run dPhi dS0 x1 t0).L) (hfresh : dEnd (run dPhi dS0 x1 t0) = false)
    (heq : run dPhi dS0 x1 t0 = run dPhi dS0 x2 (g + 1)) :
    (dPort x1).ins t0 (d1 + 1 - t0) = (dPort x2).ins (g + 1) (d2 + 1 - (g + 1)) ∧
    (dPort x1).outs t0 (d1 + 1 - t0) = (dPort x2).outs (g + 1) (d2 + 1 - (g + 1)) ∧
    (dPort x1).outs t0 (d1 + 1 - t0) = S'.F (S'.ds.val t0) (S'.len.val t0) ((dPort x1).ins t0 (d1 + 1 - t0)) ∧
    run dPhi dS0 x1 (d1 + 1) = run dPhi dS0 x2 (d2 + 1) := by
  have ok1 : ClientOK (dPort x1) S'.F (S'.ds.val t0) (S'.len.val t0) t0 d1 := by
    rw [← hP1]; exact svc_clientOK S' hS' hO' t0 d1 hst hidle hle hd1 hfirst1
  have ok2 : ClientOK (dPort x2) S'.F (S'.ds.val t0) (S'.len.val t0) (g + 1) d2 := by
    rw [← hP2, hF, hds, hlen]; exact arb_clientOK A hA hS hO g d2 hg hclean hge hd2 hfirst2
  exact d_request2 x1 x2 t0 d1 (g + 1) d2 S'.F (S'.ds.val t0) (S'.len.val t0) ok1 ok2 hwait hfresh heq

/-- The model port of a digest instance IS its circuit port (`d_run_eq`, `d_ports_state`). -/
theorem dPort_circuit (i : DIn dom) :
    dPort (inAt i) = ⟨fun t => (dU i).spInValid.val t, fun t => (dU i).spInByte.val t,
      fun t => (dU i).spInLast.val t, fun t => i.rdy.val t, fun t => i.ov.val t, fun t => i.ob.val t,
      fun t => i.dn.val t⟩ := by
  unfold dPort
  congr 1
  · funext t; rw [(d_ports_state i t).2.2.2.1, d_run_eq]
  · funext t; rw [(d_ports_state i t).2.2.2.2.1, d_run_eq]; rfl
  · funext t; rw [(d_ports_state i t).2.2.2.2.2, d_run_eq]; rfl

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- THE DIGEST INSIDE THE GENERATED TOP vs A DEDICATED SPONGE. The digest instance of `signerTopHWSharedAllKept3Tm`
    (client 1) and a digest instance `i1` wired to a dedicated sponge `S'`: under the same contract (`Svc.OK` and
    `SvcOrdered`, same `F`) for the top's shared sponge and for `S'`, if the two digests are in the same waiting state
    at the start of a request (`t0` for the dedicated one, the cycle after the grant `g` in the top) and the two sponges
    are given the same `ds`/`len`, the two digests accept the same pairs, receive the same bytes, and are in the same
    state after the request's `done`. -/
theorem top_digest_two_envs (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : DIn dom, (tInt x).dig = dU i ∧
    ∀ (g d2 : Nat), (tArb (tInt x) busy F).cg.val g = true → (tArb (tInt x) busy F).sel.val g = 1#3 →
      (tArb (tInt x) busy F).bufV.val g = false → g + 1 ≤ d2 → (tArb (tInt x) busy F).S.done.val d2 = true →
      (∀ t, g + 1 ≤ t → t < d2 → (tArb (tInt x) busy F).S.done.val t = false) →
    ∀ (i1 : DIn dom) (S' : Svc dom) (t0 d1 : Nat), S'.OK → SvcOrdered S' → S'.start.val t0 = true →
      S'.busy t0 = false → t0 ≤ d1 → S'.done.val d1 = true → (∀ t, t0 ≤ t → t < d1 → S'.done.val t = false) →
      (∀ t, S'.inV.val t = (dU i1).spInValid.val t ∧ S'.inB.val t = (dU i1).spInByte.val t ∧
        S'.inL.val t = (dU i1).spInLast.val t ∧ S'.inReady.val t = i1.rdy.val t ∧ S'.outValid.val t = i1.ov.val t ∧
        S'.outByte.val t = i1.ob.val t ∧ S'.done.val t = i1.dn.val t) →
      S'.F = F → S'.ds.val t0 = (dU i).spDs.val g → S'.len.val t0 = (dU i).spLen.val g →
      dWaitR (dState i1 t0).L → dEnd (dState i1 t0) = false → dState i1 t0 = dState i (g + 1) →
      (dPort (inAt i1)).ins t0 (d1 + 1 - t0) = (dPort (inAt i)).ins (g + 1) (d2 + 1 - (g + 1)) ∧
      (dPort (inAt i1)).outs t0 (d1 + 1 - t0) = (dPort (inAt i)).outs (g + 1) (d2 + 1 - (g + 1)) ∧
      (dPort (inAt i1)).outs t0 (d1 + 1 - t0) = F (S'.ds.val t0) (S'.len.val t0) ((dPort (inAt i1)).ins t0 (d1 + 1 - t0)) ∧
      dState i1 (d1 + 1) = dState i (d2 + 1) := by
  obtain ⟨-, -, ⟨a, b, c, d, e, r, o, dn, by_, hdig, hp⟩, -, -⟩ := top_units x
  let i : DIn dom := ⟨a, b, c, d, e, r, o, by_, dn⟩
  refine ⟨i, hdig, ?_⟩
  intro g d2 hg hk hclean hge hd2 hfirst2 i1 S' t0 d1 hS' hO' hst hidle hle hd1 hfirst1 hwire hF hds hlen hwait hfresh heq
  have hcl := (tArb_clients (tInt x) busy F).2.1
  have hP1 : svcPort S' = dPort (inAt i1) := by
    rw [dPort_circuit]
    unfold svcPort
    congr 1 <;> funext t
    · exact (hwire t).1
    · exact (hwire t).2.1
    · exact (hwire t).2.2.1
    · exact (hwire t).2.2.2.1
    · exact (hwire t).2.2.2.2.1
    · exact (hwire t).2.2.2.2.2.1
    · exact (hwire t).2.2.2.2.2.2
  have hP2 : cPort (tArb (tInt x) busy F) ((tArb (tInt x) busy F).sel.val g) = dPort (inAt i) := by
    rw [dPort_circuit, hk]
    unfold cPort
    congr 1 <;> funext t
    · rw [hcl.2.2.2.1, hdig]
    · rw [hcl.2.2.2.2.1, hdig]
    · rw [hcl.2.2.2.2.2, hdig]
    · exact ((port_eq (tInt x) busy F 1#3 r o dn by_ hp t).1).symm
    · exact ((port_eq (tInt x) busy F 1#3 r o dn by_ hp t).2.1).symm
    · exact ((port_eq (tInt x) busy F 1#3 r o dn by_ hp t).2.2.1).symm
    · exact ((port_eq (tInt x) busy F 1#3 r o dn by_ hp t).2.2.2).symm
  have hds' : S'.ds.val t0 = ((tArb (tInt x) busy F).cDs ((tArb (tInt x) busy F).sel.val g)).val g := by
    rw [hk, hcl.2.1, hdig]; exact hds
  have hlen' : S'.len.val t0 = ((tArb (tInt x) busy F).cLen ((tArb (tInt x) busy F).sel.val g)).val g := by
    rw [hk, hcl.2.2.1, hdig]; exact hlen
  rw [← d_run_eq] at hwait hfresh heq
  rw [← d_run_eq] at heq
  have := two_envs (inAt i1) (inAt i) S' hS' hO' t0 d1 hst hidle hle hd1 hfirst1 hP1
    (tArb (tInt x) busy F) (top_spec' x busy F) hS hO g d2 hg hclean hge hd2 hfirst2 hP2 hF hds' hlen' hwait hfresh heq
  rw [← d_run_eq, ← d_run_eq, ← hF]
  exact this

end Sparkle.IP.PQC.Proof.DigestCompose

#print axioms Sparkle.IP.PQC.Proof.DigestCompose.two_envs
#print axioms Sparkle.IP.PQC.Proof.DigestCompose.dPort_circuit
#print axioms Sparkle.IP.PQC.Proof.DigestCompose.top_digest_two_envs
