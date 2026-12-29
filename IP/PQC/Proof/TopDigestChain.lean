/-
  IP.PQC.Proof.TopDigestChain — the digest INSIDE THE GENERATED TOP against the DEDICATED configuration, request after
  request (notes/pqc/shared-sponge.md, section 15.6).

  `top_digest_runOK`: the digest instance of `signerTopHWSharedAllKept3Tm` (client 1) satisfies the run contract
  `RunOK` when the top's shared sponge satisfies `Svc.OK` and `SvcOrdered`. Its request windows start at the cycle
  after its launch; the arbiter's launch -> grant wait lies inside the window (the digest is not the owner there, so its
  port shows nothing, `own_until`), and every grant starts with an empty buffer (`ArbInv.clean_at_grant`).
  `top_digest_chain`: with any dedicated configuration (`DedWired`, sponge with `Svc.OK`, `SvcOrdered`, same `F`) and
  the same command sequence presented to the idle digest, after the `n`-th `done` of each the two digests are in the
  same state, and they made the same requests, had the same pairs accepted and received the same bytes up to there.
  Scope: `ndone` counts the port's `done`s, so the theorem compares completions of the same rank that both sides have
  reached; the command sequences need only be prefix-compatible, so one side's tail may be missing (nothing is said about
  requests one side has not completed). No liveness is claimed. The digest's own outputs after the last request:
  IP/PQC/Proof/DigestResult.lean.
-/
import IP.PQC.Proof.DigestEnv
import IP.PQC.Proof.ArbInv
import IP.PQC.Proof.DigestCompose

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopDigestChain

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.DigestCompose (dPort_circuit)

variable {dom : DomainConfig}

/-- A client that owns the grant keeps it until a `done` comes to it. -/
theorem own_until {w : Nat} (A : Arb dom w) (hA : A.Spec) (k : BitVec w) (u : Nat) (hu : A.own_ k u = true) :
    ∀ n, A.own_ k (u + n) = false → ∃ v, u ≤ v ∧ v < u + n ∧ A.dn k v = true := by
  intro n
  induction n with
  | zero => intro h; rw [Nat.add_zero, hu] at h; exact absurd h (by decide)
  | succ n ih =>
    intro h
    by_cases hn : A.own_ k (u + n) = true
    · simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at hn
      obtain ⟨hact, hown⟩ := hn
      have hcg : A.cg.val (u + n) = false := by
        cases hx : A.cg.val (u + n)
        · rfl
        · have := ((hA.cgDef _).1 hx).1; rw [hact] at this; exact absurd this (by decide)
      by_cases hd : A.S.done.val (u + n) = true
      · exact ⟨u + n, by omega, by omega, by simp [dn, own_, hact, hown, hd]⟩
      · rw [show u + (n + 1) = (u + n) + 1 by omega] at h
        simp only [own_, hA.actS, hA.ownS, hcg, Bool.false_eq_true, ite_false, hd, hact, hown,
          decide_true, Bool.and_self] at h
        exact absurd h (by decide)
    · obtain ⟨v, a, b, c⟩ := ih (by simpa using hn)
      exact ⟨v, a, by omega, c⟩

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- THE DIGEST IN THE TOP SATISFIES THE RUN CONTRACT (see the header). -/
theorem top_digest_runOK (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : DIn dom, (tInt x).dig = dU i ∧ RunOK (inAt i) F := by
  obtain ⟨-, -, ⟨a, b, c, d, e, r, o, dnS, by_, hdig, hp⟩, -, -⟩ := top_units x
  let i : DIn dom := ⟨a, b, c, d, e, r, o, by_, dnS⟩
  refine ⟨i, hdig, ?_⟩
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hcl := (tArb_clients (tInt x) busy F).2.1
  have hpe := fun t => port_eq (tInt x) busy F 1#3 r o dnS by_ hp t
  have hinR : ∀ t, (inAt i t).rdy = A.rdy 1#3 t := fun t => (hpe t).1
  have hinV : ∀ t, (inAt i t).ov = A.ov 1#3 t := fun t => (hpe t).2.1
  have hinB : ∀ t, (inAt i t).ob = A.S.outByte.val t := fun t => (hpe t).2.2.1
  have hinD : ∀ t, (inAt i t).dn = A.dn 1#3 t := fun t => (hpe t).2.2.2
  -- the client's request is the digest's `opRunR`
  have F1 : ∀ t, (A.req 1#3).val t = dOpRun (R (inAt i) t) := by
    intro t
    show (A.req 1#3).val t = _
    rw [hcl.1, hdig, (d_ports_state i t).1, ← d_run_eq, ← req_opRun]
  have hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true :=
    sel_req A hA 7 (by decide) (by decide) (fun t j hj => top_none x busy F t j hj) (fun t => top_sel' x busy F t)
  have hreq : ∀ t, (A.req 1#3).val t = true → (A.req 1#3).val (t + 1) = true ∨ A.dn 1#3 t = true := by
    intro t h
    rw [F1] at h ⊢
    show dOpRun (dPhi (R (inAt i) t) (inAt i t)) = true ∨ _
    rw [d_opRun_step, h]
    by_cases hd : (inAt i t).dn = true
    · right; rw [← hinD]; exact hd
    · left; simp at hd; simp [hd]
  have hown : ∀ t, A.own_ 1#3 t = true → dOpRun (R (inAt i) t) = true := fun t h =>
    (F1 t) ▸ req_of_own A hA 1#3 hreq hsr t h
  have silent : ∀ t, A.own_ 1#3 t = false →
      (inAt i t).rdy = false ∧ (inAt i t).ov = false ∧ (inAt i t).dn = false := by
    intro t h
    obtain ⟨h1, h2, h3⟩ := waiting_silent (A := A) 1#3 t h
    exact ⟨(hinR t).trans h1, (hinV t).trans h2, (hinD t).trans h3⟩
  have quiet : ∀ t, dOpRun (R (inAt i) t) = false → (inAt i t).ov = false ∧ (inAt i t).dn = false := by
    intro t h
    have ho : A.own_ 1#3 t = false := by
      cases hx : A.own_ 1#3 t
      · rfl
      · rw [hown t hx] at h; exact absurd h (by decide)
    exact ⟨(silent t ho).2.1, (silent t ho).2.2⟩
  have inv := run_inv (inAt i) (fun t h => (quiet t h).2)
  refine ⟨quiet, fun L dd hla hle hd hfirst => ?_⟩
  -- the done at `dd` is the sponge's, to the owner client 1, granted at some g
  have hdn : A.dn 1#3 dd = true := (hinD dd) ▸ hd
  have hown_d : A.own_ 1#3 dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.1
  have hSd : A.S.done.val dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.2
  have hact_d : A.act.val dd = true := by simp only [own_, Bool.and_eq_true] at hown_d; exact hown_d.1
  obtain ⟨g, hgd, hcg, hown_g, hnd⟩ := grant_origin A hA dd hact_d
  have hsel : A.sel.val g = 1#3 := by
    simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at hown_d; rw [← hown_g]; exact hown_d.2
  have hopg : dOpRun (R (inAt i) g) = true := by rw [← F1, ← hsel]; exact hsr g hcg
  have hopL : dOpRun (R (inAt i) L) = false := ((inv L).1 hla).2.1
  have hact_g : A.act.val g = false := ((hA.cgDef g).1 hcg).1
  -- the grant comes after the launch
  have hgL : L + 1 ≤ g := by
    by_cases h : L + 1 ≤ g
    · exact h
    · exfalso
      have persist : ∀ n, g + n ≤ L → dOpRun (R (inAt i) (g + n)) = true := by
        intro n
        induction n with
        | zero => intro _; exact hopg
        | succ n ih =>
          intro hn
          have hdn_u : (inAt i (g + n)).dn = false := by
            rw [hinD (g + n)]
            by_cases hn0 : n = 0
            · subst hn0; simp [dn, own_, hact_g]
            · simp [dn, hnd (g + n) (by omega) (by omega)]
          rw [show g + (n + 1) = (g + n) + 1 by omega]
          show dOpRun (dPhi (R (inAt i) (g + n)) (inAt i (g + n))) = true
          rw [d_opRun_step, hdn_u, ih (by omega)]; simp
      have := persist (L - g) (by omega)
      rw [show g + (L - g) = L by omega, hopL] at this
      exact absurd this (by decide)
  -- the client contract over g+1 .. dd, then over L+1 .. dd
  have hok := arb_clientOK A hA hS hO g dd hcg (clean_at_grant A hA hS g hcg) (by omega) hSd hnd
  have hP : cPort A (A.sel.val g) = dPort (inAt i) := by
    rw [dPort_circuit, hsel]
    unfold cPort
    congr 1 <;> funext t
    · rw [hcl.2.2.2.1, hdig]
    · rw [hcl.2.2.2.2.1, hdig]
    · rw [hcl.2.2.2.2.2, hdig]
    · exact (hinR t).symm
    · exact (hinV t).symm
    · exact (hinB t).symm
    · exact (hinD t).symm
  have hdsc := ds_const (inAt i) F (fun t h => (quiet t h).2) L dd hla hfirst (g - (L + 1)) (by omega)
  rw [show L + 1 + (g - (L + 1)) = g by omega] at hdsc
  have hds : (A.cDs (A.sel.val g)).val g = dsOf (R (inAt i) (L + 1)) := by
    rw [hsel, hcl.2.1, hdig, (d_ports_state i g).2.1, ← d_run_eq]; exact hdsc.1
  have hlen : (A.cLen (A.sel.val g)).val g = lenOf (R (inAt i) (L + 1)) := by
    rw [hsel, hcl.2.2.1, hdig, (d_ports_state i g).2.2.1, ← d_run_eq]; exact hdsc.2
  rw [hP, hds, hlen] at hok
  refine clientOK_extend (dPort (inAt i)) F _ _ (L + 1) (g + 1) dd (by omega) hok (fun u h1 h2 => ?_)
  have hou : A.own_ 1#3 u = false := by
    cases hx : A.own_ 1#3 u
    · rfl
    · exfalso
      have hog : A.own_ 1#3 (u + (g - u)) = false := by
        rw [show u + (g - u) = g by omega]; simp [own_, hact_g]
      obtain ⟨v, a1, a2, a3⟩ := own_until A hA 1#3 u hx (g - u) hog
      have := hfirst v (by omega) (by omega)
      rw [hinD v, a3] at this
      exact absurd this (by decide)
  obtain ⟨s1, s2, s3⟩ := silent u hou
  refine ⟨s2, s3, ?_⟩
  show (_ && (inAt i u).rdy) = false
  rw [s1]; simp

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- THE DIGEST IN THE TOP vs THE DEDICATED CONFIGURATION, REQUEST AFTER REQUEST (see the header). -/
theorem top_digest_chain (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : DIn dom, (tInt x).dig = dU i ∧
    ∀ (x1 : Nat → DInV) (S' : Svc dom), S'.OK → SvcOrdered S' → DedWired x1 S' → S'.F = F →
      (∀ T1 T2, cmds x1 T1 <+: cmds (inAt i) T2 ∨ cmds (inAt i) T2 <+: cmds x1 T1) →
      ∀ d1 d2, (x1 d1).dn = true → (inAt i d2).dn = true → ndone x1 d1 = ndone (inAt i) d2 →
        R x1 (d1 + 1) = dState i (d2 + 1) ∧ reqs x1 (d1 + 1) = reqs (inAt i) (d2 + 1) ∧
        (dPort x1).ins 0 (d1 + 1) = (dPort (inAt i)).ins 0 (d2 + 1) ∧
        (dPort x1).outs 0 (d1 + 1) = (dPort (inAt i)).outs 0 (d2 + 1) := by
  obtain ⟨i, hdig, hok2⟩ := top_digest_runOK x busy F hS hO
  refine ⟨i, hdig, fun x1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn => ?_⟩
  have hok1 : RunOK x1 F := hF ▸ ded_runOK x1 S' hS' hO' hW
  obtain ⟨h1, h2, h3, h4⟩ := d_chain x1 (inAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  exact ⟨h1.trans (d_run_eq i (d2 + 1)), h2, h3, h4⟩

end Sparkle.IP.PQC.Proof.TopDigestChain

#print axioms Sparkle.IP.PQC.Proof.TopDigestChain.own_until
#print axioms Sparkle.IP.PQC.Proof.TopDigestChain.top_digest_runOK
#print axioms Sparkle.IP.PQC.Proof.TopDigestChain.top_digest_chain
