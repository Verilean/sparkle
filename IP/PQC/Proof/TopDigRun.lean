/-
  IP.PQC.Proof.TopDigRun — the top's digest on its EXPLICIT input record `iD x` (TopDigView): the run contract
  (`top_dig_runOK`, the proof of `top_digest_runOK` with that record), and the digest outputs the sequencer reads
  (`top_df`: `(topW x).df` / `.dfl` are the `found` / `fail` registers of the digest's state; `top_dstart`: its
  `start` is `st == 7`) (notes/pqc/shared-sponge.md, section 15.20, item 1).
-/
import IP.PQC.Proof.TopDigView
import IP.PQC.Proof.TopDigestChain
import IP.PQC.Proof.DigRun
import IP.PQC.Proof.SeqGen

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopDigRun

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.DigestCompose (dPort_circuit)
open Sparkle.IP.PQC.Proof.TopDigestChain (own_until)
open Sparkle.IP.PQC.Proof.TopDigView (iD top_dig_unit top_dig_seq top_dig_start)
open Sparkle.IP.PQC.Proof.DigRun

variable {dom : DomainConfig}

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- The run contract for ANY input record of the top's digest instance with the arbiter's client-1 port wiring (the
    proof of `top_digest_runOK`, TopDigestChain, for a given record instead of an existential one). -/
theorem dig_runOK_of (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) (i : DIn dom)
    (hdig : (tInt x).dig = dU i) (hp : PortOK (tInt x) 1#3 i.rdy i.ov i.dn i.ob) :
    RunOK (inAt i) F := by
  let r := i.rdy
  let o := i.ov
  let dnS := i.dn
  let by_ := i.ob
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
/-- THE TOP'S DIGEST, ON ITS EXPLICIT INPUT RECORD `iD x`, SATISFIES THE RUN CONTRACT. -/
theorem top_dig_runOK (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    RunOK (inAt (iD x)) F :=
  dig_runOK_of x busy F hS hO (iD x) (top_dig_unit x).1 (top_dig_unit x).2

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SeqGen in
/-- The sequencer's `dig.found` / `dig.fail` (`(topW x).df` / `.dfl`) are the `found` / `fail` registers of the
    top's digest state. -/
theorem top_df (x : TIn dom) (t : Nat) :
    (topW x).df t = DigRun.dFo (R (inAt (iD x)) t) ∧ (topW x).dfl t = DigRun.dFa (R (inAt (iD x)) t) := by
  have h := found_fn (iD x) t
  rw [← d_run_eq] at h
  show (Sparkle.IP.PQC.Proof.TopSeqView.tSeq x).dig.found.val t = _ ∧
    (Sparkle.IP.PQC.Proof.TopSeqView.tSeq x).dig.fail.val t = _
  rw [top_dig_seq]; exact h

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SeqGen in
/-- The top's digest is started exactly in `D_S` (state 7). -/
theorem top_dstart (x : TIn dom) (t : Nat) : (inAt (iD x) t).start = ((topW x).st t == 7#5) :=
  top_dig_start x t

end Sparkle.IP.PQC.Proof.TopDigRun

#print axioms Sparkle.IP.PQC.Proof.TopDigRun.dig_runOK_of
#print axioms Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK
#print axioms Sparkle.IP.PQC.Proof.TopDigRun.top_df
#print axioms Sparkle.IP.PQC.Proof.TopDigRun.top_dstart
