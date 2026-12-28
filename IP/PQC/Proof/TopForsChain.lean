/-
  IP.PQC.Proof.TopForsChain — FORS INSIDE THE GENERATED TOP against the DEDICATED configuration, hash request after
  hash request (notes/pqc/shared-sponge.md, section 15.8), the analogue of IP/PQC/Proof/TopDigestChain.lean.

  `f_ports_state`, `f_R`, `fPort_circuit`: the generated FORS unit's sponge-port outputs are those of the model run
  (kernel `rfl` and `f_run_eq`).
  `top_fors_runOK`: the FORS instance of `signerTopHWSharedAllKept3Tm` (client 2) satisfies the run contract `FRunOK`
  when the top's shared sponge satisfies `Svc.OK` and `SvcOrdered`. Its request windows start at the cycle after its
  hash launch; the arbiter's launch -> grant wait lies inside the window (FORS is not the owner there, so its port
  shows nothing, `own_until`), and every grant starts with an empty buffer (`ArbInv.clean_at_grant`).
  `top_fors_chain`: with any dedicated configuration (`FDedWired`, sponge with `Svc.OK`, `SvcOrdered`, same `F`) and the
  same command sequence presented to the idle FORS, after the `n`-th `done` of each the two FORS states are `FSim`,
  and they made the same requests, had the same pairs accepted and received the same bytes up to there.
  Scope: `fndone` counts the port's `done`s (`sp.dn`), so the theorem compares completions of the same rank that both
  sides have reached; the command sequences need only be prefix-compatible, so one side's tail may be missing (nothing
  is said about requests one side has not completed). No liveness is claimed. FORS's own outputs after its last
  request: IP/PQC/Proof/ForsResult.lean.
-/
import IP.PQC.Proof.ForsEnv
import IP.PQC.Proof.ForsLink
import IP.PQC.Proof.TopDigestChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopForsChain

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.ForsSplit
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU fV fLoop fState fInAt f_run_eq f_out)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.TopDigestChain (own_until)
open Sparkle.IP.PQC.Proof.DigestModel (clientOK_extend)

variable {dom : DomainConfig}

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The generated FORS unit's sponge-port outputs at cycle `t` are read from its state (kernel `rfl`). -/
theorem f_ports_state (i : FIn dom) (t : Nat) :
    (fU i).spReq.val t = fReq (fState i t) ∧ (fU i).spDs.val t = fDs (fState i t) ∧
    (fU i).spLen.val t = fLen (fState i t) ∧ (fU i).spInValid.val t = fl_inValidS (fState i t) ∧
    (fU i).spInByte.val t = fl_theByte (fState i t) ∧ (fU i).spInLast.val t = fl_inLastS (fState i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- The generated FORS unit's state IS the run of `fP` on its inputs. -/
theorem f_R (i : FIn dom) (t : Nat) : R (fInAt i) t = fState i t := (f_run_split _ _ t).symm.trans (f_run_eq i t)

theorem fPort_circuit (i : FIn dom) :
    fPort (fInAt i) = ⟨fun t => (fU i).spInValid.val t, fun t => (fU i).spInByte.val t,
      fun t => (fU i).spInLast.val t, fun t => i.rdy.val t, fun t => i.ov.val t, fun t => i.ob.val t,
      fun t => i.dn.val t⟩ := by
  unfold fPort
  congr 1 <;> funext t
  · rw [(f_ports_state i t).2.2.2.1, f_R]
  · rw [(f_ports_state i t).2.2.2.2.1, f_R]
  · rw [(f_ports_state i t).2.2.2.2.2, f_R]

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- FORS IN THE TOP SATISFIES THE RUN CONTRACT (see the header). -/
theorem top_fors_runOK (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : FIn dom, (tInt x).fors = fU i ∧ FRunOK (fInAt i) F := by
  obtain ⟨-, -, -, ⟨a, b, c, d, e, f, g, h, i', r, o, dnS, by_, hfors, hp⟩, -⟩ := top_units x
  let i : FIn dom := ⟨a, b, c, d, e, f, g, h, i', r, o, by_, dnS⟩
  refine ⟨i, hfors, ?_⟩
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hcl := (tArb_clients (tInt x) busy F).2.2.1
  have hpe := fun t => port_eq (tInt x) busy F 2#3 r o dnS by_ hp t
  have hinR : ∀ t, (fInAt i t).rdy = A.rdy 2#3 t := fun t => (hpe t).1
  have hinV : ∀ t, (fInAt i t).ov = A.ov 2#3 t := fun t => (hpe t).2.1
  have hinB : ∀ t, (fInAt i t).ob = A.S.outByte.val t := fun t => (hpe t).2.2.1
  have hinD : ∀ t, (fInAt i t).dn = A.dn 2#3 t := fun t => (hpe t).2.2.2
  -- the client's request is FORS's adapter register `req`
  have F1 : ∀ t, (A.req 2#3).val t = fReq (R (fInAt i) t) := by
    intro t
    show (A.req 2#3).val t = _
    rw [hcl.1, hfors, (f_ports_state i t).1, ← f_R]
  have hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true :=
    sel_req A hA 7 (by decide) (by decide) (fun t j hj => top_none x busy F t j hj) (fun t => top_sel' x busy F t)
  have hreq : ∀ t, (A.req 2#3).val t = true → (A.req 2#3).val (t + 1) = true ∨ A.dn 2#3 t = true := by
    intro t h
    rw [F1] at h ⊢
    show fReq (fP (R (fInAt i) t) (fInAt i t)) = true ∨ _
    rw [req_step, h]
    by_cases hd : (fInAt i t).dn = true
    · right; rw [← hinD]; exact hd
    · left; simp at hd; simp [hd]
  have hown : ∀ t, A.own_ 2#3 t = true → fReq (R (fInAt i) t) = true := fun t h =>
    (F1 t) ▸ req_of_own A hA 2#3 hreq hsr t h
  have silent : ∀ t, A.own_ 2#3 t = false →
      (fInAt i t).rdy = false ∧ (fInAt i t).ov = false ∧ (fInAt i t).dn = false := by
    intro t h
    obtain ⟨h1, h2, h3⟩ := waiting_silent (A := A) 2#3 t h
    exact ⟨(hinR t).trans h1, (hinV t).trans h2, (hinD t).trans h3⟩
  have quiet : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).ov = false ∧ (fInAt i t).dn = false := by
    intro t h
    have ho : A.own_ 2#3 t = false := by
      cases hx : A.own_ 2#3 t
      · rfl
      · rw [hown t hx] at h; exact absurd h (by decide)
    exact ⟨(silent t ho).2.1, (silent t ho).2.2⟩
  have hq : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).dn = false := fun t h => (quiet t h).2
  have inv := run_invF (fInAt i) hq
  refine ⟨quiet, fun L dd hla hle hd hfirst => ?_⟩
  have hla' := hla
  simp only [fLaunchH, Bool.and_eq_true] at hla'
  have hreqL : fReq (R (fInAt i) L) = false := by rw [(inv L).req, ((inv L).la hla'.1).2]; rfl
  -- the done at `dd` is the sponge's, to the owner client 2, granted at some g
  have hdn : A.dn 2#3 dd = true := (hinD dd) ▸ hd
  have hown_d : A.own_ 2#3 dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.1
  have hSd : A.S.done.val dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.2
  have hact_d : A.act.val dd = true := by simp only [own_, Bool.and_eq_true] at hown_d; exact hown_d.1
  obtain ⟨g, hgd, hcg, hown_g, hnd⟩ := grant_origin A hA dd hact_d
  have hsel : A.sel.val g = 2#3 := by
    simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at hown_d; rw [← hown_g]; exact hown_d.2
  have hreqg : fReq (R (fInAt i) g) = true := by rw [← F1, ← hsel]; exact hsr g hcg
  have hact_g : A.act.val g = false := ((hA.cgDef g).1 hcg).1
  -- the grant comes after the launch
  have hgL : L + 1 ≤ g := by
    by_cases h : L + 1 ≤ g
    · exact h
    · exfalso
      have persist : ∀ n, g + n ≤ L → fReq (R (fInAt i) (g + n)) = true := by
        intro n
        induction n with
        | zero => intro _; exact hreqg
        | succ n ih =>
          intro hn
          have hdn_u : (fInAt i (g + n)).dn = false := by
            rw [hinD (g + n)]
            by_cases hn0 : n = 0
            · subst hn0; simp [dn, own_, hact_g]
            · simp [dn, hnd (g + n) (by omega) (by omega)]
          rw [show g + (n + 1) = (g + n) + 1 by omega]
          show fReq (fP (R (fInAt i) (g + n)) (fInAt i (g + n))) = true
          rw [req_step, hdn_u, ih (by omega)]; simp
      have := persist (L - g) (by omega)
      rw [show g + (L - g) = L by omega, hreqL] at this
      exact absurd this (by decide)
  -- the client contract over g+1 .. dd, then over L+1 .. dd
  have hok := arb_clientOK A hA hS hO g dd hcg (clean_at_grant A hA hS g hcg) (by omega) hSd hnd
  have hP : cPort A (A.sel.val g) = fPort (fInAt i) := by
    rw [fPort_circuit, hsel]
    unfold cPort
    congr 1 <;> funext t
    · rw [hcl.2.2.2.1, hfors]
    · rw [hcl.2.2.2.2.1, hfors]
    · rw [hcl.2.2.2.2.2, hfors]
    · exact (hinR t).symm
    · exact (hinV t).symm
    · exact (hinB t).symm
    · exact (hinD t).symm
  have hdL : (fInAt i L).dn = false := (quiet L hreqL).2
  have hdsc := f_ds_const (fInAt i) hq L dd hla hfirst hdL (g - (L + 1)) (by omega)
  rw [show L + 1 + (g - (L + 1)) = g by omega] at hdsc
  have hds : (A.cDs (A.sel.val g)).val g = fDs (R (fInAt i) (L + 1)) := by
    rw [hsel, hcl.2.1, hfors, (f_ports_state i g).2.1, ← f_R]; exact hdsc.1
  have hlen : (A.cLen (A.sel.val g)).val g = fLen (R (fInAt i) (L + 1)) := by
    rw [hsel, hcl.2.2.1, hfors, (f_ports_state i g).2.2.1, ← f_R]; exact hdsc.2
  rw [hP, hds, hlen] at hok
  refine clientOK_extend (fPort (fInAt i)) F _ _ (L + 1) (g + 1) dd (by omega) hok (fun u h1 h2 => ?_)
  have hou : A.own_ 2#3 u = false := by
    cases hx : A.own_ 2#3 u
    · rfl
    · exfalso
      have hog : A.own_ 2#3 (u + (g - u)) = false := by
        rw [show u + (g - u) = g by omega]; simp [own_, hact_g]
      obtain ⟨v, a1, a2, a3⟩ := own_until A hA 2#3 u hx (g - u) hog
      have := hfirst v (by omega) (by omega)
      rw [hinD v, a3] at this
      exact absurd this (by decide)
  obtain ⟨s1, s2, s3⟩ := silent u hou
  refine ⟨s2, s3, ?_⟩
  show (_ && (fInAt i u).rdy) = false
  rw [s1]; simp

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- FORS IN THE TOP vs THE DEDICATED CONFIGURATION, HASH REQUEST AFTER HASH REQUEST (see the header). -/
theorem top_fors_chain (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : FIn dom, (tInt x).fors = fU i ∧
    ∀ (x1 : Nat → FInV) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired x1 S' → S'.F = F →
      (∀ T1 T2, fcmds x1 T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds x1 T1) →
      ∀ d1 d2, (x1 d1).dn = true → (fInAt i d2).dn = true → fndone x1 d1 = fndone (fInAt i) d2 →
        FSim (R x1 (d1 + 1)) (fState i (d2 + 1)) ∧ freqs x1 (d1 + 1) = freqs (fInAt i) (d2 + 1) ∧
        (fPort x1).ins 0 (d1 + 1) = (fPort (fInAt i)).ins 0 (d2 + 1) ∧
        (fPort x1).outs 0 (d1 + 1) = (fPort (fInAt i)).outs 0 (d2 + 1) := by
  obtain ⟨i, hfors, hok2⟩ := top_fors_runOK x busy F hS hO
  refine ⟨i, hfors, fun x1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn => ?_⟩
  have hok1 : FRunOK x1 F := hF ▸ f_ded_runOK x1 S' hS' hO' hW
  obtain ⟨h1, -, h2, h3, h4⟩ := f_chain x1 (fInAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  exact ⟨f_R i (d2 + 1) ▸ h1, h2, h3, h4⟩

end Sparkle.IP.PQC.Proof.TopForsChain

#print axioms Sparkle.IP.PQC.Proof.TopForsChain.f_ports_state
#print axioms Sparkle.IP.PQC.Proof.TopForsChain.top_fors_runOK
#print axioms Sparkle.IP.PQC.Proof.TopForsChain.top_fors_chain
