/-
  IP.PQC.Proof.ForsHold — FORS's SIGNATURE MEMORY AND `okR` HELD OVER THE TOP'S COPY `CP_F` (notes/pqc/shared-sponge.md,
  section 15.13, item 3; the open part of 15.8's copy obligation, top side).

  `cpf_byte` (TopCopy) gives the byte written at a `CP_F` write cycle `u` as FORS's signature memory AT `u - 1`, gated by
  `okR` AT `u`. To make it a function of FORS's RESULT both must be the values at FORS's completion:
  * `top_fors_runOK_of`: the run contract `FRunOK` for ANY input record `i` of the top's FORS instance with the port
    facts (the proof of `top_fors_runOK`, whose record was existential); `top_fors_runOK_fI0`: for the explicit record
    `fI0` (`seq_fors`);
  * `fors_hold`: after the top in `F_W` sees FORS's `done` at `d`, while it has not reached `LD_L`, FORS is idle and its
    signature memory `Msig` and `okR` are those at `d` (idle hold `f_idle_run` with no command, `fors_copy_nocmd`);
  * `cpf_byte_held`: the `j`-th byte copied from FORS in the `CP_F` stretch that follows this completion (offset
    `4 j + 3` after the entry) is FORS's signature memory AT ITS COMPLETION `d` at address `j`, gated by `okR` AT `d`.
-/
import IP.PQC.Proof.TopCopy

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsHold

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.ForsSplit
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU fV fLoop fState fInAt f_run_eq f_out)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.TopDigestChain (own_until)
open Sparkle.IP.PQC.Proof.DigestModel (clientOK_extend)
open Sparkle.IP.PQC.Proof.TopForsChain (f_ports_state f_R fPort_circuit)

variable {dom : DomainConfig}

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- FORS IN THE TOP SATISFIES THE RUN CONTRACT FOR ANY INPUT RECORD of its instance with the port facts (the proof of
    `top_fors_runOK` with the record given; `top_fors_runOK` obtains it existentially). -/
theorem top_fors_runOK_of (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i : FIn dom) (hfors : (tInt x).fors = fU i) (hp : PortOK (tInt x) 2#3 i.rdy i.ov i.dn i.ob) :
    FRunOK (fInAt i) F := by
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hcl := (tArb_clients (tInt x) busy F).2.2.1
  have hpe := fun t => port_eq (tInt x) busy F 2#3 i.rdy i.ov i.dn i.ob hp t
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


section Hold
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq sq_fors)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0 seq_fors fors_copy_nocmd)
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopCopy (cpf_byte)
open Sparkle.IP.PQC.Proof.ForsResult (f_outs f_idle_run fNoCmd)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf)

/-- FORS's run contract for the top's explicit FORS record `fI0`. -/
theorem top_fors_runOK_fI0 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    FRunOK (fInAt (fI0 x)) F :=
  top_fors_runOK_of x busy F hS hO (fI0 x) (seq_fors x).1 (seq_fors x).2

/-- The top's view of FORS's `done` is the run's `doneR`. -/
theorem fors_done_eq (x : TIn dom) (t : Nat) : (tSeq x).fors.done.val t = fr_doneR (fState (fI0 x) t) := by
  rw [(sq_fors x (Signal.loop (nextOf (tI x) (tB x))) 0).1]
  have := congrArg (fun p => p.2.1) (f_outs (fI0 x) t).1
  exact this

/-- FORS HELD OVER THE COPY: after the top in `F_W` (11) sees FORS's `done` at `d`, while it has not reached `LD_L`
    (14), FORS is idle and keeps its signature memory and `okR` (no command, idle hold). -/
theorem fors_hold (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true)
    (k : Nat) (h14 : ∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5) :
    ∀ m, m ≤ k + 2 → fr_stR (fState (fI0 x) (d + m)) = 0#6 ∧
      (fState (fI0 x) (d + m)).Msig = (fState (fI0 x) d).Msig ∧
      fr_okR (fState (fI0 x) (d + m)) = fr_okR (fState (fI0 x) d) := by
  have ok := top_fors_runOK_fI0 x busy F hS hO
  have hq : ∀ t, fReq (R (fInAt (fI0 x)) t) = false → (fInAt (fI0 x) t).dn = false := fun t h => (ok.quiet t h).2
  have hd0 : fr_stR (R (fInAt (fI0 x)) d) = 0#6 := by
    apply (run_invF (fInAt (fI0 x)) hq d).dn
    rw [f_R, ← fors_done_eq]; exact hfd
  intro m hm
  have e := f_idle_run (fInAt (fI0 x)) hq d hd0 m (fun j hj => by
    obtain ⟨a, b, c⟩ := fors_copy_nocmd x d h11 hfd k h14 (d + j) (by omega) (by omega)
    exact ⟨a, b, c⟩)
  rw [f_R, f_R] at e
  rw [f_R] at hd0
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg fr_stR e; rw [← hd0]; exact this
  · have := congrArg FSt.Msig e; exact this
  · have := congrArg fr_okR e; exact this

/-- THE `j`-TH BYTE COPIED FROM FORS IS A FUNCTION OF FORS's RESULT: after the top in `F_W` sees FORS's `done` at `d`,
    in the `CP_F` stretch entered at `e + 1` (`d <= e`, no `LD_L` over `d + 1 .. e`), the write at offset `m = 4 j + 3`
    is FORS's signature memory AT ITS COMPLETION `d` at address `j`, gated by `okR` AT `d`. -/
theorem cpf_byte_held (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → st x j ≠ 14#5)
    (he : st x (e + 1) = 13#5) (hpre : st x e ≠ 13#5) (m : Nat)
    (hs : ∀ i, i ≤ m → st x (e + 1 + i) = 13#5) (h3 : m % 4 = 3) :
    (tCp x).wEn.val (e + 1 + m) = true ∧
    (tCp x).wData.val (e + 1 + m) = (if fr_okR (fState (fI0 x) d) then
      (fState (fI0 x) d).Msig ((BitVec.ofNat 12 (m / 4)).extractLsb' 0 12) else 0#8) := by
  obtain ⟨w, hw⟩ := cpf_byte x e he hpre m hs h3
  have H := fors_hold x busy F hS hO d h11 hfd (e - d + m) (fun j hj => by
    by_cases hj' : d + 1 + j ≤ e
    · exact hmid _ (by omega) hj'
    · rw [show d + 1 + j = e + 1 + (j - (e - d)) by omega, hs _ (by omega)]; decide)
  obtain ⟨-, -, o1⟩ := H (e + 1 + m - d) (by omega)
  obtain ⟨-, m0, -⟩ := H (e + m - d) (by omega)
  rw [show d + (e + 1 + m - d) = e + 1 + m by omega] at o1
  rw [show d + (e + m - d) = e + m by omega] at m0
  exact ⟨w, by rw [hw, o1, m0]⟩

end Hold

end Sparkle.IP.PQC.Proof.ForsHold

#print axioms Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_of
#print axioms Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0
#print axioms Sparkle.IP.PQC.Proof.ForsHold.fors_done_eq
#print axioms Sparkle.IP.PQC.Proof.ForsHold.fors_hold
#print axioms Sparkle.IP.PQC.Proof.ForsHold.cpf_byte_held
