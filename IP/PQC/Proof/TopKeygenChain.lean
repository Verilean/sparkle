/-
  IP.PQC.Proof.TopKeygenChain — KEYGEN INSIDE THE GENERATED TOP against the DEDICATED configuration, hash request after
  hash request (notes/pqc/shared-sponge.md, section 15.9), the analogue of IP/PQC/Proof/TopForsChain.lean.

  `k_ports_state`, `k_R`, `kPort_circuit`: the generated keygen unit's sponge-port outputs are those of the model run
  (kernel `rfl` and `k_run_eq`).
  `top_keygen_runOK`: the keygen instance of `signerTopHWSharedAllKept3Tm` (client 0) satisfies the run contract `KRunOK`
  when the top's shared sponge satisfies `Svc.OK` and `SvcOrdered`. Its request windows start at the cycle after its
  hash launch; the arbiter's launch -> grant wait lies inside the window (keygen is not the owner there, so its port
  shows nothing, `own_until`), and every grant starts with an empty buffer (`ArbInv.clean_at_grant`).
  `top_keygen_chain`: with any dedicated configuration (`KDedWired`, sponge with `Svc.OK`, `SvcOrdered`, same `F`) and the
  same command sequence presented to the idle keygen, after the `n`-th `done` of each the two keygen states are `KSim`,
  and they made the same requests, had the same pairs accepted and received the same bytes up to there.
  Scope: `kndone` counts the port's `done`s (`sp.dn`), so the theorem compares completions of the same rank that both
  sides have reached; the command sequences need only be prefix-compatible, so one side's tail may be missing (nothing
  is said about requests one side has not completed). No liveness is claimed. Keygen's own outputs after its last
  request: IP/PQC/Proof/KeygenResult.lean.
-/
import IP.PQC.Proof.KeygenEnv
import IP.PQC.Proof.KeygenLink
import IP.PQC.Proof.TopDigestChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopKeygenChain

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kV kLoop kState kInAt k_run_eq k_out)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.TopDigestChain (own_until)
open Sparkle.IP.PQC.Proof.DigestModel (clientOK_extend)

variable {dom : DomainConfig}

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The generated keygen unit's sponge-port outputs at cycle `t` are read from its state (kernel `rfl`). -/
theorem k_ports_state (i : KIn dom) (t : Nat) :
    (kU i).spReq.val t = kReq (kState i t) ∧ (kU i).spDs.val t = kDs (kState i t) ∧
    (kU i).spLen.val t = kLen (kState i t) ∧ (kU i).spInValid.val t = kl_inValidS (kState i t) ∧
    (kU i).spInByte.val t = kl_theByte (kState i t) ∧ (kU i).spInLast.val t = kl_inLastS (kState i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- The generated keygen unit's state IS the run of `kP` on its inputs. -/
theorem k_R (i : KIn dom) (t : Nat) : R (kInAt i) t = kState i t := (k_run_split _ _ t).symm.trans (k_run_eq i t)

theorem kPort_circuit (i : KIn dom) :
    kPort (kInAt i) = ⟨fun t => (kU i).spInValid.val t, fun t => (kU i).spInByte.val t,
      fun t => (kU i).spInLast.val t, fun t => i.rdy.val t, fun t => i.ov.val t, fun t => i.ob.val t,
      fun t => i.dn.val t⟩ := by
  unfold kPort
  congr 1 <;> funext t
  · rw [(k_ports_state i t).2.2.2.1, k_R]
  · rw [(k_ports_state i t).2.2.2.2.1, k_R]
  · rw [(k_ports_state i t).2.2.2.2.2, k_R]

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- KEYGEN IN THE TOP SATISFIES THE RUN CONTRACT (see the header), for ANY input record `i` of the keygen instance
    whose port arguments are the arbiter's view of client 0 (`PortOK`). -/
theorem top_keygen_runOK_of (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i : KIn dom) (hkg : (tInt x).kg = kU i) (hp : PortOK (tInt x) 0#3 i.rdy i.ov i.dn i.ob) :
    KRunOK (kInAt i) F := by
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hcl := (tArb_clients (tInt x) busy F).1
  have hpe := fun t => port_eq (tInt x) busy F 0#3 i.rdy i.ov i.dn i.ob hp t
  have hinR : ∀ t, (kInAt i t).rdy = A.rdy 0#3 t := fun t => (hpe t).1
  have hinV : ∀ t, (kInAt i t).ov = A.ov 0#3 t := fun t => (hpe t).2.1
  have hinB : ∀ t, (kInAt i t).ob = A.S.outByte.val t := fun t => (hpe t).2.2.1
  have hinD : ∀ t, (kInAt i t).dn = A.dn 0#3 t := fun t => (hpe t).2.2.2
  -- the client's request is keygen's adapter register `req`
  have F1 : ∀ t, (A.req 0#3).val t = kReq (R (kInAt i) t) := by
    intro t
    show (A.req 0#3).val t = _
    rw [hcl.1, hkg, (k_ports_state i t).1, ← k_R]
  have hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true :=
    sel_req A hA 7 (by decide) (by decide) (fun t j hj => top_none x busy F t j hj) (fun t => top_sel' x busy F t)
  have hreq : ∀ t, (A.req 0#3).val t = true → (A.req 0#3).val (t + 1) = true ∨ A.dn 0#3 t = true := by
    intro t h
    rw [F1] at h ⊢
    show kReq (kP (R (kInAt i) t) (kInAt i t)) = true ∨ _
    rw [req_step, h]
    by_cases hd : (kInAt i t).dn = true
    · right; rw [← hinD]; exact hd
    · left; simp at hd; simp [hd]
  have hown : ∀ t, A.own_ 0#3 t = true → kReq (R (kInAt i) t) = true := fun t h =>
    (F1 t) ▸ req_of_own A hA 0#3 hreq hsr t h
  have silent : ∀ t, A.own_ 0#3 t = false →
      (kInAt i t).rdy = false ∧ (kInAt i t).ov = false ∧ (kInAt i t).dn = false := by
    intro t h
    obtain ⟨h1, h2, h3⟩ := waiting_silent (A := A) 0#3 t h
    exact ⟨(hinR t).trans h1, (hinV t).trans h2, (hinD t).trans h3⟩
  have quiet : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).ov = false ∧ (kInAt i t).dn = false := by
    intro t h
    have ho : A.own_ 0#3 t = false := by
      cases hx : A.own_ 0#3 t
      · rfl
      · rw [hown t hx] at h; exact absurd h (by decide)
    exact ⟨(silent t ho).2.1, (silent t ho).2.2⟩
  have hq : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (quiet t h).2
  have inv := run_invK (kInAt i) hq
  refine ⟨quiet, fun L dd hla hle hd hfirst => ?_⟩
  have hla' := hla
  simp only [kLaunchH, Bool.and_eq_true] at hla'
  have hreqL : kReq (R (kInAt i) L) = false := by rw [(inv L).req, ((inv L).la hla'.1).2]; rfl
  -- the done at `dd` is the sponge's, to the owner client 2, granted at some g
  have hdn : A.dn 0#3 dd = true := (hinD dd) ▸ hd
  have hown_d : A.own_ 0#3 dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.1
  have hSd : A.S.done.val dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.2
  have hact_d : A.act.val dd = true := by simp only [own_, Bool.and_eq_true] at hown_d; exact hown_d.1
  obtain ⟨g, hgd, hcg, hown_g, hnd⟩ := grant_origin A hA dd hact_d
  have hsel : A.sel.val g = 0#3 := by
    simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at hown_d; rw [← hown_g]; exact hown_d.2
  have hreqg : kReq (R (kInAt i) g) = true := by rw [← F1, ← hsel]; exact hsr g hcg
  have hact_g : A.act.val g = false := ((hA.cgDef g).1 hcg).1
  -- the grant comes after the launch
  have hgL : L + 1 ≤ g := by
    by_cases h : L + 1 ≤ g
    · exact h
    · exfalso
      have persist : ∀ n, g + n ≤ L → kReq (R (kInAt i) (g + n)) = true := by
        intro n
        induction n with
        | zero => intro _; exact hreqg
        | succ n ih =>
          intro hn
          have hdn_u : (kInAt i (g + n)).dn = false := by
            rw [hinD (g + n)]
            by_cases hn0 : n = 0
            · subst hn0; simp [dn, own_, hact_g]
            · simp [dn, hnd (g + n) (by omega) (by omega)]
          rw [show g + (n + 1) = (g + n) + 1 by omega]
          show kReq (kP (R (kInAt i) (g + n)) (kInAt i (g + n))) = true
          rw [req_step, hdn_u, ih (by omega)]; simp
      have := persist (L - g) (by omega)
      rw [show g + (L - g) = L by omega, hreqL] at this
      exact absurd this (by decide)
  -- the client contract over g+1 .. dd, then over L+1 .. dd
  have hok := arb_clientOK A hA hS hO g dd hcg (clean_at_grant A hA hS g hcg) (by omega) hSd hnd
  have hP : cPort A (A.sel.val g) = kPort (kInAt i) := by
    rw [kPort_circuit, hsel]
    unfold cPort
    congr 1 <;> funext t
    · rw [hcl.2.2.2.1, hkg]
    · rw [hcl.2.2.2.2.1, hkg]
    · rw [hcl.2.2.2.2.2, hkg]
    · exact (hinR t).symm
    · exact (hinV t).symm
    · exact (hinB t).symm
    · exact (hinD t).symm
  have hdL : (kInAt i L).dn = false := (quiet L hreqL).2
  have hdsc := k_ds_const (kInAt i) hq L dd hla hfirst hdL (g - (L + 1)) (by omega)
  rw [show L + 1 + (g - (L + 1)) = g by omega] at hdsc
  have hds : (A.cDs (A.sel.val g)).val g = kDs (R (kInAt i) (L + 1)) := by
    rw [hsel, hcl.2.1, hkg, (k_ports_state i g).2.1, ← k_R]; exact hdsc.1
  have hlen : (A.cLen (A.sel.val g)).val g = kLen (R (kInAt i) (L + 1)) := by
    rw [hsel, hcl.2.2.1, hkg, (k_ports_state i g).2.2.1, ← k_R]; exact hdsc.2
  rw [hP, hds, hlen] at hok
  refine clientOK_extend (kPort (kInAt i)) F _ _ (L + 1) (g + 1) dd (by omega) hok (fun u h1 h2 => ?_)
  have hou : A.own_ 0#3 u = false := by
    cases hx : A.own_ 0#3 u
    · rfl
    · exfalso
      have hog : A.own_ 0#3 (u + (g - u)) = false := by
        rw [show u + (g - u) = g by omega]; simp [own_, hact_g]
      obtain ⟨v, a1, a2, a3⟩ := own_until A hA 0#3 u hx (g - u) hog
      have := hfirst v (by omega) (by omega)
      rw [hinD v, a3] at this
      exact absurd this (by decide)
  obtain ⟨s1, s2, s3⟩ := silent u hou
  refine ⟨s2, s3, ?_⟩
  show (_ && (kInAt i u).rdy) = false
  rw [s1]; simp

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- KEYGEN IN THE TOP SATISFIES THE RUN CONTRACT, for the keygen instance's input record read from `top_units`. -/
theorem top_keygen_runOK (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : KIn dom, (tInt x).kg = kU i ∧ KRunOK (kInAt i) F := by
  obtain ⟨-, ⟨a, b, c, d, e, f, g, r, o, dnS, by_, hkg, hp⟩, -⟩ := top_units x
  let i : KIn dom := ⟨a, b, c, d, e, f, g, r, o, by_, dnS⟩
  exact ⟨i, hkg, top_keygen_runOK_of x busy F hS hO i hkg hp⟩

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- KEYGEN IN THE TOP vs THE DEDICATED CONFIGURATION, HASH REQUEST AFTER HASH REQUEST (see the header). -/
theorem top_keygen_chain (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : KIn dom, (tInt x).kg = kU i ∧
    ∀ (x1 : Nat → KInV) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired x1 S' → S'.F = F →
      (∀ T1 T2, kcmds x1 T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds x1 T1) →
      ∀ d1 d2, (x1 d1).dn = true → (kInAt i d2).dn = true → kndone x1 d1 = kndone (kInAt i) d2 →
        KSim (R x1 (d1 + 1)) (kState i (d2 + 1)) ∧ kreqs x1 (d1 + 1) = kreqs (kInAt i) (d2 + 1) ∧
        (kPort x1).ins 0 (d1 + 1) = (kPort (kInAt i)).ins 0 (d2 + 1) ∧
        (kPort x1).outs 0 (d1 + 1) = (kPort (kInAt i)).outs 0 (d2 + 1) := by
  obtain ⟨i, hkg, hok2⟩ := top_keygen_runOK x busy F hS hO
  refine ⟨i, hkg, fun x1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn => ?_⟩
  have hok1 : KRunOK x1 F := hF ▸ k_ded_runOK x1 S' hS' hO' hW
  obtain ⟨h1, -, h2, h3, h4⟩ := k_chain x1 (kInAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  exact ⟨k_R i (d2 + 1) ▸ h1, h2, h3, h4⟩

end Sparkle.IP.PQC.Proof.TopKeygenChain

#print axioms Sparkle.IP.PQC.Proof.TopKeygenChain.k_ports_state
#print axioms Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK_of
#print axioms Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK
#print axioms Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_chain
