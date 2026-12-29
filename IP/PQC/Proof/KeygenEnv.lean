/-
  IP.PQC.Proof.KeygenEnv — the DEDICATED configuration of keygen satisfies the run contract `KRunOK`
  (notes/pqc/shared-sponge.md, section 15.9), as IP/PQC/Proof/ForsEnv.lean for FORS: a sponge `S` (`Svc.OK`,
  `SvcOrdered`) wired to keygen's request side — `start` is the rising edge of keygen's `req` (the adapter's register),
  `ds` / `len` are keygen's latched `spDs` / `spLen`, the sponge's input stream is keygen's `inValid` / `inByte` /
  `inLast`, and keygen's port inputs are the sponge's outputs (`KDedWired`). The request window: keygen launches a hash
  operation at `L` (`launchR && isHash`, the adapter's `start`), `req` rises at `L + 1`, which is the sponge's `start`.
  Also: `ds` / `len` are constant inside a window (`k_ds_const`).
-/
import IP.PQC.Proof.KeygenChain
import IP.PQC.Proof.DigestEnv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil Svc)
open Sparkle.IP.PQC.Proof.ClientContract

/-- Inside a hash request window, `ds` / `len` are the ones latched at the launch. -/
theorem k_ds_const (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false)
    (L d : Nat) (hla : kLaunchH (R x L) = true) (hfirst : ∀ u, L + 1 ≤ u → u < d → (x u).dn = false)
    (hdL : (x L).dn = false) :
    ∀ k, L + 1 + k ≤ d → kDs (R x (L + 1 + k)) = kDs (R x (L + 1)) ∧ kLen (R x (L + 1 + k)) = kLen (R x (L + 1)) := by
  have hw := win_wait x hq L d hla hfirst hdL
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hla' : (kr_launchR (R x (L + 1 + k)) && kl_isHash (R x (L + 1 + k))) = false := by
      rw [(hw k (by omega)).2.2.1]; rfl
    rw [show L + 1 + (k + 1) = (L + 1 + k) + 1 by omega]
    obtain ⟨h1, h2⟩ := ds_step (R x (L + 1 + k)) (x (L + 1 + k)) hla'
    obtain ⟨i1, i2⟩ := ih (by omega)
    exact ⟨h1.trans i1, h2.trans i2⟩

variable {dom : Sparkle.Core.Domain.DomainConfig}

/-- The rising edge of keygen's `req`. -/
def kreqEdge (x : Nat → KInV) : Nat → Bool
  | 0 => kReq (R x 0)
  | t + 1 => kReq (R x (t + 1)) && !kReq (R x t)

/-- The DEDICATED configuration: sponge `S` wired to the keygen run on inputs `x` (see the header). -/
structure KDedWired (x : Nat → KInV) (S : Svc dom) : Prop where
  start : ∀ t, S.start.val t = kreqEdge x t
  ds : ∀ t, S.ds.val t = kDs (R x t)
  len : ∀ t, S.len.val t = kLen (R x t)
  inV : ∀ t, S.inV.val t = (kPort x).inV t
  inB : ∀ t, S.inB.val t = (kPort x).inB t
  inL : ∀ t, S.inL.val t = (kPort x).inL t
  rdy : ∀ t, (x t).rdy = S.inReady.val t
  ov : ∀ t, (x t).ov = S.outValid.val t
  ob : ∀ t, (x t).ob = S.outByte.val t
  dn : ∀ t, (x t).dn = S.done.val t

/-- THE DEDICATED CONFIGURATION SATISFIES THE RUN CONTRACT. -/
theorem k_ded_runOK (x : Nat → KInV) (S : Svc dom) (hS : S.OK) (hO : SvcOrdered S) (hW : KDedWired x S) :
    KRunOK x S.F := by
  -- the sponge is busy only while keygen's request runs
  have hbusy : ∀ t, S.busy t = true → kReq (R x t) = true := by
    intro t
    induction t with
    | zero => intro h; rw [hS.busy0] at h; exact absurd h (by decide)
    | succ t ih =>
      intro h
      rw [hS.busyStep] at h
      show kReq (kP (R x t) (x t)) = true
      rw [req_step]
      by_cases hb : S.busy t = true
      · rw [if_pos hb] at h
        have hd : (x t).dn = false := by rw [hW.dn]; simpa using h
        simp [hd, ih hb]
      · rw [if_neg hb, hW.start] at h
        have hr : kReq (R x t) = true := by
          cases t with
          | zero => exact h
          | succ t => simp only [kreqEdge, Bool.and_eq_true] at h; exact h.1
        have hd : (x t).dn = false := by
          rw [hW.dn]
          cases hx : S.done.val t
          · rfl
          · exact absurd (hS.doneBusy t hx) hb
        simp [hd, hr]
  have quiet : ∀ t, kReq (R x t) = false → (x t).ov = false ∧ (x t).dn = false := by
    intro t h
    have hb : S.busy t = false := by
      cases hx : S.busy t
      · rfl
      · rw [hbusy t hx] at h; exact absurd h (by decide)
    refine ⟨?_, ?_⟩
    · rw [hW.ov]; cases hx : S.outValid.val t
      · rfl
      · rw [hS.validBusy t hx] at hb; exact absurd hb (by decide)
    · rw [hW.dn]; cases hx : S.done.val t
      · rfl
      · rw [hS.doneBusy t hx] at hb; exact absurd hb (by decide)
  have inv := run_invK x (fun t h => (quiet t h).2)
  refine ⟨quiet, fun L d hla hle hd hfirst => ?_⟩
  have hla' := hla
  simp only [kLaunchH, Bool.and_eq_true] at hla'
  have hreqL : kReq (R x L) = false := by rw [(inv L).req, ((inv L).la hla'.1).2]; rfl
  have hreq1 : kReq (R x (L + 1)) = true := by
    show kReq (kP (R x L) (x L)) = true
    rw [req_step, hla'.1, hla'.2]; rfl
  have hst : S.start.val (L + 1) = true := by
    rw [hW.start]; simp only [kreqEdge, hreq1, hreqL]; rfl
  have hidle : S.busy (L + 1) = false := by
    rw [hS.busyStep]
    have hbL : S.busy L = false := by
      cases hx : S.busy L
      · rfl
      · rw [hbusy L hx] at hreqL; exact absurd hreqL (by decide)
    rw [if_neg (by simp [hbL]), hW.start]
    cases L with
    | zero => show kReq (R x 0) = false; exact hreqL
    | succ L => simp [kreqEdge, hreqL]
  have hok := svc_clientOK S hS hO (L + 1) d hst hidle hle (by rw [← hW.dn]; exact hd)
    (fun t a b => by rw [← hW.dn]; exact hfirst t a b)
  have hP : (⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
      fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩ : Port) = kPort x := by
    unfold kPort
    congr 1 <;> funext t
    · exact hW.inV t
    · exact hW.inB t
    · exact hW.inL t
    · exact (hW.rdy t).symm
    · exact (hW.ov t).symm
    · exact (hW.ob t).symm
    · exact (hW.dn t).symm
  rw [hP, hW.ds, hW.len] at hok
  exact hok

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_ds_const
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_ded_runOK
