/-
  IP.PQC.Proof.ForsEnv — the DEDICATED configuration of FORS satisfies the run contract `FRunOK`
  (notes/pqc/shared-sponge.md, section 15.8), as IP/PQC/Proof/DigestEnv.lean for the digest: a sponge `S` (`Svc.OK`,
  `SvcOrdered`) wired to FORS's request side — `start` is the rising edge of FORS's `req` (the adapter's register),
  `ds` / `len` are FORS's latched `spDs` / `spLen`, the sponge's input stream is FORS's `inValid` / `inByte` /
  `inLast`, and FORS's port inputs are the sponge's outputs (`FDedWired`). The request window: FORS launches a hash
  operation at `L` (`launchR && isHash`, the adapter's `start`), `req` rises at `L + 1`, which is the sponge's `start`.
  Also: `ds` / `len` are constant inside a window (`f_ds_const`).
-/
import IP.PQC.Proof.ForsChain
import IP.PQC.Proof.DigestEnv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil Svc)
open Sparkle.IP.PQC.Proof.ClientContract

/-- Inside a hash request window, `ds` / `len` are the ones latched at the launch. -/
theorem f_ds_const (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false)
    (L d : Nat) (hla : fLaunchH (R x L) = true) (hfirst : ∀ u, L + 1 ≤ u → u < d → (x u).dn = false)
    (hdL : (x L).dn = false) :
    ∀ k, L + 1 + k ≤ d → fDs (R x (L + 1 + k)) = fDs (R x (L + 1)) ∧ fLen (R x (L + 1 + k)) = fLen (R x (L + 1)) := by
  have hw := win_wait x hq L d hla hfirst hdL
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hla' : (fr_launchR (R x (L + 1 + k)) && fl_isHash (R x (L + 1 + k))) = false := by
      rw [(hw k (by omega)).2.2.1]; rfl
    rw [show L + 1 + (k + 1) = (L + 1 + k) + 1 by omega]
    obtain ⟨h1, h2⟩ := ds_step (R x (L + 1 + k)) (x (L + 1 + k)) hla'
    obtain ⟨i1, i2⟩ := ih (by omega)
    exact ⟨h1.trans i1, h2.trans i2⟩

variable {dom : Sparkle.Core.Domain.DomainConfig}

/-- The rising edge of FORS's `req`. -/
def freqEdge (x : Nat → FInV) : Nat → Bool
  | 0 => fReq (R x 0)
  | t + 1 => fReq (R x (t + 1)) && !fReq (R x t)

/-- The DEDICATED configuration: sponge `S` wired to the FORS run on inputs `x` (see the header). -/
structure FDedWired (x : Nat → FInV) (S : Svc dom) : Prop where
  start : ∀ t, S.start.val t = freqEdge x t
  ds : ∀ t, S.ds.val t = fDs (R x t)
  len : ∀ t, S.len.val t = fLen (R x t)
  inV : ∀ t, S.inV.val t = (fPort x).inV t
  inB : ∀ t, S.inB.val t = (fPort x).inB t
  inL : ∀ t, S.inL.val t = (fPort x).inL t
  rdy : ∀ t, (x t).rdy = S.inReady.val t
  ov : ∀ t, (x t).ov = S.outValid.val t
  ob : ∀ t, (x t).ob = S.outByte.val t
  dn : ∀ t, (x t).dn = S.done.val t

/-- THE DEDICATED CONFIGURATION SATISFIES THE RUN CONTRACT. -/
theorem f_ded_runOK (x : Nat → FInV) (S : Svc dom) (hS : S.OK) (hO : SvcOrdered S) (hW : FDedWired x S) :
    FRunOK x S.F := by
  -- the sponge is busy only while FORS's request runs
  have hbusy : ∀ t, S.busy t = true → fReq (R x t) = true := by
    intro t
    induction t with
    | zero => intro h; rw [hS.busy0] at h; exact absurd h (by decide)
    | succ t ih =>
      intro h
      rw [hS.busyStep] at h
      show fReq (fP (R x t) (x t)) = true
      rw [req_step]
      by_cases hb : S.busy t = true
      · rw [if_pos hb] at h
        have hd : (x t).dn = false := by rw [hW.dn]; simpa using h
        simp [hd, ih hb]
      · rw [if_neg hb, hW.start] at h
        have hr : fReq (R x t) = true := by
          cases t with
          | zero => exact h
          | succ t => simp only [freqEdge, Bool.and_eq_true] at h; exact h.1
        have hd : (x t).dn = false := by
          rw [hW.dn]
          cases hx : S.done.val t
          · rfl
          · exact absurd (hS.doneBusy t hx) hb
        simp [hd, hr]
  have quiet : ∀ t, fReq (R x t) = false → (x t).ov = false ∧ (x t).dn = false := by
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
  have inv := run_invF x (fun t h => (quiet t h).2)
  refine ⟨quiet, fun L d hla hle hd hfirst => ?_⟩
  have hla' := hla
  simp only [fLaunchH, Bool.and_eq_true] at hla'
  have hreqL : fReq (R x L) = false := by rw [(inv L).req, ((inv L).la hla'.1).2]; rfl
  have hreq1 : fReq (R x (L + 1)) = true := by
    show fReq (fP (R x L) (x L)) = true
    rw [req_step, hla'.1, hla'.2]; rfl
  have hst : S.start.val (L + 1) = true := by
    rw [hW.start]; simp only [freqEdge, hreq1, hreqL]; rfl
  have hidle : S.busy (L + 1) = false := by
    rw [hS.busyStep]
    have hbL : S.busy L = false := by
      cases hx : S.busy L
      · rfl
      · rw [hbusy L hx] at hreqL; exact absurd hreqL (by decide)
    rw [if_neg (by simp [hbL]), hW.start]
    cases L with
    | zero => show fReq (R x 0) = false; exact hreqL
    | succ L => simp [freqEdge, hreqL]
  have hok := svc_clientOK S hS hO (L + 1) d hst hidle hle (by rw [← hW.dn]; exact hd)
    (fun t a b => by rw [← hW.dn]; exact hfirst t a b)
  have hP : (⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
      fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩ : Port) = fPort x := by
    unfold fPort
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

end Sparkle.IP.PQC.Proof.ForsSplit

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_ds_const
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_ded_runOK
