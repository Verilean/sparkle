/-
  IP.PQC.Proof.DigestEnv — the DEDICATED configuration satisfies the run contract `RunOK` (notes/pqc/shared-sponge.md,
  section 15.6): a sponge `S` (`Svc.OK`, `SvcOrdered`) wired to the digest's request side — `start` is the rising edge
  of the digest's `req`, `ds`/`len` are the digest's latched `spDs`/`spLen`, the sponge's input stream is the digest's
  `inValid`/`inByte`/`inLast`, and the digest's port inputs are the sponge's outputs (`DedWired`).
  The request window: the digest launches at `L` (its adapter's `start`), `req` rises at `L + 1`, which is the sponge's
  `start` (idle then); the window is `L + 1 .. d` on both sides of the comparison (`RunOK.win`).
  Also: `req` = `opRunR` (`req_opRun`), `ds`/`len` are constant inside a window (`ds_const`), and a `ClientOK` window may
  be extended to the left over quiet cycles (`clientOK_extend`).
-/
import IP.PQC.Proof.DigestChain

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- The adapter's `req`. -/
abbrev dReq (s : DSt) : Bool := s.C.1

theorem d_C_step (s : DSt) (x : DInV) :
    (dPhi s x).C = clNext s.C (dLaunch s) 1#8 (vmux s.L.2.2.2.1 27#16 20#16) x.dn := rfl

/-- `req` is `opRunR` at every cycle. -/
theorem req_opRun (x : Nat → DInV) : ∀ t, dReq (R x t) = dOpRun (R x t)
  | 0 => rfl
  | t + 1 => by
    show dReq (dPhi (R x t) (x t)) = dOpRun (dPhi (R x t) (x t))
    rw [d_opRun_step, show dReq (dPhi (R x t) (x t)) = (dPhi (R x t) (x t)).C.1 from rfl, d_C_step, ← req_opRun x t]
    simp only [clNext]
    cases dLaunch (R x t) <;> cases (x t).dn <;> simp

/-- Without a launch, `ds`/`len` keep their values. -/
theorem ds_step (s : DSt) (x : DInV) (h : dLaunch s = false) : dsOf (dPhi s x) = dsOf s ∧ lenOf (dPhi s x) = lenOf s := by
  simp only [dsOf, lenOf, d_C_step, clNext, h]; exact ⟨rfl, rfl⟩

/-- Inside a request window, `ds`/`len` are the ones latched at the launch. -/
theorem ds_const (x : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok_quiet : ∀ t, dOpRun (R x t) = false → (x t).dn = false)
    (L d : Nat) (hla : dLaunch (R x L) = true) (hfirst : ∀ u, L + 1 ≤ u → u < d → (x u).dn = false) :
    ∀ k, L + 1 + k ≤ d → dsOf (R x (L + 1 + k)) = dsOf (R x (L + 1)) ∧ lenOf (R x (L + 1 + k)) = lenOf (R x (L + 1)) := by
  have inv := run_inv x ok_quiet
  have run := win_running x L d hla hfirst
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hla' : dLaunch (R x (L + 1 + k)) = false := ((inv _).2 (run k (by omega))).2.1
    rw [show L + 1 + (k + 1) = (L + 1 + k) + 1 by omega]
    obtain ⟨h1, h2⟩ := ds_step (R x (L + 1 + k)) (x (L + 1 + k)) hla'
    obtain ⟨i1, i2⟩ := ih (by omega)
    exact ⟨h1.trans i1, h2.trans i2⟩

/-- A `ClientOK` window extends to the left over cycles in which the port shows nothing. -/
theorem clientOK_extend (P : Port) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ds : BitVec 8) (len : BitVec 16) (w w' d : Nat) (hww : w ≤ w') (hok : ClientOK P F ds len w' d)
    (hq : ∀ u, w ≤ u → u < w' → P.ov u = false ∧ P.dn u = false ∧ (P.inV u && P.rdy u) = false) :
    ClientOK P F ds len w d := by
  have hins : P.ins w (d + 1 - w) = P.ins w' (d + 1 - w') := by
    unfold Port.ins
    rw [show d + 1 - w = (w' - w) + (d + 1 - w') by have := hok.le; omega, acc_append,
      acc_nil _ _ _ _ (fun k hk => (hq (w + k) (by omega) (by omega)).2.2), show w + (w' - w) = w' by omega]
    rfl
  have houts : P.outs w (d + 1 - w) = P.outs w' (d + 1 - w') := by
    unfold Port.outs
    rw [show d + 1 - w = (w' - w) + (d + 1 - w') by have := hok.le; omega, acc_append,
      acc_nil _ _ _ _ (fun k hk => (hq (w + k) (by omega) (by omega)).1), show w + (w' - w) = w' by omega]
    rfl
  refine { le := by have := hok.le; omega, done := hok.done, first := fun t a b => ?_, func := ?_, ordered := ?_,
           doneByte := hok.doneByte, afterLast := ?_ }
  · by_cases ht : t < w'
    · exact (hq t a ht).2.1
    · exact hok.first t (by omega) b
  · intro hwf; rw [hins, houts]; rw [hins] at hwf; exact hok.func hwf
  · intro u h1 h2 hu
    have hu' : w' ≤ u := by
      by_cases h : u < w'
      · rw [(hq u h1 h).1] at hu; exact absurd hu (by simp)
      · omega
    obtain ⟨v, a, b, c⟩ := hok.ordered u hu' h2 hu
    exact ⟨v, by omega, b, c⟩
  · intro v u h1 h2 h3 hv
    have hv' : w' ≤ v := by
      by_cases h : v < w'
      · have := (hq v h1 h).2.2
        simp only [Port.accLast, Bool.and_eq_true] at hv
        simp [hv.1.1, hv.1.2] at this
      · omega
    exact hok.afterLast v u hv' h2 h3 hv

variable {dom : Sparkle.Core.Domain.DomainConfig}

/-- The rising edge of the digest's `req`. -/
def reqEdge (x : Nat → DInV) : Nat → Bool
  | 0 => dReq (R x 0)
  | t + 1 => dReq (R x (t + 1)) && !dReq (R x t)

/-- The DEDICATED configuration: sponge `S` wired to the digest run on inputs `x` (see the header). -/
structure DedWired (x : Nat → DInV) (S : Svc dom) : Prop where
  start : ∀ t, S.start.val t = reqEdge x t
  ds : ∀ t, S.ds.val t = dsOf (R x t)
  len : ∀ t, S.len.val t = lenOf (R x t)
  inV : ∀ t, S.inV.val t = (dPort x).inV t
  inB : ∀ t, S.inB.val t = (dPort x).inB t
  inL : ∀ t, S.inL.val t = (dPort x).inL t
  rdy : ∀ t, (x t).rdy = S.inReady.val t
  ov : ∀ t, (x t).ov = S.outValid.val t
  ob : ∀ t, (x t).ob = S.outByte.val t
  dn : ∀ t, (x t).dn = S.done.val t

/-- THE DEDICATED CONFIGURATION SATISFIES THE RUN CONTRACT. -/
theorem ded_runOK (x : Nat → DInV) (S : Svc dom) (hS : S.OK) (hO : SvcOrdered S) (hW : DedWired x S) :
    RunOK x S.F := by
  -- the sponge is busy only while the digest's request runs
  have hbusy : ∀ t, S.busy t = true → dOpRun (R x t) = true := by
    intro t
    induction t with
    | zero => intro h; rw [hS.busy0] at h; exact absurd h (by decide)
    | succ t ih =>
      intro h
      rw [hS.busyStep] at h
      show dOpRun (dPhi (R x t) (x t)) = true
      rw [d_opRun_step]
      by_cases hb : S.busy t = true
      · rw [if_pos hb] at h
        have hd : (x t).dn = false := by rw [hW.dn]; simpa using h
        simp [hd, ih hb]
      · rw [if_neg hb, hW.start] at h
        have hr : dReq (R x t) = true := by
          cases t with
          | zero => exact h
          | succ t => simp only [reqEdge, Bool.and_eq_true] at h; exact h.1
        have hd : (x t).dn = false := by
          rw [hW.dn]
          cases hx : S.done.val t
          · rfl
          · exact absurd (hS.doneBusy t hx) hb
        rw [req_opRun] at hr
        simp [hd, hr]
  have quiet : ∀ t, dOpRun (R x t) = false → (x t).ov = false ∧ (x t).dn = false := by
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
  have inv := run_inv x (fun t h => (quiet t h).2)
  refine ⟨quiet, fun L d hla hle hd hfirst => ?_⟩
  have hopL : dOpRun (R x L) = false := ((inv L).1 hla).2.1
  have hop1 : dOpRun (R x (L + 1)) = true := by
    show dOpRun (dPhi (R x L) (x L)) = true
    rw [d_opRun_step, hla]; rfl
  have hst : S.start.val (L + 1) = true := by
    rw [hW.start]; simp only [reqEdge, req_opRun, hop1, hopL]; rfl
  have hidle : S.busy (L + 1) = false := by
    rw [hS.busyStep]
    have hbL : S.busy L = false := by
      cases hx : S.busy L
      · rfl
      · rw [hbusy L hx] at hopL; exact absurd hopL (by decide)
    rw [if_neg (by simp [hbL]), hW.start]
    cases L with
    | zero => show dReq (R x 0) = false; rw [req_opRun]; exact hopL
    | succ L => simp [reqEdge, req_opRun, hopL]
  have hok := svc_clientOK S hS hO (L + 1) d hst hidle hle (by rw [← hW.dn]; exact hd)
    (fun t a b => by rw [← hW.dn]; exact hfirst t a b)
  have hP : (⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
      fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩ : Port) = dPort x := by
    unfold dPort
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

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.req_opRun
#print axioms Sparkle.IP.PQC.Proof.DigestModel.ds_const
#print axioms Sparkle.IP.PQC.Proof.DigestModel.clientOK_extend
#print axioms Sparkle.IP.PQC.Proof.DigestModel.ded_runOK
