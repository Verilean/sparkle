/-
  IP.PQC.Proof.ForsLoc — FORS's chain / result / idle theorems with the command prefix-compatibility LOCALIZED to
  finite bounds (notes/pqc/shared-sponge.md, section 15.12): the analogue of KeygenLoc.lean.

  `FCmdPre x1 x2 B1 B2`: `fcmds` prefix-compatible only for lengths up to `B1` / `B2` (`B1 > d1`, `B2 > d2` for the
  target `done`s; `B = d + 1` suffices). `f_chain_loc` is `f_chain` applied to the inputs truncated at the bounds
  (`ftr`, CmdTrunc.lean); `f_result_loc` / `f_idle_loc` are `f_result_core` / `f_idle_core` (ForsResult.lean, not
  edited) with `f_chain_loc`. The next FORS command (e.g. the next signature's, chosen after this result) is not
  compared.
-/
import IP.PQC.Proof.ForsResult
import IP.PQC.Proof.CmdTrunc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsLoc

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.ForsSplit
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU fState fInAt)
open Sparkle.IP.PQC.Proof.TopForsChain (f_R top_fors_runOK)
open Sparkle.IP.PQC.Proof.ForsResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiter (acc Svc)
open Sparkle.IP.PQC.Proof.CmdTrunc

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 1. Truncation -/

/-- The input `x` truncated at `B`: from `B` on, no command (`start`, `loadEn`) and no response (`ov`, `dn`). -/
def ftr (x : Nat → FInV) (B : Nat) (t : Nat) : FInV :=
  if t < B then x t else { x t with start := false, loadEn := false, loadIdxEn := false, ov := false, dn := false }

theorem ftr_lt (x : Nat → FInV) (B t : Nat) (h : t < B) : ftr x B t = x t := by simp [ftr, h]
theorem ftr_ge (x : Nat → FInV) (B t : Nat) (h : B ≤ t) :
    (ftr x B t).start = false ∧ (ftr x B t).loadEn = false ∧ (ftr x B t).loadIdxEn = false ∧ (ftr x B t).ov = false ∧
    (ftr x B t).dn = false := by
  simp [ftr, show ¬ t < B by omega]

theorem ftr_R (x : Nat → FInV) (B t : Nat) (h : t ≤ B) : R (ftr x B) t = R x t :=
  run_congr fP fS0 x (ftr x B) B (fun t ht => ftr_lt x B t ht) t h

/-- The truncated input satisfies the run contract. -/
theorem ftr_ok (x : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : FRunOK x F) (B : Nat) : FRunOK (ftr x B) F := by
  refine ⟨fun t h => ?_, fun L d hL hLd hd hf => ?_⟩
  · by_cases ht : t < B
    · rw [ftr_R x B t (by omega)] at h; rw [ftr_lt x B t ht]; exact ok.quiet t h
    · exact ⟨(ftr_ge x B t (by omega)).2.2.2.1, (ftr_ge x B t (by omega)).2.2.2.2⟩
  · have hdB : d < B := by
      apply Classical.byContradiction; intro c
      rw [(ftr_ge x B d (by omega)).2.2.2.2] at hd; exact absurd hd (by decide)
    rw [ftr_R x B L (by omega)] at hL
    rw [ftr_lt x B d hdB] at hd
    have hc := ok.win L d hL hLd hd (fun u a b => by rw [← ftr_lt x B u (by omega)]; exact hf u a b)
    rw [ftr_R x B (L + 1) (by omega)]
    refine clientOK_congr _ _ F _ _ _ _ (fun t a b => ?_) hc
    have e1 := ftr_R x B t (by omega)
    have e2 := ftr_lt x B t (by omega)
    simp [fPort, e1, e2]

theorem ftr_cmds (x : Nat → FInV) (B T : Nat) : fcmds (ftr x B) T = fcmds x (min T B) := by
  unfold fcmds
  apply acc_trunc
  · intro t ht
    simp [fIsCmd, ftr_R x B t (by omega), ftr_lt x B t ht]
  · intro t ht
    obtain ⟨a, b, c, -, -⟩ := ftr_ge x B t ht
    simp [fIsCmd, a, b, c]

theorem ftr_ndone (x : Nat → FInV) (B T : Nat) (h : T ≤ B) : fndone (ftr x B) T = fndone x T := by
  unfold fndone
  rw [acc_congr_on _ (fun t => (x t).dn) _ (fun _ => ()) 0 T (fun t a b => ⟨by rw [ftr_lt x B t (by omega)], rfl⟩)]

theorem ftr_reqs (x : Nat → FInV) (B T : Nat) (h : T ≤ B) : freqs (ftr x B) T = freqs x T := by
  unfold freqs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [ftr_R x B t (by omega), ftr_R x B (t + 1) (by omega)])

theorem ftr_ins (x : Nat → FInV) (B T : Nat) (h : T ≤ B) : (fPort (ftr x B)).ins 0 T = (fPort x).ins 0 T := by
  unfold Port.ins
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [fPort, ftr_R x B t (by omega), ftr_lt x B t (by omega)])

theorem ftr_outs (x : Nat → FInV) (B T : Nat) (h : T ≤ B) : (fPort (ftr x B)).outs 0 T = (fPort x).outs 0 T := by
  unfold Port.outs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by simp [fPort, ftr_lt x B t (by omega)])

/-! ## 2. The localized chain, result and idle theorems -/

/-- The idle-command sequences of the two runs are prefix-compatible UP TO the bounds `B1` / `B2`. -/
def FCmdPre (x1 x2 : Nat → FInV) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1

theorem fcmdpre_mono (x1 x2 : Nat → FInV) (B1 B2 B1' B2' : Nat) (h1 : B1' ≤ B1) (h2 : B2' ≤ B2)
    (h : FCmdPre x1 x2 B1 B2) : FCmdPre x1 x2 B1' B2' :=
  fun T1 T2 a b => h T1 T2 (by omega) (by omega)

/-- The all-lengths form implies the localized one for any bounds. -/
theorem fcmdpre_of_all (x1 x2 : Nat → FInV) (B1 B2 : Nat)
    (h : ∀ T1 T2, fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1) : FCmdPre x1 x2 B1 B2 :=
  fun T1 T2 _ _ => h T1 T2

/-- FORS, HASH REQUEST AFTER HASH REQUEST, LOCALIZED: `f_chain` with the idle commands compared only before the bounds
    `B1 > d1`, `B2 > d2` (`B = d + 1` suffices). -/
theorem f_chain_loc (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F) (B1 B2 : Nat) (hext : FCmdPre x1 x2 B1 B2) :
    ∀ d1 d2, d1 < B1 → d2 < B2 → (x1 d1).dn = true → (x2 d2).dn = true → fndone x1 d1 = fndone x2 d2 →
      FSim (R x1 (d1 + 1)) (R x2 (d2 + 1)) ∧ fReq (R x1 (d1 + 1)) = false ∧
      freqs x1 (d1 + 1) = freqs x2 (d2 + 1) ∧
      (fPort x1).ins 0 (d1 + 1) = (fPort x2).ins 0 (d2 + 1) ∧
      (fPort x1).outs 0 (d1 + 1) = (fPort x2).outs 0 (d2 + 1) := by
  intro d1 d2 hb1 hb2 hd1 hd2 hn
  have H := f_chain (ftr x1 B1) (ftr x2 B2) F (ftr_ok x1 F ok1 B1) (ftr_ok x2 F ok2 B2)
    (pre_all _ _ _ _ B1 B2 (ftr_cmds x1 B1) (ftr_cmds x2 B2) hext) d1 d2
    (by rw [ftr_lt x1 B1 d1 hb1]; exact hd1) (by rw [ftr_lt x2 B2 d2 hb2]; exact hd2)
    (by rw [ftr_ndone x1 B1 d1 (by omega), ftr_ndone x2 B2 d2 (by omega)]; exact hn)
  rw [ftr_R x1 B1 _ (by omega), ftr_R x2 B2 _ (by omega), ftr_reqs x1 B1 _ (by omega), ftr_reqs x2 B2 _ (by omega),
    ftr_ins x1 B1 _ (by omega), ftr_ins x2 B2 _ (by omega), ftr_outs x1 B1 _ (by omega),
    ftr_outs x2 B2 _ (by omega)] at H
  exact H

variable {dom : DomainConfig}

/-- FORS'S RESULTS, LOCALIZED (`f_result_core` with `FCmdPre` up to `B1 > d1`, `B2 > d2`). -/
theorem f_result_loc (i : FIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : FRunOK (fInAt i) F) :
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      ∀ B1 B2, FCmdPre (fInAt i1) (fInAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (fInAt i1 d1).dn = true → (fInAt i d2).dn = true →
        fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        FSim (fState i1 (d1 + 1 + k)) (fState i (d2 + 1 + k)) ∧
        fOuts (fU i1) (d1 + 1 + k) = fOuts (fU i) (d2 + 1 + k) ∧
        (fState i1 (d1 + 1 + k)).Msig = (fState i (d2 + 1 + k)).Msig := by
  intro i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk
  have hok1 : FRunOK (fInAt i1) F := hF ▸ f_ded_runOK (fInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, fReq (R (fInAt i1) t) = false → (fInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  obtain ⟨hsim, hrq, -, -, -⟩ := f_chain_loc (fInAt i1) (fInAt i) F hok1 hok2 B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn
  -- the done pulse right after a port `done` is low on both sides (the state at the `done` is a W state)
  have hdn0 : ∀ (j : FIn dom) (d : Nat), FRunOK (fInAt j) F → (fInAt j d).dn = true →
      fr_doneR (R (fInAt j) (d + 1)) = false := by
    intro j d ok hd
    have hq : ∀ t, fReq (R (fInAt j) t) = false → (fInAt j t).dn = false := fun t h => (ok.quiet t h).2
    have hr : fReq (R (fInAt j) d) = true := by
      cases h : fReq (R (fInAt j) d)
      · rw [hq d h] at hd; exact absurd hd (by decide)
      · rfl
    have hop : fr_opRunR (R (fInAt j) d) = true := by
      have h1 := (run_invF _ hq d).req; rw [hr] at h1
      have h2 := h1.symm
      simp only [Bool.and_eq_true] at h2; exact h2.1
    exact (w_step _ (fInAt j d) ((run_invF _ hq d).op hop).1).2.2.1
  have hk' : ∀ j, j < k → fr_stR (R (fInAt i1) (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (R (fInAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [f_R]; exact hk j hj
  obtain ⟨e, ed, -⟩ := f_after (fInAt i1) (fInAt i) F hok1 hok2 (d1 + 1) (d2 + 1) hsim.1
    (by rw [hdn0 i1 d1 hok1 hd1, hdn0 i d2 hok2 hd2]) hrq k hk'
  rw [f_R, f_R] at e ed
  have hS1 : FSim (fState i1 (d1 + 1 + k)) (fState i (d2 + 1 + k)) := by
    rw [← f_R, ← f_R] at e ⊢
    exact fsim_of_lat e (run_invF _ hq1 _) (run_lat _ hq1 _) (run_lat _ hq2 _)
  refine ⟨hS1, ?_, ?_⟩
  · rw [(f_outs i1 _).1, (f_outs i _).1]
    have hst : fr_stR (fState i1 (d1 + 1 + k)) = fr_stR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_stR e; exact this
    have hcur : fr_curR (fState i1 (d1 + 1 + k)) = fr_curR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_curR e; exact this
    have hok : fr_okR (fState i1 (d1 + 1 + k)) = fr_okR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_okR e; exact this
    simp only [fOutsS, fl_isIDLE, hst, hcur, hok, ed]
  · have := congrArg FSt.Msig e; exact this

/-- FORS IDLE AFTER ITS RESULT, LOCALIZED (`f_idle_core` with `FCmdPre` up to `B1 > d1`, `B2 > d2`). -/
theorem f_idle_loc (i : FIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : FRunOK (fInAt i) F) :
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      ∀ B1 B2, FCmdPre (fInAt i1) (fInAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (fInAt i1 d1).dn = true → (fInAt i d2).dn = true →
        fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        fr_stR (fState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → fNoCmd (fInAt i1 (d1 + 1 + k + j)) ∧ fNoCmd (fInAt i (d2 + 1 + k + j))) →
        nrm (fState i1 (d1 + 1 + k + m)) = nrm (fState i (d2 + 1 + k + m)) ∧
        (fState i1 (d1 + 1 + k + m)).Msig = (fState i (d2 + 1 + k + m)).Msig ∧
        fr_okR (fState i1 (d1 + 1 + k + m)) = fr_okR (fState i (d2 + 1 + k + m)) := by
  have H := f_result_loc i F hok2
  intro i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk h0 m hm
  have hok1 : FRunOK (fInAt i1) F := hF ▸ f_ded_runOK (fInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, fReq (R (fInAt i1) t) = false → (fInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  have e0 := (H i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk).1.1
  have h0' : fr_stR (fState i (d2 + 1 + k)) = 0#6 := by
    have := congrArg fr_stR e0; rw [← h0]; exact this.symm
  have e1 := f_idle_run (fInAt i1) hq1 (d1 + 1 + k) (by rw [f_R]; exact h0) m (fun j hj => (hm j hj).1)
  have e2 := f_idle_run (fInAt i) hq2 (d2 + 1 + k) (by rw [f_R]; exact h0') m (fun j hj => (hm j hj).2)
  rw [f_R, f_R] at e1 e2
  have e : nrm (fState i1 (d1 + 1 + k + m)) = nrm (fState i (d2 + 1 + k + m)) := by rw [e1, e2, e0]
  refine ⟨e, ?_, ?_⟩
  · have := congrArg FSt.Msig e; exact this
  · have := congrArg fr_okR e; exact this

end Sparkle.IP.PQC.Proof.ForsLoc

#print axioms Sparkle.IP.PQC.Proof.ForsLoc.ftr_ok
#print axioms Sparkle.IP.PQC.Proof.ForsLoc.ftr_cmds
#print axioms Sparkle.IP.PQC.Proof.ForsLoc.f_chain_loc
#print axioms Sparkle.IP.PQC.Proof.ForsLoc.f_result_loc
#print axioms Sparkle.IP.PQC.Proof.ForsLoc.f_idle_loc
