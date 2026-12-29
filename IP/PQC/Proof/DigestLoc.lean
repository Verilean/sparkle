/-
  IP.PQC.Proof.DigestLoc — the digest's chain / result theorems with the command prefix-compatibility LOCALIZED to
  finite bounds (notes/pqc/shared-sponge.md, section 15.12): the analogue of KeygenLoc.lean.

  `DCmdPre x1 x2 B1 B2`: `cmds` prefix-compatible only for lengths up to `B1` / `B2` (`B1 > d1`, `B2 > d2` for the
  target `done`s; `B = d + 1` suffices). `d_chain_loc` is `d_chain` applied to the inputs truncated at the bounds
  (`dtr`, CmdTrunc.lean); `top_digest_chain_loc` / `top_digest_result_loc` are `top_digest_chain` /
  `top_digest_result` (not edited) with `d_chain_loc`. The next digest command (the next signature's) is not compared.
-/
import IP.PQC.Proof.DigestResult
import IP.PQC.Proof.CmdTrunc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.DigestLoc

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.DigestResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiter (acc Svc)
open Sparkle.IP.PQC.Proof.CmdTrunc

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 1. Truncation -/

/-- The input `x` truncated at `B`: from `B` on, no command (`start`, `loadEn`) and no response (`ov`, `dn`). -/
def dtr (x : Nat → DInV) (B : Nat) (t : Nat) : DInV :=
  if t < B then x t else { x t with start := false, loadEn := false, ov := false, dn := false }

theorem dtr_lt (x : Nat → DInV) (B t : Nat) (h : t < B) : dtr x B t = x t := by simp [dtr, h]
theorem dtr_ge (x : Nat → DInV) (B t : Nat) (h : B ≤ t) :
    (dtr x B t).start = false ∧ (dtr x B t).loadEn = false ∧ (dtr x B t).ov = false ∧ (dtr x B t).dn = false := by
  simp [dtr, show ¬ t < B by omega]

theorem dtr_R (x : Nat → DInV) (B t : Nat) (h : t ≤ B) : R (dtr x B) t = R x t :=
  run_congr dPhi dS0 x (dtr x B) B (fun t ht => dtr_lt x B t ht) t h

/-- The truncated input satisfies the run contract. -/
theorem dtr_ok (x : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : RunOK x F) (B : Nat) : RunOK (dtr x B) F := by
  refine ⟨fun t h => ?_, fun L d hL hLd hd hf => ?_⟩
  · by_cases ht : t < B
    · rw [dtr_R x B t (by omega)] at h; rw [dtr_lt x B t ht]; exact ok.quiet t h
    · exact ⟨(dtr_ge x B t (by omega)).2.2.1, (dtr_ge x B t (by omega)).2.2.2⟩
  · have hdB : d < B := by
      apply Classical.byContradiction; intro c
      rw [(dtr_ge x B d (by omega)).2.2.2] at hd; exact absurd hd (by decide)
    rw [dtr_R x B L (by omega)] at hL
    rw [dtr_lt x B d hdB] at hd
    have hc := ok.win L d hL hLd hd (fun u a b => by rw [← dtr_lt x B u (by omega)]; exact hf u a b)
    rw [dtr_R x B (L + 1) (by omega)]
    refine clientOK_congr _ _ F _ _ _ _ (fun t a b => ?_) hc
    have e1 := dtr_R x B t (by omega)
    have e2 := dtr_lt x B t (by omega)
    simp [dPort, e1, e2]

theorem dtr_cmds (x : Nat → DInV) (B T : Nat) : cmds (dtr x B) T = cmds x (min T B) := by
  unfold cmds
  apply acc_trunc
  · intro t ht
    simp [isCmd, dtr_R x B t (by omega), dtr_lt x B t ht]
  · intro t ht
    obtain ⟨a, b, -, -⟩ := dtr_ge x B t ht
    simp [isCmd, a, b]

theorem dtr_ndone (x : Nat → DInV) (B T : Nat) (h : T ≤ B) : ndone (dtr x B) T = ndone x T := by
  unfold ndone
  rw [acc_congr_on _ (fun t => (x t).dn) _ (fun _ => ()) 0 T (fun t a b => ⟨by rw [dtr_lt x B t (by omega)], rfl⟩)]

theorem dtr_reqs (x : Nat → DInV) (B T : Nat) (h : T ≤ B) : reqs (dtr x B) T = reqs x T := by
  unfold reqs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [dtr_R x B t (by omega), dtr_R x B (t + 1) (by omega)])

theorem dtr_ins (x : Nat → DInV) (B T : Nat) (h : T ≤ B) : (dPort (dtr x B)).ins 0 T = (dPort x).ins 0 T := by
  unfold Port.ins
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [dPort, dtr_R x B t (by omega), dtr_lt x B t (by omega)])

theorem dtr_outs (x : Nat → DInV) (B T : Nat) (h : T ≤ B) : (dPort (dtr x B)).outs 0 T = (dPort x).outs 0 T := by
  unfold Port.outs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by simp [dPort, dtr_lt x B t (by omega)])

/-! ## 2. The localized chain, result and idle theorems -/

/-- The idle-command sequences of the two runs are prefix-compatible UP TO the bounds `B1` / `B2`. -/
def DCmdPre (x1 x2 : Nat → DInV) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → cmds x1 T1 <+: cmds x2 T2 ∨ cmds x2 T2 <+: cmds x1 T1

theorem dcmdpre_mono (x1 x2 : Nat → DInV) (B1 B2 B1' B2' : Nat) (h1 : B1' ≤ B1) (h2 : B2' ≤ B2)
    (h : DCmdPre x1 x2 B1 B2) : DCmdPre x1 x2 B1' B2' :=
  fun T1 T2 a b => h T1 T2 (by omega) (by omega)

/-- The all-lengths form implies the localized one for any bounds. -/
theorem dcmdpre_of_all (x1 x2 : Nat → DInV) (B1 B2 : Nat)
    (h : ∀ T1 T2, cmds x1 T1 <+: cmds x2 T2 ∨ cmds x2 T2 <+: cmds x1 T1) : DCmdPre x1 x2 B1 B2 :=
  fun T1 T2 _ _ => h T1 T2

/-- THE DIGEST, REQUEST AFTER REQUEST, LOCALIZED: `d_chain` with the idle commands compared only before the bounds
    `B1 > d1`, `B2 > d2` (`B = d + 1` suffices). -/
theorem d_chain_loc (x1 x2 : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) (B1 B2 : Nat) (hext : DCmdPre x1 x2 B1 B2) :
    ∀ d1 d2, d1 < B1 → d2 < B2 → (x1 d1).dn = true → (x2 d2).dn = true → ndone x1 d1 = ndone x2 d2 →
      R x1 (d1 + 1) = R x2 (d2 + 1) ∧ reqs x1 (d1 + 1) = reqs x2 (d2 + 1) ∧
      (dPort x1).ins 0 (d1 + 1) = (dPort x2).ins 0 (d2 + 1) ∧
      (dPort x1).outs 0 (d1 + 1) = (dPort x2).outs 0 (d2 + 1) := by
  intro d1 d2 hb1 hb2 hd1 hd2 hn
  have H := d_chain (dtr x1 B1) (dtr x2 B2) F (dtr_ok x1 F ok1 B1) (dtr_ok x2 F ok2 B2)
    (pre_all _ _ _ _ B1 B2 (dtr_cmds x1 B1) (dtr_cmds x2 B2) hext) d1 d2
    (by rw [dtr_lt x1 B1 d1 hb1]; exact hd1) (by rw [dtr_lt x2 B2 d2 hb2]; exact hd2)
    (by rw [dtr_ndone x1 B1 d1 (by omega), dtr_ndone x2 B2 d2 (by omega)]; exact hn)
  rw [dtr_R x1 B1 _ (by omega), dtr_R x2 B2 _ (by omega), dtr_reqs x1 B1 _ (by omega), dtr_reqs x2 B2 _ (by omega),
    dtr_ins x1 B1 _ (by omega), dtr_ins x2 B2 _ (by omega), dtr_outs x1 B1 _ (by omega),
    dtr_outs x2 B2 _ (by omega)] at H
  exact H

variable {dom : DomainConfig}

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- THE DIGEST IN THE TOP vs THE DEDICATED CONFIGURATION, LOCALIZED (`top_digest_chain` with `DCmdPre`). -/
theorem top_digest_chain_loc (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : DIn dom, (tInt x).dig = dU i ∧
    ∀ (x1 : Nat → DInV) (S' : Svc dom), S'.OK → SvcOrdered S' → DedWired x1 S' → S'.F = F →
      ∀ B1 B2, DCmdPre x1 (inAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (x1 d1).dn = true → (inAt i d2).dn = true → ndone x1 d1 = ndone (inAt i) d2 →
        R x1 (d1 + 1) = dState i (d2 + 1) ∧ reqs x1 (d1 + 1) = reqs (inAt i) (d2 + 1) ∧
        (dPort x1).ins 0 (d1 + 1) = (dPort (inAt i)).ins 0 (d2 + 1) ∧
        (dPort x1).outs 0 (d1 + 1) = (dPort (inAt i)).outs 0 (d2 + 1) := by
  obtain ⟨i, hdig, hok2⟩ := TopDigestChain.top_digest_runOK x busy F hS hO
  refine ⟨i, hdig, fun x1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn => ?_⟩
  have hok1 : RunOK x1 F := hF ▸ ded_runOK x1 S' hS' hO' hW
  obtain ⟨h1, h2, h3, h4⟩ := d_chain_loc x1 (inAt i) F hok1 hok2 B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn
  exact ⟨h1.trans (d_run_eq i (d2 + 1)), h2, h3, h4⟩

/-- THE DIGEST'S RESULTS, LOCALIZED (`top_digest_result` with `DCmdPre` up to `B1 > d1`, `B2 > d2`). -/
theorem top_digest_result_loc (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : DIn dom, (SpArbiterTop.tInt x).dig = dU i ∧
    ∀ (i1 : DIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → DedWired (inAt i1) S' → S'.F = F →
      ∀ B1 B2, DCmdPre (inAt i1) (inAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (inAt i1 d1).dn = true → (inAt i d2).dn = true →
        ndone (inAt i1) d1 = ndone (inAt i) d2 →
      ∀ k, (∀ j, j < k → dSt (dState i1 (d1 + 1 + j)) ≠ 0#3 ∧ dLaunch (dState i1 (d1 + 1 + j)) = false) →
        dState i1 (d1 + 1 + k) = dState i (d2 + 1 + k) ∧ dOuts (dU i1) (d1 + 1 + k) = dOuts (dU i) (d2 + 1 + k) := by
  obtain ⟨i, hdig, hok2⟩ := TopDigestChain.top_digest_runOK x busy F hS hO
  refine ⟨i, hdig, fun i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk => ?_⟩
  have hok1 : RunOK (inAt i1) F := hF ▸ ded_runOK (inAt i1) S' hS' hO' hW
  obtain ⟨heq, -, -, -⟩ := d_chain_loc (inAt i1) (inAt i) F hok1 hok2 B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn
  have inv := run_inv (inAt i1) (fun t h => (hok1.quiet t h).2)
  have hop : dOpRun (R (inAt i1) (d1 + 1)) = false := by
    have hrun : dOpRun (R (inAt i1) d1) = true := by
      cases h : dOpRun (R (inAt i1) d1)
      · rw [(hok1.quiet d1 h).2] at hd1; exact absurd hd1 (by simp)
      · rfl
    have hla : dLaunch (R (inAt i1) d1) = false := ((inv d1).2 hrun).2.1
    show dOpRun (dPhi (R (inAt i1) d1) (inAt i1 d1)) = false
    rw [d_opRun_step, hla, hd1]; rfl
  have hRs : ∀ (j : DIn dom) t, R (inAt j) t = dState j t := fun j t => d_run_eq j t
  have hk' : ∀ j, j < k → dSt (R (inAt i1) (d1 + 1 + j)) ≠ 0#3 ∧ dLaunch (R (inAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [hRs]; exact hk j hj
  obtain ⟨e, -⟩ := d_after (inAt i1) (inAt i) F hok1 hok2 (d1 + 1) (d2 + 1) heq hop k hk'
  rw [hRs, hRs] at e
  refine ⟨e, ?_⟩
  rw [d_out_fn, d_out_fn]
  have hL : (dLoop i1).val (d1 + 1 + k) = (dLoop i).val (d2 + 1 + k) := congrArg DSt.L e
  rw [hL]

end Sparkle.IP.PQC.Proof.DigestLoc

#print axioms Sparkle.IP.PQC.Proof.DigestLoc.dtr_ok
#print axioms Sparkle.IP.PQC.Proof.DigestLoc.dtr_cmds
#print axioms Sparkle.IP.PQC.Proof.DigestLoc.d_chain_loc
#print axioms Sparkle.IP.PQC.Proof.DigestLoc.top_digest_chain_loc
#print axioms Sparkle.IP.PQC.Proof.DigestLoc.top_digest_result_loc
