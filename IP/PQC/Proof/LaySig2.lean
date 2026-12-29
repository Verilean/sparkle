/-
  IP.PQC.Proof.LaySig2 — THE THREE LAYER RUNS OF A SIGN WITHOUT ASSUMED MATCHED COMPLETIONS, and `sig_out_agree` for
  the closed model with `RunM` replaced by the existence of the `L_W` exits (notes/pqc/shared-sponge.md, section 15.35,
  items 4-5).

  `runs_cl2`: at the `k`-th `F_W` exits `d1` / `d2` (`EPre` up to them, the exit rank, `nTIn = 17`, `hbase`, and
  EQUAL completion counts `lnd` of the two layers at the exits, `hlnd`), with
  * the closed model's run order of `sig_out_agree` (`hord0`, `hnext`: it waits in `L_W` from just after each `L_S`
    up to `E1 j`) and the layer's `done` at `E1 j` (so `E1 j` is the closed model's FIRST `L_W` exit after its `L_S`),
  * the top's `L_W` exits `E2 j` (`ht`: the top waits in `L_W` from just after its `L_S` cycle `sXt j` up to `E2 j`
    and is not in `L_W` at `E2 j + 1`, i.e. `E2 j` is its first exit; by LayRunPair's `first_exit` this is exactly the
    EXISTENCE of an exit; no liveness is claimed),
  for every run `j <= 2` there are matched completions `D1 j` / `D2 j` with CopyLNext's `RunH` and
  `D2 j + (E1 j - D1 j) = E2 j`. Proof: an induction over the stages carrying LayNextCl's invariant plus equal `lnd`
  and `EPre` at the `LD_L` entries; at each stage LayRunM's `runm_cl` CONSTRUCTS `RunM` (from equal `lnd` at the
  entries, `l_run_out2` gives equal `lnd` at the exits and the ranks of the last completions agree), LayNextCl's
  `stage_cl` gives `LCmdPre`, `RunH` and the next entries; `lnd` and `EPre` are carried over `CP_L` / `LD_L` (layer
  idle, no `IDLE`).
  `sig_out_agree_cl2`: OutAgree's `sig_out_agree` for `clR (liveSponge F) ext g r` with the matched completions
  derived; `sig_out_agree_cl02`: the first sign (`nexit = 0` on both sides), `hbase` and `hlnd` discharged (no layer
  run, so no completion, before the first `F_W` exit).
-/
import IP.PQC.Proof.LayRunM

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LaySig2

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LayerLink (LInV lInAt)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR lr_doneR lr_failR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre lDn lnd R)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (stNext tSeq lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopHistView (tHv lLenV)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL cpl_next_x)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.Bpre8 (DR)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.TopRView (dRS tRv)
open Sparkle.IP.PQC.Proof.TopOutView (tOv)
open Sparkle.IP.PQC.Proof.OutPhase (oBuf)
open Sparkle.IP.PQC.Proof.OutGen
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.TopOutFeed
open Sparkle.IP.PQC.Proof.OutHist
open Sparkle.IP.PQC.Proof.OutSig
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT)
open Sparkle.IP.PQC.Proof.LayBase (cl_busy)
open Sparkle.IP.PQC.Proof.LayNext (w_st16)
open Sparkle.IP.PQC.Proof.LayNextCl
open Sparkle.IP.PQC.Proof.LaySig (sXc)
open Sparkle.IP.PQC.Proof.LayRunPair (epre_ext)
open Sparkle.IP.PQC.Proof.LayRunM

variable {dom : DomainConfig}

/-- The top's `CP_L` length at a result cycle `e` (CopyLNext's `tL` at `d2 + (e1 - d1) = e`). -/
noncomputable abbrev tLe (x : TIn dom) (e : Nat) : Nat :=
  (lLenV ((tSeq x).lyR.val e) ((tHv x).hR.val e)).toNat

/-- The top's `L_S` cycles of the three runs, given its `L_W` exits `E2`. -/
noncomputable def sXt (x : TIn dom) (d2 : Nat) (E2 : Nat → Nat) : Nat → Nat
  | 0 => d2 + 21 + 4 * 3740 + 72
  | j + 1 => E2 j + 1 + 4 * tLe x (E2 j) + 72

set_option maxHeartbeats 16000000 in
/-- THE THREE LAYER RUNS OF A SIGN, THE MATCHED COMPLETIONS DERIVED (see the header). -/
theorem runs_cl2 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hlnd : lnd (lxL (liveSponge F) ext g r) d1 = lnd (lInAt (lI0 x)) d2)
    (E1 E2 : Nat → Nat)
    (hdn : ∀ j, j ≤ 2 → lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (ht : ∀ j, j ≤ 2 → sXt x d2 E2 j < E2 j ∧ (∀ v, sXt x d2 E2 j < v → v ≤ E2 j → (topW x).st v = 16#5) ∧
      (topW x).st (E2 j + 1) ≠ 16#5) :
    ∀ j, j ≤ 2 → ∃ D1 D2, RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g D1 D2 (E1 j) ∧
      D2 + (E1 j - D1) = E2 j := by
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hsx : ∀ t, (WL (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t := stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  -- the closed waits
  have hwait : ∀ j, j ≤ 2 → sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j < E1 j ∧
      ∀ v, sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j < v → v ≤ E1 j → (WL (liveSponge F) ext g r).st v = 16#5 := by
    intro j hj
    cases j with
    | zero => exact ⟨hord0.1, fun v a b => by rw [hsx]; exact hord0.2 v a b⟩
    | succ j => exact ⟨(hnext j (by omega)).1, fun v a b => by rw [hsx]; exact (hnext j (by omega)).2 v a b⟩
  -- the closed exits (from `done`)
  have h17 : ∀ j, j ≤ 2 → (WL (liveSponge F) ext g r).st (E1 j + 1) = 17#5 := by
    intro j hj
    have h16 : (WL (liveSponge F) ext g r).st (E1 j) = 16#5 := (hwait j hj).2 (E1 j) (hwait j hj).1 (Nat.le_refl _)
    rw [w_st16 hW1 (E1 j) h16]
    have : lr_doneR (LR (lxL (liveSponge F) ext g r) (E1 j)) = true := hdn j hj
    rw [this]; rfl
  -- the invariant at each stage
  have hinv : ∀ j, j ≤ 2 → ∃ t1 t2, t1 + 1 + 72 = sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j ∧
      t2 + 1 + 72 = sXt x d2 E2 j ∧
      (WL (liveSponge F) ext g r).st t1 ≠ 14#5 ∧ (topW x).st t2 ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5 ∧ (topW x).st (t2 + 1) = 14#5 ∧
      lcmds (lxL (liveSponge F) ext g r) (t1 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1) ∧ PEqC x F ext g r (t1 + 1) (t2 + 1) ∧
      mcL (liveSponge F) ext g r (t1 + 1) = mcT x (t2 + 1) ∧
      lyc (WL (liveSponge F) ext g r) (t1 + 1) = j ∧ lyc (topW x) (t2 + 1) = j ∧
      lnd (lxL (liveSponge F) ext g r) (t1 + 1) = lnd (lInAt (lI0 x)) (t2 + 1) ∧
      EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) (t1 + 1) (t2 + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨q1, q2, e1, e2, hlc, hpe, hmc, c1, c2⟩ := first_inv_cl x busy F hS hO hn17 ext g r d1 d2
        (d1 + 21 + 4 * 3740) (d2 + 21 + 4 * 3740) rfl rfl hep hx1 hx2 hn hbase
      -- the states from the exits to the entries
      have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
          (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
        rw [dE_extO, dE_extL]; exact hep
      obtain ⟨p1, -, p2, -, f1, f2, -⟩ :=
        Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
          (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
      have hx1' := hx1
      simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
      have hx2' := hx2
      simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
      have pre1 : ∀ w, d1 ≤ w → w < d1 + 21 + 4 * 3740 → (WL (liveSponge F) ext g r).st w ≠ 1#5 ∧
          (WL (liveSponge F) ext g r).st w ≠ 16#5 := by
        intro w a b
        by_cases c0 : w = d1
        · rw [c0, hx1'.1]; exact ⟨by decide, by decide⟩
        · by_cases c : w < d1 + 21
          · rw [hsx, show w = d1 + 1 + (w - d1 - 1) by omega, p1 (w - d1 - 1) (by omega)]; exact ⟨by decide, by decide⟩
          · rw [hsx, show w = d1 + 21 + (w - d1 - 21) by omega, f1 (w - d1 - 21) (by omega)]; exact ⟨by decide, by decide⟩
      have pre2 : ∀ w, d2 ≤ w → w < d2 + 21 + 4 * 3740 → (topW x).st w ≠ 1#5 ∧ (topW x).st w ≠ 16#5 := by
        intro w a b
        by_cases c0 : w = d2
        · rw [c0, hx2'.1]; exact ⟨by decide, by decide⟩
        · by_cases c : w < d2 + 21
          · rw [show w = d2 + 1 + (w - d2 - 1) by omega]
            show st x _ ≠ 1#5 ∧ st x _ ≠ 16#5
            rw [p2 (w - d2 - 1) (by omega)]; exact ⟨by decide, by decide⟩
          · rw [show w = d2 + 21 + (w - d2 - 21) by omega]
            show st x _ ≠ 1#5 ∧ st x _ ≠ 16#5
            rw [f2 (w - d2 - 21) (by omega)]; exact ⟨by decide, by decide⟩
      have hl1 : lnd (lxL (liveSponge F) ext g r) (d1 + 21 + 4 * 3740) = lnd (lxL (liveSponge F) ext g r) d1 :=
        Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega)
          (fun t a b => nodn_cl16 dom F ext g r t (pre1 t a b).2)
      have hl2 : lnd (lInAt (lI0 x)) (d2 + 21 + 4 * 3740) = lnd (lInAt (lI0 x)) d2 :=
        Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega)
          (fun t a b => nodn_top16 x busy F hS hO t (pre2 t a b).2)
      have hepu := epre_ext hep (show d1 ≤ d1 + 21 + 4 * 3740 by omega) (show d2 ≤ d2 + 21 + 4 * 3740 by omega)
        (fun v a b => (pre1 v a b).1) (fun v a b => (pre2 v a b).1)
      refine ⟨d1 + 21 + 4 * 3740 - 1, d2 + 21 + 4 * 3740 - 1, by simp only [sXc]; omega, by simp only [sXt]; omega, ?_⟩
      rw [show d1 + 21 + 4 * 3740 - 1 + 1 = d1 + 21 + 4 * 3740 by omega,
        show d2 + 21 + 4 * 3740 - 1 + 1 = d2 + 21 + 4 * 3740 by omega]
      exact ⟨by rw [q1]; decide, by rw [q2]; decide, e1, e2, hlc, hpe, hmc, c1, c2, by rw [hl1, hl2, hlnd], hepu⟩
    | succ j ih =>
      intro hj
      obtain ⟨t1, t2, hS1, hS2, n1, n2, l1, l2, hlc, hpe, hmc, c1, c2, hnd, hepu⟩ := ih (by omega)
      obtain ⟨hlt, hw⟩ := hwait j (by omega)
      obtain ⟨tlt, tw, tx⟩ := ht j (by omega)
      obtain ⟨d1', d2', H, hsd, htm, hlndn, hepn⟩ := runm_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
        (by rw [c1, c2]) hnd hepu (E1 j) (E2 j) (by rw [hS1]; exact hlt)
        (fun v a b => hw v (by rw [← hS1]; exact a) b) (by rw [h17 j (by omega)]; decide)
        (by rw [hS2]; exact tlt) (fun v a b => tw v (by rw [← hS2]; exact a) b) tx
      obtain ⟨-, -, -, hwc, -, -, -, -, hsucc⟩ := stage_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
        (by rw [c1, c2]) d1' d2' (E1 j) H hsd (fun v a b => hw v (by rw [← hS1]; exact a) (by
          have := H.hde; omega))
      obtain ⟨HH, s1, s2, hx⟩ := hsucc (h17 j (by omega))
      have hcl := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1' d2' (E1 j) HH).1
      have hL1 : 1 ≤ 4 * tL x d1' d2' (E1 j) := by
        have := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1' d2' (E1 j) HH).2.1; omega
      have htl : tL x d1' d2' (E1 j) = tLe x (E2 j) := by
        show tLe x (d2' + (E1 j - d1')) = tLe x (E2 j); rw [htm]
      rcases hx with ⟨-, -, o3, -⟩ | ⟨v1, v2, -, hlv, pe2, mc2, c1', c2'⟩
      · rw [c2] at o3; omega
      · -- the counts and `EPre` carried over the copy
        have hm1 : lnd (lxL (liveSponge F) ext g r) (E1 j + 1 + 4 * tL x d1' d2' (E1 j)) =
            lnd (lxL (liveSponge F) ext g r) (E1 j + 1) :=
          Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_cl16 dom F ext g r t (by
            have := s1 (t - (E1 j + 1)) (by omega)
            rw [show E1 j + 1 + (t - (E1 j + 1)) = t by omega] at this; rw [this]; decide))
        have hm2 : lnd (lInAt (lI0 x)) (d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j)) =
            lnd (lInAt (lI0 x)) (d2' + (E1 j - d1') + 1) :=
          Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_top16 x busy F hS hO t (by
            have := s2 (t - (d2' + (E1 j - d1') + 1)) (by omega)
            rw [show d2' + (E1 j - d1') + 1 + (t - (d2' + (E1 j - d1') + 1)) = t by omega] at this; rw [this]; decide))
        have hepn' : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x)
            (E1 j + 1 + 4 * tL x d1' d2' (E1 j)) (d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j)) := by
          refine epre_ext hepn (by omega) (by omega) (fun v a b => ?_) (fun v a b => ?_)
          · by_cases c : v = E1 j
            · rw [c, hwc (E1 j) (by rw [hS1]; exact hlt) (Nat.le_refl _)]; decide
            · have := s1 (v - (E1 j + 1)) (by omega)
              rw [show E1 j + 1 + (v - (E1 j + 1)) = v by omega] at this; rw [this]; decide
          · by_cases c : v = E2 j
            · rw [c, tw (E2 j) tlt (Nat.le_refl _)]; decide
            · have := s2 (v - (d2' + (E1 j - d1') + 1)) (by omega)
              rw [show d2' + (E1 j - d1') + 1 + (v - (d2' + (E1 j - d1') + 1)) = v by omega] at this; rw [this]; decide
        refine ⟨E1 j + 1 + 4 * tL x d1' d2' (E1 j) - 1,
          d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j) - 1, ?_, ?_, ?_, ?_, ?_⟩
        · show _ = E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72
          rw [hcl]; omega
        · show _ = E2 j + 1 + 4 * tLe x (E2 j) + 72
          rw [← htl]; omega
        · have := s1 (4 * tL x d1' d2' (E1 j) - 1) (by omega)
          rw [show E1 j + 1 + (4 * tL x d1' d2' (E1 j) - 1) =
            E1 j + 1 + 4 * tL x d1' d2' (E1 j) - 1 by omega] at this
          rw [this]; decide
        · have := s2 (4 * tL x d1' d2' (E1 j) - 1) (by omega)
          rw [show d2' + (E1 j - d1') + 1 + (4 * tL x d1' d2' (E1 j) - 1) =
            d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j) - 1 by omega] at this
          rw [this]; decide
        · rw [show E1 j + 1 + 4 * tL x d1' d2' (E1 j) - 1 + 1 = E1 j + 1 + 4 * tL x d1' d2' (E1 j) by
            omega, show d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j) - 1 + 1 =
            d2' + (E1 j - d1') + 1 + 4 * tL x d1' d2' (E1 j) by omega]
          exact ⟨v1, v2, hlv, pe2, mc2, by rw [c1', c1], by rw [c2', c2], by rw [hm1, hm2, htm]; exact hlndn, hepn'⟩
  -- `RunH` of every run
  intro j hj
  obtain ⟨t1, t2, hS1, hS2, n1, n2, l1, l2, hlc, hpe, hmc, c1, c2, hnd, hepu⟩ := hinv j hj
  obtain ⟨hlt, hw⟩ := hwait j hj
  obtain ⟨tlt, tw, tx⟩ := ht j hj
  obtain ⟨d1', d2', H, hsd, htm, -, -⟩ := runm_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
    (by rw [c1, c2]) hnd hepu (E1 j) (E2 j) (by rw [hS1]; exact hlt)
    (fun v a b => hw v (by rw [← hS1]; exact a) b) (by rw [h17 j hj]; decide)
    (by rw [hS2]; exact tlt) (fun v a b => tw v (by rw [← hS2]; exact a) b) tx
  obtain ⟨-, hpre, -⟩ := stage_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
    (by rw [c1, c2]) d1' d2' (E1 j) H hsd (fun v a b => hw v (by rw [← hS1]; exact a) (by
      have := H.hde; omega))
  exact ⟨d1', d2', ⟨hpre, H.hd1, H.hd2, H.hn, H.hde, H.hidle, H.hfirst, H.hlast, H.hep, hdn j hj⟩, htm⟩

/-- OutAgree's `sig_out_agree` conclusion for the closed model with the layer feeder (as in LaySig's
    `sig_out_agree_cl`), for given matched completions `D1` / `D2` and closed result cycles `E1`. -/
abbrev SigOutC (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d2 : Nat) (D1 D2 E1 : Nat → Nat) : Prop :=
    lyc (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (E1 0) = 0 ∧
    (d2 + 21 + 4 * 3740 + 72 < D2 0 + (E1 0 - D1 0) ∧
      ∀ v, d2 + 21 + 4 * 3740 + 72 < v → v ≤ D2 0 + (E1 0 - D1 0) → st x v = 16#5) ∧
    (∀ j, j < 2 → D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) ∧
      ∀ v, D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v →
        v ≤ D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) → st x v = 16#5) ∧
    20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ≤ 7372 ∧
    (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).Mb (BitVec.ofNat 13 j)) =
      (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j)) ∧
    (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j)) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 0 + (E1 0 - D1 0) + 1)
        (4 * tL x (D1 0) (D2 0) (E1 0)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 1 + (E1 1 - D1 1) + 1)
        (4 * tL x (D1 1) (D2 1) (E1 1)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 2 + (E1 2 - D1 2) + 1)
        (4 * tL x (D1 2) (D2 2) (E1 2)) ∧
    (∃ c, c < d2 ∧ st x c = 8#5 ∧ st x (c + 1) = 9#5 ∧
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 = rBytes (dRS (DR (inAt (iD x)) c))) ∧
    (coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).tot =
      BitVec.ofNat 13 (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2)) ∧
    (tOv x).totR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) =
      BitVec.ofNat 13 (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2)) ∧
    (∀ m, (∀ i, i < m → (WO (liveSponge F) (extL (liveSponge F) ext g r) g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + i) = false) →
      (WO (liveSponge F) (extL (liveSponge F) ext g r) g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = 18#5 ∧
      (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = 18#5 ∧
      (coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).ov =
        (tOv x).outValidR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      (coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).oa =
        (tOv x).oaR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      ((coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).oa).toNat <
        20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ∧
      oacc (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).ov) r
          (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oacc (topW x) (fun t => (tOv x).outValidR.val t) (fun t => x.outReady.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      oLast (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).ov) (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).oa)
          (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).tot) (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oLast (fun t => (tOv x).outValidR.val t) (fun t => (tOv x).oaR.val t) (fun t => (tOv x).totR.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      (WO (liveSponge F) (extL (liveSponge F) ext g r) g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      oData (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).ov) (fun t => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r t).rd)
          (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oData (fun t => (tOv x).outValidR.val t) (fun t => (tOv x).sigByte.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      ((WO (liveSponge F) (extL (liveSponge F) ext g r) g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = true →
        (WO (liveSponge F) (extL (liveSponge F) ext g r) g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5 ∧
        (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5))

set_option maxHeartbeats 16000000 in
/-- `sig_out_agree` FOR THE CLOSED MODEL WITH THE LAYER FEEDER, `RunM` REPLACED BY THE EXISTENCE OF THE `L_W` EXITS
    (see the header): the matched completions `D1` / `D2` exist, satisfy `RunH`, `D2 j + (E1 j - D1 j) = E2 j`, and
    the conclusion of LaySig's `sig_out_agree_cl` holds for them. -/
theorem sig_out_agree_cl2 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hlnd : lnd (lxL (liveSponge F) ext g r) d1 = lnd (lInAt (lI0 x)) d2)
    (E1 E2 : Nat → Nat)
    (hdn : ∀ j, j ≤ 2 → lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (ht : ∀ j, j ≤ 2 → sXt x d2 E2 j < E2 j ∧ (∀ v, sXt x d2 E2 j < v → v ≤ E2 j → (topW x).st v = 16#5) ∧
      (topW x).st (E2 j + 1) ≠ 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tLe x (E2 2) + 1 + m) = x.outReady.val (E2 2 + 4 * tLe x (E2 2) + 1 + m)) :
    ∃ D1 D2 : Nat → Nat,
      (∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
        D2 j + (E1 j - D1 j) = E2 j) ∧
      SigOutC x F ext g r d2 D1 D2 E1 := by
  have HR := runs_cl2 x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn hbase hlnd E1 E2 hdn hord0 hnext ht
  have hch : ∀ j, ∃ p : Nat × Nat, j ≤ 2 →
      RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g p.1 p.2 (E1 j) ∧ p.2 + (E1 j - p.1) = E2 j := by
    intro j
    by_cases hj : j ≤ 2
    · obtain ⟨a, b, h⟩ := HR j hj; exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h hj⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hch
  have hD : ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g ((f j).1) ((f j).2) (E1 j) ∧
      (f j).2 + (E1 j - (f j).1) = E2 j := fun j hj => hf j hj
  refine ⟨fun j => (f j).1, fun j => (f j).2, hD, ?_⟩
  have htl : tL x (f 2).1 (f 2).2 (E1 2) = tLe x (E2 2) := by
    show tLe x ((f 2).2 + (E1 2 - (f 2).1)) = tLe x (E2 2); rw [(hD 2 (by omega)).2]
  have hr' : ∀ m, r (E1 2 + 4 * tL x (f 2).1 (f 2).2 (E1 2) + 1 + m) =
      x.outReady.val ((f 2).2 + (E1 2 - (f 2).1) + 4 * tL x (f 2).1 (f 2).2 (E1 2) + 1 + m) := by
    intro m; rw [htl, (hD 2 (by omega)).2]; exact hr m
  have hep' : EPre (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (dE (extL (liveSponge F) ext g r) g)
      (topW x) (topE x) d1 d2 := by
    rw [dE_extL]; exact hep
  exact Sparkle.IP.PQC.Proof.OutAgree.sig_out_agree x busy F hS hO hn17 (extL (liveSponge F) ext g r) g r d1 d2 hep'
    hx1 hx2 hn (fun j => (f j).1) (fun j => (f j).2) E1 (fun j hj => (hD j hj).1) hord0 hnext hr'

/-- NO COMPLETION BEFORE THE FIRST `F_W` EXIT (closed model and top): no state `CP_R` .. `CP_L`, so the layer is idle
    and `lnd` is 0 on both sides. -/
theorem lnd_first (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hn1 : nexit (WL (liveSponge F) ext g r) d1 = 0) (hn2 : nexit (topW x) d2 = 0) :
    lnd (lxL (liveSponge F) ext g r) d1 = lnd (lInAt (lI0 x)) d2 := by
  have k : ∀ s : BitVec 5, Sparkle.IP.PQC.Proof.LayFirstE.in1217 s = false → s ≠ 16#5 := by decide +kernel
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have a1 : lnd (lxL (liveSponge F) ext g r) d1 = lnd (lxL (liveSponge F) ext g r) 0 :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (Nat.zero_le _) (fun t a b => nodn_cl16 dom F ext g r t (by
      have hm0 : nexit (WL (liveSponge F) ext g r) t = 0 := by
        have := Sparkle.IP.PQC.Proof.ForsFin.cnt_le (isExit (WL (liveSponge F) ext g r)) t d1 (by omega)
        unfold nexit at hn1 ⊢; omega
      exact k _ (Sparkle.IP.PQC.Proof.LayFirstE.no_lay_first hW1 t hm0)))
  have a2 : lnd (lInAt (lI0 x)) d2 = lnd (lInAt (lI0 x)) 0 :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (Nat.zero_le _) (fun t a b => nodn_top16 x busy F hS hO t (by
      have hm0 : nexit (topW x) t = 0 := by
        have := Sparkle.IP.PQC.Proof.ForsFin.cnt_le (isExit (topW x)) t d2 (by omega)
        unfold nexit at hn2 ⊢; omega
      exact k _ (Sparkle.IP.PQC.Proof.LayFirstE.no_lay_first hW2 t hm0)))
  rw [a1, a2]; rfl

set_option maxHeartbeats 16000000 in
/-- THE FIRST SIGN (`nexit = 0` on both sides): `sig_out_agree_cl2` with `hbase` (LayFirstE's `lcmds_first`) and
    `hlnd` (`lnd_first`) discharged. -/
theorem sig_out_agree_cl02 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn1 : nexit (WL (liveSponge F) ext g r) d1 = 0) (hn2 : nexit (topW x) d2 = 0)
    (E1 E2 : Nat → Nat)
    (hdn : ∀ j, j ≤ 2 → lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (ht : ∀ j, j ≤ 2 → sXt x d2 E2 j < E2 j ∧ (∀ v, sXt x d2 E2 j < v → v ≤ E2 j → (topW x).st v = 16#5) ∧
      (topW x).st (E2 j + 1) ≠ 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tLe x (E2 2) + 1 + m) = x.outReady.val (E2 2 + 4 * tLe x (E2 2) + 1 + m)) :
    ∃ D1 D2 : Nat → Nat,
      (∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
        D2 j + (E1 j - D1 j) = E2 j) ∧
      SigOutC x F ext g r d2 D1 D2 E1 := by
  have hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2 := by rw [hn1, hn2]
  have hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) := by
    rw [Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r))
        (cl_lfeed (liveSponge F) ext g r) (cl_busy dom F ext g r) d1 hn1 hx1,
      Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (top_seqOK x) (Sparkle.IP.PQC.Proof.TopLayFeed.top_lfeed x)
        (Sparkle.IP.PQC.Proof.LayBase.top_busy x busy F hS hO) d2 hn2 hx2]
  exact sig_out_agree_cl2 x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn hbase
    (lnd_first x busy F hS hO ext g r d1 d2 hn1 hn2) E1 E2 hdn hord0 hnext ht hr

end Sparkle.IP.PQC.Proof.LaySig2

#print axioms Sparkle.IP.PQC.Proof.LaySig2.runs_cl2
#print axioms Sparkle.IP.PQC.Proof.LaySig2.sig_out_agree_cl2
#print axioms Sparkle.IP.PQC.Proof.LaySig2.lnd_first
#print axioms Sparkle.IP.PQC.Proof.LaySig2.sig_out_agree_cl02
