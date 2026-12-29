/-
  IP.PQC.Proof.LaySig — THE THREE LAYER RUNS OF A SIGN WITHOUT `LCmdPre`, and OutAgree's `sig_out_agree` restated for
  the closed model with the layer feeder (notes/pqc/shared-sponge.md, section 15.34, item 7).

  `runs_cl`: at the `k`-th `F_W` exits (`EPre` up to them, the exit rank, `nTIn = 17`, `hbase`), for three layer runs
  with matched completions (`RunM`, LayNextCl) and the layer's `done` at the closed result cycles, and the closed run
  order of `sig_out_agree` (`hord0`, `hnext`: the closed model waits in `L_W` from just after each `L_S` up to the run's
  result cycle): CopyLNext's `RunH` of every run, i.e. `LCmdPre` up to the completions DERIVED stage by stage
  (LayNextCl's `first_inv_cl` / `stage_cl`; the closed completion is after its `L_S`, `cl_sd`: the layer is busy at a
  completion and busy only in `L_W`). `sig_out_agree_cl`: `sig_out_agree` for `clR (liveSponge F) ext g r` (that is
  `coR` on `extL`) with `RunH` replaced by `RunM` + `done` + `hbase`; `sig_out_agree_cl0`: the first sign
  (`nexit = 0` on both sides), `hbase` discharged too (LayFirstE's `lcmds_first`). For a later sign `hbase` comes
  from LayNextCl's `hbase_next_cl2` applied to the previous sign.
-/
import IP.PQC.Proof.LayNextCl

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LaySig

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
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopHistView (lLenV)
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

variable {dom : DomainConfig}

/-- The closed `L_S` cycles of the three runs (as in `sig_out_agree`'s `hord0` / `hnext`). -/
def sXc (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ext : Nat → DIn) (g : Nat → MIn)
    (d1 : Nat) (E1 : Nat → Nat) : Nat → Nat
  | 0 => d1 + 21 + 4 * 3740 + 72
  | j + 1 => E1 j + 1 + 4 * cL F ext g (E1 j) + 72

/-- THE CLOSED COMPLETION IS AFTER ITS `L_S`: the layer is busy at a completion and over `(d1, e1)`, and busy only in
    `L_W`. -/
theorem cl_sd (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (S d1 d2 e1 : Nat) (h15 : (WL (liveSponge F) ext g r).st S = 15#5) (hSe : S < e1)
    (H : RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1) : S < d1 := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eLL (liveSponge F) ext g r)
  obtain ⟨hWl, -, -, -, -⟩ := ded_hyps_live dom F (eLL (liveSponge F) ext g r)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxL (liveSponge F) ext g r) _ _ _ _ hE hG hP hN
    oE oG oP oN hWl (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  apply Classical.byContradiction; intro c
  have hbusy : lr_stR (LR (lxL (liveSponge F) ext g r) S) ≠ 0#5 := by
    by_cases e : d1 = S
    · subst e
      intro h0
      have a := Sparkle.IP.PQC.Proof.LayerRun.idle_nodn (lxL (liveSponge F) ext g r) _ hok d1 h0
      have b : lDn ((lxL (liveSponge F) ext g r) d1) = true := H.hd1
      rw [a] at b; exact absurd b (by decide)
    · exact H.hfirst S (by omega) hSe
  have := cl_busy dom F ext g r S hbusy
  rw [h15] at this; exact absurd this (by decide)

set_option maxHeartbeats 8000000 in
/-- THE THREE LAYER RUNS OF A SIGN: `RunH` DERIVED (see the header). -/
theorem runs_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (D1 D2 E1 : Nat → Nat)
    (HM : ∀ j, j ≤ 2 → RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
      lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5) :
    ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) := by
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hsx : ∀ t, (WL (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t := stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  -- the closed waits
  have hwait : ∀ j, j ≤ 2 → sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j < E1 j ∧
      ∀ v, sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j < v → v ≤ E1 j → (WL (liveSponge F) ext g r).st v = 16#5 := by
    intro j hj
    cases j with
    | zero => exact ⟨hord0.1, fun v a b => by rw [hsx]; exact hord0.2 v a b⟩
    | succ j => exact ⟨(hnext j (by omega)).1, fun v a b => by rw [hsx]; exact (hnext j (by omega)).2 v a b⟩
  -- the invariant at each stage
  have hinv : ∀ j, j ≤ 2 → ∃ t1 t2, t1 + 1 + 72 = sXc F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 E1 j ∧
      (WL (liveSponge F) ext g r).st t1 ≠ 14#5 ∧ (topW x).st t2 ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5 ∧ (topW x).st (t2 + 1) = 14#5 ∧
      lcmds (lxL (liveSponge F) ext g r) (t1 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1) ∧ PEqC x F ext g r (t1 + 1) (t2 + 1) ∧
      mcL (liveSponge F) ext g r (t1 + 1) = mcT x (t2 + 1) ∧
      lyc (WL (liveSponge F) ext g r) (t1 + 1) = j ∧ lyc (topW x) (t2 + 1) = j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨q1, q2, e1, e2, hlc, hpe, hmc, c1, c2⟩ := first_inv_cl x busy F hS hO hn17 ext g r d1 d2
        (d1 + 21 + 4 * 3740) (d2 + 21 + 4 * 3740) rfl rfl hep hx1 hx2 hn hbase
      refine ⟨d1 + 21 + 4 * 3740 - 1, d2 + 21 + 4 * 3740 - 1, by simp only [sXc]; omega, ?_⟩
      rw [show d1 + 21 + 4 * 3740 - 1 + 1 = d1 + 21 + 4 * 3740 by omega,
        show d2 + 21 + 4 * 3740 - 1 + 1 = d2 + 21 + 4 * 3740 by omega]
      exact ⟨by rw [q1]; decide, by rw [q2]; decide, e1, e2, hlc, hpe, hmc, c1, c2⟩
    | succ j ih =>
      intro hj
      obtain ⟨t1, t2, hS1, n1, n2, l1, l2, hlc, hpe, hmc, c1, c2⟩ := ih (by omega)
      obtain ⟨H, hdn⟩ := HM j (by omega)
      obtain ⟨hlt, hw⟩ := hwait j (by omega)
      have h15 : (WL (liveSponge F) ext g r).st (t1 + 1 + 72) = 15#5 := (lcmds_blk hW1 (cl_lfeed (liveSponge F) ext g r)
        (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g)
        (cl_busy dom F ext g r) t1 n1 l1).2.1
      have hsd := cl_sd x F ext g r (t1 + 1 + 72) (D1 j) (D2 j) (E1 j) h15 (by rw [hS1]; exact hlt) H
      obtain ⟨-, -, -, hwc, -, -, -, -, hsucc⟩ := stage_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
        (by rw [c1, c2]) (D1 j) (D2 j) (E1 j) H hsd (fun v a b => hw v (by rw [← hS1]; exact a) (by
          have := H.hde; omega))
      have h16 : (WL (liveSponge F) ext g r).st (E1 j) = 16#5 := hwc (E1 j) (by rw [hS1]; exact hlt) (Nat.le_refl _)
      have h17 : (WL (liveSponge F) ext g r).st (E1 j + 1) = 17#5 := by
        rw [w_st16 hW1 (E1 j) h16]
        have : lr_doneR (LR (lxL (liveSponge F) ext g r) (E1 j)) = true := hdn
        rw [this]; rfl
      obtain ⟨HH, s1, s2, hx⟩ := hsucc h17
      have hcl := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) HH).1
      have hL1 : 1 ≤ 4 * tL x (D1 j) (D2 j) (E1 j) := by
        have := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) HH).2.1; omega
      rcases hx with ⟨-, -, o3, -⟩ | ⟨v1, v2, -, hlv, pe2, mc2, c1', c2'⟩
      · rw [c2] at o3; omega
      · refine ⟨E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1,
          D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1, ?_, ?_, ?_, ?_⟩
        · show _ = E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72
          rw [hcl]; omega
        · have := s1 (4 * tL x (D1 j) (D2 j) (E1 j) - 1) (by omega)
          rw [show E1 j + 1 + (4 * tL x (D1 j) (D2 j) (E1 j) - 1) =
            E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1 by omega] at this
          rw [this]; decide
        · have := s2 (4 * tL x (D1 j) (D2 j) (E1 j) - 1) (by omega)
          rw [show D2 j + (E1 j - D1 j) + 1 + (4 * tL x (D1 j) (D2 j) (E1 j) - 1) =
            D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1 by omega] at this
          rw [this]; decide
        · rw [show E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1 + 1 = E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) by
            omega, show D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) - 1 + 1 =
            D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) by omega]
          exact ⟨v1, v2, hlv, pe2, mc2, by rw [c1', c1], by rw [c2', c2]⟩
  -- `RunH` of every run
  intro j hj
  obtain ⟨t1, t2, hS1, n1, n2, l1, l2, hlc, hpe, hmc, c1, c2⟩ := hinv j hj
  obtain ⟨H, hdn⟩ := HM j hj
  obtain ⟨hlt, hw⟩ := hwait j hj
  have h15 : (WL (liveSponge F) ext g r).st (t1 + 1 + 72) = 15#5 := (lcmds_blk hW1 (cl_lfeed (liveSponge F) ext g r)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g)
    (cl_busy dom F ext g r) t1 n1 l1).2.1
  have hsd := cl_sd x F ext g r (t1 + 1 + 72) (D1 j) (D2 j) (E1 j) h15 (by rw [hS1]; exact hlt) H
  obtain ⟨-, hpre, -⟩ := stage_cl x busy F hS hO ext g r t1 t2 n1 n2 l1 l2 hlc hpe hmc
    (by rw [c1, c2]) (D1 j) (D2 j) (E1 j) H hsd (fun v a b => hw v (by rw [← hS1]; exact a) (by
      have := H.hde; omega))
  exact ⟨hpre, H.hd1, H.hd2, H.hn, H.hde, H.hidle, H.hfirst, H.hlast, H.hep, hdn⟩

set_option maxHeartbeats 8000000 in
/-- `sig_out_agree` FOR THE CLOSED MODEL WITH THE LAYER FEEDER, WITHOUT `LCmdPre`: OutAgree's theorem at
    `ext := extL (liveSponge F) ext g r` (the closed component of `clR` is `coR` on it), its `RunH` from `runs_cl`. -/
theorem sig_out_agree_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (D1 D2 E1 : Nat → Nat)
    (HM : ∀ j, j ≤ 2 → RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
      lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
      x.outReady.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)) :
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
        (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5)) := by
  have H := runs_cl x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn hbase D1 D2 E1 HM hord0 hnext
  have hep' : EPre (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (dE (extL (liveSponge F) ext g r) g)
      (topW x) (topE x) d1 d2 := by
    rw [dE_extL]; exact hep
  exact Sparkle.IP.PQC.Proof.OutAgree.sig_out_agree x busy F hS hO hn17 (extL (liveSponge F) ext g r) g r d1 d2 hep'
    hx1 hx2 hn D1 D2 E1 H hord0 hnext hr

set_option maxHeartbeats 8000000 in
/-- THE FIRST SIGN (`nexit = 0` on both sides): `sig_out_agree_cl` with `hbase` discharged (LayFirstE's
    `lcmds_first`: no layer command before the first `F_W` exit). -/
theorem sig_out_agree_cl0 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn1 : nexit (WL (liveSponge F) ext g r) d1 = 0) (hn2 : nexit (topW x) d2 = 0)
    (D1 D2 E1 : Nat → Nat)
    (HM : ∀ j, j ≤ 2 → RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
      lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
      x.outReady.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)) :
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
        (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5)) := by
  have hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2 := by rw [hn1, hn2]
  have hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) := by
    rw [Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r))
        (cl_lfeed (liveSponge F) ext g r) (cl_busy dom F ext g r) d1 hn1 hx1,
      Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (top_seqOK x) (Sparkle.IP.PQC.Proof.TopLayFeed.top_lfeed x)
        (Sparkle.IP.PQC.Proof.LayBase.top_busy x busy F hS hO) d2 hn2 hx2]
  have H := runs_cl x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn hbase D1 D2 E1 HM hord0 hnext
  have hep' : EPre (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (dE (extL (liveSponge F) ext g r) g)
      (topW x) (topE x) d1 d2 := by
    rw [dE_extL]; exact hep
  exact Sparkle.IP.PQC.Proof.OutAgree.sig_out_agree x busy F hS hO hn17 (extL (liveSponge F) ext g r) g r d1 d2 hep'
    hx1 hx2 hn D1 D2 E1 H hord0 hnext hr

end Sparkle.IP.PQC.Proof.LaySig

#print axioms Sparkle.IP.PQC.Proof.LaySig.cl_sd
#print axioms Sparkle.IP.PQC.Proof.LaySig.runs_cl
#print axioms Sparkle.IP.PQC.Proof.LaySig.sig_out_agree_cl
#print axioms Sparkle.IP.PQC.Proof.LaySig.sig_out_agree_cl0
