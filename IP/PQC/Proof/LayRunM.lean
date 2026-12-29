/-
  IP.PQC.Proof.LayRunM — LayNextCl's `RunM` CONSTRUCTED for one stage, top vs the closed model with the layer feeder
  (notes/pqc/shared-sponge.md, section 15.35, item 3).

  `runm_cl`: at the `j`-th `LD_L` entries `t1 + 1` / `t2 + 1` of a sign with LayNextCl's stage invariant (equal
  command lists, `PEqC`, equal `mCur`, equal `lyc`), and in addition EQUAL completion counts `lnd` and `EPre` at the
  entries, and the FIRST `L_W` exits `c1` / `c2` after the two `L_S` cycles `t + 1 + 72` (each side waits in `L_W`
  over `(t + 1 + 72, c]` and is not in `L_W` at `c + 1`; by LayRunPair's `first_exit` this is only the existence of
  the exits):
  * the blocks are equal and the lists after `L_S` are equal (as in `stage_cl` (a)), so `LCmdPre` holds up to
    `c1 + 1` / any top bound (LayFeed's `lcmdpre_after`, the closed model waits in `L_W` over `(L_S, c1]`);
  * `EPre` extends from the entries to the exits (no `IDLE` over `LD_L`, `L_S`, `L_W`, LayRunPair's `epre_ext`);
  * the layer is idle over `LD_L` (busy only in `L_W`), so the counts at the `L_S` cycles are those at the entries;
  * LayRunPair's `run_pair_x` gives the matched completions: the closed run's last completion `d1`, the top's `d2`
    with the same `lnd`, `d2 + (c1 - d1) = c2`.
  Result: `RunM d1 d2 c1` (its `EPre` up to `c1` / `d2 + (c1 - d1) = c2`), `d1` after the closed `L_S`, the timing,
  equal `lnd` just after the exits and `EPre` up to the exits. Nothing after the exits is used.
-/
import IP.PQC.Proof.LaySig
import IP.PQC.Proof.LayRunPair

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayRunM

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE top_seqE ded_seqE)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD topD top_seqDOK)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 tSeq seq_units)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_ffeed)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV LSt lState)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR lr_doneR lr_failR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre lDn lnd R)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.LayStage (lblk_top lblk_cl)
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok ded_hyps_live)
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)
open Sparkle.IP.PQC.Proof.LayBase (cl_busy top_busy)
open Sparkle.IP.PQC.Proof.LayNext
open Sparkle.IP.PQC.Proof.LayNextCl
open Sparkle.IP.PQC.Proof.LayRunPair

variable {dom : DomainConfig}

/-- No port completion of the closed model's layer outside `L_W` (the layer is busy only in `L_W`). -/
theorem nodn_cl (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t : Nat) (h : lr_stR (LR (lxL (liveSponge F) ext g r) t) = 0#5) :
    lDn (lxL (liveSponge F) ext g r t) = false := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eLL (liveSponge F) ext g r)
  obtain ⟨hWl, -, -, -, -⟩ := ded_hyps_live dom F (eLL (liveSponge F) ext g r)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxL (liveSponge F) ext g r) _ _ _ _ hE hG hP hN
    oE oG oP oN hWl (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  exact Sparkle.IP.PQC.Proof.LayerRun.idle_nodn (lxL (liveSponge F) ext g r) _ hok t h

/-- No port completion of the top's layer while it is idle. -/
theorem nodn_top (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) (t : Nat)
    (h : lr_stR (LR (lInAt (lI0 x)) t) = 0#5) : lDn (lInAt (lI0 x) t) = false := by
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  exact Sparkle.IP.PQC.Proof.LayerRun.idle_nodn (lInAt (lI0 x)) F hok2 t h

theorem nodn_cl16 (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t : Nat) (h : (WL (liveSponge F) ext g r).st t ≠ 16#5) :
    lDn (lxL (liveSponge F) ext g r t) = false :=
  nodn_cl dom F ext g r t (Classical.byContradiction fun c => h (cl_busy dom F ext g r t c))

theorem nodn_top16 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) (t : Nat)
    (h : (topW x).st t ≠ 16#5) : lDn (lInAt (lI0 x) t) = false :=
  nodn_top x busy F hS hO t (Classical.byContradiction fun c => h (top_busy x busy F hS hO t c))

set_option maxHeartbeats 8000000 in
/-- `RunM` CONSTRUCTED FOR ONE STAGE (see the header). -/
theorem runm_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t1 t2 : Nat)
    (n1 : (WL (liveSponge F) ext g r).st t1 ≠ 14#5) (n2 : (topW x).st t2 ≠ 14#5)
    (l1 : (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5) (l2 : (topW x).st (t2 + 1) = 14#5)
    (hlc : lcmds (lxL (liveSponge F) ext g r) (t1 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1))
    (hpe : PEqC x F ext g r (t1 + 1) (t2 + 1))
    (hmc : mcL (liveSponge F) ext g r (t1 + 1) = mcT x (t2 + 1))
    (hly : lyc (WL (liveSponge F) ext g r) (t1 + 1) = lyc (topW x) (t2 + 1))
    (hnd : lnd (lxL (liveSponge F) ext g r) (t1 + 1) = lnd (lInAt (lI0 x)) (t2 + 1))
    (hepu : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) (t1 + 1) (t2 + 1))
    (c1 c2 : Nat) (hc1 : t1 + 1 + 72 < c1)
    (hw1 : ∀ v, t1 + 1 + 72 < v → v ≤ c1 → (WL (liveSponge F) ext g r).st v = 16#5)
    (hx1 : (WL (liveSponge F) ext g r).st (c1 + 1) ≠ 16#5)
    (hc2 : t2 + 1 + 72 < c2) (hw2 : ∀ v, t2 + 1 + 72 < v → v ≤ c2 → (topW x).st v = 16#5)
    (hx2 : (topW x).st (c2 + 1) ≠ 16#5) :
    ∃ d1 d2, RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 c1 ∧ t1 + 1 + 72 < d1 ∧
      d2 + (c1 - d1) = c2 ∧
      lnd (lxL (liveSponge F) ext g r) (c1 + 1) = lnd (lInAt (lI0 x)) (c2 + 1) ∧
      EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) c1 c2 := by
  -- the wiring of both sides
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have hl1 := cl_lfeed (liveSponge F) ext g r
  have hl2 := top_lfeed x
  have hb1 := cl_busy dom F ext g r
  have hb2 := top_busy x busy F hS hO
  have hs1 := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g
  have hs2 := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  -- (1) the block of this stage (as in `stage_cl`)
  have p1 := w_into14 hW1 t1 n1 l1
  have p2 := w_into14 hW2 t2 n2 l2
  have hpe' : PEq (WL (liveSponge F) ext g r) (topW x) (DL (liveSponge F) ext g r) (topD x) (FL (liveSponge F) ext g r) (topF x)
      (GL (liveSponge F) ext g r) (topG x) (xDL (liveSponge F) ext g r) (inAt (iD x))
      (dE (eLL (liveSponge F) ext g r) g) (topE x) (t1 + 1) (t2 + 1) := by
    rw [dE_extG, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact hpe
  have hblk : lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r) (GL (liveSponge F) ext g r)
        (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t1 + 1)) =
      lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t2 + 1)) :=
    blk_of_peq hW1 hW2 (ded_seqE (liveSponge F) (eLL (liveSponge F) ext g r) g) (top_seqE x)
      (mfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed x)
      (ded_ffeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g) (top_ffeed x) hs1 hs2 t1 t2 p1 p2 l1 l2 hpe' hmc
      (by unfold lyB; rw [hly])
  obtain ⟨hk1, h72c, h73c⟩ := lcmds_blk hW1 hl1 hs1 hb1 t1 n1 l1
  obtain ⟨hk2, h72t, h73t⟩ := lcmds_blk hW2 hl2 hs2 hb2 t2 n2 l2
  have hA : lcmds (lxL (liveSponge F) ext g r) (t1 + 1 + 73) = lcmds (lInAt (lI0 x)) (t2 + 1 + 73) := by
    rw [hk1, hk2, hlc, lblk_cl dom F ext g r t1 n1 l1, lblk_top x busy F hS hO t2 n2 l2, hblk]
  -- (2) `LCmdPre` up to the exits
  have hqc : ∀ u, t1 + 1 + 73 ≤ u → u < c1 + 1 → (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧
      (WL (liveSponge F) ext g r).st u ≠ 15#5 := fun u a b => by
    rw [hw1 u (by omega) (by omega)]; exact ⟨by decide, by decide⟩
  have hpre : LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (c1 + 1) c2 := lcmdpre_after hW1 hl1 hb1 c2 hA hqc
  have hext : LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) c1 c2 :=
    Sparkle.IP.PQC.Proof.RunAlign.lcmdpre_mono hpre (by omega) (Nat.le_refl _)
  -- (3) `EPre` up to the exits
  obtain ⟨Hc, -⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW1 hs1 t1 n1 l1
  obtain ⟨Ht, -⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW2 hs2 t2 n2 l2
  have st1 : ∀ v, t1 + 1 ≤ v → v ≤ c1 → (WL (liveSponge F) ext g r).st v = 14#5 ∨
      (WL (liveSponge F) ext g r).st v = 15#5 ∨ (WL (liveSponge F) ext g r).st v = 16#5 := by
    intro v a b
    by_cases c : v ≤ t1 + 1 + 71
    · left; have := (Hc (v - (t1 + 1)) (by omega)).st; rwa [show t1 + 1 + (v - (t1 + 1)) = v by omega] at this
    · by_cases d : v = t1 + 1 + 72
      · right; left; rw [d]; exact h72c
      · right; right; exact hw1 v (by omega) b
  have st2 : ∀ v, t2 + 1 ≤ v → v ≤ c2 → (topW x).st v = 14#5 ∨ (topW x).st v = 15#5 ∨ (topW x).st v = 16#5 := by
    intro v a b
    by_cases c : v ≤ t2 + 1 + 71
    · left; have := (Ht (v - (t2 + 1)) (by omega)).st; rwa [show t2 + 1 + (v - (t2 + 1)) = v by omega] at this
    · by_cases d : v = t2 + 1 + 72
      · right; left; rw [d]; exact h72t
      · right; right; exact hw2 v (by omega) b
  have hepc : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) c1 c2 :=
    epre_ext hepu (by omega) (by omega)
      (fun v a b => by rcases st1 v a (by omega) with h | h | h <;> rw [h] <;> decide)
      (fun v a b => by rcases st2 v a (by omega) with h | h | h <;> rw [h] <;> decide)
  have hepX : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) c1 c2 := by
    rw [dE_extO, dE_extL]; exact hepc
  -- (4) the counts at the `L_S` cycles
  have hn1 : lnd (lxL (liveSponge F) ext g r) (t1 + 1 + 72) = lnd (lxL (liveSponge F) ext g r) (t1 + 1) :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_cl16 dom F ext g r t (by
      rcases st1 t a (by omega) with h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · exfalso; have := (Hc (t - (t1 + 1)) (by omega)).st
        rw [show t1 + 1 + (t - (t1 + 1)) = t by omega, h] at this; exact absurd this (by decide)))
  have hn2 : lnd (lInAt (lI0 x)) (t2 + 1 + 72) = lnd (lInAt (lI0 x)) (t2 + 1) :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_top16 x busy F hS hO t (by
      have := (Ht (t - (t2 + 1)) (by omega)).st
      rw [show t2 + 1 + (t - (t2 + 1)) = t by omega] at this; rw [this]; decide))
  -- (5) the matched completions
  obtain ⟨d1, d2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ :=
    run_pair_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (t1 + 1 + 72) c1
      (t2 + 1 + 72) c2 hc1 h72c hw1 hx1 hc2 h72t hw2 hx2 hext hepX (by rw [hn2]; exact hn1.trans hnd)
  have hepM : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) c1 (d2 + (c1 - d1)) := by
    rw [q9]; exact hepX
  refine ⟨d1, d2, ⟨q3, q7, q8, q2, q10, fun u a b => q11 u (by omega) b, q4, hepM⟩, q1, q9, ?_, hepc⟩
  rw [Sparkle.IP.PQC.Proof.LayerRun.lnd_succ, Sparkle.IP.PQC.Proof.LayerRun.lnd_succ, nodn_cl dom F ext g r c1 q10,
    nodn_top x busy F hS hO c2 q12]
  exact congrArg (· + _) q13

end Sparkle.IP.PQC.Proof.LayRunM

#print axioms Sparkle.IP.PQC.Proof.LayRunM.nodn_cl
#print axioms Sparkle.IP.PQC.Proof.LayRunM.nodn_top
#print axioms Sparkle.IP.PQC.Proof.LayRunM.runm_cl
