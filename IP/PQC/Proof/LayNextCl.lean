/-
  IP.PQC.Proof.LayNextCl — THE `LD_L` STAGES OF ONE SIGN, BLOCK BY BLOCK, top vs the closed model
  (notes/pqc/shared-sponge.md, section 15.34, items 4-6).

  1. `first_inv_cl`: at the `k`-th `F_W` exits (from `EPre` up to the exits, the exit rank, `nTIn = 17`, `hbase`): at
     the first `LD_L` entries `u = d + 21 + 4 * 3740` the command lists are equal, the layer-independent entry data
     agree (`PEqC`: key window, offer history, tree / leaf for EVERY layer index (`dig_first`), `h`, `bk` (`bk_eq`),
     `cap`), `mCur` agree (FORS's public key) and the count `lyc` is 0 on both sides.
  2. `stage_cl` (ONE STAGE): from such an invariant at the `j`-th entries and the matched completions of the run that
     follows (`RunM`: `RunH` WITHOUT its `LCmdPre` and without `done`), with the closed model's run order (it waits in
     `L_W` from just after its `L_S` up to its last completion `d1`, `d1` after the `L_S`): the lists after the block
     are equal, `LCmdPre` holds up to the completions (from the lists, not assumed), the top also waits in `L_W` from
     its `L_S` up to its result cycle (from the equal lists: no command in between), both sequencers take the same
     step out of `L_W` (to `CP_L` on `done`, to 19 on `fail`), the lists are equal there, and after a successful run
     `RunH` holds, both copy `CP_L` and either both are in `OUT` (`lyc = 2 mod 4`) or both enter the next `LD_L` with
     the invariant again: equal lists, `PEqC` (`ent_hold`, `peq_hold`), `mCur` = the two layer roots, EQUAL
     (`layer_result_x`'s `lOutR`), counts + 1. The next block's data use only results completed before its entry.
  3. `sign_cl` / `hbase_next_cl2`: from the first stage, by induction over the stages (at most three: the count is
     the stage index and `OUT` comes at count 2), up to the next `F_W` exits `E1` / `E2` (no exit in between):
     after a failed run (state 19) or `OUT` (18) neither side reaches `CP_R` .. `CP_L` before its next exit
     (`no_lay_after`), so the lists at `E + 1` are equal, and `LCmdPre` holds up to the completions of every layer run
     of the sign. The hypothesis on the runs is per closed `L_S` cycle in the sign: the matched completions exist
     (`RunM`) and the closed model waits for them; the NUMBER of stages is not assumed, it is derived (the top enters
     an `LD_L` exactly when the closed model does). `next_stage_cl2`: the first stage of sign `k + 1` without LayBase's
     `hlen` / `hlater`.
-/
import IP.PQC.Proof.LayNext

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayNextCl

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE top_seqE ded_seqE)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD topD top_seqDOK)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 tSeq)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_ffeed)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fState)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV LSt lState)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR lr_doneR lr_failR lr_okR lr_rootR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre lDn lnd R)
open Sparkle.IP.PQC.Proof.LayerResult (lOutR)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 itn)
open Sparkle.IP.PQC.Proof.ForsFeed (GS)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.LayStage (lblk_top lblk_cl)
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok ded_hyps_live)
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)
open Sparkle.IP.PQC.Proof.LayFirstE (in1217 first_ent_cl first_stage_cle cl_kstep top_kstep dE_extG1)
open Sparkle.IP.PQC.Proof.LayBase (cl_busy top_busy)
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL cpl_next_x lyc_hold)
open Sparkle.IP.PQC.Proof.LayNext

variable {dom : DomainConfig}

/-! ## 1. Definitions and the first stage -/

/-- `PEq` for the closed model `clR (liveSponge F) ext g r` (offers `dE ext g`) vs the top. -/
abbrev PEqC (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (u1 u2 : Nat) : Prop :=
  PEq (WL (liveSponge F) ext g r) (topW x) (DL (liveSponge F) ext g r) (topD x) (FL (liveSponge F) ext g r) (topF x)
    (GL (liveSponge F) ext g r) (topG x) (xDL (liveSponge F) ext g r) (inAt (iD x)) (dE ext g) (topE x) u1 u2

/-- THE MATCHED COMPLETIONS OF ONE LAYER RUN: CopyLNext's `RunH` without its `LCmdPre` (`hext`) and without the
    layer's `done` (`hdone`): the completions `d1` / `d2` with the same `lnd`, the closed run's result cycle `e1`
    (its first idle cycle after `d1`), `EPre` up to the result cycles. -/
structure RunM (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat) : Prop where
  hd1 : lDn (lxX (liveSponge F) ext g d1) = true
  hd2 : lDn (lInAt (lI0 x) d2) = true
  hn : lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2
  hde : d1 < e1
  hidle : lr_stR (R (lxX (liveSponge F) ext g) e1) = 0#5
  hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxX (liveSponge F) ext g) u) ≠ 0#5
  hlast : ∀ u, d1 < u → u < e1 → lDn (lxX (liveSponge F) ext g u) = false
  hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1))

/-- Equal register outputs give equal roots. -/
theorem root_out {s s' : LSt} (h : lOutR s = lOutR s') : rootOfS s = rootOfS s' := by
  have o : lr_okR s = lr_okR s' := congrArg (fun p => p.2.2.2.1) h
  have m : DigestStep.vmux (lr_okR s) (lr_rootR s) 0#160 = DigestStep.vmux (lr_okR s') (lr_rootR s') 0#160 :=
    congrArg (fun p => p.2.2.2.2.2.1) h
  unfold rootOfS
  rw [← o]
  cases c : lr_okR s
  · simp only [Bool.false_eq_true, ite_false]
  · rw [← o, c] at m
    simp only [DigestStep.vmux, ite_true] at m
    simp only [ite_true]; rw [m]

theorem top_bk0 (x : TIn dom) : (topD x).bk 0 = 0#4 := by
  show (tSeq x).bkR.val 0 = 0#4
  rw [← (Sparkle.IP.PQC.Proof.TopHistView.hv_same x _).2.2.2.2.2.1]
  exact (Sparkle.IP.PQC.Proof.TopHistView.hv_run x 0).2.1

set_option maxHeartbeats 4000000 in
/-- THE INVARIANT AT THE FIRST `LD_L` ENTRIES OF A SIGN (see the header, item 1). -/
theorem first_inv_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1)) :
    (WL (liveSponge F) ext g r).st (u1 - 1) = 13#5 ∧ (topW x).st (u2 - 1) = 13#5 ∧
    (WL (liveSponge F) ext g r).st u1 = 14#5 ∧ (topW x).st u2 = 14#5 ∧
    lcmds (lxL (liveSponge F) ext g r) u1 = lcmds (lInAt (lI0 x)) u2 ∧
    PEqC x F ext g r u1 u2 ∧ mcL (liveSponge F) ext g r u1 = mcT x u2 ∧
    lyc (WL (liveSponge F) ext g r) u1 = 0 ∧ lyc (topW x) u2 = 0 := by
  -- the timing (as in `first_ent_cl`)
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extO, dE_extL]; exact hep
  obtain ⟨p1, -, p2, -, f1, f2, -, -, l1, -, l2, -⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
  have hs1 : ∀ t, (WL (liveSponge F) ext g r).st t =
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have pre1 : ∀ w, d1 < w → w < u1 → (WL (liveSponge F) ext g r).st w = 12#5 ∨
      (WL (liveSponge F) ext g r).st w = 13#5 := by
    intro w a b
    by_cases c : w < d1 + 21
    · left; rw [hs1, show w = d1 + 1 + (w - d1 - 1) by omega]; exact p1 (w - d1 - 1) (by omega)
    · right; rw [hs1, show w = d1 + 21 + (w - d1 - 21) by omega]; exact f1 (w - d1 - 21) (by omega)
  have pre2 : ∀ w, d2 < w → w < u2 → (topW x).st w = 12#5 ∨ (topW x).st w = 13#5 := by
    intro w a b
    by_cases c : w < d2 + 21
    · left; rw [show w = d2 + 1 + (w - d2 - 1) by omega]; exact p2 (w - d2 - 1) (by omega)
    · right; rw [show w = d2 + 21 + (w - d2 - 21) by omega]; exact f2 (w - d2 - 21) (by omega)
  have q1 : (WL (liveSponge F) ext g r).st (u1 - 1) = 13#5 := by
    rw [hs1, show u1 - 1 = d1 + 21 + (4 * 3740 - 1) by omega]; exact f1 _ (by omega)
  have q2 : (topW x).st (u2 - 1) = 13#5 := by
    rw [show u2 - 1 = d2 + 21 + (4 * 3740 - 1) by omega]; exact f2 _ (by omega)
  have e1 : (WL (liveSponge F) ext g r).st u1 = 14#5 := by
    have := l1 0 (by omega); rw [show d1 + 21 + 4 * 3740 + 0 = u1 by omega] at this; rw [hs1]; exact this
  have e2 : (topW x).st u2 = 14#5 := by
    have := l2 0 (by omega); rw [show d2 + 21 + 4 * 3740 + 0 = u2 by omega] at this; exact this
  -- the wiring of both sides
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (E1L (liveSponge F) ext g r) g)
  have okd : DigestModel.RunOK (xDL (liveSponge F) ext g r) F :=
    DigestModel.ded_runOK (xDf (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (svcF dom (liveSponge F) F (E1L (liveSponge F) ext g r) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (E1L (liveSponge F) ext g r) g dom F)
  have hep1 : EPre (WL (liveSponge F) ext g r) (dE (E1L (liveSponge F) ext g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extG1, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact hep
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO (E1L (liveSponge F) ext g r) g d1 d2 hep1
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  -- the entry data of `first_ent_cl`
  obtain ⟨heo, hkw, -, -, -, hhi, hcp⟩ :=
    first_ent_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 hu1 hu2 hep hx1 hx2 hn
  -- the digest for every layer index
  obtain ⟨htr, hlf⟩ := dig_first hW1 hW2
    (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (top_dfeed x)
    (ded_ffeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g) (top_ffeed x)
    (ded_digOK_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x)
    okd (Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO)
    d1 d2 u1 u2 hc hx1 hx2 hn (by omega) (by omega) pre1 pre2
  -- `bk`
  have heo' : eoff (WL (liveSponge F) ext g r) (dE (eLL (liveSponge F) ext g r) g) u1 = eoff (topW x) (topE x) u2 := by
    rw [dE_extG, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact heo
  have hbk : (DL (liveSponge F) ext g r).bk u1 = (topD x).bk u2 :=
    bk_eq hW1 hW2 (ded_seqE (liveSponge F) (eLL (liveSponge F) ext g r) g) (top_seqE x)
      (ded_seqDOK (liveSponge F) (eLL (liveSponge F) ext g r)) (top_seqDOK x) (by rw [top_bk0]; rfl) u1 u2 heo'
  -- `mCur` (`first_stage_cle` with an empty quiet stretch)
  obtain ⟨m1, m2, -, -, -, -⟩ := first_stage_cle x busy F hS hO hn17 ext g r d1 d2 u1 u2 (u1 + 73) (u2 + 73) hu1 hu2
    hep hx1 hx2 hn hbase (fun u a b => absurd b (by omega))
  -- the counts
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  have ly1 : lyc (WL (liveSponge F) ext g r) u1 = 0 := by
    have z := Sparkle.IP.PQC.Proof.OutSig.lyc_zero hW1 d1 (by rw [hx1'.1]; rfl)
    have h := lyc_hold hW1 d1 (u1 - d1) (fun m hm => by
      by_cases m0 : m = 0
      · subst m0; rw [Nat.add_zero, hx1'.1]; exact ⟨by decide, by decide⟩
      · rcases pre1 (d1 + m) (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
    rw [show d1 + (u1 - d1) = u1 by omega] at h; rw [h, z]
  have ly2 : lyc (topW x) u2 = 0 := by
    have z := Sparkle.IP.PQC.Proof.OutSig.lyc_zero hW2 d2 (by rw [hx2'.1]; rfl)
    have h := lyc_hold hW2 d2 (u2 - d2) (fun m hm => by
      by_cases m0 : m = 0
      · subst m0; rw [Nat.add_zero, hx2'.1]; exact ⟨by decide, by decide⟩
      · rcases pre2 (d2 + m) (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
    rw [show d2 + (u2 - d2) = u2 by omega] at h; rw [h, z]
  -- the lists at the entries
  have hq1 := lcmds_quiet hW1 (cl_lfeed (liveSponge F) ext g r) (cl_busy dom F ext g r) (d1 + 1) (u1 - (d1 + 1))
    (fun m hm => by
      rcases pre1 (d1 + 1 + m) (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
  have hq2 := lcmds_quiet hW2 (top_lfeed x) (top_busy x busy F hS hO) (d2 + 1) (u2 - (d2 + 1))
    (fun m hm => by
      rcases pre2 (d2 + 1 + m) (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
  rw [show d1 + 1 + (u1 - (d1 + 1)) = u1 by omega] at hq1
  rw [show d2 + 1 + (u2 - (d2 + 1)) = u2 by omega] at hq2
  refine ⟨q1, q2, e1, e2, by rw [hq1, hq2, hbase], ⟨hkw, heo, htr, hlf, ?_, hbk, hcp⟩, by rw [m1, m2], ly1, ly2⟩
  rw [LayEnt.hOf0, LayEnt.hOf0] at hhi; exact hhi

/-! ## 2. One stage -/

set_option maxHeartbeats 8000000 in
/-- ONE `LD_L` STAGE AND THE LAYER RUN AFTER IT, top vs closed model (see the header, item 2). -/
theorem stage_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t1 t2 : Nat)
    (n1 : (WL (liveSponge F) ext g r).st t1 ≠ 14#5) (n2 : (topW x).st t2 ≠ 14#5)
    (l1 : (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5) (l2 : (topW x).st (t2 + 1) = 14#5)
    (hlc : lcmds (lxL (liveSponge F) ext g r) (t1 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1))
    (hpe : PEqC x F ext g r (t1 + 1) (t2 + 1))
    (hmc : mcL (liveSponge F) ext g r (t1 + 1) = mcT x (t2 + 1))
    (hly : lyc (WL (liveSponge F) ext g r) (t1 + 1) = lyc (topW x) (t2 + 1))
    (d1 d2 e1 : Nat) (H : RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1)
    (hsd : t1 + 1 + 72 < d1)
    (hw1 : ∀ v, t1 + 1 + 72 < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) :
    lcmds (lxL (liveSponge F) ext g r) (t1 + 1 + 73) = lcmds (lInAt (lI0 x)) (t2 + 1 + 73) ∧
    LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (d1 + 1) (d2 + 1) ∧
    t2 + 1 + 72 ≤ d2 ∧
    (∀ v, t1 + 1 + 72 < v → v ≤ e1 → (WL (liveSponge F) ext g r).st v = 16#5) ∧
    (∀ v, t2 + 1 + 72 < v → v ≤ (d2 + (e1 - d1)) → (topW x).st v = 16#5) ∧
    (WL (liveSponge F) ext g r).st (e1 + 1) = (topW x).st ((d2 + (e1 - d1)) + 1) ∧
    ((WL (liveSponge F) ext g r).st (e1 + 1) = 17#5 ∨ (WL (liveSponge F) ext g r).st (e1 + 1) = 19#5) ∧
    lcmds (lxL (liveSponge F) ext g r) (e1 + 1) = lcmds (lInAt (lI0 x)) ((d2 + (e1 - d1)) + 1) ∧
    ((WL (liveSponge F) ext g r).st (e1 + 1) = 17#5 →
      RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 ∧
      (∀ m, m < (4 * tL x d1 d2 e1) → (WL (liveSponge F) ext g r).st (e1 + 1 + m) = 17#5) ∧
      (∀ m, m < (4 * tL x d1 d2 e1) → (topW x).st ((d2 + (e1 - d1)) + 1 + m) = 17#5) ∧
      (((WL (liveSponge F) ext g r).st (e1 + 1 + (4 * tL x d1 d2 e1)) = 18#5 ∧ (topW x).st ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) = 18#5 ∧
        lyc (topW x) (t2 + 1) % 4 = 2 ∧
        lcmds (lxL (liveSponge F) ext g r) (e1 + 1 + (4 * tL x d1 d2 e1)) = lcmds (lInAt (lI0 x)) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1))) ∨
       ((WL (liveSponge F) ext g r).st (e1 + 1 + (4 * tL x d1 d2 e1)) = 14#5 ∧ (topW x).st ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) = 14#5 ∧
        lyc (topW x) (t2 + 1) % 4 ≠ 2 ∧
        lcmds (lxL (liveSponge F) ext g r) (e1 + 1 + (4 * tL x d1 d2 e1)) = lcmds (lInAt (lI0 x)) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) ∧
        PEqC x F ext g r (e1 + 1 + (4 * tL x d1 d2 e1)) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) ∧
        mcL (liveSponge F) ext g r (e1 + 1 + (4 * tL x d1 d2 e1)) = mcT x ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) ∧
        lyc (WL (liveSponge F) ext g r) (e1 + 1 + (4 * tL x d1 d2 e1)) = lyc (WL (liveSponge F) ext g r) (t1 + 1) + 1 ∧
        lyc (topW x) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) = lyc (topW x) (t2 + 1) + 1))) := by
  -- the wiring of both sides
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have hl1 := cl_lfeed (liveSponge F) ext g r
  have hl2 := top_lfeed x
  have hb1 := cl_busy dom F ext g r
  have hb2 := top_busy x busy F hS hO
  have hs1 := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g
  have hs2 := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  have hsx : ∀ t, (WL (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t := stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (E1L (liveSponge F) ext g r) g)
  have okd : DigestModel.RunOK (xDL (liveSponge F) ext g r) F :=
    DigestModel.ded_runOK (xDf (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (svcF dom (liveSponge F) F (E1L (liveSponge F) ext g r) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (E1L (liveSponge F) ext g r) g dom F)
  -- (1) the block of this stage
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
  -- (2) `LCmdPre` up to the completions, from the lists
  have hqc : ∀ u, t1 + 1 + 73 ≤ u → u < d1 + 1 → (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5 := fun u a b => by
    rw [hw1 u (by omega) (by omega)]; exact ⟨by decide, by decide⟩
  have hpre : LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (d1 + 1) (d2 + 1) := lcmdpre_after hW1 hl1 hb1 (d2 + 1) hA hqc
  -- the layer result at the matched completions
  obtain ⟨⟨hde', -, hout, -, -⟩, ⟨hst1, hst2, hdn, -, hnx⟩, hcm, -⟩ :=
    Sparkle.IP.PQC.Proof.LayResX.layer_result_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 hpre H.hd1 H.hd2 H.hn H.hde
      H.hidle H.hfirst H.hlast H.hep
  have hst1' : ∀ u, d1 < u → u ≤ e1 → (WL (liveSponge F) ext g r).st u = 16#5 := hst1
  have hcm' : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) := hcm
  have hqd : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lxL (liveSponge F) ext g r) (t1 + 1 + 73) := by
    have := lcmds_quiet hW1 hl1 hb1 (t1 + 1 + 73) (d1 + 1 - (t1 + 1 + 73)) (fun m hm => hqc _ (by omega) (by omega))
    rwa [show t1 + 1 + 73 + (d1 + 1 - (t1 + 1 + 73)) = d1 + 1 by omega] at this
  have htl : lcmds (lInAt (lI0 x)) (d2 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1 + 73) := by
    rw [← hcm', hqd, hA]
  -- (3) the top's completion is after its `L_S`, and the top waits in `L_W`
  have hd2s : t2 + 1 + 72 ≤ d2 := by
    apply Classical.byContradiction; intro c
    have := lcmds_len_lt hW2 hl2 hb2 (T := d2 + 1) (w := t2 + 1 + 72) (T' := t2 + 1 + 73) (by omega) (by omega)
      (Or.inr h72t)
    rw [htl] at this; omega
  have hwt : ∀ v, t2 + 1 + 72 < v → v ≤ (d2 + (e1 - d1)) → (topW x).st v = 16#5 := by
    intro v a b
    by_cases c : d2 < v
    · exact hst2 v c b
    · have hq := quiet_of_eq hW2 hl2 hb2 htl
      exact wait_back hW2 (t2 + 1 + 73) (d2 + 1) (hst2 _ (by omega) (by omega))
        (fun w a' b' => (hq w a' b').2) v (by omega) (by omega)
  have hwc : ∀ v, t1 + 1 + 72 < v → v ≤ e1 → (WL (liveSponge F) ext g r).st v = 16#5 := by
    intro v a b
    by_cases c : v ≤ d1
    · exact hw1 v a c
    · exact hst1' v (by omega) b
  -- (4) the step out of `L_W`
  have h16c : (WL (liveSponge F) ext g r).st e1 = 16#5 := hwc e1 (by omega) (Nat.le_refl _)
  have hdf : lr_doneR (LR (lxL (liveSponge F) ext g r) e1) = true ∨ lr_failR (LR (lxL (liveSponge F) ext g r) e1) = true := by
    have hb' : lr_stR (R (lxL (liveSponge F) ext g r) (e1 - 1)) ≠ 0#5 := H.hfirst (e1 - 1) (by omega) (by omega)
    have := Sparkle.IP.PQC.Proof.LayerRun.first_idle_out (R (lxL (liveSponge F) ext g r) (e1 - 1)) ((lxL (liveSponge F) ext g r) (e1 - 1)) hb'
      (by rw [← Sparkle.IP.PQC.Proof.LayerRun.R_succ, show e1 - 1 + 1 = e1 by omega]; exact H.hidle)
    rwa [← Sparkle.IP.PQC.Proof.LayerRun.R_succ, show e1 - 1 + 1 = e1 by omega] at this
  have hstep := w_st16 hW1 e1 h16c
  have h1719 : (WL (liveSponge F) ext g r).st (e1 + 1) = 17#5 ∨ (WL (liveSponge F) ext g r).st (e1 + 1) = 19#5 := by
    rw [hstep]
    by_cases c : lr_doneR (LR (lxL (liveSponge F) ext g r) e1) = true
    · left; simp [c]
    · right
      have f : lr_failR (LR (lxL (liveSponge F) ext g r) e1) = true := by rcases hdf with d | f; exact absurd d c; exact f
      simp [c, f]
  have hle : lcmds (lxL (liveSponge F) ext g r) (e1 + 1) = lcmds (lInAt (lI0 x)) ((d2 + (e1 - d1)) + 1) := by
    have c1 := lcmds_quiet hW1 hl1 hb1 (d1 + 1) (e1 - d1) (fun m hm => by
      rw [hst1' _ (by omega) (by omega)]; exact ⟨by decide, by decide⟩)
    have c2 := lcmds_quiet hW2 hl2 hb2 (d2 + 1) (e1 - d1) (fun m hm => by
      rw [hst2 _ (by omega) (by omega)]; exact ⟨by decide, by decide⟩)
    rw [show d1 + 1 + (e1 - d1) = e1 + 1 by omega] at c1
    rw [show d2 + 1 + (e1 - d1) = (d2 + (e1 - d1)) + 1 by omega] at c2
    rw [c1, c2, hcm']
  -- the counts held over the stage
  obtain ⟨Hc, -⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW1 hs1 t1 n1 l1
  obtain ⟨Ht, -⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW2 hs2 t2 n2 l2
  have lyc1 : lyc (WL (liveSponge F) ext g r) e1 = lyc (WL (liveSponge F) ext g r) (t1 + 1) := by
    have h := lyc_hold hW1 (t1 + 1) (e1 - (t1 + 1)) (fun m hm => by
      by_cases a : m ≤ 71
      · rw [(Hc m a).st]; exact ⟨by decide, by decide⟩
      · by_cases b : m = 72
        · subst b; rw [h72c]; exact ⟨by decide, by decide⟩
        · rw [hwc _ (by omega) (by omega)]; exact ⟨by decide, by decide⟩)
    rwa [show t1 + 1 + (e1 - (t1 + 1)) = e1 by omega] at h
  have lyc2 : lyc (topW x) (d2 + (e1 - d1)) = lyc (topW x) (t2 + 1) := by
    have h := lyc_hold hW2 (t2 + 1) ((d2 + (e1 - d1)) - (t2 + 1)) (fun m hm => by
      by_cases a : m ≤ 71
      · rw [(Ht m a).st]; exact ⟨by decide, by decide⟩
      · by_cases b : m = 72
        · subst b; rw [h72t]; exact ⟨by decide, by decide⟩
        · rw [hwt _ (by omega) (by omega)]; exact ⟨by decide, by decide⟩)
    rwa [show t2 + 1 + ((d2 + (e1 - d1)) - (t2 + 1)) = (d2 + (e1 - d1)) by omega] at h
  refine ⟨hA, hpre, hd2s, hwc, hwt, hnx, h1719, hle, fun hsucc => ?_⟩
  -- (5) after a successful run
  have hdone : lr_doneR (LR (lxL (liveSponge F) ext g r) e1) = true := by
    by_cases c : lr_doneR (LR (lxL (liveSponge F) ext g r) e1) = true
    · exact c
    · exfalso; rw [hstep] at hsucc
      by_cases f : lr_failR (LR (lxL (liveSponge F) ext g r) e1) = true <;> simp [c, f] at hsucc
  have HH : RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 :=
    ⟨hpre, H.hd1, H.hd2, H.hn, H.hde, H.hidle, H.hfirst, H.hlast, H.hep, hdone⟩
  obtain ⟨hcl, -, s1, s2, -, hlyc, c1, c2, -, -, hx⟩ := cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 HH
  have s1' : ∀ m, m < (4 * tL x d1 d2 e1) → (WL (liveSponge F) ext g r).st (e1 + 1 + m) = 17#5 := fun m h => by rw [hsx]; exact s1 m h
  have s2' : ∀ m, m < (4 * tL x d1 d2 e1) → (topW x).st ((d2 + (e1 - d1)) + 1 + m) = 17#5 := s2
  have hL1 : 1 ≤ (4 * tL x d1 d2 e1) := by have := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 HH).2.1; omega
  -- the lists after the copy
  have hlv : lcmds (lxL (liveSponge F) ext g r) (e1 + 1 + (4 * tL x d1 d2 e1)) = lcmds (lInAt (lI0 x)) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) := by
    have c1 := lcmds_quiet hW1 hl1 hb1 (e1 + 1) (4 * tL x d1 d2 e1) (fun m hm => by rw [s1' m hm]; exact ⟨by decide, by decide⟩)
    have c2 := lcmds_quiet hW2 hl2 hb2 ((d2 + (e1 - d1)) + 1) (4 * tL x d1 d2 e1) (fun m hm => by rw [s2' m hm]; exact ⟨by decide, by decide⟩)
    rw [c1, c2, hle]
  have hlyt : lyc (topW x) (d2 + (e1 - d1)) = lyc (topW x) (t2 + 1) := lyc2
  refine ⟨HH, s1', s2', ?_⟩
  rcases hx with ⟨o1, o2, o3⟩ | ⟨a1, a2, -, -, -, -, o3⟩
  · left
    exact ⟨by rw [hsx]; exact o1, o2, by rw [← hlyt]; exact o3, hlv⟩
  · right
    have v1 : (WL (liveSponge F) ext g r).st (e1 + 1 + (4 * tL x d1 d2 e1)) = 14#5 := by rw [hsx]; have := a1 0 (by omega); rwa [Nat.add_zero] at this
    have v2 : (topW x).st ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) = 14#5 := by have := a2 0 (by omega); rwa [Nat.add_zero] at this
    -- the per-side facts from the entry to the next one
    have hm1 : ∀ w, t1 + 1 + 73 ≤ w → w < e1 + 1 + (4 * tL x d1 d2 e1) → (WL (liveSponge F) ext g r).st w = 16#5 ∨ (WL (liveSponge F) ext g r).st w = 17#5 := by
      intro w a b
      by_cases c : w ≤ e1
      · left; exact hwc w (by omega) c
      · right; have := s1' (w - (e1 + 1)) (by omega); rwa [show e1 + 1 + (w - (e1 + 1)) = w by omega] at this
    have hm2 : ∀ w, t2 + 1 + 73 ≤ w → w < (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) → (topW x).st w = 16#5 ∨ (topW x).st w = 17#5 := by
      intro w a b
      by_cases c : w ≤ (d2 + (e1 - d1))
      · left; exact hwt w (by omega) c
      · right; have := s2' (w - ((d2 + (e1 - d1)) + 1)) (by omega); rwa [show (d2 + (e1 - d1)) + 1 + (w - ((d2 + (e1 - d1)) + 1)) = w by omega] at this
    have q1 := ent_hold hW1 hl1 hs1 (mfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (cl_kstep (liveSponge F) (E1L (liveSponge F) ext g r) g) (ded_digOK_F (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g).ld okd
      (ded_ffeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g).hs
      (ded_seqDOK (liveSponge F) (eLL (liveSponge F) ext g r)).bks
      (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g).cps t1 (e1 + 1 + (4 * tL x d1 d2 e1)) n1 l1 (by omega) hm1
    have q2 := ent_hold hW2 hl2 hs2 (Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed x) (top_kstep x)
      (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) (top_dfeed x).ld
      (Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO) (top_ffeed x).hs (top_seqDOK x).bks
      (top_dfeed x).cps t2 ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) n2 l2 (by omega) hm2
    have pe2 := peq_hold hpe' q1 q2
    -- `mCur`: the two roots
    have h16t : (topW x).st (d2 + (e1 - d1)) = 16#5 := hwt _ (by omega) (Nat.le_refl _)
    have hdt : lr_doneR (LR (lInAt (lI0 x)) (d2 + (e1 - d1))) = true := by
      rw [Sparkle.IP.PQC.Proof.SeqGen.lR_top, ← hdn]; exact hdone
    have mc1 := mc_cpl hl1 e1 (4 * tL x d1 d2 e1) h16c hdone s1'
    have mc2 := mc_cpl hl2 (d2 + (e1 - d1)) (4 * tL x d1 d2 e1) h16t hdt s2'
    have hroot : rootOfS (LR (lxL (liveSponge F) ext g r) e1) = rootOfS (LR (lInAt (lI0 x)) (d2 + (e1 - d1))) := by
      rw [Sparkle.IP.PQC.Proof.SeqGen.lR_top]; exact root_out hout
    refine ⟨v1, v2, by rw [← hlyt]; exact o3, hlv, ?_, by rw [mc1, mc2, hroot], ?_, ?_⟩
    · have pe3 := pe2
      rw [dE_extG, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL] at pe3
      exact pe3
    · rw [c1, lyc1]
    · rw [c2, hlyt]

/-! ## 3. The stages of one sign -/

section Quiet

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {Fd : FdS} {G : GS}
  {mc : Nat → BitVec 160} {xD : Nat → DigestModel.DInV} {xf : Nat → ForsModel.FInV}

/-- AFTER THE LAST STAGE (any configuration): from a cycle `a` outside `CP_R` .. `CP_L`, reached from `u` through
    those states only, up to the next `F_W` exit `E` (no exit in `[u, E)`): `a <= E`, no state of `CP_R` .. `CP_L` on
    `[a, E]` (`no_lay_after`), so the command list at `E + 1` is the one at `a`. -/
theorem quiet_after (hW : SeqOK W kx lx) (hl : LFeed W D Fd G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (u a E : Nat) (hE : isExit W E = true)
    (hnx : ∀ t, u ≤ t → t < E → isExit W t = false) (hua : u ≤ a) (huE : u ≤ E)
    (hr : ∀ w, u ≤ w → w < a → in1217 (W.st w) = true) (ht : in1217 (W.st a) = false) :
    a ≤ E ∧ lcmds lx (E + 1) = lcmds lx a ∧ ∀ s, a ≤ s → s ≤ E → in1217 (W.st s) = false := by
  have hE' := hE
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hE'
  have haE : a ≤ E := by
    apply Classical.byContradiction; intro c
    have := hr E huE (by omega); rw [hE'.1] at this; exact absurd this (by decide)
  have hq : ∀ s, a ≤ s → s ≤ E → in1217 (W.st s) = false := by
    intro s a1 a2
    have := no_lay_after hW a ht (s - a) (fun m hm => hnx (a + m) (by omega) (by omega))
    rwa [show a + (s - a) = s by omega] at this
  refine ⟨haE, ?_, hq⟩
  have := lcmds_quiet hW hl hb a (E + 1 - a) (fun m hm => by
    have h := hq (a + m) (by omega) (by omega)
    have k : ∀ s : BitVec 5, in1217 s = false → s ≠ 14#5 ∧ s ≠ 15#5 := by decide +kernel
    exact k _ h)
  rwa [show a + (E + 1 - a) = E + 1 by omega] at this

end Quiet

/-- THE INVARIANT AT THE `j`-th `LD_L` ENTRIES `t1 + 1` / `t2 + 1` of a sign whose first entries are `u1` / `u2`:
    the entries, equal command lists before them, `PEqC`, equal `mCur`, the count `j` on both sides, and only
    `CP_R` .. `CP_L` states since the first entries. -/
structure SInv (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (u1 u2 j t1 t2 : Nat) : Prop where
  n1 : (WL (liveSponge F) ext g r).st t1 ≠ 14#5
  n2 : (topW x).st t2 ≠ 14#5
  l1 : (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5
  l2 : (topW x).st (t2 + 1) = 14#5
  lc : lcmds (lxL (liveSponge F) ext g r) (t1 + 1) = lcmds (lInAt (lI0 x)) (t2 + 1)
  pe : PEqC x F ext g r (t1 + 1) (t2 + 1)
  mc : mcL (liveSponge F) ext g r (t1 + 1) = mcT x (t2 + 1)
  c1 : lyc (WL (liveSponge F) ext g r) (t1 + 1) = j
  c2 : lyc (topW x) (t2 + 1) = j
  u1t : u1 ≤ t1 + 1
  u2t : u2 ≤ t2 + 1
  r1 : ∀ w, u1 ≤ w → w ≤ t1 + 1 → in1217 ((WL (liveSponge F) ext g r).st w) = true
  r2 : ∀ w, u2 ≤ w → w ≤ t2 + 1 → in1217 ((topW x).st w) = true

set_option maxHeartbeats 8000000 in
/-- THE STAGES OF ONE SIGN, BY INDUCTION (see the header, item 3). From the invariant at the `j`-th entries, up to the
    next `F_W` exits `E1` / `E2`: the lists at `E + 1` are equal, and `LCmdPre` holds up to the completions of every
    layer run whose closed `L_S` is at or after this stage's. `Hrun`: every closed `L_S` cycle of the sign has matched
    completions (`RunM`) for which the closed model waits in `L_W`. -/
theorem sign_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (u1 u2 E1 E2 : Nat)
    (hE1 : isExit (WL (liveSponge F) ext g r) E1 = true) (hE2 : isExit (topW x) E2 = true) (hu1 : u1 ≤ E1) (hu2 : u2 ≤ E2)
    (hnx1 : ∀ t, u1 ≤ t → t < E1 → isExit (WL (liveSponge F) ext g r) t = false)
    (hnx2 : ∀ t, u2 ≤ t → t < E2 → isExit (topW x) t = false)
    (Hrun : ∀ s, u1 + 72 ≤ s → s < E1 → (WL (liveSponge F) ext g r).st s = 15#5 →
      ∃ d1 d2 e1, RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 ∧ s < d1 ∧ ∀ v, s < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) :
    ∀ m j t1 t2, j + m = 2 → SInv x F ext g r u1 u2 j t1 t2 →
      lcmds (lxL (liveSponge F) ext g r) (E1 + 1) = lcmds (lInAt (lI0 x)) (E2 + 1) ∧
      ∀ s d1 d2 e1, t1 + 1 + 72 ≤ s → s < E1 → (WL (liveSponge F) ext g r).st s = 15#5 → RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 → s < d1 →
        (∀ v, s < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) → LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (d1 + 1) (d2 + 1) := by
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have hl1 := cl_lfeed (liveSponge F) ext g r
  have hl2 := top_lfeed x
  have hb1 := cl_busy dom F ext g r
  have hb2 := top_busy x busy F hS hO
  have hs1 := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g
  have hs2 := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  have k11 : in1217 11#5 = false := by decide
  have k14 : in1217 14#5 = true := by decide
  have k15 : in1217 15#5 = true := by decide
  have k16 : in1217 16#5 = true := by decide
  have k17 : in1217 17#5 = true := by decide
  have k18 : in1217 18#5 = false := by decide
  have k19 : in1217 19#5 = false := by decide
  have hE1' := hE1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hE1'
  have hE2' := hE2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hE2'
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro j t1 t2 hjm I
  -- the phase of this stage
  obtain ⟨Hc, h72c⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW1 hs1 t1 I.n1 I.l1
  obtain ⟨Ht, h72t⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW2 hs2 t2 I.n2 I.l2
  have hSE : t1 + 1 + 72 < E1 := by
    apply Classical.byContradiction; intro c
    have : in1217 ((WL (liveSponge F) ext g r).st E1) = true := by
      by_cases a : E1 ≤ t1 + 1
      · exact I.r1 E1 hu1 a
      · by_cases b : E1 ≤ t1 + 1 + 71
        · rw [show E1 = t1 + 1 + (E1 - (t1 + 1)) by omega, (Hc _ (by omega)).st]; exact k14
        · rw [show E1 = t1 + 1 + 72 by omega, h72c]; exact k15
    rw [hE1'.1, k11] at this; exact absurd this (by decide)
  obtain ⟨d1, d2, e1, H, hsd, hw1⟩ := Hrun (t1 + 1 + 72) (by have := I.u1t; omega) hSE h72c
  obtain ⟨hA, hpre, hd2s, hwc, hwt, hnx, h1719, hle, hsucc⟩ := stage_cl x busy F hS hO ext g r t1 t2 I.n1 I.n2
    I.l1 I.l2 I.lc I.pe I.mc (by rw [I.c1, I.c2]) d1 d2 e1 H hsd hw1
  have hu1t := I.u1t
  have hu2t := I.u2t
  have hde := H.hde
  -- the states since the first entries
  have r1' : ∀ w, u1 ≤ w → w ≤ e1 → in1217 ((WL (liveSponge F) ext g r).st w) = true := by
    intro w a b
    by_cases c : w ≤ t1 + 1
    · exact I.r1 w a c
    · by_cases c2 : w ≤ t1 + 1 + 71
      · rw [show w = t1 + 1 + (w - (t1 + 1)) by omega, (Hc _ (by omega)).st]; exact k14
      · by_cases c3 : w = t1 + 1 + 72
        · rw [c3, h72c]; exact k15
        · rw [hwc w (by omega) b]; exact k16
  have r2' : ∀ w, u2 ≤ w → w ≤ (d2 + (e1 - d1)) → in1217 ((topW x).st w) = true := by
    intro w a b
    by_cases c : w ≤ t2 + 1
    · exact I.r2 w a c
    · by_cases c2 : w ≤ t2 + 1 + 71
      · rw [show w = t2 + 1 + (w - (t2 + 1)) by omega, (Ht _ (by omega)).st]; exact k14
      · by_cases c3 : w = t2 + 1 + 72
        · rw [c3, h72t]; exact k15
        · rw [hwt w (by omega) b]; exact k16
  -- `LCmdPre` for the run of this stage, any witness
  have hthis : ∀ d1 d2 e1, RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 → t1 + 1 + 72 < d1 →
      (∀ v, t1 + 1 + 72 < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) → LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (d1 + 1) (d2 + 1) :=
    fun d1' d2' e1' H' hsd' hw1' => (stage_cl x busy F hS hO ext g r t1 t2 I.n1 I.n2 I.l1 I.l2 I.lc I.pe I.mc
      (by rw [I.c1, I.c2]) d1' d2' e1' H' hsd' hw1').2.1
  rcases h1719 with h17 | h19
  · -- a successful run
    obtain ⟨-, s1, s2, hx⟩ := hsucc h17
    have hL1 : 1 ≤ (4 * tL x d1 d2 e1) := by
      have := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 (hsucc h17).1).2.1; omega
    have r1'' : ∀ w, u1 ≤ w → w < e1 + 1 + (4 * tL x d1 d2 e1) → in1217 ((WL (liveSponge F) ext g r).st w) = true := by
      intro w a b
      by_cases c : w ≤ e1
      · exact r1' w a c
      · have := s1 (w - (e1 + 1)) (by omega); rw [show e1 + 1 + (w - (e1 + 1)) = w by omega] at this
        rw [this]; exact k17
    have r2'' : ∀ w, u2 ≤ w → w < (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) → in1217 ((topW x).st w) = true := by
      intro w a b
      by_cases c : w ≤ (d2 + (e1 - d1))
      · exact r2' w a c
      · have := s2 (w - ((d2 + (e1 - d1)) + 1)) (by omega); rw [show (d2 + (e1 - d1)) + 1 + (w - ((d2 + (e1 - d1)) + 1)) = w by omega] at this
        rw [this]; exact k17
    -- no `L_S` between this stage's and the copy end
    have nl : ∀ s, t1 + 1 + 72 < s → s < e1 + 1 + (4 * tL x d1 d2 e1) → (WL (liveSponge F) ext g r).st s ≠ 15#5 := by
      intro s a b
      by_cases c : s ≤ e1
      · rw [hwc s a c]; decide
      · have := s1 (s - (e1 + 1)) (by omega); rw [show e1 + 1 + (s - (e1 + 1)) = s by omega] at this
        rw [this]; decide
    rcases hx with ⟨o1, o2, -, hlv⟩ | ⟨v1, v2, o3, hlv, pe2, mc2, c1', c2'⟩
    · -- `OUT`: no further stage
      obtain ⟨-, q1, z1⟩ := quiet_after hW1 hl1 hb1 u1 (e1 + 1 + (4 * tL x d1 d2 e1)) E1 hE1 hnx1 (by omega) hu1 r1''
        (by rw [o1]; exact k18)
      obtain ⟨-, q2, -⟩ := quiet_after hW2 hl2 hb2 u2 ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)) E2 hE2 hnx2 (by have := I.u2t; omega) hu2 r2''
        (by rw [o2]; exact k18)
      refine ⟨by rw [q1, q2, hlv], fun s d1' d2' e1' hs hsE hs15 H' hsd' hw1' => ?_⟩
      by_cases c : s = t1 + 1 + 72
      · subst c; exact hthis d1' d2' e1' H' hsd' hw1'
      · exfalso
        by_cases c2 : s < e1 + 1 + (4 * tL x d1 d2 e1)
        · exact nl s (by omega) c2 hs15
        · have := z1 s (by omega) (by omega); rw [hs15] at this; exact absurd this (by decide)
    · -- the next `LD_L` stage
      have hj : j ≠ 2 := fun e => o3 (by rw [I.c2, e])
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have I' : SInv x F ext g r u1 u2 (j + 1) (e1 + 1 + (4 * tL x d1 d2 e1) - 1) ((d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) - 1) := by
        have e1v : e1 + 1 + (4 * tL x d1 d2 e1) - 1 + 1 = e1 + 1 + (4 * tL x d1 d2 e1) := by omega
        have e2v : (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) - 1 + 1 = (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) := by omega
        refine ⟨?_, ?_, by rw [e1v]; exact v1, by rw [e2v]; exact v2, by rw [e1v, e2v]; exact hlv,
          by rw [e1v, e2v]; exact pe2, by rw [e1v, e2v]; exact mc2, by rw [e1v, c1', I.c1],
          by rw [e2v, c2', I.c2], by have := I.u1t; omega, by have := I.u2t; omega, ?_, ?_⟩
        · have := s1 ((4 * tL x d1 d2 e1) - 1) (by omega); rw [show e1 + 1 + ((4 * tL x d1 d2 e1) - 1) = e1 + 1 + (4 * tL x d1 d2 e1) - 1 by omega] at this
          rw [this]; decide
        · have := s2 ((4 * tL x d1 d2 e1) - 1) (by omega); rw [show (d2 + (e1 - d1)) + 1 + ((4 * tL x d1 d2 e1) - 1) = (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) - 1 by omega] at this
          rw [this]; decide
        · intro w a b
          rw [e1v] at b
          by_cases c : w < e1 + 1 + (4 * tL x d1 d2 e1)
          · exact r1'' w a c
          · rw [show w = e1 + 1 + (4 * tL x d1 d2 e1) by omega, v1]; exact k14
        · intro w a b
          rw [e2v] at b
          by_cases c : w < (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1)
          · exact r2'' w a c
          · rw [show w = (d2 + (e1 - d1)) + 1 + (4 * tL x d1 d2 e1) by omega, v2]; exact k14
      obtain ⟨hlE, hpE⟩ := ih m' (by omega) (j + 1) _ _ (by omega) I'
      refine ⟨hlE, fun s d1' d2' e1' hs hsE hs15 H' hsd' hw1' => ?_⟩
      by_cases c : s = t1 + 1 + 72
      · subst c; exact hthis d1' d2' e1' H' hsd' hw1'
      · by_cases c2 : s < e1 + 1 + (4 * tL x d1 d2 e1)
        · exact absurd hs15 (nl s (by omega) c2)
        · by_cases c3 : s < e1 + 1 + (4 * tL x d1 d2 e1) + 72
          · exfalso
            obtain ⟨Hn, -⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW1 hs1 (e1 + 1 + (4 * tL x d1 d2 e1) - 1) I'.n1 I'.l1
            have := (Hn (s - (e1 + 1 + (4 * tL x d1 d2 e1))) (by omega)).st
            rw [show e1 + 1 + (4 * tL x d1 d2 e1) - 1 + 1 + (s - (e1 + 1 + (4 * tL x d1 d2 e1))) = s by omega, hs15] at this
            exact absurd this (by decide)
          · exact hpE s d1' d2' e1' (by omega) hsE hs15 H' hsd' hw1'
  · -- a failed run (state 19): no further stage
    have h19t : (topW x).st ((d2 + (e1 - d1)) + 1) = 19#5 := by rw [← hnx]; exact h19
    obtain ⟨-, q1, z1⟩ := quiet_after hW1 hl1 hb1 u1 (e1 + 1) E1 hE1 hnx1 (by have := I.u1t; omega) hu1
      (fun w a b => r1' w a (by omega)) (by rw [h19]; exact k19)
    obtain ⟨-, q2, -⟩ := quiet_after hW2 hl2 hb2 u2 ((d2 + (e1 - d1)) + 1) E2 hE2 hnx2 (by have := I.u2t; omega) hu2
      (fun w a b => r2' w a (by omega)) (by rw [h19t]; exact k19)
    refine ⟨by rw [q1, q2, hle], fun s d1' d2' e1' hs hsE hs15 H' hsd' hw1' => ?_⟩
    by_cases c : s = t1 + 1 + 72
    · subst c; exact hthis d1' d2' e1' H' hsd' hw1'
    · exfalso
      by_cases c2 : s ≤ e1
      · rw [hwc s (by omega) c2] at hs15; exact absurd hs15 (by decide)
      · have := z1 s (by omega) (by omega); rw [hs15] at this; exact absurd this (by decide)

set_option maxHeartbeats 8000000 in
/-- `hbase` FROM ONE `F_W` EXIT TO THE NEXT, WITHOUT `hlen` / `hlater` (see the header, item 3): at the `k`-th exits
    `d1` / `d2` (`EPre` up to them, the exit rank, `nTIn = 17`, `hbase`), with the next exits `E1` / `E2` (no exit in
    between, after the first `LD_L` entries) and the matched completions of every closed layer run of the sign
    (`Hrun`): the lists at `E + 1` are equal, and `LCmdPre` holds up to the completions of every layer run of the sign
    (so CopyLNext's `RunH` of a successful run reduces to `RunM` and `done`). -/
theorem hbase_next_cl2 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 E1 E2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hy1 : isExit (WL (liveSponge F) ext g r) E1 = true) (hy2 : isExit (topW x) E2 = true) (hde1 : u1 ≤ E1) (hde2 : u2 ≤ E2)
    (hnx1 : ∀ t, d1 < t → t < E1 → isExit (WL (liveSponge F) ext g r) t = false)
    (hnx2 : ∀ t, d2 < t → t < E2 → isExit (topW x) t = false)
    (Hrun : ∀ s, u1 + 72 ≤ s → s < E1 → (WL (liveSponge F) ext g r).st s = 15#5 →
      ∃ d1 d2 e1, RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 ∧ s < d1 ∧ ∀ v, s < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) :
    lcmds (lxL (liveSponge F) ext g r) (E1 + 1) = lcmds (lInAt (lI0 x)) (E2 + 1) ∧
    ∀ s d1 d2 e1, u1 + 72 ≤ s → s < E1 → (WL (liveSponge F) ext g r).st s = 15#5 → RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 → s < d1 →
      (∀ v, s < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5) → LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) (d1 + 1) (d2 + 1) := by
  obtain ⟨q1, q2, e1, e2, hlc, hpe, hmc, c1, c2⟩ :=
    first_inv_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 hu1 hu2 hep hx1 hx2 hn hbase
  have eu1 : u1 - 1 + 1 = u1 := by omega
  have eu2 : u2 - 1 + 1 = u2 := by omega
  have I : SInv x F ext g r u1 u2 0 (u1 - 1) (u2 - 1) := by
    refine ⟨by rw [q1]; decide, by rw [q2]; decide, by rw [eu1]; exact e1, by rw [eu2]; exact e2,
      by rw [eu1, eu2]; exact hlc, by rw [eu1, eu2]; exact hpe, by rw [eu1, eu2]; exact hmc, by rw [eu1]; exact c1,
      by rw [eu2]; exact c2, by omega, by omega, fun w a b => ?_, fun w a b => ?_⟩
    · rw [show w = u1 by omega, e1]; decide
    · rw [show w = u2 by omega, e2]; decide
  have H := sign_cl x busy F hS hO ext g r u1 u2 E1 E2 hy1 hy2 hde1 hde2
    (fun t a b => hnx1 t (by omega) b) (fun t a b => hnx2 t (by omega) b) Hrun 2 0 (u1 - 1) (u2 - 1) rfl I
  rw [eu1] at H
  exact H

/-- THE FIRST `LD_L` STAGE OF THE NEXT SIGN, WITHOUT `hlen` / `hlater`: LayBase's `next_stage_cl` with `hbase` at the
    `k + 1`-th exits from `hbase_next_cl2`. -/
theorem next_stage_cl2 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 E1 E2 v1 v2 b1 b2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hv1 : v1 = E1 + 21 + 4 * 3740) (hv2 : v2 = E2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) E1 E2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hy1 : isExit (WL (liveSponge F) ext g r) E1 = true) (hy2 : isExit (topW x) E2 = true)
    (hm : nexit (WL (liveSponge F) ext g r) E1 = nexit (topW x) E2) (hde1 : u1 ≤ E1) (hde2 : u2 ≤ E2)
    (hnx1 : ∀ t, d1 < t → t < E1 → isExit (WL (liveSponge F) ext g r) t = false)
    (hnx2 : ∀ t, d2 < t → t < E2 → isExit (topW x) t = false)
    (Hrun : ∀ s, u1 + 72 ≤ s → s < E1 → (WL (liveSponge F) ext g r).st s = 15#5 →
      ∃ d1 d2 e1, RunM x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 e1 ∧ s < d1 ∧ ∀ v, s < v → v ≤ d1 → (WL (liveSponge F) ext g r).st v = 16#5)
    (hq1 : ∀ u, v1 + 73 ≤ u → u < b1 → (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    mcL (liveSponge F) ext g r v1 = pkOfS (fState (fI0 x) E2) ∧ mcT x v2 = pkOfS (fState (fI0 x) E2) ∧
    lyB (WL (liveSponge F) ext g r) v1 = 0#2 ∧ lyB (topW x) v2 = 0#2 ∧
    lcmds (lxL (liveSponge F) ext g r) (v1 + 73) = lcmds (lInAt (lI0 x)) (v2 + 73) ∧ LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  have hepd : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2 := fun T1 T2 a b => hep T1 T2 (by omega) (by omega)
  have hb := (hbase_next_cl2 x busy F hS hO hn17 ext g r d1 d2 u1 u2 E1 E2 hu1 hu2 hepd hx1 hx2 hn hbase hy1 hy2
    hde1 hde2 hnx1 hnx2 Hrun).1
  exact first_stage_cle x busy F hS hO hn17 ext g r E1 E2 v1 v2 b1 b2 hv1 hv2 hep hy1 hy2 hm hb hq1

end Sparkle.IP.PQC.Proof.LayNextCl

#print axioms Sparkle.IP.PQC.Proof.LayNextCl.root_out
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.top_bk0
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.first_inv_cl
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.stage_cl
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.quiet_after
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.sign_cl
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.hbase_next_cl2
#print axioms Sparkle.IP.PQC.Proof.LayNextCl.next_stage_cl2
