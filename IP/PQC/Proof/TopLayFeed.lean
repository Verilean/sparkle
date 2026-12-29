/-
  IP.PQC.Proof.TopLayFeed — the generated top feeds its layer as `LFeed` (LayFeed) says
  (notes/pqc/shared-sponge.md, section 15.32, item 1).

  * `dig_outs2`: the digest's `tree1`, `leaf1`, `leaf2` are the functions `dTree1S`, `dLeaf1S`, `dLeaf2S` of its state
    (`d_out_fn`, kernel `rfl`); `l_root`: the layer's `rootHi ++ rootMid ++ rootLo` is `rootOfS` of its state (kernel
    `rfl`).
  * `mcT x`: the top's `mCur` register (TopLView). `top_lfeed`: `LFeed (topW x) (topD x) (topF x) (topG x) (mcT x)
    (inAt (iD x)) (fInAt (fI0 x)) (lInAt (lI0 x))`: the layer's `loadEn` / `mLoadEn` are `layLd` / `layMLd`
    (`LD_L` with `segR <> 2` / `= 2`), its `layerIn` is `0 ++ lyR` (`lyR` = the count mod 4, `lyR_top`), its tree /
    leaf / height inputs are `treeL` / `leafL` / `hL` (the digest's outputs by `lyR`, the masks from `hR` / `bkR`),
    its attempt cap is `capR`; the byte loaded after `CP_F` / `LD_L` / `CP_L` is the registered read of `bMem` at
    `pN + 32` / `sMem` at `sN` (the current pointers) or `mCur[159:152]`; `mCur`'s generated line; `pP` / `bMem` at
    the entry into `LD_L` and in `LD_L`; `segR` restarted at `LD_L -> L_S`.
-/
import IP.PQC.Proof.TopLView
import IP.PQC.Proof.TopForsFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopLayFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS lI0 sq_fors)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0 seq_lay l_outs_seq)
open Sparkle.IP.PQC.Proof.TopDigView (iD top_dig_seq)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.TopFView
open Sparkle.IP.PQC.Proof.TopLView
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_fd_run fd_st fd_changed fd_dec_at)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_fv_run fv_st dig_outs top_dR)
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.CmdHist (topD)
open Sparkle.IP.PQC.Proof.DigestStutter (DIn dU inAt dState)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fU fState)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt)
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.DigFeed (inc20)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_doneR)

noncomputable section

variable {dom : DomainConfig}

/-- The digest's `tree1`, `leaf1`, `leaf2` as functions of its state (kernel `rfl`). -/
theorem dig_outs2 (i : DIn dom) (t : Nat) :
    (dU i).tree1.val t = dTree1S (dState i t) ∧ (dU i).leaf1.val t = dLeaf1S (dState i t) ∧
    (dU i).leaf2.val t = dLeaf2S (dState i t) := by
  have h := Sparkle.IP.PQC.Proof.DigestResult.d_out_fn i t
  have h15 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  have h16 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  have h17 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h
  simp only [Sparkle.IP.PQC.Proof.DigestResult.dOuts] at h15 h16 h17
  exact ⟨h15.trans rfl, h16.trans rfl, h17.trans rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The layer's root output from its state (kernel `rfl`). -/
theorem l_root (i : LIn dom) (t : Nat) :
    ((lU i).rootHi.val t ++ (lU i).rootMid.val t) ++ (lU i).rootLo.val t = rootOfS (lState i t) := by
  kernel_rfl'

/-- The top's `mCur` register. -/
def mcT (x : TIn dom) (t : Nat) : BitVec 160 := (tLv x).mCur.val t

theorem lv_dec_at (x : TIn dom) (t : Nat) :
    (tLv x).isSWP.val t = ((topW x).st t == 0#5) ∧ (tLv x).isF_W.val t = ((topW x).st t == 11#5) ∧
    (tLv x).isL_W.val t = ((topW x).st t == 16#5) ∧ (tLv x).isLD_L.val t = ((topW x).st t == 14#5) := by
  have d := lv_dec x (Signal.loop (nextOf (tI x) (tB x))) t
  have e : (tLv x).stR.val t = (topW x).st t := by
    rw [(lv_same x (Signal.loop (nextOf (tI x) (tB x)))).1]; exact fd_st x t
  simp only at d
  rw [e] at d
  exact d

theorem bwe_off (x : TIn dom) (t : Nat) (h0 : (topW x).st t ≠ 0#5) (h4 : (topW x).st t ≠ 4#5)
    (h5 : (topW x).st t ≠ 5#5) : (topF x).bM (t + 1) = (topF x).bM t := by
  obtain ⟨a0, -, a4, a5, -⟩ := fd_dec_at x t _ rfl
  obtain ⟨m1, -, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
  show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
  funext a
  rw [Signal.memState_succ]
  have hwe : (tFd x).bWE.val t = false := by
    rw [m1, a0, a4, a5]; simp [h0, h4, h5]
  rw [hwe]; rfl

theorem pp_step (x : TIn dom) (t : Nat) (h4 : (topW x).st t ≠ 4#5) (h5 : (topW x).st t ≠ 5#5)
    (h6 : (topW x).st t ≠ 6#5) :
    (topF x).pP (t + 1) = (if ((topW x).st t == 14#5 && (topF x).seg t == 0#3) then inc20 ((topF x).pP t)
      else (topF x).pP t) := by
  obtain ⟨-, -, -, -, -, p6, -, -⟩ := top_fd_run x t
  obtain ⟨-, i2, -, -, -, n2, -, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
  obtain ⟨-, -, a4, a5, a6, -, -, a14⟩ := fd_dec_at x t _ rfl
  have e4 : ((topW x).st t == 4#5) = false := by simpa using h4
  have e5 : ((topW x).st t == 5#5) = false := by simpa using h5
  have e6 : ((topW x).st t == 6#5) = false := by simpa using h6
  show (tFd x).pP.val (t + 1) = _
  rw [p6, n2, i2, a4, a5, a6, a14, e4, e5, e6]
  simp only [Bool.false_and, Bool.false_or]
  rfl

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP FEEDS ITS LAYER AS `LFeed` SAYS. -/
theorem top_lfeed (x : TIn dom) :
    LFeed (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (fInAt (fI0 x)) (lInAt (lI0 x)) := by
  obtain ⟨sSt, sSeg, sB, sCap, sCap', sS, sH, sLy, sBk, sLd, sML, sLB, sTr, sLf, sHL, sDig, sF, sL⟩ :=
    lv_same x (Signal.loop (nextOf (tI x) (tB x)))
  have hseg : ∀ t, (tLv x).segR.val t = (topF x).seg t := fun t => by rw [sSeg]; rfl
  have hdig : (tLv x).dig = dU (iD x) := sDig.trans (top_dig_seq x)
  have hly : ∀ t, (tLv x).lyR.val t = lyB (topW x) t := fun t => by
    rw [sLy]; exact Sparkle.IP.PQC.Proof.LyCount.lyR_top x t
  have hbk : ∀ t, (tLv x).bkR.val t = (topD x).bk t := fun t => by rw [sBk]; rfl
  have hh : ∀ t, (tLv x).hR.val t = (topG x).h t := fun t => by rw [sH]; rfl
  have hS : ∀ u, (tFv x).sMem.val (u + 1) = (topG x).sM u (sRAv (tFv x) u) := fun u => by
    rw [fv_smem]; rfl
  have hB : ∀ u, (tFd x).bMem.val (u + 1) = (topF x).bM u (bRAv (tFd x) u) := fun u => by
    rw [fd_bmem]; rfl
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t hpre => ?_, fun t => ?_, fun t hpre => ?_, fun t h14 => ?_, fun t h14 h15 => ?_⟩
  · -- `loadEn`
    show (tSeq x).layLd.val t = _
    rw [← sLd, (lv_out x _ t).1, (lv_dec_at x t).2.2.2, hseg]
  · -- `mLoadEn`
    show (tSeq x).layMLd.val t = _
    rw [← sML, (lv_out x _ t).2.1, (lv_dec_at x t).2.2.2, hseg]
  · -- `layerIn`
    show 0#6 ++ (tSeq x).lyR.val t = _
    rw [← sLy, hly]
  · -- `treeIn`
    show (tSeq x).treeL.val t = _
    rw [← sTr, (lv_out x _ t).2.2.2.2.2.1, hly, hdig, (dig_outs (iD x) t).1, (dig_outs2 (iD x) t).1, top_dR]
    rfl
  · -- `leafIn`
    show (tSeq x).leafL.val t = _
    rw [← sLf, (lv_out x _ t).2.2.2.2.2.2.1, (lv_out x _ t).2.2.2.1, (lv_out x _ t).2.2.2.2.1, hly, hdig,
      (dig_outs (iD x) t).2.1, (dig_outs2 (iD x) t).2.1, (dig_outs2 (iD x) t).2.2, top_dR, hh, hbk]
    rfl
  · -- `hIn`
    show (tSeq x).hL.val t = _
    rw [← sHL, (lv_out x _ t).2.2.2.2.2.2.2, hly, hh, hbk]
    rfl
  · -- `attemptCap`
    show (tSeq x).capR.val t = (tFd x).capR.val t
    rw [← sCap', sCap]
  · -- the loaded byte
    show (tSeq x).layByte.val (t + 1) = _
    rw [← sLB, (lv_out x _ (t + 1)).2.2.1, sB, sS, hB, hS, hseg]
    have h4 : (topW x).st t ≠ 4#5 := by rcases hpre with e | e | e <;> rw [e] <;> decide
    have h5 : (topW x).st t ≠ 5#5 := by rcases hpre with e | e | e <;> rw [e] <;> decide
    obtain ⟨-, -, a4, a5, -⟩ := fd_dec_at x t _ rfl
    have hra : bRAv (tFd x) t = (0#2 ++ (topF x).pP (t + 1)) + 32#7 := by
      have e4 : ((topW x).st t == 4#5) = false := by simpa using h4
      have e5 : ((topW x).st t == 5#5) = false := by simpa using h5
      unfold bRAv; rw [a4, a5, e4, e5]
      simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false]
      show _ = (0#2 ++ (tFd x).pP.val (t + 1)) + 32#7
      rw [(top_fd_run x t).2.2.2.2.2.1]
    have hsa : sRAv (tFv x) t = 0#2 ++ (topG x).sP (t + 1) := by
      unfold sRAv; show _ = 0#2 ++ (tFv x).sP.val (t + 1); rw [(top_fv_run x t).2.2.2.2]
    rw [hra, hsa]
    rfl
  · -- `mCur`
    have e := (lv_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)).trans
      ((congrArg slMC (loop_fixS x (t + 1))).trans (lv_next x (Signal.loop (nextOf (tI x) (tB x))) t))
    show (tLv x).mCur.val (t + 1) = _
    rw [e]
    obtain ⟨d0, d11, d16, d14⟩ := lv_dec_at x t
    have hf : (tLv x).fors = fU (fI0 x) := sF.trans (sq_fors x (Signal.loop (nextOf (tI x) (tB x))) 0).1
    have hl : (tLv x).lay = lU (lI0 x) := sL.trans (seq_lay x)
    have hfd : (topW x).fd t = (tLv x).fors.done.val t := by rw [sF]; rfl
    have hpk : ((tLv x).fors.pkHi.val t ++ (tLv x).fors.pkMid.val t) ++ (tLv x).fors.pkLo.val t =
        pkOfS (Sparkle.IP.PQC.Proof.ForsSplit.R (fInAt (fI0 x)) t) := by
      rw [hf, Sparkle.IP.PQC.Proof.TopForsChain.f_R]
      have o := (Sparkle.IP.PQC.Proof.ForsResult.f_outs (fI0 x) t).1
      have o4 := congrArg (fun p => p.2.2.2.1) o
      have o5 := congrArg (fun p => p.2.2.2.2.1) o
      have o6 := congrArg (fun p => p.2.2.2.2.2.1) o
      simp only [Sparkle.IP.PQC.Proof.ForsResult.fOuts, Sparkle.IP.PQC.Proof.ForsResult.fOutsS] at o4 o5 o6
      rw [o4, o5, o6]; rfl
    have hld : (tLv x).lay.done.val t = lr_doneR (LR (lInAt (lI0 x)) t) := by
      rw [hl, (l_outs_seq (lI0 x) t).1, lR_top]
    have hrt : ((tLv x).lay.rootHi.val t ++ (tLv x).lay.rootMid.val t) ++ (tLv x).lay.rootLo.val t =
        rootOfS (LR (lInAt (lI0 x)) t) := by
      rw [hl, l_root, lR_top]
    rw [d0, d11, d16, d14, ← hfd, hpk, hld, hrt, hseg]
    rfl
  · -- the entry into `LD_L`: `pP` and `bMem` held
    have h0 : (topW x).st t ≠ 0#5 := by rcases hpre with e | e <;> rw [e] <;> decide
    have h4 : (topW x).st t ≠ 4#5 := by rcases hpre with e | e <;> rw [e] <;> decide
    have h5 : (topW x).st t ≠ 5#5 := by rcases hpre with e | e <;> rw [e] <;> decide
    have h6 : (topW x).st t ≠ 6#5 := by rcases hpre with e | e <;> rw [e] <;> decide
    have h14 : ((topW x).st t == 14#5) = false := by rcases hpre with e | e <;> rw [e] <;> decide
    refine ⟨?_, bwe_off x t h0 h4 h5⟩
    rw [pp_step x t h4 h5 h6, h14]; rfl
  · -- in `LD_L`
    refine ⟨?_, bwe_off x t (by rw [h14]; decide) (by rw [h14]; decide) (by rw [h14]; decide)⟩
    rw [pp_step x t (by rw [h14]; decide) (by rw [h14]; decide) (by rw [h14]; decide), h14]
    simp only [show (14#5 == 14#5) = true by decide, Bool.true_and]
  · -- `LD_L -> L_S` restarts the segment counter
    have hch : (tFd x).changed.val t = true := by rw [fd_changed, h14, h15]; decide
    show (tFd x).segR.val (t + 1) = _
    rw [(top_fd_run x t).1, hch]; rfl

end

end Sparkle.IP.PQC.Proof.TopLayFeed

#print axioms Sparkle.IP.PQC.Proof.TopLayFeed.dig_outs2
#print axioms Sparkle.IP.PQC.Proof.TopLayFeed.l_root
#print axioms Sparkle.IP.PQC.Proof.TopLayFeed.lv_dec_at
#print axioms Sparkle.IP.PQC.Proof.TopLayFeed.top_lfeed
