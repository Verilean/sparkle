/-
  IP.PQC.Proof.TopForsFeed — the generated top reads and feeds its FORS unit as `FOK` / `FFeed` (ForsFeed) say
  (notes/pqc/shared-sponge.md, section 15.25).

  * `dig_outs`: the digest's `tree0`, `leaf0` and `bitHi ++ bitMid ++ bitLo` are the functions `dTreeS`, `dLeafS`,
    `dBitsS` of its state (`d_out_fn`, kernel `rfl`).
  * `top_fOK`: FORS's `start` is `isF_S` and the sequencer's `fors.done` is FORS's `doneR` (`sq_fors`, `fors_done_eq`).
  * `topG x`: the top's FORS-side signals from the tenth view (TopFView): `sP`, the contents of `sMem` as
    `Signal.memState` of its generated write port, `idxSh`, `nTR`, `hR`. `top_ffeed`: `FFeed (topW x) (topE x)
    (fInAt (fI0 x)) (topF x) (topG x) (inAt (iD x))`: FORS's `loadEn` / `loadIdxEn` are `isLD_F` / `isLD_I`, its
    `loadIdx` is `idxSh[175:166]`, its tree / leaf are `0 ++ dig.tree0` / `0 ++ dig.leaf0`, its `nTIn` is `nTR`
    (latched at `cmdSign` from `nTIn`, as `hR` from `hIn`); `idxSh` is cleared at `SWP`, loaded at `D_W & found`,
    shifted in `LD_I`; in `LD_F` the counters, `pP` (segment 0) and `sP` (segment 1) step as generated and no memory is
    written; the byte FORS loads is the registered read of `bMem` at `pN + 32` / `sMem` at `sN`, i.e. at the current
    pointer.
-/
import IP.PQC.Proof.TopFView
import IP.PQC.Proof.TopDigFeed
import IP.PQC.Proof.ForsFeed
import IP.PQC.Proof.ForsHold
import IP.PQC.Proof.FeedClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopForsFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS seq_run sq_fors)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0)
open Sparkle.IP.PQC.Proof.TopDigView (gV tDg iD top_dig_seq)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.TopFView
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_fd_run fd_st fd_changed inc32 fd_dec_at top_se)
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 lvD w_st5 w_into6)
open Sparkle.IP.PQC.Proof.DigestModel (DInV)
open Sparkle.IP.PQC.Proof.DigestStutter (DIn dU inAt dState d_run_eq)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsLink (fInAt)

noncomputable section

variable {dom : DomainConfig}

/-- THE DIGEST'S OUTPUTS READ BY FORS AND THE INDEX REGISTER are functions of its state (kernel `rfl`). -/
theorem dig_outs (i : DIn dom) (t : Nat) :
    (dU i).tree0.val t = dTreeS (dState i t) ∧ (dU i).leaf0.val t = dLeafS (dState i t) ∧
    ((dU i).bitHi.val t ++ (dU i).bitMid.val t) ++ (dU i).bitLo.val t = dBitsS (dState i t) := by
  have h := Sparkle.IP.PQC.Proof.DigestResult.d_out_fn i t
  have h10 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.1) h
  have h11 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.1) h
  have h12 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  have h13 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  have h14 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  simp only [Sparkle.IP.PQC.Proof.DigestResult.dOuts] at h10 h11 h12 h13 h14
  refine ⟨h13.trans ?_, h14.trans ?_, ?_⟩
  · rfl
  · rfl
  · rw [h10, h11, h12]; rfl

/-- The top's digest state is the run of its explicit input record. -/
theorem top_dR (x : TIn dom) (t : Nat) :
    Sparkle.IP.PQC.Proof.Bpre8.DR (inAt (iD x)) t = dState (iD x) t := d_run_eq (iD x) t

/-! ## 1. `FOK` -/

/-- THE TOP READS ITS OWN FORS. -/
theorem top_fOK (x : TIn dom) : FOK (topW x) (fInAt (fI0 x)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨-, -, -, -, h10, -⟩ := sq_fors x (Signal.loop (nextOf (tI x) (tB x))) t
    exact h10
  · show (tSeq x).fors.done.val t = _
    rw [Sparkle.IP.PQC.Proof.ForsHold.fors_done_eq, Sparkle.IP.PQC.Proof.TopForsChain.f_R]

/-! ## 2. `FFeed` -/

/-- THE TOP'S FORS-SIDE SIGNALS. -/
def topG (x : TIn dom) : GS :=
  ⟨fun t => (tFv x).sP.val t,
   fun t => Signal.memState (fun _ => 0#8) (⟨sWAv (tFv x)⟩ : Signal dom (BitVec 7))
     (⟨sWDv x (tFv x)⟩ : Signal dom (BitVec 8)) (⟨sWEv x (tFv x)⟩ : Signal dom Bool) t,
   fun t => (tFv x).idxSh.val t, fun t => (tFv x).nTR.val t, fun t => (tFv x).hR.val t⟩

/-- The FORS-side registers along the top's run. -/
theorem top_fv_run (x : TIn dom) (t : Nat) :
    let V := tFv x
    V.idxSh.val (t + 1) = (if V.isSWP.val t then 0#176 else if (V.isD_W.val t && V.dig.found.val t) then
      (V.dig.bitHi.val t ++ V.dig.bitMid.val t) ++ V.dig.bitLo.val t else
      if V.isLD_I.val t then (V.idxSh.val t).extractLsb' 0 166 ++ 0#10 else V.idxSh.val t) ∧
    V.hR.val (t + 1) = (if V.cmdSign.val t then x.hIn.val t else V.hR.val t) ∧
    V.nTR.val (t + 1) = (if V.cmdSign.val t then x.nTIn.val t else V.nTR.val t) ∧
    V.wipeR.val (t + 1) = (if V.cmdClr.val t then true else if (V.isSWP.val t && V.sweepEnd.val t) then false
      else V.wipeR.val t) ∧
    V.sP.val (t + 1) = V.sN.val t := by
  intro V
  have l := loop_fixS x (t + 1)
  obtain ⟨r1, r2, r3, r4, r5⟩ := fv_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  obtain ⟨n1, n2, n3, n4, n5⟩ := fv_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r1.trans ((congrArg slIdx l).trans n1), r2.trans ((congrArg slH l).trans n2),
    r3.trans ((congrArg slNT l).trans n3), r4.trans ((congrArg slWipe l).trans n4),
    r5.trans ((congrArg slSP l).trans n5)⟩

theorem fv_st (x : TIn dom) (t : Nat) : (tFv x).stR.val t = (topW x).st t := by
  rw [(fv_same x (Signal.loop (nextOf (tI x) (tB x)))).1]; exact fd_st x t

theorem fv_dec_at (x : TIn dom) (t : Nat) (s : BitVec 5) (h : (topW x).st t = s) :
    (tFv x).isSWP.val t = (s == 0#5) ∧ (tFv x).idle.val t = (s == 1#5) ∧ (tFv x).isLD_D.val t = (s == 5#5) ∧
    (tFv x).isLD_F.val t = (s == 6#5) ∧ (tFv x).isD_W.val t = (s == 8#5) ∧ (tFv x).isLD_I.val t = (s == 9#5) ∧
    (tFv x).isLD_L.val t = (s == 14#5) := by
  have d := fv_dec x (Signal.loop (nextOf (tI x) (tB x))) t
  simp only at d
  rw [fv_st x t, h] at d
  exact d

/-- The segment-end table and `stEnd` at a known state. -/
theorem seg_at (x : TIn dom) (t : Nat) (s : BitVec 5) (h : (topW x).st t = s) :
    (topW x).se t = (((tFd x).byteStep.val t && (tFd x).segLast.val t) && (tFd x).lastSeg.val t) := by
  rw [top_se, (fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.1]

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP FEEDS ITS FORS AS `FFeed` SAYS. -/
theorem top_ffeed (x : TIn dom) :
    FFeed (topW x) (Sparkle.IP.PQC.Proof.ExtChain.topE x) (fInAt (fI0 x)) (topF x) (topG x) (inAt (iD x)) := by
  have S := fv_same x (Signal.loop (nextOf (tI x) (tB x)))
  have hsg : ∀ t, (tFv x).cmdSign.val t = ((topW x).cSOk t || (topW x).cSNo t) := fun t => by
    rw [S.2.2.2.2.2.2.2.2.2.2.1]; exact (Sparkle.IP.PQC.Proof.LyCount.top_sgn x t).symm
  have hdig : (tFv x).dig = dU (iD x) := S.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (top_dig_seq x)
  have hdf : ∀ t, (topW x).df t = (tFv x).dig.found.val t := fun t => by
    show (tSeq x).dig.found.val t = _; rw [S.2.2.2.2.2.2.2.2.2.2.2.2.2]
  -- the segment bookkeeping at a known state
  have tab : ∀ t (s : BitVec 5), (topW x).st t = s →
      (tFd x).byteStep.val t = (((((s == 5#5 || s == 6#5) || s == 9#5) || s == 12#5) || s == 14#5) ||
        ((s == 4#5) && (tFd x).kph3.val t)) ∧
      (tFd x).segLast.val t = ((tFd x).cR.val t == Sparkle.IP.PQC.Proof.FeedClosed.segLV s ((tFd x).segR.val t)) ∧
      (tFd x).lastSeg.val t = Sparkle.IP.PQC.Proof.FeedClosed.lastSeg s ((tFd x).segR.val t) := by
    intro t s h
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h
    obtain ⟨g1, g2, g3, g4, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
    refine ⟨?_, ?_, ?_⟩
    · rw [g3, a4, a5, a6, a9, a12, a14]
    · rw [g1, g2, a4, a5, a6, a9, a12, a14]; rfl
    · rw [g4, a4, a5, a6, a9, a12, a14]; rfl
  have hS : ∀ u, (tFv x).sMem.val (u + 1) = (topG x).sM u (sRAv (tFv x) u) := fun u => by
    rw [fv_smem]; rfl
  have hB : ∀ u, (tFd x).bMem.val (u + 1) = (topF x).bM u (bRAv (tFd x) u) := fun u => by
    rw [fd_bmem]; rfl
  refine ⟨fun t => ?_, fun t => ?_, fun t => rfl, fun t => ?_, fun t => ?_, fun t => rfl, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t h6 => ?_, fun t h9 => ?_, fun t h5 h6 => ?_, fun t h6 h6' => ?_,
    fun t h8 h9 => ?_, fun t h9 h9' => ?_, fun t h6 hpre => ?_⟩
  · obtain ⟨-, -, h, -⟩ := sq_fors x (Signal.loop (nextOf (tI x) (tB x))) t; exact h
  · obtain ⟨-, -, -, h, -⟩ := sq_fors x (Signal.loop (nextOf (tI x) (tB x))) t; exact h
  · show (tSeq x).treeF.val t = _
    rw [← S.2.2.2.2.2.2.1, (fv_out x _ t).2.1, hdig, (dig_outs (iD x) t).1, top_dR]
  · show (tSeq x).leafF.val t = _
    rw [← S.2.2.2.2.2.2.2.1, (fv_out x _ t).2.2, hdig, (dig_outs (iD x) t).2.1, top_dR]
  · show (tSeq x).nTR.val (t + 1) = _
    rw [← S.2.2.2.2.2.2.2.2.2.1, (top_fv_run x t).2.2.1, hsg]; rfl
  · show (tFv x).hR.val (t + 1) = _
    rw [(top_fv_run x t).2.1, hsg]; rfl
  · show (tSeq x).idxSh.val (t + 1) = _
    rw [← S.2.2.2.2.2.2.2.2.1, (top_fv_run x t).1]
    obtain ⟨a0, -, -, -, a8, a9, -⟩ := fv_dec_at x t _ rfl
    rw [a0, a8, a9, hdf, top_dR, ← (dig_outs (iD x) t).2.2, ← hdig]; rfl
  · -- the end of `LD_F`
    obtain ⟨b, l, g⟩ := tab t _ h6
    rw [seg_at x t _ h6, b, l, g]
    show _ = (((tFd x).cR.val t == lvF ((tFd x).segR.val t)) && ((tFd x).segR.val t == 1#3))
    simp only [show (6#5 == 5#5) = false by decide, show (6#5 == 6#5) = true by decide, Bool.false_or,
      Bool.true_or, Bool.true_and]
    unfold Sparkle.IP.PQC.Proof.FeedClosed.segLV Sparkle.IP.PQC.Proof.FeedClosed.lastSeg lvF
    generalize (tFd x).segR.val t = s
    generalize (tFd x).cR.val t = c
    by_cases e0 : s = 0#3 <;> by_cases e1 : s = 1#3 <;> simp_all
  · -- the end of `LD_I`
    obtain ⟨b, l, g⟩ := tab t _ h9
    rw [seg_at x t _ h9, b, l, g]
    show _ = (((tFd x).cR.val t == 16#8) && ((tFd x).segR.val t == 0#3))
    simp only [show (9#5 == 5#5) = false by decide, show (9#5 == 6#5) = false by decide,
      show (9#5 == 9#5) = true by decide, Bool.false_or, Bool.true_or, Bool.true_and]
    unfold Sparkle.IP.PQC.Proof.FeedClosed.segLV Sparkle.IP.PQC.Proof.FeedClosed.lastSeg
    generalize (tFd x).segR.val t = s
    generalize (tFd x).cR.val t = c
    revert c s; decide +kernel
  · -- the entry `LD_D -> LD_F`
    have hse : (topW x).se t = true := by
      have := w_st5 (top_seqOK x) t h5
      rw [h6] at this
      cases c : (topW x).se t
      · rw [c] at this; exact absurd this (by decide)
      · rfl
    obtain ⟨b, l, g⟩ := tab t _ h5
    rw [seg_at x t _ h5, b, l, g] at hse
    have hs3 : (tFd x).segR.val t = 3#3 := by
      unfold Sparkle.IP.PQC.Proof.FeedClosed.lastSeg at hse
      simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide,
        show (5#5 == 6#5) = false by decide, show (5#5 == 9#5) = false by decide,
        show (5#5 == 12#5) = false by decide, show (5#5 == 14#5) = false by decide,
        Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at hse
      simpa using hse.2
    have hch : (tFd x).changed.val t = true := by rw [fd_changed, h5, h6]; decide
    obtain ⟨p1, p2, -, -, -, p6, -, -⟩ := top_fd_run x t
    obtain ⟨-, i2, -, -, -, n2, -, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨m1, -, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h5
    obtain ⟨v0, v1, -, v6, -, -, v14⟩ := fv_dec_at x t _ h5
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
    · show (tFd x).pP.val (t + 1) = _
      rw [p6, n2, i2, a4, a5, a6, a14, hs3]; rfl
    · show (tFv x).sP.val (t + 1) = _
      rw [(top_fv_run x t).2.2.2.2, s2, s1, v1, v6, v14]; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : (tFd x).bWE.val t = false := by rw [m1, a0, a4, a5, hs3]; rfl
      rw [hwe]; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : sWEv x (tFv x) t = false := by unfold sWEv; rw [v1, v0]; rfl
      show (if sWEv x (tFv x) t && _ then _ else _) = _
      rw [hwe]; rfl
  · -- one step inside `LD_F`
    obtain ⟨b, l, g⟩ := tab t _ h6
    have hch : (tFd x).changed.val t = false := by rw [fd_changed, h6, h6']; decide
    obtain ⟨p1, p2, -, -, -, p6, -, -⟩ := top_fd_run x t
    obtain ⟨-, i2, -, -, -, n2, -, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨m1, -, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h6
    obtain ⟨v0, v1, -, v6, -, -, v14⟩ := fv_dec_at x t _ h6
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    have hbs : (tFd x).byteStep.val t = true := by rw [b]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lvF ((tFd x).segR.val t)) := by
      rw [l]; congr 1
      try (unfold Sparkle.IP.PQC.Proof.FeedClosed.segLV lvF
           generalize (tFd x).segR.val t = s
           revert s; decide +kernel)
    have hseg : (fV x (Signal.loop (nextOf (tI x) (tB x)))).segR.val t = (tFd x).segR.val t := rfl
    have hsv : (tFv x).segR.val t = (tFd x).segR.val t := by rw [S.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; first | rfl | simp
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; first | rfl | simp
    · show (tFd x).pP.val (t + 1) = _
      rw [p6, n2, i2, a4, a5, a6, a14]
      simp only [show (6#5 == 4#5) = false by decide, show (6#5 == 5#5) = false by decide,
        show (6#5 == 6#5) = true by decide, show (6#5 == 14#5) = false by decide, Bool.false_and,
        Bool.true_and, Bool.false_or, Bool.or_false]
      rfl
    · show (tFv x).sP.val (t + 1) = _
      rw [(top_fv_run x t).2.2.2.2, s2, s1, v1, v6, v14, hsv, inc32]
      simp only [show (6#5 == 1#5) = false by decide, show (6#5 == 6#5) = true by decide,
        show (6#5 == 14#5) = false by decide, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
      rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : (tFd x).bWE.val t = false := by rw [m1, a0, a4, a5]; rfl
      rw [hwe]; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : sWEv x (tFv x) t = false := by unfold sWEv; rw [v1, v0]; rfl
      show (if sWEv x (tFv x) t && _ then _ else _) = _
      rw [hwe]; rfl
  · -- the entry `D_W -> LD_I`
    have hch : (tFd x).changed.val t = true := by rw [fd_changed, h8, h9]; decide
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    refine ⟨?_, ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
  · -- one step inside `LD_I`
    obtain ⟨b, l, g⟩ := tab t _ h9
    have hch : (tFd x).changed.val t = false := by rw [fd_changed, h9, h9']; decide
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    have hbs : (tFd x).byteStep.val t = true := by rw [b]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lvI ((tFd x).segR.val t)) := by
      rw [l]; congr 1
      try (unfold Sparkle.IP.PQC.Proof.FeedClosed.segLV lvI
           generalize (tFd x).segR.val t = s
           revert s; decide +kernel)
    refine ⟨?_, ?_⟩
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; first | rfl | simp
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; first | rfl | simp
  · -- the loaded byte
    show (tSeq x).forsByte.val (t + 1) = _
    rw [← S.2.2.2.2.2.1, (fv_out x _ (t + 1)).1, S.2.1, S.2.2.2.1, hB, hS]
    obtain ⟨-, -, -, -, -, p6, -, -⟩ := top_fd_run x t
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    show _ = fbyteOf ((tFd x).segR.val (t + 1)) ((tFd x).pP.val (t + 1)) ((tFv x).sP.val (t + 1))
      ((topF x).bM t) ((topG x).sM t)
    rw [p6, (top_fv_run x t).2.2.2.2]
    have hra : bRAv (tFd x) t = (0#2 ++ (tFd x).pN.val t) + 32#7 := by
      rcases hpre with h5 | h6t
      · have hse : (topW x).se t = true := by
          have := w_st5 (top_seqOK x) t h5
          rw [h6] at this
          cases c : (topW x).se t
          · rw [c] at this; exact absurd this (by decide)
          · rfl
        obtain ⟨b, l, g⟩ := tab t _ h5
        rw [seg_at x t _ h5, b, l, g] at hse
        have hs3 : (tFd x).segR.val t = 3#3 := by
          unfold Sparkle.IP.PQC.Proof.FeedClosed.lastSeg at hse
          simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide,
            show (5#5 == 6#5) = false by decide, show (5#5 == 9#5) = false by decide,
            show (5#5 == 12#5) = false by decide, show (5#5 == 14#5) = false by decide,
            Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at hse
          simpa using hse.2
        obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ h5
        unfold bRAv; rw [a4, a5, hs3]; rfl
      · obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ h6t
        unfold bRAv; rw [a4, a5]; rfl
    rw [hra]
    unfold fbyteOf sRAv
    rfl

end

end Sparkle.IP.PQC.Proof.TopForsFeed

#print axioms Sparkle.IP.PQC.Proof.TopForsFeed.dig_outs
#print axioms Sparkle.IP.PQC.Proof.TopForsFeed.top_fOK
#print axioms Sparkle.IP.PQC.Proof.TopForsFeed.top_ffeed
