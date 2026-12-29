/-
  IP.PQC.Proof.TopDigFeed — the generated top's digest feeder satisfies `DFeed` (DigFeed), and the forms with
  `DCmdPre` derived (notes/pqc/shared-sponge.md, section 15.21).

  1. `topF x`: the top's feeder signals, from the eighth view (TopFdView): the registers `segR`, `cR`, `fP`, `pP`,
     `tP`, `mP`, `bdR`, `capR`, and the CONTENTS of `bMem` / `mMem` as `Signal.memState` of their generated write
     ports (the contents after the writes of the earlier cycles). `top_fd_run`: the register lines along the top's
     run. `top_dfeed`: `DFeed (topW x) (topE x) (inAt (iD x)) (topF x)`: the digest's `loadEn` is `isLD_D`, its
     `loadData` is `digByte`, which at a cycle in `LD_D` is the registered read of `bMem` (segments 0, 1, 2) or
     `mMem` (segment 3) at the NEXT pointer of the previous cycle (`fN`, `pN + 32`, `tN + 64`, `mN`), i.e. the
     current pointer; `bIn` / `attemptCap` are `bdR` / `capR`, latched at `cmdSign` from `bDig` / `attemptCap`.
  2. `dcmdpre_top`: `DCmdPre xD (inAt (iD x)) B1 B2` for a dedicated sequencer `W` whose digest `xD` is fed by a
     feeder of the same shape (`DFeed W E xD FD`), from `EPre` and `WinPre` up to the bounds (`DigFeed.dcmdpre_feed`).
  3. The forms of 15.20 with `DCmdPre` replaced by the feeder condition and the windows: `bpre8_feed`,
     `bpre_ext_f`, `top_layer_chain_f`, `layer_outcome_f`, `top_layer_chain_elive_f`. The closed model `extD`
     (DigClosed) still takes its digest's data from the free stream `gD` (no feeder), so `top_layer_chain_eclosed_d`
     is not improved here.
-/
import IP.PQC.Proof.TopFdView
import IP.PQC.Proof.DigFeed
import IP.PQC.Proof.BpreD

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopDigFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS seq_run)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopDigView (gV tDg iD)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.DigFeed
open Sparkle.IP.PQC.Proof.DigestModel (DInV)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)

noncomputable section

variable {dom : DomainConfig}

/-- THE TOP'S FEEDER SIGNALS. -/
def topF (x : TIn dom) : FdS :=
  ⟨fun t => (tFd x).segR.val t, fun t => (tFd x).cR.val t, fun t => (tFd x).fP.val t, fun t => (tFd x).pP.val t,
   fun t => (tFd x).tP.val t, fun t => (tFd x).mP.val t,
   fun t => Signal.memState (fun _ => 0#8) (⟨bWAv (tFd x)⟩ : Signal dom (BitVec 7)) (tFd x).bWD (tFd x).bWE t,
   fun t => Signal.memState (fun _ => 0#8) (⟨mWAv (tFd x)⟩ : Signal dom (BitVec 7))
     (⟨mWDv x (tFd x)⟩ : Signal dom (BitVec 8)) (⟨mWEv x (tFd x)⟩ : Signal dom Bool) t,
   fun t => (tFd x).bdR.val t, fun t => (tFd x).capR.val t⟩

/-- The feeder registers along the top's run (the generated register lines). -/
theorem top_fd_run (x : TIn dom) (t : Nat) :
    let V := tFd x
    V.segR.val (t + 1) = (if V.changed.val t then 0#3 else
      if (V.byteStep.val t && V.segLast.val t) then V.segR.val t + 1#3 else V.segR.val t) ∧
    V.cR.val (t + 1) = (if V.changed.val t then 0#8 else
      if V.byteStep.val t then (if V.segLast.val t then 0#8 else V.cR.val t + 1#8) else V.cR.val t) ∧
    V.bdR.val (t + 1) = (if V.cmdSign.val t then x.bDig.val t else V.bdR.val t) ∧
    V.capR.val (t + 1) = (if V.cmdSign.val t then x.attemptCap.val t else V.capR.val t) ∧
    V.fP.val (t + 1) = V.fN.val t ∧ V.pP.val (t + 1) = V.pN.val t ∧ V.tP.val (t + 1) = V.tN.val t ∧
    V.mP.val (t + 1) = V.mN.val t := by
  intro V
  have l := loop_fixS x (t + 1)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := fd_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := fd_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r1.trans ((congrArg slSeg l).trans n1), r2.trans ((congrArg slC l).trans n2),
    r3.trans ((congrArg slBd l).trans n3), r4.trans ((congrArg slCap l).trans n4),
    r5.trans ((congrArg slFP l).trans n5), r6.trans ((congrArg slPP l).trans n6),
    r7.trans ((congrArg slTP l).trans n7), r8.trans ((congrArg slMP l).trans n8)⟩

theorem fd_st (x : TIn dom) (t : Nat) : (tFd x).stR.val t = (topW x).st t := by
  have := (fd_same x (Signal.loop (nextOf (tI x) (tB x)))).1
  show _ = (tSeq x).stR.val t
  rw [this]

theorem fd_changed (x : TIn dom) (t : Nat) :
    (tFd x).changed.val t = !((topW x).st (t + 1) == (topW x).st t) := by
  rw [(fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2]
  have h1 := (fd_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.1
  have h2 := (seq_run x t).2.2.1
  rw [fd_st x t]
  show (!((tFd x).stNew.val t == _)) = !((tSeq x).stR.val (t + 1) == _)
  rw [h2, h1]

theorem inc32 (f : BitVec 5) : (if f == 31#5 then 0#5 else f + 1#5) = f + 1#5 := by
  revert f; decide +kernel

theorem seg4 (s : BitVec 3) (h : s.toNat < 4) : s = 0#3 ∨ s = 1#3 ∨ s = 2#3 ∨ s = 3#3 := by
  revert s h; decide +kernel

/-- The decoded state at a known value. -/
theorem fd_dec_at (x : TIn dom) (t : Nat) (s : BitVec 5) (h : (topW x).st t = s) :
    (tFd x).isSWP.val t = (s == 0#5) ∧ (tFd x).idle.val t = (s == 1#5) ∧ (tFd x).isRD.val t = (s == 4#5) ∧
    (tFd x).isLD_D.val t = (s == 5#5) ∧ (tFd x).isLD_F.val t = (s == 6#5) ∧ (tFd x).isLD_I.val t = (s == 9#5) ∧
    (tFd x).isCP_R.val t = (s == 12#5) ∧ (tFd x).isLD_L.val t = (s == 14#5) := by
  have d := fd_dec x (Signal.loop (nextOf (tI x) (tB x))) t
  simp only at d
  rw [fd_st x t, h] at d
  exact d

theorem top_se (x : TIn dom) (t : Nat) : (topW x).se t = (tFd x).stEnd.val t := by
  have := (fd_same x (Signal.loop (nextOf (tI x) (tB x)))).2.1
  show (tSeq x).stEnd.val t = _
  rw [this]

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP'S DIGEST FEEDER SATISFIES `DFeed`. -/
theorem top_dfeed (x : TIn dom) :
    DFeed (topW x) (Sparkle.IP.PQC.Proof.ExtChain.topE x) (inAt (iD x)) (topF x) := by
  have S := fd_same x (Signal.loop (nextOf (tI x) (tB x)))
  have hLD : ∀ t, (inAt (iD x) t).loadEn = (tFd x).isLD_D.val t := fun t => by
    show (tDg x).isLD_D.val t = _; rw [S.2.2.2.2.1]
  have hDB : ∀ t, (inAt (iD x) t).loadData = (tFd x).digByte.val t := fun t => by
    show (tDg x).digByte.val t = _; rw [S.2.2.2.2.2.1]
  have hsg : ∀ t, (tFd x).cmdSign.val t = ((topW x).cSOk t || (topW x).cSNo t) := fun t => by
    rw [S.2.2.2.1]; exact (Sparkle.IP.PQC.Proof.LyCount.top_sgn x t).symm
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t h5 => ?_, fun t h4 h5 => ?_,
    fun t h5 h5' => ?_, fun t h5 hpre => ?_⟩
  · rw [hLD, (fd_dec x _ t).2.2.2.1, fd_st]
  · show (tDg x).bdR.val t = (tFd x).bdR.val t; rw [S.2.2.2.2.2.2.1]
  · show (tDg x).capR.val t = (tFd x).capR.val t; rw [S.2.2.2.2.2.2.2]
  · show (tFd x).bdR.val (t + 1) = _
    rw [(top_fd_run x t).2.2.1, hsg]; rfl
  · show (tFd x).capR.val (t + 1) = _
    rw [(top_fd_run x t).2.2.2.1, hsg]; rfl
  · -- the end of `LD_D`
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h5
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
    rw [top_se, g5, g4, g3, g1, g2, a4, a5, a6, a9, a12, a14]
    show _ = (((tFd x).cR.val t == lvD ((tFd x).segR.val t)) && ((tFd x).segR.val t == 3#3))
    simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide,
      show (5#5 == 6#5) = false by decide, show (5#5 == 9#5) = false by decide,
      show (5#5 == 12#5) = false by decide, show (5#5 == 14#5) = false by decide,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.true_or, Bool.and_true,
      Bool.false_eq_true, if_false]
    unfold lvD
    generalize (tFd x).segR.val t = s
    generalize (tFd x).cR.val t = c
    by_cases e0 : s = 0#3 <;> by_cases e1 : s = 1#3 <;> by_cases e2 : s = 2#3 <;> by_cases e3 : s = 3#3 <;>
      simp_all
  · -- the entry `RD -> LD_D`
    have hse : (topW x).se t = true := by
      have := w_st4 (top_seqOK x) t h4
      rw [h5] at this
      cases c : (topW x).se t
      · rw [c] at this; exact absurd this (by decide)
      · rfl
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h4
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
    rw [top_se, g5, g3, g4, a4, a5, a6, a9, a12, a14] at hse
    simp only [show (4#5 == 4#5) = true by decide, show (4#5 == 5#5) = false by decide,
      show (4#5 == 6#5) = false by decide, show (4#5 == 9#5) = false by decide,
      show (4#5 == 12#5) = false by decide, show (4#5 == 14#5) = false by decide,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.and_eq_true] at hse
    obtain ⟨⟨hk, -⟩, hs2⟩ := hse
    have hs2' : (tFd x).segR.val t = 2#3 := by simpa using hs2
    have hch : (tFd x).changed.val t = true := by
      rw [fd_changed, h4, h5]; decide
    obtain ⟨p1, p2, -, -, p5, -⟩ := top_fd_run x t
    obtain ⟨i1, -, -, -, n1, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨m1, m2, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
    refine ⟨?_, ?_, ?_, fun a ha => ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
    · show (tFd x).fP.val (t + 1) = _
      rw [p5, n1, i1, a4, hk, hs2']
      simp only [show (4#5 == 4#5) = true by decide, Bool.true_and, beq_self_eq_true, Bool.true_or, if_true]
      exact inc32 _
    · show Signal.memState _ _ _ _ (t + 1) a = Signal.memState _ _ _ _ t a
      rw [Signal.memState_succ]
      have hwa : bWAv (tFd x) t = 0#2 ++ (tFd x).fP.val t := by
        unfold bWAv; rw [a0, a4, hs2']; rfl
      have ha' : a ≠ 0#2 ++ (tFd x).fP.val t := ha
      have : (a == bWAv (tFd x) t) = false := by rw [hwa]; simpa using ha'
      simp only [this, Bool.and_false, Bool.false_eq_true, if_false]
  · -- one step inside `LD_D`
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h5
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
    have hch : (tFd x).changed.val t = false := by
      rw [fd_changed, h5, h5']; decide
    obtain ⟨p1, p2, -, -, p5, p6, p7, p8⟩ := top_fd_run x t
    obtain ⟨i1, i2, i3, i4, n1, n2, n3, n4⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨m1, m2, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
    have hbs : (tFd x).byteStep.val t = true := by
      rw [g3, a5]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lvD ((tFd x).segR.val t)) := by
      rw [g1, g2, a4, a5, a6, a9, a12, a14]
      simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide,
        show (5#5 == 6#5) = false by decide, show (5#5 == 9#5) = false by decide,
        show (5#5 == 12#5) = false by decide, show (5#5 == 14#5) = false by decide,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false]
      rfl
    have hidle : (tFd x).idle.val t = false := by rw [a1]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; simp only [Bool.false_eq_true, if_false, if_true]
      rfl
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; simp only [Bool.false_eq_true, if_false, Bool.true_and]
      rfl
    · show (tFd x).fP.val (t + 1) = _
      rw [p5, n1, i1, a4, a5, inc32]
      simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide, Bool.false_and,
        Bool.true_and, Bool.false_or]
      rfl
    · show (tFd x).pP.val (t + 1) = _
      rw [p6, n2, i2, a4, a5, a6, a14]
      simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide,
        show (5#5 == 6#5) = false by decide, show (5#5 == 14#5) = false by decide, Bool.false_and,
        Bool.true_and, Bool.false_or, Bool.or_false]
      rfl
    · show (tFd x).tP.val (t + 1) = _
      rw [p7, n3, i3, a4, a5]
      simp only [show (5#5 == 4#5) = false by decide, show (5#5 == 5#5) = true by decide, Bool.false_and,
        Bool.true_and, Bool.false_or]
      rfl
    · show (tFd x).mP.val (t + 1) = _
      rw [p8, n4, i4, hidle, a5]
      simp only [show (5#5 == 5#5) = true by decide, Bool.false_and, Bool.true_and, Bool.false_or]
      rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwa : bWAv (tFd x) t = 0#2 ++ (tFd x).fP.val t := by
        unfold bWAv; rw [a0, a4]; rfl
      have hwe : (tFd x).bWE.val t = ((tFd x).segR.val t == 0#3) := by
        rw [m1, a0, a4, a5]; simp
      have hwd : (tFd x).bWD.val t = 0#8 := by
        rw [m2, a0, a5]; rfl
      show (if (tFd x).bWE.val t && a == bWAv (tFd x) t then (tFd x).bWD.val t else _) =
        (if ((tFd x).segR.val t == 0#3) = true then wr _ _ _ else _) a
      rw [hwa, hwe, hwd]
      cases ((tFd x).segR.val t == 0#3) <;> simp [wr] <;> rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : mWEv x (tFd x) t = false := by
        unfold mWEv; rw [hidle, a0]; simp
      show (if mWEv x (tFd x) t && _ then _ else _) = _
      rw [hwe]; rfl
  · -- the loaded byte
    have hS : ∀ u, (tFd x).bMem.val (u + 1) = (topF x).bM u (bRAv (tFd x) u) := fun u => by
      rw [fd_bmem]; rfl
    have hM : ∀ u, (tFd x).mMem.val (u + 1) = (topF x).mM u (mRAv (tFd x) u) := fun u => by
      rw [fd_mmem]; rfl
    rw [hDB]
    obtain ⟨-, -, d3⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
    try simp only at d3
    rw [d3, hS, hM]
    obtain ⟨p1, -, -, -, p5, p6, p7, p8⟩ := top_fd_run x t
    show _ = byteOf ((tFd x).segR.val (t + 1)) ((tFd x).fP.val (t + 1)) ((tFd x).pP.val (t + 1))
      ((tFd x).tP.val (t + 1)) ((tFd x).mP.val (t + 1)) ((topF x).bM t) ((topF x).mM t)
    rw [p5, p6, p7, p8]
    unfold byteOf mRAv
    rcases w_into5 (top_seqOK x) t h5 with h4 | h5t
    · -- from `RD`
      obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ h4
      have hch : (tFd x).changed.val t = true := by rw [fd_changed, h4, h5]; decide
      rw [p1, hch]
      have : bRAv (tFd x) t = 0#2 ++ (tFd x).fN.val t := by
        unfold bRAv; rw [a4]; rfl
      rw [this]; simp
    · -- inside `LD_D`
      obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h5t
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
      have hch : (tFd x).changed.val t = false := by rw [fd_changed, h5t, h5]; decide
      have hbs : (tFd x).byteStep.val t = true := by rw [g3, a5]; simp
      have hlt : ((tFd x).segR.val t).toNat < 4 := by
        rcases hpre with h | h
        · rw [h5t] at h; exact absurd h (by decide)
        · exact h
      rw [p1, hch, hbs]
      have hra : bRAv (tFd x) t =
          (if ((((tFd x).segR.val t == 0#3) && !(tFd x).segLast.val t)) then 0#2 ++ (tFd x).fN.val t else
           if ((((tFd x).segR.val t == 1#3) && (tFd x).segLast.val t) ||
               (((tFd x).segR.val t == 2#3) && !(tFd x).segLast.val t)) then (0#2 ++ (tFd x).tN.val t) + 64#7
           else (0#2 ++ (tFd x).pN.val t) + 32#7) := by
        unfold bRAv; rw [a4, a5]; simp
      rw [hra]
      generalize (tFd x).segLast.val t = sl
      rcases seg4 _ hlt with e | e | e | e <;> rw [e] <;> cases sl <;> simp

end

end Sparkle.IP.PQC.Proof.TopDigFeed

#print axioms Sparkle.IP.PQC.Proof.TopDigFeed.top_fd_run
#print axioms Sparkle.IP.PQC.Proof.TopDigFeed.fd_changed
#print axioms Sparkle.IP.PQC.Proof.TopDigFeed.top_dfeed
