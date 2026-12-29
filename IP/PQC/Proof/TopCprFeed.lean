/-
  IP.PQC.Proof.TopCprFeed — the generated top's `CP_R` counters satisfy `RFeed` (notes/pqc/shared-sponge.md,
  section 15.28, item 1): the generated `segR` / `cR` lines restart on a state change and step in `CP_R`
  (`byteStep` holds in state 12), with `segLastV 12 0 = 19` and `lastSeg` = segment 0; the step end is `stEnd`.
-/
import IP.PQC.Proof.TopSeedFeed
import IP.PQC.Proof.CprFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopCprFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_fd_run fd_st fd_changed fd_dec_at)
open Sparkle.IP.PQC.Proof.TopForsFeed (seg_at)
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.CprFeed

noncomputable section

variable {dom : DomainConfig}

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP'S `CP_R` COUNTERS SATISFY `RFeed`. -/
theorem top_rfeed (x : TIn dom) : RFeed (topW x) (topF x) := by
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
  refine ⟨fun t h h12 => ?_, fun t h12 h12' => ?_, fun t h12 => ?_⟩
  · -- the entry into `CP_R`
    have hch : (tFd x).changed.val t = true := by
      rw [fd_changed, h12]
      have : ((12#5 : BitVec 5) == (topW x).st t) = false := by
        cases e : ((12#5 : BitVec 5) == (topW x).st t)
        · rfl
        · exact absurd (by simpa using e) (Ne.symm h)
      rw [this]; rfl
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    refine ⟨?_, ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
  · -- one step inside `CP_R`
    obtain ⟨b, l, g⟩ := tab t _ h12
    have hch : (tFd x).changed.val t = false := by rw [fd_changed, h12, h12']; decide
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    have hbs : (tFd x).byteStep.val t = true := by rw [b]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lv12 ((tFd x).segR.val t)) := by
      rw [l, segLV_12]
    refine ⟨?_, ?_⟩
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; first | rfl | simp
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; first | rfl | simp
  · -- the end of `CP_R`
    obtain ⟨b, l, g⟩ := tab t _ h12
    rw [seg_at x t _ h12, b, l, g, segLV_12, lastSeg_12]
    simp only [show (12#5 == 5#5) = false by decide, show (12#5 == 6#5) = false by decide,
      show (12#5 == 9#5) = false by decide, show (12#5 == 12#5) = true by decide, Bool.false_or, Bool.true_or,
      Bool.or_true, Bool.true_and]
    rfl

end

end Sparkle.IP.PQC.Proof.TopCprFeed

#print axioms Sparkle.IP.PQC.Proof.TopCprFeed.top_rfeed
