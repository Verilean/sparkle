/-
  IP.PQC.Proof.TopSeedFeed — the generated top's seed buffer is wired as `SFeed` (SeedWin) says
  (notes/pqc/shared-sponge.md, section 15.26).

  * `fv_wipe0` (kernel `rfl`): the reset value of `wipeR` is false.
  * `topWp x`: the top's `wipeR`. `top_sfeed`: `SFeed (topW x) (topE x) (topF x) (topG x) (topM x) (topWp x)`: the
    buffer `sMem` (`Signal.memState` of its generated write port, 0 at reset) is written at `idle & loadEn` with
    `loadData` at `sP` (whatever command comes with it) and at `SWP & wipeR` with 0 at `swR[6:0]`, nowhere else;
    `sP <~ sN` (`sInc = idle & loadEn | LD_F & seg = 1 | LD_L & seg = 1`, `+ 1` mod 32); `wipeR` set at `cmdClr`,
    cleared at `SWP & sweepEnd`; the `LD_L` counters from the generated `segR` / `cR` lines (`changed`, `byteStep`,
    `segLastV` = 19 / 31 / 19, `lastSeg` = segment 2).
-/
import IP.PQC.Proof.TopForsFeed
import IP.PQC.Proof.TopMemFeed
import IP.PQC.Proof.SeedWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopSeedFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.TopMemView
open Sparkle.IP.PQC.Proof.TopFView
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_fd_run fd_st fd_changed inc32 fd_dec_at top_se)
open Sparkle.IP.PQC.Proof.TopMemFeed (topM)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_fv_run fv_st fv_dec_at seg_at)
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.DigFeed (FdS wr)
open Sparkle.IP.PQC.Proof.SeedWin

noncomputable section

variable {dom : DomainConfig}

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The reset value of `wipeR`. -/
theorem fv_wipe0 (x : TIn dom) (live : Signal dom (HList TS)) : slWipe ((tN x live).val 0) = false := by
  kernel_rfl

/-- The top's wipe flag. -/
def topWp (x : TIn dom) (t : Nat) : Bool := (tFv x).wipeR.val t

theorem segLV_14 : ∀ s : BitVec 3, Sparkle.IP.PQC.Proof.FeedClosed.segLV 14#5 s = lvL s := by decide +kernel
theorem lastSeg_14 : ∀ s : BitVec 3, Sparkle.IP.PQC.Proof.FeedClosed.lastSeg 14#5 s = (s == 2#3) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP'S SEED BUFFER SATISFIES `SFeed`. -/
theorem top_sfeed (x : TIn dom) :
    SFeed (topW x) (Sparkle.IP.PQC.Proof.ExtChain.topE x) (topF x) (topG x) (topM x) (topWp x) := by
  have S := fv_same x (Signal.loop (nextOf (tI x) (tB x)))
  have hsw : ∀ t, (tFv x).swR.val t = (topM x).sw t := fun t => by
    rw [S.2.2.2.2.1]
    show (tFd x).swR.val t = (tMv x).swR.val t
    rw [(mv_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.1]
  have hseg : ∀ t, (tFv x).segR.val t = (topF x).seg t := fun t => by rw [S.2.1]; rfl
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
  refine ⟨fun a => rfl, ?_, fun t => ?_, fun t h1 => ?_, fun t h0 => ?_, fun t h0 h1 => ?_, fun t h h14 => ?_,
    fun t h14 h14' => ?_, fun t h14 => ?_⟩
  · -- reset
    show (tFv x).wipeR.val 0 = false
    rw [(fv_regs x (Signal.loop (nextOf (tI x) (tB x))) 0).2.2.2.1, loop_fixS x 0, fv_wipe0]
  · -- the wipe flag
    show (tFv x).wipeR.val (t + 1) = (if (tSeq x).cmdClr.val t then true else
      if ((topW x).st t == 0#5 && (tSeq x).sweepEnd.val t) then false else (tFv x).wipeR.val t)
    rw [(top_fv_run x t).2.2.2.1, S.2.2.2.2.2.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (fv_dec_at x t _ rfl).1]
  · -- `IDLE`: the seed byte
    obtain ⟨v0, v1, -, v6, -, -, v14⟩ := fv_dec_at x t _ h1
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    refine ⟨?_, ?_⟩
    · show (tFv x).sP.val (t + 1) = (if x.loadEn.val t then (tFv x).sP.val t + 1#5 else (tFv x).sP.val t)
      rw [(top_fv_run x t).2.2.2.2, s2, s1, v1, v6, v14, inc32]
      cases x.loadEn.val t <;> simp
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : sWEv x (tFv x) t = x.loadEn.val t := by unfold sWEv; rw [v1, v0]; simp
      have hwa : sWAv (tFv x) t = 0#2 ++ (tFv x).sP.val t := by unfold sWAv; rw [v0]; rfl
      have hwd : sWDv x (tFv x) t = x.loadData.val t := by unfold sWDv; rw [v0]; rfl
      show (if sWEv x (tFv x) t && a == sWAv (tFv x) t then sWDv x (tFv x) t else _) =
        (if x.loadEn.val t = true then wr _ _ _ else _) a
      rw [hwe, hwa, hwd]
      cases x.loadEn.val t <;> simp [wr] <;> rfl
  · -- `SWP`: the pointer holds, the wipe
    obtain ⟨v0, v1, -, v6, -, -, v14⟩ := fv_dec_at x t _ h0
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    refine ⟨?_, ?_⟩
    · show (tFv x).sP.val (t + 1) = (tFv x).sP.val t
      rw [(top_fv_run x t).2.2.2.2, s2, s1, v1, v6, v14]; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : sWEv x (tFv x) t = (tFv x).wipeR.val t := by unfold sWEv; rw [v1, v0]; simp
      have hwa : sWAv (tFv x) t = BitVec.extractLsb' 0 7 ((topM x).sw t) := by unfold sWAv; rw [v0, hsw]; rfl
      have hwd : sWDv x (tFv x) t = 0#8 := by unfold sWDv; rw [v0]; rfl
      show (if sWEv x (tFv x) t && a == sWAv (tFv x) t then sWDv x (tFv x) t else _) =
        (if (tFv x).wipeR.val t = true then wr _ _ _ else _) a
      rw [hwe, hwa, hwd]
      cases (tFv x).wipeR.val t <;> simp [wr] <;> rfl
  · -- elsewhere
    obtain ⟨v0, v1, -, v6, -, -, v14⟩ := fv_dec_at x t _ rfl
    have b0 : ((topW x).st t == 0#5) = false := by simpa using h0
    have b1 : ((topW x).st t == 1#5) = false := by simpa using h1
    obtain ⟨s1, s2⟩ := fv_s x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at s1 s2
    refine ⟨?_, ?_⟩
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : sWEv x (tFv x) t = false := by unfold sWEv; rw [v1, v0, b0, b1]; simp
      show (if sWEv x (tFv x) t && _ then _ else _) = _
      rw [hwe]; rfl
    · show (tFv x).sP.val (t + 1) = _
      rw [(top_fv_run x t).2.2.2.2, s2, s1, v1, v6, v14, b1, inc32, hseg]
      show _ = (if (((topW x).st t == 6#5 || (topW x).st t == 14#5) && (topF x).seg t == 1#3) then
        (tFv x).sP.val t + 1#5 else (tFv x).sP.val t)
      cases ((topW x).st t == 6#5) <;> cases ((topW x).st t == 14#5) <;> simp
  · -- the entry into `LD_L`
    have hch : (tFd x).changed.val t = true := by
      rw [fd_changed, h14]
      have : ((14#5 : BitVec 5) == (topW x).st t) = false := by
        cases e : ((14#5 : BitVec 5) == (topW x).st t)
        · rfl
        · exact absurd (by simpa using e) (Ne.symm h)
      rw [this]; rfl
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    refine ⟨?_, ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
  · -- one step inside `LD_L`
    obtain ⟨b, l, g⟩ := tab t _ h14
    have hch : (tFd x).changed.val t = false := by rw [fd_changed, h14, h14']; decide
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    have hbs : (tFd x).byteStep.val t = true := by rw [b]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lvL ((tFd x).segR.val t)) := by
      rw [l, segLV_14]
    refine ⟨?_, ?_⟩
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; first | rfl | simp
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; first | rfl | simp
  · -- the end of `LD_L`
    obtain ⟨b, l, g⟩ := tab t _ h14
    rw [seg_at x t _ h14, b, l, g, segLV_14, lastSeg_14]
    simp only [show (14#5 == 5#5) = false by decide, show (14#5 == 6#5) = false by decide,
      show (14#5 == 9#5) = false by decide, show (14#5 == 12#5) = false by decide,
      show (14#5 == 14#5) = true by decide, Bool.false_or, Bool.true_or, Bool.true_and]
    rfl

end

end Sparkle.IP.PQC.Proof.TopSeedFeed

#print axioms Sparkle.IP.PQC.Proof.TopSeedFeed.fv_wipe0
#print axioms Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed
