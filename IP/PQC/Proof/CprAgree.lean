/-
  IP.PQC.Proof.CprAgree — THE `CP_R` BYTES, TOP vs CLOSED MODEL (notes/pqc/shared-sponge.md, section 15.31, item 1).

  WHAT THEY ARE (generated top, TopRView): in `CP_R` (state 12, the 20 cycles after the `F_W` exit) the signature
  buffer is written at `dR` (`wAddr = dR` outside `SWP`) with `rR[159:152]`, and `rR` is rotated left by one byte per
  cycle. `rR` is loaded at `D_W & found` with the digest's `rHi ++ rMid ++ rLo` (the randomizer `R`, 20 bytes
  big-endian, the digest's own `rR` register gated by `foundR`), cleared in `SWP`, held otherwise. So the 20 `CP_R`
  bytes are `R` from the digest at the found exit of `D_W`, most significant byte first (`rBytes`), at addresses
  `dR .. dR + 19` (`dR = 0` there: OutGen's `dr_zero`).
  THE CLOSED MODEL (OutClosed's `coR`) has the same lines from its own state: its `rR` takes `dRS` of its own digest
  at `D_W` with `found`.
  `cpr_agree`: at the `k`-th `F_W` exits `d1` (closed, sequencer `WO`) / `d2` (top), from `EPre` up to the exits only:
  the last found exits `c1` / `c2` before the exits have equal digest states (they are the found exits of the same
  rank: the found exits before `c` are the `F_W` exits before `d`, `exit_fnd`; the `D_W` outcome lists are
  prefix-compatible, `bpre8_of`, so the found exits of equal count have equal positions, `count_pos`; ForsBlk's
  `exits8_st` gives equal digest states), `rR (d + 1)` is `dRS` of that state on both sides, both are in `CP_R` over
  `d + 1 .. d + 20`, and the 20 bytes written there are EQUAL, `rBytes (dRS ..)`. No `LCmdPre`, nothing after the
  exits.
-/
import IP.PQC.Proof.OutClosed
import IP.PQC.Proof.TopOutFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CprAgree

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.Bpre8 (DR)
open Sparkle.IP.PQC.Proof.TopRView (dRS tRv)
open Sparkle.IP.PQC.Proof.TopOutView (tOv)
open Sparkle.IP.PQC.Proof.OutGen
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.TopOutFeed
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

variable {dom : DomainConfig}

/-- `boutS 8` after a found exit. -/
theorem bout_fnd (W : SeqW) (c : Nat) (a : W.st c = 8#5) (b : W.st (c + 1) = 9#5) :
    boutS 8#5 W (c + 1) = boutS 8#5 W c ++ [(8#5, 9#5)] := by
  unfold boutS
  rw [acc_succ, Nat.zero_add]
  have : isOutS 8#5 W c = true := by unfold isOutS; rw [a, b]; rfl
  rw [this, a, b]; rfl

set_option maxHeartbeats 4000000 in
/-- THE `CP_R` BYTES, TOP vs CLOSED MODEL (see the header). -/
theorem cpr_agree (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WO (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WO (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WO (liveSponge F) ext g r) d1 = nexit (topW x) d2) :
    ∃ c1 c2, c1 < d1 ∧ c2 < d2 ∧ (WO (liveSponge F) ext g r).st c1 = 8#5 ∧
      (WO (liveSponge F) ext g r).st (c1 + 1) = 9#5 ∧ st x c2 = 8#5 ∧ st x (c2 + 1) = 9#5 ∧
      DR (xDO (liveSponge F) ext g r) c1 = DR (inAt (iD x)) c2 ∧
      (coR (liveSponge F) ext g r (d1 + 1)).rR = dRS (DR (inAt (iD x)) c2) ∧
      (tRv x).rR.val (d2 + 1) = dRS (DR (inAt (iD x)) c2) ∧
      (∀ j, j < 20 → (WO (liveSponge F) ext g r).st (d1 + 1 + j) = 12#5) ∧
      (∀ j, j < 20 → st x (d2 + 1 + j) = 12#5) ∧
      acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t)) (d1 + 1) 20 =
        rBytes (dRS (DR (inAt (iD x)) c2)) ∧
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 =
        rBytes (dRS (DR (inAt (iD x)) c2)) := by
  let sp := liveSponge F
  let E' := extG sp (extC sp (extX sp (extO sp ext g r) g) g) g
  have hW1 := ded_seqOK sp (eX sp (extO sp ext g r) g)
  have hW2 := top_seqOK x
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  obtain ⟨c1, hc1, a1, b1, n1, r1⟩ := rr_exit hW1 (co_rrfeed sp ext g r) d1 hx1'.1 hx1'.2
  obtain ⟨c2, hc2, a2, b2, n2, r2⟩ := rr_exit hW2 (top_rrfeed x) d2 hx2'.1 hx2'.2
  -- the digest commands and outcomes up to the exits
  have hsp := liveSponge_ok dom F (inpF sp E' g)
  have ok1 : DigestModel.RunOK (xDO sp ext g r) F :=
    DigestModel.ded_runOK (xDf sp E' g) (svcF dom sp F E' g) hsp.1 hsp.2 (ded_dwired_F sp E' g dom F)
  have ok2 := Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO
  have hd1 := ded_digOK_F sp E' g
  have hd2 := Sparkle.IP.PQC.Proof.Bpre8.top_digOK x
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO E' g d1 d2 hep
  have hb := Sparkle.IP.PQC.Proof.Bpre8.bpre8_of hW1 hW2 hd1 hd2 ok1 ok2 d1 d2 hc
  have hcp := hb (c1 + 1) (c2 + 1) (by omega) (by omega)
  rw [bout_fnd _ c1 a1 b1, bout_fnd _ c2 a2 b2] at hcp
  have hk := count_pos (8#5, 9#5) _ _ hcp (by rw [cnt89, cnt89, n1, n2, hn])
  have o1 : isOutS 8#5 (WO sp ext g r) c1 = true := by unfold isOutS; rw [a1, b1]; rfl
  have o2 : isOutS 8#5 (topW x) c2 = true := by unfold isOutS; rw [a2, b2]; rfl
  have hdr : DR (xDO sp ext g r) c1 = DR (inAt (iD x)) c2 :=
    Sparkle.IP.PQC.Proof.ForsBlk.exits8_st hW1 hW2 hd1 hd2 ok1 ok2 d1 d2 hc _ c1 c2 hc1 hc2 o1 o2 hk rfl
  -- the `CP_R` stretches and bytes
  have rf1 := Sparkle.IP.PQC.Proof.CopyFAgree.wc_rfeed sp (extX sp (extO sp ext g r) g) g
  have rf2 := Sparkle.IP.PQC.Proof.TopCprFeed.top_rfeed x
  obtain ⟨-, l1⟩ := cpr_bytes hW1 rf1 (co_rrfeed sp ext g r) (fun t => wEnO (coR sp ext g r t))
    (fun t => wDataO (coR sp ext g r t)) (fun t h => ⟨(co_cpr sp ext g r t h).1, (co_cpr sp ext g r t h).2.1⟩)
    d1 hx1'.1 hx1'.2
  obtain ⟨-, l2⟩ := cpr_bytes hW2 rf2 (top_rrfeed x) (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t)
    (fun t h => ⟨(top_cpr x t h).1, (top_cpr x t h).2.1⟩) d2 hx2'.1 hx2'.2
  obtain ⟨s1, -⟩ := Sparkle.IP.PQC.Proof.CprFeed.cpr_run hW1 rf1 d1 hx1'.1 hx1'.2
  obtain ⟨s2, -⟩ := Sparkle.IP.PQC.Proof.CprFeed.cpr_run hW2 rf2 d2 hx2'.1 hx2'.2
  have r1' : (coR sp ext g r (d1 + 1)).rR = dRS (DR (inAt (iD x)) c2) := by rw [← hdr]; exact r1
  refine ⟨c1, c2, hc1, hc2, a1, b1, a2, b2, hdr, r1', r2, s1, s2, ?_, ?_⟩
  · rw [l1]; exact congrArg rBytes r1'
  · rw [l2]; exact congrArg rBytes r2

end Sparkle.IP.PQC.Proof.CprAgree

#print axioms Sparkle.IP.PQC.Proof.CprAgree.bout_fnd
#print axioms Sparkle.IP.PQC.Proof.CprAgree.cpr_agree
