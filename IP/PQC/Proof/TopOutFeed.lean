/-
  IP.PQC.Proof.TopOutFeed — THE GENERATED TOP SATISFIES OutGen's feeder conditions (notes/pqc/shared-sponge.md,
  section 15.31): from the kernel-`rfl` views TopOutView, TopCopyView, TopRView and TopSeqView.
  * `top_outF`: `OutF` for the top's `outValidR`, `oaR`, `totR`, `kphR`, the signature buffer (`oBuf`, the
    `Signal.memState` of its generated write port) and its registered read `sigByte`, with the external `outReady`;
  * `top_rrfeed`: `RRFeed` for the top's `rR` with its digest (`inAt (iD x)`);
  * `top_drfeed`: `DRFeed` for the top's `dR` and buffer write enable;
  * `top_mem`, `top_addr`, `top_cpr`, `top_tot`, `top_off`: the buffer's write port, the write address outside `SWP`,
    the `CP_R` writes, the `totR` line, no write in `LD_L` / `L_S` / `L_W` / `OUT`.
-/
import IP.PQC.Proof.OutGen

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopOutFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq sq_comb)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopCopyView (cV tCp cp_comb cp_same cp_run)
open Sparkle.IP.PQC.Proof.TopOutView
open Sparkle.IP.PQC.Proof.TopRView
open Sparkle.IP.PQC.Proof.OutPhase (ost ochanged odl oBuf)
open Sparkle.IP.PQC.Proof.OutGen
open Sparkle.IP.PQC.Proof.TopDigView (iD top_dig_seq)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)

noncomputable section

variable {dom : DomainConfig}

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The copy view's `rR` is the `CP_R` view's (kernel `rfl`). -/
theorem cr_same (x : TIn dom) (live : Signal dom (HList TS)) : (cV x live).rR = (rV x live).rR := by
  kernel_rfl

abbrev L0 (x : TIn dom) := Signal.loop (nextOf (tI x) (tB x))

/-- The decode of the output view at the top's state. -/
theorem odec (x : TIn dom) (t : Nat) :
    (tOv x).isSWP.val t = (st x t == 0#5) ∧ (tOv x).isCP_R.val t = (st x t == 12#5) ∧
    (tOv x).isCP_F.val t = (st x t == 13#5) ∧ (tOv x).isCP_L.val t = (st x t == 17#5) ∧
    (tOv x).isOUT.val t = (st x t == 18#5) := by
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := ov_comb x (L0 x) t
  rw [ost] at c0 c1 c2 c3 c4
  exact ⟨c0, c1, c2, c3, c4⟩

/-- The write enable of the buffer. -/
theorem owen (x : TIn dom) (t : Nat) : (tOv x).wEn.val t =
    (((st x t == 0#5) || (st x t == 12#5)) || ((st x t == 13#5 || st x t == 17#5) && (tCp x).kphR.val t == 3#2)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, -, -, -, cw, -⟩ := ov_comb x (L0 x) t
  rw [cw, c0, c1, c2, c3, c5, ost, (ov_same x (L0 x)).2.2.2.2.2.2.2.1]

/-- THE OUTPUT REGISTERS OF THE TOP (`OutF`). -/
theorem top_outF (x : TIn dom) : OutF (topW x) (fun t => (tOv x).outValidR.val t) (fun t => (tOv x).oaR.val t)
    (fun t => (tOv x).totR.val t) (fun t => (tCp x).kphR.val t) (fun t => oBuf x t) (fun t => (tOv x).sigByte.val t)
    (fun t => x.outReady.val t) := by
  have hacc : ∀ t, (tOv x).outAcc.val t =
      oacc (topW x) (fun t => (tOv x).outValidR.val t) (fun t => x.outReady.val t) t := by
    intro t
    rw [(ov_comb x (L0 x) t).2.2.2.2.2.2.2.1, (odec x t).2.2.2.2]; rfl
  have hk3 : ∀ t, (tOv x).kph3.val t = ((tCp x).kphR.val t == 3#2) := by
    intro t; rw [(ov_comb x (L0 x) t).2.2.2.2.2.1, (ov_same x (L0 x)).2.2.2.2.2.2.2.1]
  refine ⟨fun t => ?_, fun t h => ?_, fun t => ?_, fun t => ?_, fun t h h' => ?_, fun t h => ?_, fun t h => ?_,
    fun t => ?_⟩
  · show (tOv x).sigByte.val (t + 1) = _
    rw [ov_mem]; rfl
  · funext a
    show Signal.memState _ _ _ _ (t + 1) a = _
    rw [Signal.memState_succ]
    have : (tOv x).wEn.val t = false := by rw [owen]; simp only [topW] at h; rw [h]; rfl
    rw [this]; rfl
  · show (tOv x).outValidR.val (t + 1) = _
    rw [(ov_run x t).2.2.2.2.2, (odec x t).2.2.2.2, hacc, hk3]
    show _ = (if st x t == 18#5 then _ else _)
    cases (st x t == 18#5) <;> cases oacc (topW x) (fun t => (tOv x).outValidR.val t) (fun t => x.outReady.val t) t <;>
      cases (tOv x).outValidR.val t <;> cases ((tCp x).kphR.val t == 3#2) <;> rfl
  · show (tOv x).oaR.val (t + 1) = _
    rw [(ov_run x t).2.2.2.1, ochanged, hacc]; rfl
  · simp only [topW] at h h'
    rw [(cp_run x t).2.2.1, Sparkle.IP.PQC.Proof.TopCopy.changed_eq, h, h']
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := cp_comb x (L0 x) t
    rw [Sparkle.IP.PQC.Proof.TopCopy.cst] at c1 c3 c6 c7
    rw [c1, c3, c6, c7, h, show (tCp x).outAcc.val t = (tOv x).outAcc.val t from by
      rw [(ov_same x (L0 x)).2.2.2.2.2.2.2.2.2.2.2.2.1], hacc,
      show (tCp x).kph3.val t = (tOv x).kph3.val t from by rw [(ov_same x (L0 x)).2.2.2.2.2.2.2.2.2.2.2.2.2], hk3]
    rfl
  · simp only [topW] at h
    rw [(cp_run x t).2.2.1, Sparkle.IP.PQC.Proof.TopCopy.changed_eq]
    have : (st x (t + 1) == st x t) = false := by simpa using h
    rw [this]; rfl
  · simp only [topW] at h
    show (tOv x).totR.val (t + 1) = _
    rw [(ov_run x t).2.2.2.2.1, (odec x t).2.2.2.1, h]; rfl
  · rw [odl, (ov_comb x (L0 x) t).2.2.2.2.2.2.2.2.1, hacc, (ov_comb x (L0 x) t).2.2.2.2.2.2.1]; rfl

/-- THE TOP's `R` REGISTER (`RRFeed`). -/
theorem top_rrfeed (x : TIn dom) : RRFeed (topW x) (inAt (iD x)) (fun t => (tRv x).rR.val t) := by
  refine ⟨fun t => ?_⟩
  obtain ⟨c0, c1, c2, -⟩ := rv_comb x (L0 x) t
  have hs : (tRv x).stR.val t = st x t := by rw [(rv_same x (L0 x)).1]
  rw [hs] at c0 c1 c2
  have hd : (tRv x).dig = (tSeq x).dig := (rv_same x (L0 x)).2.2.1
  show (tRv x).rR.val (t + 1) = _
  rw [(rv_run x t).2.2.1, c0, c1, c2, hd, top_dig_seq, dig_r, ← Sparkle.IP.PQC.Proof.TopForsFeed.top_dR]
  show _ = (if st x t == 0#5 then _ else if (st x t == 8#5 && (tSeq x).dig.found.val t) then _ else _)
  rw [top_dig_seq]; rfl

/-- THE TOP's WRITE POINTER (`DRFeed`). -/
theorem top_drfeed (x : TIn dom) : DRFeed (topW x) (fun t => (tOv x).wEn.val t) (fun t => (tRv x).dR.val t) := by
  refine ⟨fun t => ?_, fun t h => ?_⟩
  · have hs : ((topW x).cSOk t || (topW x).cSNo t) = (tRv x).cmdSign.val t := by
      show ((tSeq x).cmdSignOk.val t || (tSeq x).cmdSignNo.val t) = _
      obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, -⟩ := sq_comb x (L0 x) t
      rw [b, a, (rv_same x (L0 x)).2.1]
      cases (tSeq x).cmdSign.val t <;> cases (tSeq x).keyValidR.val t <;> cases x.loadEn.val t <;> rfl
    show (tRv x).dR.val (t + 1) = _
    rw [(rv_run x t).2.2.2, hs, (rv_same x (L0 x)).2.2.2.1, (rv_same x (L0 x)).2.2.2.2.2.2.1, (odec x t).1]; rfl
  · rw [owen] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [topW]
    rcases h with (h | h) | ⟨h | h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- THE TOP's BUFFER WRITE PORT. -/
theorem top_mem (x : TIn dom) (t : Nat) (a : BitVec 13) : oBuf x (t + 1) a =
    (if ((tOv x).wEn.val t && a == (tOv x).wAddr.val t) then (tOv x).wData.val t else oBuf x t a) := by
  show Signal.memState _ _ _ _ (t + 1) a = _
  rw [Signal.memState_succ]

/-- The write address outside `SWP` is `dR`. -/
theorem top_addr (x : TIn dom) (t : Nat) (h : st x t ≠ 0#5) : (tOv x).wAddr.val t = (tRv x).dR.val t := by
  rw [← (rv_same x (L0 x)).2.2.2.2.2.1]
  obtain ⟨c0, -, -, c3⟩ := rv_comb x (L0 x) t
  rw [c3, c0, (rv_same x (L0 x)).1]
  have : ((tSeq x).stR.val t == 0#5) = false := by simpa using h
  rw [this]; rfl

/-- THE TOP's `CP_R` WRITES. -/
theorem top_cpr (x : TIn dom) (t : Nat) (h : (topW x).st t = 12#5) :
    (tOv x).wEn.val t = true ∧ (tOv x).wData.val t = ((tRv x).rR.val t).extractLsb' 152 8 ∧
    (tOv x).wAddr.val t = (tRv x).dR.val t := by
  simp only [topW] at h
  refine ⟨by rw [owen, h]; rfl, ?_, top_addr x t (by rw [h]; decide)⟩
  obtain ⟨c0, -, c2, -, -, -, -, -, -, -, -, cd, -⟩ := cp_comb x (L0 x) t
  rw [Sparkle.IP.PQC.Proof.TopCopy.cst] at c0 c2
  rw [(ov_same x (L0 x)).2.2.2.2.2.2.2.2.2.1, cd, c0, c2, h, cr_same]; rfl

/-- THE TOP's `totR` LINE. -/
theorem top_tot (x : TIn dom) (t : Nat) : (tOv x).totR.val (t + 1) =
    (if (((topW x).st t == 17#5 && (topW x).cp t) && (topW x).ly2 t) then (tRv x).dR.val t + 1#13
     else (tOv x).totR.val t) := by
  rw [(ov_run x t).2.2.2.2.1, (odec x t).2.2.2.1, (ov_same x (L0 x)).2.2.2.2.2.2.1, (ov_same x (L0 x)).2.2.2.2.2.1,
    ← (rv_same x (L0 x)).2.2.2.2.2.2.2.2]
  rfl

/-- No buffer write in `LD_L`, `L_S`, `L_W`, `OUT`. -/
theorem top_off (x : TIn dom) (t : Nat) (h : st x t = 14#5 ∨ st x t = 15#5 ∨ st x t = 16#5 ∨ st x t = 18#5) :
    (tOv x).wEn.val t = false := by
  rw [owen]; rcases h with h | h | h | h <;> rw [h] <;> rfl

/-- In the copy states the buffer's write port is the copy view's. -/
theorem top_wcp (x : TIn dom) (t : Nat) :
    (tOv x).wEn.val t = (tCp x).wEn.val t ∧ (tOv x).wData.val t = (tCp x).wData.val t := by
  rw [(ov_same x (L0 x)).2.2.2.2.2.2.2.2.1, (ov_same x (L0 x)).2.2.2.2.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩

end

end Sparkle.IP.PQC.Proof.TopOutFeed

#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.cr_same
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_outF
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_rrfeed
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_drfeed
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_mem
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_addr
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_cpr
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_tot
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_off
#print axioms Sparkle.IP.PQC.Proof.TopOutFeed.top_wcp
