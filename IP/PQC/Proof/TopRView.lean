/-
  IP.PQC.Proof.TopRView — a widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`) exposing what the
  signature buffer's `CP_R` bytes and write addresses are built from (notes/pqc/shared-sponge.md, section 15.31).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied): the
  registers `stR`, `dR`, `rR`, `swR`; the lets `isSWP`, `isD_W`, `isCP_R`, `cmdSign`, `wEn`, `wData`, `wAddr`; the
  digest instance `dig`. Every fact is `Eq.refl`, checked by the kernel against the generated text:
  * `rv_regs` / `rv_next` / `rv_init`: `dR` and `rR` are state slots 5 and 12; their next values are the generated
    lines (`rR`: 0 in `SWP`, the digest's `rHi ++ rMid ++ rLo` at `D_W & found`, rotated left by one byte in `CP_R`,
    else held; `dR`: 0 at `cmdSign`, + 1 at a buffer write outside `SWP`, else held); reset values 0;
  * `rv_comb`: the decode and the buffer's write address `wAddr = isSWP ? swR : dR`;
  * `rv_same`: `stR`, `cmdSign`, `dig` are those of the sequencer view (TopSeqView); `wEn`, `wData`, `wAddr`,
    `isSWP`, `isCP_R` are those of the output view (TopOutView).
  * `dig_r`: the digest's `rHi ++ rMid ++ rLo` is the function `dRS` of its state (DigestResult's `d_out_fn`).
-/
import IP.PQC.Proof.TopOutView
import IP.PQC.Proof.TopForsFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopRView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)
open Sparkle.IP.PQC.Proof.TopOutView (oV tOv slD)

noncomputable section

/-- The `CP_R` view of the top. -/
structure TR (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  dR : Signal dom (BitVec 13)
  rR : Signal dom (BitVec 160)
  swR : Signal dom (BitVec 13)
  isSWP : Signal dom Bool
  isD_W : Signal dom Bool
  isCP_R : Signal dom Bool
  cmdSign : Signal dom Bool
  wEn : Signal dom Bool
  wData : Signal dom (BitVec 8)
  wAddr : Signal dom (BitVec 13)
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTR {dom : DomainConfig} : Sparkle.Core.HasDomain (TR dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyR TR
  stR dR rR swR |
  isSWP isD_W isCP_R cmdSign wEn wData wAddr dig

variable {dom : DomainConfig}

abbrev tBR (x : TIn dom) := topBodyR x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The `CP_R` view of the top's body at a state signal `live`. -/
abbrev rV (x : TIn dom) (live : Signal dom (HList TS)) : TR dom := viewOf (tI x) (tBR x) live
/-- The `CP_R` view at the top's own state loop. -/
abbrev tRv (x : TIn dom) : TR dom := rV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slot 12 (`rR`) of the top (`TS_eq`). -/
def slR (s : HList TS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The registers of the view are the state slots. -/
theorem rv_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (rV x live).stR.val t = slSt (live.val t) ∧ (rV x live).dR.val t = slD (live.val t) ∧
    (rV x live).rR.val t = slR (live.val t) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next values of `rR` and `dR` (the generated register lines). -/
theorem rv_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := rV x live
    slR ((tN x live).val (t + 1)) =
      (if V.isSWP.val t then 0#160 else if (V.isD_W.val t && V.dig.found.val t) then
        (V.dig.rHi.val t ++ V.dig.rMid.val t) ++ V.dig.rLo.val t else
       if V.isCP_R.val t then (V.rR.val t).extractLsb' 0 152 ++ (V.rR.val t).extractLsb' 152 8 else V.rR.val t) ∧
    slD ((tN x live).val (t + 1)) =
      (if V.cmdSign.val t then 0#13 else if (V.wEn.val t && !V.isSWP.val t) then V.dR.val t + 1#13 else V.dR.val t) := by
  intro V
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset values of `rR` and `dR`. -/
theorem rv_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slR ((tN x live).val 0) = 0#160 ∧ slD ((tN x live).val 0) = 0#13 := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The decode and the buffer's write address. -/
theorem rv_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := rV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.isD_W.val t = (V.stR.val t == 8#5) ∧
    V.isCP_R.val t = (V.stR.val t == 12#5) ∧
    V.wAddr.val t = (if V.isSWP.val t then V.swR.val t else V.dR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The `CP_R` view, the sequencer view and the output view are views of the same body. -/
theorem rv_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (rV x live).stR = (sV x live).stR ∧ (rV x live).cmdSign = (sV x live).cmdSign ∧
    (rV x live).dig = (sV x live).dig ∧ (rV x live).wEn = (oV x live).wEn ∧
    (rV x live).wData = (oV x live).wData ∧ (rV x live).wAddr = (oV x live).wAddr ∧
    (rV x live).isSWP = (oV x live).isSWP ∧ (rV x live).isCP_R = (oV x live).isCP_R ∧
    (rV x live).dR = (oV x live).dR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `rR` and `dR` along the top's run: reset values and the generated register lines. -/
theorem rv_run (x : TIn dom) (t : Nat) :
    (tRv x).rR.val 0 = 0#160 ∧ (tRv x).dR.val 0 = 0#13 ∧
    (tRv x).rR.val (t + 1) =
      (if (tRv x).isSWP.val t then 0#160 else if ((tRv x).isD_W.val t && (tRv x).dig.found.val t) then
        ((tRv x).dig.rHi.val t ++ (tRv x).dig.rMid.val t) ++ (tRv x).dig.rLo.val t else
       if (tRv x).isCP_R.val t then ((tRv x).rR.val t).extractLsb' 0 152 ++ ((tRv x).rR.val t).extractLsb' 152 8
       else (tRv x).rR.val t) ∧
    (tRv x).dR.val (t + 1) =
      (if (tRv x).cmdSign.val t then 0#13 else if ((tRv x).wEn.val t && !(tRv x).isSWP.val t) then
        (tRv x).dR.val t + 1#13 else (tRv x).dR.val t) := by
  have r0 := congrArg slR (loop_fixS x 0)
  have d0 := congrArg slD (loop_fixS x 0)
  have r1 := congrArg slR (loop_fixS x (t + 1))
  have d1 := congrArg slD (loop_fixS x (t + 1))
  have g0 := rv_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have g1 := rv_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := rv_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := rv_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨g0.2.2.trans (r0.trans i0.1), g0.2.1.trans (d0.trans i0.2), g1.2.2.trans (r1.trans n1.1),
    g1.2.1.trans (d1.trans n1.2)⟩

end

/-! ## The digest's `R` as a function of its state -/

open Sparkle.IP.PQC.Proof.DigestModel (DSt)
open Sparkle.IP.PQC.Proof.DigRun (dFo)
open Sparkle.IP.PQC.Proof.DigestStutter (DIn dU dState)

/-- The digest's register `rR` (160 bits, state slot 7). -/
abbrev dRRS (s : DSt) : BitVec 160 := s.L.2.2.2.2.2.2.2.1
/-- The digest's outputs `rHi ++ rMid ++ rLo` (the generated output lines, as a function of the state). -/
def dRS (s : DSt) : BitVec 160 :=
  ((if dFo s then (dRRS s).extractLsb' 128 32 else 0#32) ++ (if dFo s then (dRRS s).extractLsb' 64 64 else 0#64))
    ++ (if dFo s then (dRRS s).extractLsb' 0 64 else 0#64)

/-- THE DIGEST'S `R` OUTPUTS are the function `dRS` of its state (kernel `rfl` via `d_out_fn`). -/
theorem dig_r {dom : DomainConfig} (i : DIn dom) (t : Nat) :
    ((dU i).rHi.val t ++ (dU i).rMid.val t) ++ (dU i).rLo.val t = dRS (dState i t) := by
  have h := Sparkle.IP.PQC.Proof.DigestResult.d_out_fn i t
  have h6 := congrArg (fun p => p.2.2.2.2.2.2.1) h
  have h7 := congrArg (fun p => p.2.2.2.2.2.2.2.1) h
  have h8 := congrArg (fun p => p.2.2.2.2.2.2.2.2.1) h
  simp only [Sparkle.IP.PQC.Proof.DigestResult.dOuts] at h6 h7 h8
  rw [h6, h7, h8]; rfl

end Sparkle.IP.PQC.Proof.TopRView

#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_regs
#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_next
#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_init
#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_comb
#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_same
#print axioms Sparkle.IP.PQC.Proof.TopRView.rv_run
#print axioms Sparkle.IP.PQC.Proof.TopRView.dig_r
