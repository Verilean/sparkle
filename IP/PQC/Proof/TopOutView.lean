/-
  IP.PQC.Proof.TopOutView — a widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`) exposing the
  output phase `OUT` (18) (notes/pqc/shared-sponge.md, section 15.30, item 2).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied): the
  registers `stR`, `kphR`, `dR`, `lyR`, `oaR`, `totR`, `outValidR`; the lets `isSWP`, `isCP_R`, `isCP_F`, `isCP_L`,
  `isOUT`, `kph3`, `cpEnd`, `outLastV`, `outAcc`, `doneLast`, `wEn`, `wData`, `wAddr`, `sigByte`, `stNew`, `changed`;
  and the output record. Every fact is `Eq.refl`, checked by the kernel against the generated text:
  * `ov_regs` / `ov_next` / `ov_init`: `oaR`, `totR`, `outValidR` are state slots 8, 9, 25 (`dR` 5); their next values
    are the generated lines (`oaR`: 0 on `changed`, + 1 on `outAcc`; `totR`: `dR + 1` at the last-layer copy end
    `CP_L & cpEnd & lyR == 2`; `outValidR`: in `OUT`, false on `outAcc`, else set by `outValidR | kph3`; false
    outside `OUT`); reset values 0 / false;
  * `ov_comb`: the decode, `kph3`, `outLastV = outValidR & (oaR + 1 == totR)`, `outAcc = OUT & outValidR & outReady`,
    `doneLast = outAcc & outLastV`, the buffer's write enable, `changed`, and the three output ports
    (`outValid = outValidR`, `outData = outValidR ? sigByte : 0`, `outLast = outValidR & outLastV`);
  * `ov_mem`: `sigByte` IS `Signal.memory wAddr wData wEn oaR` (the signature buffer, registered read at `oaR`);
  * `ov_same`: the registers and lets shared with the copy view (TopCopyView) and the sequencer view (TopSeqView).
-/
import IP.PQC.Proof.TopCopyView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopOutView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)
open Sparkle.IP.PQC.Proof.TopCopyView (cV tCp slKph)

noncomputable section

/-- The output view of the top. -/
structure TOut (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  kphR : Signal dom (BitVec 2)
  dR : Signal dom (BitVec 13)
  lyR : Signal dom (BitVec 2)
  oaR : Signal dom (BitVec 13)
  totR : Signal dom (BitVec 13)
  outValidR : Signal dom Bool
  isSWP : Signal dom Bool
  isCP_R : Signal dom Bool
  isCP_F : Signal dom Bool
  isCP_L : Signal dom Bool
  isOUT : Signal dom Bool
  kph3 : Signal dom Bool
  cpEnd : Signal dom Bool
  outLastV : Signal dom Bool
  outAcc : Signal dom Bool
  doneLast : Signal dom Bool
  wEn : Signal dom Bool
  wData : Signal dom (BitVec 8)
  wAddr : Signal dom (BitVec 13)
  sigByte : Signal dom (BitVec 8)
  stNew : Signal dom (BitVec 5)
  changed : Signal dom Bool
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTOut {dom : DomainConfig} : Sparkle.Core.HasDomain (TOut dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyO TOut
  stR kphR dR lyR oaR totR outValidR |
  isSWP isCP_R isCP_F isCP_L isOUT kph3 cpEnd outLastV outAcc doneLast wEn wData wAddr sigByte stNew changed

variable {dom : DomainConfig}

abbrev tBO (x : TIn dom) := topBodyO x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The output view of the top's body at a state signal `live`. -/
abbrev oV (x : TIn dom) (live : Signal dom (HList TS)) : TOut dom := viewOf (tI x) (tBO x) live
/-- The output view at the top's own state loop. -/
abbrev tOv (x : TIn dom) : TOut dom := oV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slots 5 (`dR`), 8 (`oaR`), 9 (`totR`), 25 (`outValidR`) of the top (`TS_eq`). -/
def slD (s : HList TS) : BitVec 13 := s.2.2.2.2.2.1
def slOa (s : HList TS) : BitVec 13 := s.2.2.2.2.2.2.2.2.1
def slTot (s : HList TS) : BitVec 13 := s.2.2.2.2.2.2.2.2.2.1
def slOv (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The registers of the view are the state slots. -/
theorem ov_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := oV x live
    V.stR.val t = slSt (live.val t) ∧ V.kphR.val t = slKph (live.val t) ∧ V.dR.val t = slD (live.val t) ∧
    V.oaR.val t = slOa (live.val t) ∧ V.totR.val t = slTot (live.val t) ∧ V.outValidR.val t = slOv (live.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next values of `oaR`, `totR`, `outValidR` (the generated register lines). -/
theorem ov_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := oV x live
    slOa ((tN x live).val (t + 1)) =
      (if V.changed.val t then 0#13 else if V.outAcc.val t then V.oaR.val t + 1#13 else V.oaR.val t) ∧
    slTot ((tN x live).val (t + 1)) =
      (if ((V.isCP_L.val t && V.cpEnd.val t) && (V.lyR.val t == 2#2)) then V.dR.val t + 1#13 else V.totR.val t) ∧
    slOv ((tN x live).val (t + 1)) =
      (if V.isOUT.val t then (if V.outAcc.val t then false else
        if (V.outValidR.val t || (V.isOUT.val t && V.kph3.val t)) then true else false) else false) := by
  intro V
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset values of `oaR`, `totR`, `outValidR`. -/
theorem ov_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slOa ((tN x live).val 0) = 0#13 ∧ slTot ((tN x live).val 0) = 0#13 ∧ slOv ((tN x live).val 0) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The decode, the handshake lets, the buffer's write enable, `changed` and the output ports. -/
theorem ov_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := oV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.isCP_R.val t = (V.stR.val t == 12#5) ∧
    V.isCP_F.val t = (V.stR.val t == 13#5) ∧ V.isCP_L.val t = (V.stR.val t == 17#5) ∧
    V.isOUT.val t = (V.stR.val t == 18#5) ∧ V.kph3.val t = (V.kphR.val t == 3#2) ∧
    V.outLastV.val t = (V.outValidR.val t && (V.oaR.val t + 1#13 == V.totR.val t)) ∧
    V.outAcc.val t = ((V.isOUT.val t && V.outValidR.val t) && x.outReady.val t) ∧
    V.doneLast.val t = (V.outAcc.val t && V.outLastV.val t) ∧
    V.wEn.val t = ((V.isSWP.val t || V.isCP_R.val t) || ((V.isCP_F.val t || V.isCP_L.val t) && V.kph3.val t)) ∧
    V.changed.val t = !(V.stNew.val t == V.stR.val t) ∧
    V.out.outValid.val t = V.outValidR.val t ∧
    V.out.outData.val t = (if V.outValidR.val t then V.sigByte.val t else 0#8) ∧
    V.out.outLast.val t = (V.outValidR.val t && V.outLastV.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `sigByte` IS `Signal.memory` of the generated ports: the signature buffer read at `oaR`. -/
theorem ov_mem (x : TIn dom) (live : Signal dom (HList TS)) :
    (oV x live).sigByte = Signal.memory (oV x live).wAddr (oV x live).wData (oV x live).wEn (oV x live).oaR := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The output view, the copy view and the sequencer view are views of the same body. -/
theorem ov_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (oV x live).stR = (sV x live).stR ∧ (oV x live).stNew = (sV x live).stNew ∧
    (oV x live).doneLast = (sV x live).doneLast ∧ (oV x live).outValidR = (sV x live).outValidR ∧
    (oV x live).outLastV = (sV x live).outLastV ∧ (oV x live).lyR = (sV x live).lyR ∧
    (oV x live).cpEnd = (sV x live).cpEnd ∧
    (oV x live).kphR = (cV x live).kphR ∧ (oV x live).wEn = (cV x live).wEn ∧ (oV x live).wData = (cV x live).wData ∧
    (oV x live).changed = (cV x live).changed ∧ (oV x live).isOUT = (cV x live).isOUT ∧
    (oV x live).outAcc = (cV x live).outAcc ∧ (oV x live).kph3 = (cV x live).kph3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `oaR`, `totR`, `outValidR` along the top's run: reset values and the generated register lines. -/
theorem ov_run (x : TIn dom) (t : Nat) :
    (tOv x).oaR.val 0 = 0#13 ∧ (tOv x).totR.val 0 = 0#13 ∧ (tOv x).outValidR.val 0 = false ∧
    (tOv x).oaR.val (t + 1) =
      (if (tOv x).changed.val t then 0#13 else if (tOv x).outAcc.val t then (tOv x).oaR.val t + 1#13
       else (tOv x).oaR.val t) ∧
    (tOv x).totR.val (t + 1) =
      (if (((tOv x).isCP_L.val t && (tOv x).cpEnd.val t) && ((tOv x).lyR.val t == 2#2)) then (tOv x).dR.val t + 1#13
       else (tOv x).totR.val t) ∧
    (tOv x).outValidR.val (t + 1) =
      (if (tOv x).isOUT.val t then (if (tOv x).outAcc.val t then false else
        if ((tOv x).outValidR.val t || ((tOv x).isOUT.val t && (tOv x).kph3.val t)) then true else false)
       else false) := by
  have o0 := congrArg slOa (loop_fixS x 0)
  have u0 := congrArg slTot (loop_fixS x 0)
  have v0 := congrArg slOv (loop_fixS x 0)
  have o1 := congrArg slOa (loop_fixS x (t + 1))
  have u1 := congrArg slTot (loop_fixS x (t + 1))
  have v1 := congrArg slOv (loop_fixS x (t + 1))
  have r0 := ov_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := ov_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := ov_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := ov_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r0.2.2.2.1.trans (o0.trans i0.1), r0.2.2.2.2.1.trans (u0.trans i0.2.1),
    r0.2.2.2.2.2.trans (v0.trans i0.2.2), r1.2.2.2.1.trans (o1.trans n1.1), r1.2.2.2.2.1.trans (u1.trans n1.2.1),
    r1.2.2.2.2.2.trans (v1.trans n1.2.2)⟩

end

end Sparkle.IP.PQC.Proof.TopOutView

#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_regs
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_next
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_init
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_comb
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_mem
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_same
#print axioms Sparkle.IP.PQC.Proof.TopOutView.ov_run
