/-
  IP.PQC.Proof.TopCopyView — a THIRD widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), exposing
  what the copy phases `CP_F` (13) and `CP_L` (17) are built from (notes/pqc/shared-sponge.md, section 15.12).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied): the
  registers `stR`, `segR`, `kphR`, `aR`, `rR`; the lets `isSWP`, `isRD`, `isCP_R`, `isCP_F`, `isLD_L`, `isL_S`,
  `isCP_L`, `isOUT`, `kph3`, `outAcc`, `layLd`, `layMLd`, `wEn`, `wData`, `stNew`, `changed`; the unit instances `fors`,
  `lay`. Every fact is `Eq.refl`, checked by the kernel against the generated text:
  * `cp_regs` / `cp_next` / `cp_init`: `kphR`, `aR` are state slots 3, 4; their next values are the generated lines
    (`kphR`: 0 on `changed`, +1 in `RD` / `CP_F` / `CP_L`, the `OUT` handshake otherwise; `aR`: 0 on `changed`, +1 on
    a copy write `(CP_F | CP_L) & kph3`); reset values 0;
  * `cp_comb`: the state decode, `kph3`, `changed = !(stNew == stR)`, the write enable `wEn` and data `wData` of the
    signature buffer (`CP_F` writes `fors.rdData`, `CP_L` writes `lay.rdData`), the layer's load lets;
  * `cp_same`: `stR`, `stNew`, `aR`, `fors`, `lay`, `layLd`, `layMLd`, `isL_S` are those of the sequencer view `TSeq`.
-/
import IP.PQC.Proof.TopSeqView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopCopyView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)

noncomputable section

/-- The copy-phase view of the top. -/
structure TCp (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  kphR : Signal dom (BitVec 2)
  aR : Signal dom (BitVec 12)
  rR : Signal dom (BitVec 160)
  isSWP : Signal dom Bool
  isRD : Signal dom Bool
  isCP_R : Signal dom Bool
  isCP_F : Signal dom Bool
  isLD_L : Signal dom Bool
  isL_S : Signal dom Bool
  isCP_L : Signal dom Bool
  isOUT : Signal dom Bool
  kph3 : Signal dom Bool
  outAcc : Signal dom Bool
  layLd : Signal dom Bool
  layMLd : Signal dom Bool
  wEn : Signal dom Bool
  wData : Signal dom (BitVec 8)
  stNew : Signal dom (BitVec 5)
  changed : Signal dom Bool
  fors : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom
  lay : Sparkle.IP.PQC.HtLayerHWPortMem.HtLayerOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTCp {dom : DomainConfig} : Sparkle.Core.HasDomain (TCp dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyC TCp
  stR segR kphR aR rR |
  isSWP isRD isCP_R isCP_F isLD_L isL_S isCP_L isOUT kph3 outAcc layLd layMLd wEn wData stNew changed fors lay

variable {dom : DomainConfig}

abbrev tBC (x : TIn dom) := topBodyC x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The copy view of the top's body at a state signal `live`. -/
abbrev cV (x : TIn dom) (live : Signal dom (HList TS)) : TCp dom := viewOf (tI x) (tBC x) live
/-- The copy view at the top's own state loop. -/
abbrev tCp (x : TIn dom) : TCp dom := cV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slots 3 (`kphR`) and 4 (`aR`) of the top (`TS_eq`). -/
def slKph (s : HList TS) : BitVec 2 := s.2.2.2.1
def slA (s : HList TS) : BitVec 12 := s.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The registers `stR`, `kphR`, `aR` of the view are the state slots 0, 3, 4. -/
theorem cp_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (cV x live).stR.val t = slSt (live.val t) ∧ (cV x live).kphR.val t = slKph (live.val t) ∧
    (cV x live).aR.val t = slA (live.val t) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next values of `stR`, `kphR`, `aR` (the generated register lines). -/
theorem cp_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := cV x live
    slSt ((tN x live).val (t + 1)) = V.stNew.val t ∧
    slKph ((tN x live).val (t + 1)) =
      (if V.changed.val t then 0#2 else if ((V.isRD.val t || V.isCP_F.val t) || V.isCP_L.val t) then V.kphR.val t + 1#2
       else if V.isOUT.val t then (if V.outAcc.val t then 0#2 else if V.kph3.val t then V.kphR.val t else
         V.kphR.val t + 1#2) else V.kphR.val t) ∧
    slA ((tN x live).val (t + 1)) =
      (if V.changed.val t then 0#12 else if ((V.isCP_F.val t || V.isCP_L.val t) && V.kph3.val t) then V.aR.val t + 1#12
       else V.aR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset values of `kphR`, `aR`. -/
theorem cp_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slKph ((tN x live).val 0) = 0#2 ∧ slA ((tN x live).val 0) = 0#12 := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode, `kph3`, `changed`, the signature buffer's write enable and data, the layer's load lets. -/
theorem cp_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := cV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.isRD.val t = (V.stR.val t == 4#5) ∧
    V.isCP_R.val t = (V.stR.val t == 12#5) ∧ V.isCP_F.val t = (V.stR.val t == 13#5) ∧
    V.isLD_L.val t = (V.stR.val t == 14#5) ∧ V.isL_S.val t = (V.stR.val t == 15#5) ∧
    V.isCP_L.val t = (V.stR.val t == 17#5) ∧ V.isOUT.val t = (V.stR.val t == 18#5) ∧
    V.kph3.val t = (V.kphR.val t == 3#2) ∧ V.changed.val t = !(V.stNew.val t == V.stR.val t) ∧
    V.wEn.val t = ((V.isSWP.val t || V.isCP_R.val t) || ((V.isCP_F.val t || V.isCP_L.val t) && V.kph3.val t)) ∧
    V.wData.val t = (if V.isSWP.val t then 0#8 else if V.isCP_R.val t then (V.rR.val t).extractLsb' 152 8 else
      if V.isCP_F.val t then V.fors.rdData.val t else V.lay.rdData.val t) ∧
    V.layLd.val t = (V.isLD_L.val t && !(V.segR.val t == 2#3)) ∧
    V.layMLd.val t = (V.isLD_L.val t && (V.segR.val t == 2#3)) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The copy view and the sequencer view are views of the same body: the same `stR`, `stNew`, `aR`, instances and
    layer command lets. -/
theorem cp_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (cV x live).stR = (sV x live).stR ∧ (cV x live).stNew = (sV x live).stNew ∧ (cV x live).aR = (sV x live).aR ∧
    (cV x live).fors = (sV x live).fors ∧ (cV x live).lay = (sV x live).lay ∧
    (cV x live).layLd = (sV x live).layLd ∧ (cV x live).layMLd = (sV x live).layMLd ∧
    (cV x live).isL_S = (sV x live).isL_S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `kphR` and `aR` along the top's run: reset values and the generated register lines. -/
theorem cp_run (x : TIn dom) (t : Nat) :
    (tCp x).kphR.val 0 = 0#2 ∧ (tCp x).aR.val 0 = 0#12 ∧
    (tCp x).kphR.val (t + 1) =
      (if (tCp x).changed.val t then 0#2 else if (((tCp x).isRD.val t || (tCp x).isCP_F.val t) || (tCp x).isCP_L.val t)
       then (tCp x).kphR.val t + 1#2 else if (tCp x).isOUT.val t then (if (tCp x).outAcc.val t then 0#2 else
         if (tCp x).kph3.val t then (tCp x).kphR.val t else (tCp x).kphR.val t + 1#2) else (tCp x).kphR.val t) ∧
    (tCp x).aR.val (t + 1) =
      (if (tCp x).changed.val t then 0#12 else if (((tCp x).isCP_F.val t || (tCp x).isCP_L.val t) && (tCp x).kph3.val t)
       then (tCp x).aR.val t + 1#12 else (tCp x).aR.val t) := by
  have k0 := congrArg slKph (loop_fixS x 0)
  have a0 := congrArg slA (loop_fixS x 0)
  have k1 := congrArg slKph (loop_fixS x (t + 1))
  have a1 := congrArg slA (loop_fixS x (t + 1))
  have r0 := cp_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := cp_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := cp_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := cp_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r0.2.1.trans (k0.trans i0.1), r0.2.2.trans (a0.trans i0.2), r1.2.1.trans (k1.trans n1.2.1),
    r1.2.2.trans (a1.trans n1.2.2)⟩

end

end Sparkle.IP.PQC.Proof.TopCopyView

#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_regs
#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_next
#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_init
#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_comb
#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_same
#print axioms Sparkle.IP.PQC.Proof.TopCopyView.cp_run
