/-
  IP.PQC.Proof.TopLView — a widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`) for the LAYER'S
  FEEDER: what drives the layer's command inputs at `LD_L` / `L_S` (notes/pqc/shared-sponge.md, section 15.32).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied):
  the registers `stR`, `segR`, `lyR`, `bkR`, `hR`, `capR`, `mCur`; the lets `isSWP`, `isF_W`, `isL_W`, `isLD_L`,
  `layLd`, `layMLd`, `layByte`, `mask5`, `maskB`, `treeL`, `leafL`, `hL`, `bMem`, `sMem` and the unit instances `dig`,
  `fors`, `lay`. Every fact is `Eq.refl`, checked by the kernel:
  * `lv_dec`, `lv_out`: the decode lets; `layLd = LD_L & segR <> 2`, `layMLd = LD_L & segR == 2`,
    `layByte = segR == 0 ? bMem : segR == 1 ? sMem : mCur[159:152]`, the two leaf masks (`m5 hR`, `mB bkR`),
    `treeL` / `leafL` from the digest's `tree0` / `leaf0`, `tree1` / `leaf1`, `leaf2` by `lyR`, and
    `hL = lyR == 2 ? 0 ++ bkR : hR`;
  * `lv_regs`, `lv_next`: `mCur` is state slot 11; its generated line (0 in `SWP`, FORS's public key at
    `F_W & fors.done`, the layer's root at `L_W & lay.done`, rotated in `LD_L` segment 2, else held);
  * `lv_same`: the shared binders are those of the sequencer view (`TSeq`: the layer's load lets and data, `lyR`,
    `bkR`, `capR`, the unit instances), of the feeder view (`TFd`: `stR`, `segR`, `bMem`) and of FORS's feeder view
    (`TFv`: `sMem`, `hR`).
-/
import IP.PQC.Proof.TopFView
import IP.PQC.Proof.LayFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopLView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopFdView (fV tFd)
open Sparkle.IP.PQC.Proof.LayFeed (m5 mB)

noncomputable section

/-- The layer feeder's view of the top. -/
structure TLv (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  lyR : Signal dom (BitVec 2)
  bkR : Signal dom (BitVec 4)
  hR : Signal dom (BitVec 5)
  capR : Signal dom (BitVec 33)
  mCur : Signal dom (BitVec 160)
  isSWP : Signal dom Bool
  isF_W : Signal dom Bool
  isL_W : Signal dom Bool
  isLD_L : Signal dom Bool
  layLd : Signal dom Bool
  layMLd : Signal dom Bool
  layByte : Signal dom (BitVec 8)
  mask5 : Signal dom (BitVec 32)
  maskB : Signal dom (BitVec 32)
  treeL : Signal dom (BitVec 64)
  leafL : Signal dom (BitVec 32)
  hL : Signal dom (BitVec 5)
  bMem : Signal dom (BitVec 8)
  sMem : Signal dom (BitVec 8)
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  fors : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom
  lay : Sparkle.IP.PQC.HtLayerHWPortMem.HtLayerOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTLv {dom : DomainConfig} : Sparkle.Core.HasDomain (TLv dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyLv TLv
  stR segR lyR bkR hR capR mCur |
  isSWP isF_W isL_W isLD_L layLd layMLd layByte mask5 maskB treeL leafL hL bMem sMem dig fors lay

variable {dom : DomainConfig}

abbrev tBLv (x : TIn dom) := topBodyLv x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The layer feeder's view of the top's body at a state signal `live`. -/
abbrev lvV (x : TIn dom) (live : Signal dom (HList TS)) : TLv dom := viewOf (tI x) (tBLv x) live
/-- The layer feeder's view at the top's own state loop. -/
abbrev tLv (x : TIn dom) : TLv dom := lvV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slot 11: `mCur`. -/
def slMC (s : HList TS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode. -/
theorem lv_dec (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := lvV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.isF_W.val t = (V.stR.val t == 11#5) ∧
    V.isL_W.val t = (V.stR.val t == 16#5) ∧ V.isLD_L.val t = (V.stR.val t == 14#5) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The layer's load lets, byte, masks, tree, leaf and height. -/
theorem lv_out (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := lvV x live
    V.layLd.val t = (V.isLD_L.val t && !(V.segR.val t == 2#3)) ∧
    V.layMLd.val t = (V.isLD_L.val t && V.segR.val t == 2#3) ∧
    V.layByte.val t = (if V.segR.val t == 0#3 then V.bMem.val t else if V.segR.val t == 1#3 then V.sMem.val t
      else (V.mCur.val t).extractLsb' 152 8) ∧
    V.mask5.val t = m5 (V.hR.val t) ∧ V.maskB.val t = mB (V.bkR.val t) ∧
    V.treeL.val t = (if V.lyR.val t == 0#2 then 0#39 ++ V.dig.tree0.val t else
      if V.lyR.val t == 1#2 then 0#44 ++ V.dig.tree1.val t else 0#64) ∧
    V.leafL.val t = (if V.lyR.val t == 0#2 then (0#27 ++ V.dig.leaf0.val t) &&& V.mask5.val t else
      if V.lyR.val t == 1#2 then (0#27 ++ V.dig.leaf1.val t) &&& V.mask5.val t else
      (0#12 ++ V.dig.leaf2.val t) &&& V.maskB.val t) ∧
    V.hL.val t = (if V.lyR.val t == 2#2 then 0#1 ++ V.bkR.val t else V.hR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register slot of `mCur`. -/
theorem lv_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (lvV x live).mCur.val t = slMC (live.val t) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The generated `mCur` line. -/
theorem lv_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := lvV x live
    slMC ((tN x live).val (t + 1)) = (if V.isSWP.val t then 0#160 else
      if (V.isF_W.val t && V.fors.done.val t) then (V.fors.pkHi.val t ++ V.fors.pkMid.val t) ++ V.fors.pkLo.val t else
      if (V.isL_W.val t && V.lay.done.val t) then (V.lay.rootHi.val t ++ V.lay.rootMid.val t) ++ V.lay.rootLo.val t
      else if (V.isLD_L.val t && V.segR.val t == 2#3) then
        (V.mCur.val t).extractLsb' 0 152 ++ (V.mCur.val t).extractLsb' 152 8
      else V.mCur.val t) := by
  intro V
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The views agree on the shared binders. -/
theorem lv_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (lvV x live).stR = (fV x live).stR ∧ (lvV x live).segR = (fV x live).segR ∧
    (lvV x live).bMem = (fV x live).bMem ∧ (lvV x live).capR = (fV x live).capR ∧
    (lvV x live).capR = (sV x live).capR ∧
    (lvV x live).sMem = (Sparkle.IP.PQC.Proof.TopFView.vV x live).sMem ∧
    (lvV x live).hR = (Sparkle.IP.PQC.Proof.TopFView.vV x live).hR ∧
    (lvV x live).lyR = (sV x live).lyR ∧ (lvV x live).bkR = (sV x live).bkR ∧
    (lvV x live).layLd = (sV x live).layLd ∧ (lvV x live).layMLd = (sV x live).layMLd ∧
    (lvV x live).layByte = (sV x live).layByte ∧ (lvV x live).treeL = (sV x live).treeL ∧
    (lvV x live).leafL = (sV x live).leafL ∧ (lvV x live).hL = (sV x live).hL ∧
    (lvV x live).dig = (sV x live).dig ∧ (lvV x live).fors = (sV x live).fors ∧
    (lvV x live).lay = (sV x live).lay := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

end

end Sparkle.IP.PQC.Proof.TopLView

#print axioms Sparkle.IP.PQC.Proof.TopLView.lv_dec
#print axioms Sparkle.IP.PQC.Proof.TopLView.lv_out
#print axioms Sparkle.IP.PQC.Proof.TopLView.lv_regs
#print axioms Sparkle.IP.PQC.Proof.TopLView.lv_next
#print axioms Sparkle.IP.PQC.Proof.TopLView.lv_same
