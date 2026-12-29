/-
  IP.PQC.Proof.TopFView — a TENTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for FORS's
  FEEDER: the byte FORS loads at `LD_F`, the index it loads at `LD_I`, the tree / leaf / `nT` it is started with at
  `F_S`, and the seed buffer `sMem` (notes/pqc/shared-sponge.md, section 15.25).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied):
  the registers `stR`, `segR`, `cR`, `swR`, `sP`, `idxSh`, `hR`, `nTR`, `wipeR`; the lets `isSWP`, `idle`, `isLD_D`,
  `isLD_F`, `isD_W`, `isLD_I`, `isLD_L`, `sInc`, `sN`, `sMem`, `bMem`, `forsByte`, `treeF`, `leafF`, `cmdClr`,
  `cmdSign`, `sweepEnd`, the digest instance `dig`. Every fact is `Eq.refl`, checked by the kernel:
  * `fv_dec`, `fv_s`, `fv_out`: the decode lets, `sInc` / `sN`, `forsByte` = `segR == 0 ? bMem : sMem`,
    `treeF` = `0 ++ dig.tree0`, `leafF` = `0 ++ dig.leaf0`;
  * `fv_smem`: `sMem` IS `Signal.memory` of the generated ports (write address `swR[6:0]` / `sP`, data 0 / `loadData`,
    enable `idle & loadEn | SWP & wipeR`, read address `sN`);
  * `fv_regs`, `fv_next`: the slots and the generated lines of `sP`, `idxSh`, `hR`, `nTR`, `wipeR`;
  * `fv_same`: `stR`, `segR`, `cR`, `bMem`, `swR` are the feeder view's (TopFdView); `forsByte`, `treeF`, `leafF`,
    `idxSh`, `nTR`, `cmdSign`, `cmdClr`, `sweepEnd`, `dig` are the sequencer view's (TopSeqView).
-/
import IP.PQC.Proof.TopFdView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopFView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopFdView (fV tFd)

noncomputable section

/-- FORS's feeder view of the top. -/
structure TFv (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  cR : Signal dom (BitVec 8)
  swR : Signal dom (BitVec 13)
  sP : Signal dom (BitVec 5)
  idxSh : Signal dom (BitVec 176)
  hR : Signal dom (BitVec 5)
  nTR : Signal dom (BitVec 5)
  wipeR : Signal dom Bool
  isSWP : Signal dom Bool
  idle : Signal dom Bool
  isLD_D : Signal dom Bool
  isLD_F : Signal dom Bool
  isD_W : Signal dom Bool
  isLD_I : Signal dom Bool
  isLD_L : Signal dom Bool
  sInc : Signal dom Bool
  sN : Signal dom (BitVec 5)
  sMem : Signal dom (BitVec 8)
  bMem : Signal dom (BitVec 8)
  forsByte : Signal dom (BitVec 8)
  treeF : Signal dom (BitVec 64)
  leafF : Signal dom (BitVec 32)
  cmdClr : Signal dom Bool
  cmdSign : Signal dom Bool
  sweepEnd : Signal dom Bool
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTFv {dom : DomainConfig} : Sparkle.Core.HasDomain (TFv dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyFv TFv
  stR segR cR swR sP idxSh hR nTR wipeR |
  isSWP idle isLD_D isLD_F isD_W isLD_I isLD_L sInc sN sMem bMem forsByte treeF leafF cmdClr cmdSign sweepEnd dig

variable {dom : DomainConfig}

abbrev tBFv (x : TIn dom) := topBodyFv x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- FORS's feeder view of the top's body at a state signal `live`. -/
abbrev vV (x : TIn dom) (live : Signal dom (HList TS)) : TFv dom := viewOf (tI x) (tBFv x) live
/-- FORS's feeder view at the top's own state loop. -/
abbrev tFv (x : TIn dom) : TFv dom := vV x (Signal.loop (nextOf (tI x) (tB x)))

/-! ## State slots (`TS_eq`) -/

def slIdx (s : HList TS) : BitVec 176 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slH (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slNT (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slWipe (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slSP (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## `sMem`'s ports as value-level functions of the view -/

def sWAv (V : TFv dom) (t : Nat) : BitVec 7 :=
  if V.isSWP.val t then BitVec.extractLsb' 0 7 (V.swR.val t) else 0#2 ++ V.sP.val t
def sWDv (x : TIn dom) (V : TFv dom) (t : Nat) : BitVec 8 := if V.isSWP.val t then 0#8 else x.loadData.val t
def sWEv (x : TIn dom) (V : TFv dom) (t : Nat) : Bool := (V.idle.val t && x.loadEn.val t) || (V.isSWP.val t && V.wipeR.val t)
def sRAv (V : TFv dom) (t : Nat) : BitVec 7 := 0#2 ++ V.sN.val t

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode. -/
theorem fv_dec (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := vV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.idle.val t = (V.stR.val t == 1#5) ∧
    V.isLD_D.val t = (V.stR.val t == 5#5) ∧ V.isLD_F.val t = (V.stR.val t == 6#5) ∧
    V.isD_W.val t = (V.stR.val t == 8#5) ∧ V.isLD_I.val t = (V.stR.val t == 9#5) ∧
    V.isLD_L.val t = (V.stR.val t == 14#5) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The seed pointer's increment and next value. -/
theorem fv_s (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := vV x live
    V.sInc.val t = (((V.idle.val t && x.loadEn.val t) || (V.isLD_F.val t && V.segR.val t == 1#3)) ||
      (V.isLD_L.val t && V.segR.val t == 1#3)) ∧
    V.sN.val t = (if V.sInc.val t then (if V.sP.val t == 31#5 then 0#5 else V.sP.val t + 1#5) else V.sP.val t) := by
  intro V
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- FORS's byte, tree and leaf. -/
theorem fv_out (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := vV x live
    V.forsByte.val t = (if V.segR.val t == 0#3 then V.bMem.val t else V.sMem.val t) ∧
    V.treeF.val t = 0#39 ++ V.dig.tree0.val t ∧ V.leafF.val t = 0#27 ++ V.dig.leaf0.val t := by
  intro V
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `sMem` IS `Signal.memory` of the generated ports. -/
theorem fv_smem (x : TIn dom) (live : Signal dom (HList TS)) :
    (vV x live).sMem = Signal.memory ⟨sWAv (vV x live)⟩ ⟨sWDv x (vV x live)⟩ ⟨sWEv x (vV x live)⟩ ⟨sRAv (vV x live)⟩ := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register slots. -/
theorem fv_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := vV x live
    V.idxSh.val t = slIdx (live.val t) ∧ V.hR.val t = slH (live.val t) ∧ V.nTR.val t = slNT (live.val t) ∧
    V.wipeR.val t = slWipe (live.val t) ∧ V.sP.val t = slSP (live.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The generated register lines. -/
theorem fv_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := vV x live
    let n := (tN x live).val (t + 1)
    slIdx n = (if V.isSWP.val t then 0#176 else if (V.isD_W.val t && V.dig.found.val t) then
      (V.dig.bitHi.val t ++ V.dig.bitMid.val t) ++ V.dig.bitLo.val t else
      if V.isLD_I.val t then (V.idxSh.val t).extractLsb' 0 166 ++ 0#10 else V.idxSh.val t) ∧
    slH n = (if V.cmdSign.val t then x.hIn.val t else V.hR.val t) ∧
    slNT n = (if V.cmdSign.val t then x.nTIn.val t else V.nTR.val t) ∧
    slWipe n = (if V.cmdClr.val t then true else if (V.isSWP.val t && V.sweepEnd.val t) then false else V.wipeR.val t) ∧
    slSP n = V.sN.val t := by
  intro V n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The views agree on the shared binders. -/
theorem fv_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (vV x live).stR = (fV x live).stR ∧ (vV x live).segR = (fV x live).segR ∧ (vV x live).cR = (fV x live).cR ∧
    (vV x live).bMem = (fV x live).bMem ∧ (vV x live).swR = (fV x live).swR ∧
    (vV x live).forsByte = (sV x live).forsByte ∧ (vV x live).treeF = (sV x live).treeF ∧
    (vV x live).leafF = (sV x live).leafF ∧ (vV x live).idxSh = (sV x live).idxSh ∧
    (vV x live).nTR = (sV x live).nTR ∧ (vV x live).cmdSign = (sV x live).cmdSign ∧
    (vV x live).cmdClr = (sV x live).cmdClr ∧ (vV x live).sweepEnd = (sV x live).sweepEnd ∧
    (vV x live).dig = (sV x live).dig := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

end

end Sparkle.IP.PQC.Proof.TopFView

#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_dec
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_s
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_out
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_smem
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_regs
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_next
#print axioms Sparkle.IP.PQC.Proof.TopFView.fv_same
