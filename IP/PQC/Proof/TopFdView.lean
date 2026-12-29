/-
  IP.PQC.Proof.TopFdView — an EIGHTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for
  the digest's FEEDER: the byte the digest loads at `LD_D` and the settings it is started with at `D_S`
  (notes/pqc/shared-sponge.md, section 15.21).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied):
  the registers `stR`, `segR`, `cR`, `swR`, `kdR`, the pointers `fP`, `pP`, `tP`, `mP`, the settings `bdR`, `capR`;
  the lets of the state decode, the segment bookkeeping (`segLastV`, `segLast`, `byteStep`, `lastSeg`, `stEnd`), the
  pointer increments and next pointers (`fInc` .. `mInc`, `fN` .. `mN`), the two byte memories `bMem` / `mMem` with
  `bWE` / `bWD`, `digByte`, `cmdSign`, `stNew`, `changed`. Every fact is `Eq.refl`, checked by the kernel:
  * `fd_dec`, `fd_seg`, `fd_ptr`, `fd_mem`: the lets as value-level functions of the registers (and inputs);
  * `fd_bmem`, `fd_mmem`: `bMem` / `mMem` ARE `Signal.memory` of the generated write address / data / enable and read
    address (`bWAv`, `bRAv`, `mWAv`, `mWDv`, `mWEv`: the generated port expressions as value-level functions of the
    view; the read address of `bMem` is the NEXT pointer of the segment, `fN` / `pN + 32` / `tN + 64`);
  * `fd_regs`, `fd_next`: the register slots and the generated register lines of `segR`, `cR`, `fP`, `pP`, `tP`,
    `mP`, `bdR`, `capR`;
  * `fd_same`: `stR`, `stEnd`, `stNew`, `cmdSign` are the sequencer view's; `isLD_D`, `digByte`, `bdR`, `capR` are the
    digest view's (TopDigView), i.e. the digest's `loadEn` / `loadData` / `bIn` / `attemptCap`.
-/
import IP.PQC.Proof.TopDigView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopFdView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopDigView (gV tDg)

noncomputable section

/-- The feeder view of the top. -/
structure TFd (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  cR : Signal dom (BitVec 8)
  swR : Signal dom (BitVec 13)
  kdR : Signal dom (BitVec 8)
  fP : Signal dom (BitVec 5)
  pP : Signal dom (BitVec 5)
  tP : Signal dom (BitVec 5)
  mP : Signal dom (BitVec 6)
  bdR : Signal dom (BitVec 5)
  capR : Signal dom (BitVec 33)
  isSWP : Signal dom Bool
  idle : Signal dom Bool
  isRD : Signal dom Bool
  isLD_D : Signal dom Bool
  isLD_F : Signal dom Bool
  isLD_I : Signal dom Bool
  isCP_R : Signal dom Bool
  isLD_L : Signal dom Bool
  kph3 : Signal dom Bool
  segLastV : Signal dom (BitVec 8)
  segLast : Signal dom Bool
  byteStep : Signal dom Bool
  lastSeg : Signal dom Bool
  stEnd : Signal dom Bool
  fInc : Signal dom Bool
  pInc : Signal dom Bool
  tInc : Signal dom Bool
  mInc : Signal dom Bool
  fN : Signal dom (BitVec 5)
  pN : Signal dom (BitVec 5)
  tN : Signal dom (BitVec 5)
  mN : Signal dom (BitVec 6)
  mMem : Signal dom (BitVec 8)
  bWE : Signal dom Bool
  bWD : Signal dom (BitVec 8)
  bMem : Signal dom (BitVec 8)
  digByte : Signal dom (BitVec 8)
  cmdSign : Signal dom Bool
  stNew : Signal dom (BitVec 5)
  changed : Signal dom Bool
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTFd {dom : DomainConfig} : Sparkle.Core.HasDomain (TFd dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyF TFd
  stR segR cR swR kdR fP pP tP mP bdR capR |
  isSWP idle isRD isLD_D isLD_F isLD_I isCP_R isLD_L kph3 segLastV segLast byteStep lastSeg stEnd fInc pInc tInc
  mInc fN pN tN mN mMem bWE bWD bMem digByte cmdSign stNew changed

variable {dom : DomainConfig}

abbrev tBF (x : TIn dom) := topBodyF x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The feeder view of the top's body at a state signal `live`. -/
abbrev fV (x : TIn dom) (live : Signal dom (HList TS)) : TFd dom := viewOf (tI x) (tBF x) live
/-- The feeder view at the top's own state loop. -/
abbrev tFd (x : TIn dom) : TFd dom := fV x (Signal.loop (nextOf (tI x) (tB x)))

/-! ## State slots (`TS_eq`) -/

def slSeg (s : HList TS) : BitVec 3 := s.2.1
def slC (s : HList TS) : BitVec 8 := s.2.2.1
def slBd (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slCap (s : HList TS) : BitVec 33 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slFP (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slPP (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slTP (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slMP (s : HList TS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## The memory ports as value-level functions of the view -/

/-- `bMem`'s write address. -/
def bWAv (V : TFd dom) (t : Nat) : BitVec 7 :=
  if V.isSWP.val t then BitVec.extractLsb' 0 7 (V.swR.val t) else
  if V.isRD.val t then
    (if V.segR.val t == 0#3 then (0#2 ++ V.pP.val t) + 32#7 else
     if V.segR.val t == 1#3 then (0#2 ++ V.tP.val t) + 64#7 else 0#2 ++ V.fP.val t)
  else 0#2 ++ V.fP.val t
/-- `bMem`'s read address (the next pointer of the segment). -/
def bRAv (V : TFd dom) (t : Nat) : BitVec 7 :=
  if (V.isRD.val t || ((V.isLD_D.val t && V.segR.val t == 0#3) && !V.segLast.val t)) then 0#2 ++ V.fN.val t else
  if (((V.isLD_D.val t && V.segR.val t == 1#3) && V.segLast.val t) ||
      ((V.isLD_D.val t && V.segR.val t == 2#3) && !V.segLast.val t)) then (0#2 ++ V.tN.val t) + 64#7
  else (0#2 ++ V.pN.val t) + 32#7
/-- `mMem`'s write address, data, enable and read address. -/
def mWAv (V : TFd dom) (t : Nat) : BitVec 7 :=
  if V.isSWP.val t then BitVec.extractLsb' 0 7 (V.swR.val t) else 0#1 ++ V.mP.val t
def mWDv (x : TIn dom) (V : TFd dom) (t : Nat) : BitVec 8 := if V.isSWP.val t then 0#8 else x.loadData.val t
def mWEv (x : TIn dom) (V : TFd dom) (t : Nat) : Bool := (V.idle.val t && x.mLoadEn.val t) || V.isSWP.val t
def mRAv (V : TFd dom) (t : Nat) : BitVec 7 := 0#1 ++ V.mN.val t

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode. -/
theorem fd_dec (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.idle.val t = (V.stR.val t == 1#5) ∧ V.isRD.val t = (V.stR.val t == 4#5) ∧
    V.isLD_D.val t = (V.stR.val t == 5#5) ∧ V.isLD_F.val t = (V.stR.val t == 6#5) ∧
    V.isLD_I.val t = (V.stR.val t == 9#5) ∧ V.isCP_R.val t = (V.stR.val t == 12#5) ∧
    V.isLD_L.val t = (V.stR.val t == 14#5) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The segment bookkeeping. -/
theorem fd_seg (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    let s := V.segR.val t
    V.segLast.val t = (V.cR.val t == V.segLastV.val t) ∧
    V.segLastV.val t =
      (if (V.isRD.val t && s == 0#3) then 19#8 else if (V.isRD.val t && s == 1#3) then 19#8 else
       if (V.isRD.val t && s == 2#3) then 31#8 else if (V.isLD_D.val t && s == 0#3) then 31#8 else
       if (V.isLD_D.val t && s == 1#3) then 19#8 else if (V.isLD_D.val t && s == 2#3) then 19#8 else
       if (V.isLD_D.val t && s == 3#3) then 39#8 else if (V.isLD_F.val t && s == 0#3) then 19#8 else
       if (V.isLD_F.val t && s == 1#3) then 31#8 else if (V.isLD_I.val t && s == 0#3) then 16#8 else
       if (V.isCP_R.val t && s == 0#3) then 19#8 else if (V.isLD_L.val t && s == 0#3) then 19#8 else
       if (V.isLD_L.val t && s == 1#3) then 31#8 else if (V.isLD_L.val t && s == 2#3) then 19#8 else 0#8) ∧
    V.byteStep.val t = (((((V.isLD_D.val t || V.isLD_F.val t) || V.isLD_I.val t) || V.isCP_R.val t) ||
      V.isLD_L.val t) || (V.isRD.val t && V.kph3.val t)) ∧
    V.lastSeg.val t = ((((((V.isRD.val t && s == 2#3) || (V.isLD_D.val t && s == 3#3)) ||
      (V.isLD_F.val t && s == 1#3)) || (V.isLD_I.val t && s == 0#3)) || (V.isCP_R.val t && s == 0#3)) ||
      (V.isLD_L.val t && s == 2#3)) ∧
    V.stEnd.val t = ((V.byteStep.val t && V.segLast.val t) && V.lastSeg.val t) ∧
    V.changed.val t = !(V.stNew.val t == V.stR.val t) := by
  intro V s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The pointer increments and the next pointers. -/
theorem fd_ptr (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    let s := V.segR.val t
    V.fInc.val t = (((V.isRD.val t && V.kph3.val t) && s == 2#3) || (V.isLD_D.val t && s == 0#3)) ∧
    V.pInc.val t = (((((V.isRD.val t && V.kph3.val t) && s == 0#3) || (V.isLD_D.val t && s == 1#3)) ||
      (V.isLD_F.val t && s == 0#3)) || (V.isLD_L.val t && s == 0#3)) ∧
    V.tInc.val t = (((V.isRD.val t && V.kph3.val t) && s == 1#3) || (V.isLD_D.val t && s == 2#3)) ∧
    V.mInc.val t = ((V.idle.val t && x.mLoadEn.val t) || (V.isLD_D.val t && s == 3#3)) ∧
    V.fN.val t = (if V.fInc.val t then (if V.fP.val t == 31#5 then 0#5 else V.fP.val t + 1#5) else V.fP.val t) ∧
    V.pN.val t = (if V.pInc.val t then (if V.pP.val t == 19#5 then 0#5 else V.pP.val t + 1#5) else V.pP.val t) ∧
    V.tN.val t = (if V.tInc.val t then (if V.tP.val t == 19#5 then 0#5 else V.tP.val t + 1#5) else V.tP.val t) ∧
    V.mN.val t = (if V.mInc.val t then (if V.mP.val t == 39#6 then 0#6 else V.mP.val t + 1#6) else V.mP.val t) := by
  intro V s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `bMem`'s write enable / data, the digest's byte. -/
theorem fd_mem (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    let s := V.segR.val t
    V.bWE.val t = ((V.isSWP.val t || (V.isRD.val t && V.kph3.val t)) || (V.isLD_D.val t && s == 0#3)) ∧
    V.bWD.val t = (if (V.isSWP.val t || V.isLD_D.val t) then 0#8 else V.kdR.val t) ∧
    V.digByte.val t = (if s == 0#3 then V.bMem.val t else if s == 1#3 then V.bMem.val t else
      if s == 2#3 then V.bMem.val t else V.mMem.val t) := by
  intro V s
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `bMem` IS `Signal.memory` of the generated ports. -/
theorem fd_bmem (x : TIn dom) (live : Signal dom (HList TS)) :
    (fV x live).bMem = Signal.memory ⟨bWAv (fV x live)⟩ (fV x live).bWD (fV x live).bWE ⟨bRAv (fV x live)⟩ := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `mMem` IS `Signal.memory` of the generated ports. -/
theorem fd_mmem (x : TIn dom) (live : Signal dom (HList TS)) :
    (fV x live).mMem = Signal.memory ⟨mWAv (fV x live)⟩ ⟨mWDv x (fV x live)⟩ ⟨mWEv x (fV x live)⟩ ⟨mRAv (fV x live)⟩ := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register slots. -/
theorem fd_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    V.segR.val t = slSeg (live.val t) ∧ V.cR.val t = slC (live.val t) ∧ V.bdR.val t = slBd (live.val t) ∧
    V.capR.val t = slCap (live.val t) ∧ V.fP.val t = slFP (live.val t) ∧ V.pP.val t = slPP (live.val t) ∧
    V.tP.val t = slTP (live.val t) ∧ V.mP.val t = slMP (live.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The generated register lines. -/
theorem fd_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := fV x live
    let n := (tN x live).val (t + 1)
    slSeg n = (if V.changed.val t then 0#3 else
      if (V.byteStep.val t && V.segLast.val t) then V.segR.val t + 1#3 else V.segR.val t) ∧
    slC n = (if V.changed.val t then 0#8 else
      if V.byteStep.val t then (if V.segLast.val t then 0#8 else V.cR.val t + 1#8) else V.cR.val t) ∧
    slBd n = (if V.cmdSign.val t then x.bDig.val t else V.bdR.val t) ∧
    slCap n = (if V.cmdSign.val t then x.attemptCap.val t else V.capR.val t) ∧
    slFP n = V.fN.val t ∧ slPP n = V.pN.val t ∧ slTP n = V.tN.val t ∧ slMP n = V.mN.val t := by
  intro V n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The feeder view, the sequencer view and the digest view are views of the same body. -/
theorem fd_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (fV x live).stR = (sV x live).stR ∧ (fV x live).stEnd = (sV x live).stEnd ∧
    (fV x live).stNew = (sV x live).stNew ∧ (fV x live).cmdSign = (sV x live).cmdSign ∧
    (fV x live).isLD_D = (gV x live).isLD_D ∧ (fV x live).digByte = (gV x live).digByte ∧
    (fV x live).bdR = (gV x live).bdR ∧ (fV x live).capR = (gV x live).capR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

end

end Sparkle.IP.PQC.Proof.TopFdView

#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_dec
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_seg
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_ptr
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_mem
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_bmem
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_mmem
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_regs
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_next
#print axioms Sparkle.IP.PQC.Proof.TopFdView.fd_same
