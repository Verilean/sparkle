/-
  IP.PQC.Proof.TopMemView — a NINTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for the
  contents of the two byte memories at the digest's load phases: the `RD` byte phase counter `kphR`, the sweep counter
  `swR`, and the reset values of the memory pointers (notes/pqc/shared-sponge.md, section 15.22).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied):
  the registers `stR`, `segR`, `cR`, `kphR`, `swR`, `kdR`, `fP`, `pP`, `tP`, `mP`; the lets `isSWP`, `isRD`, `isCP_F`,
  `isCP_L`, `isOUT`, `outAcc`, `kph3`, `sweepEnd`, `changed`. Every fact is `Eq.refl`, checked by the kernel:
  * `mv_dec`: the decode lets, `kph3` = (`kphR` == 3), `sweepEnd` = (`swR` == 8191);
  * `mv_regs`, `mv_next`: `kphR` / `swR` are state slots 3 / 10 with the generated lines
    (`kphR <~ changed ? 0 : (isRD | isCP_F | isCP_L) ? kphR + 1 : isOUT ? .. : kphR`,
    `swR <~ changed ? 0 : isSWP ? swR + 1 : swR`);
  * `mv_init`: the reset values of `fP`, `pP`, `tP`, `mP`, `swR` (all 0);
  * `mv_same`: the registers and lets shared with the feeder view (TopFdView) and the sequencer view (TopSeqView).
-/
import IP.PQC.Proof.TopFdView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopMemView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS)
open Sparkle.IP.PQC.Proof.TopFdView (fV tFd slFP slPP slTP slMP)

noncomputable section

/-- The memory view of the top. -/
structure TMv (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  cR : Signal dom (BitVec 8)
  kphR : Signal dom (BitVec 2)
  swR : Signal dom (BitVec 13)
  kdR : Signal dom (BitVec 8)
  fP : Signal dom (BitVec 5)
  pP : Signal dom (BitVec 5)
  tP : Signal dom (BitVec 5)
  mP : Signal dom (BitVec 6)
  isSWP : Signal dom Bool
  isRD : Signal dom Bool
  isCP_F : Signal dom Bool
  isCP_L : Signal dom Bool
  isOUT : Signal dom Bool
  outAcc : Signal dom Bool
  kph3 : Signal dom Bool
  sweepEnd : Signal dom Bool
  changed : Signal dom Bool
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTMv {dom : DomainConfig} : Sparkle.Core.HasDomain (TMv dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyM TMv
  stR segR cR kphR swR kdR fP pP tP mP |
  isSWP isRD isCP_F isCP_L isOUT outAcc kph3 sweepEnd changed

variable {dom : DomainConfig}

abbrev tBM (x : TIn dom) := topBodyM x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The memory view of the top's body at a state signal `live`. -/
abbrev mV (x : TIn dom) (live : Signal dom (HList TS)) : TMv dom := viewOf (tI x) (tBM x) live
/-- The memory view at the top's own state loop. -/
abbrev tMv (x : TIn dom) : TMv dom := mV x (Signal.loop (nextOf (tI x) (tB x)))

/-! ## State slots (`TS_eq`) -/

def slKph (s : HList TS) : BitVec 2 := s.2.2.2.1
def slSw (s : HList TS) : BitVec 13 := s.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The decode lets. -/
theorem mv_dec (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := mV x live
    V.isSWP.val t = (V.stR.val t == 0#5) ∧ V.isRD.val t = (V.stR.val t == 4#5) ∧
    V.isCP_F.val t = (V.stR.val t == 13#5) ∧ V.isCP_L.val t = (V.stR.val t == 17#5) ∧
    V.isOUT.val t = (V.stR.val t == 18#5) ∧ V.kph3.val t = (V.kphR.val t == 3#2) ∧
    V.sweepEnd.val t = (V.swR.val t == 8191#13) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register slots. -/
theorem mv_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (mV x live).kphR.val t = slKph (live.val t) ∧ (mV x live).swR.val t = slSw (live.val t) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The generated register lines of `kphR` and `swR`. -/
theorem mv_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := mV x live
    let n := (tN x live).val (t + 1)
    slKph n = (if V.changed.val t then 0#2 else
      if ((V.isRD.val t || V.isCP_F.val t) || V.isCP_L.val t) then V.kphR.val t + 1#2 else
      if V.isOUT.val t then (if V.outAcc.val t then 0#2 else if V.kph3.val t then V.kphR.val t else V.kphR.val t + 1#2)
      else V.kphR.val t) ∧
    slSw n = (if V.changed.val t then 0#13 else if V.isSWP.val t then V.swR.val t + 1#13 else V.swR.val t) := by
  intro V n
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The reset values of the memory pointers and the sweep counter. -/
theorem mv_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slFP ((tN x live).val 0) = 0#5 ∧ slPP ((tN x live).val 0) = 0#5 ∧ slTP ((tN x live).val 0) = 0#5 ∧
    slMP ((tN x live).val 0) = 0#6 ∧ slSw ((tN x live).val 0) = 0#13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The memory view, the feeder view and the sequencer view are views of the same body. -/
theorem mv_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (mV x live).stR = (fV x live).stR ∧ (mV x live).segR = (fV x live).segR ∧ (mV x live).cR = (fV x live).cR ∧
    (mV x live).swR = (fV x live).swR ∧ (mV x live).kdR = (fV x live).kdR ∧ (mV x live).fP = (fV x live).fP ∧
    (mV x live).pP = (fV x live).pP ∧ (mV x live).tP = (fV x live).tP ∧ (mV x live).mP = (fV x live).mP ∧
    (mV x live).isSWP = (fV x live).isSWP ∧ (mV x live).isRD = (fV x live).isRD ∧
    (mV x live).kph3 = (fV x live).kph3 ∧ (mV x live).changed = (fV x live).changed ∧
    (mV x live).sweepEnd = (sV x live).sweepEnd ∧ (fV x live).kdR = (sV x live).kdR ∧
    (fV x live).segR = (sV x live).segR ∧ (fV x live).cR = (sV x live).cR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

end

end Sparkle.IP.PQC.Proof.TopMemView

#print axioms Sparkle.IP.PQC.Proof.TopMemView.mv_dec
#print axioms Sparkle.IP.PQC.Proof.TopMemView.mv_regs
#print axioms Sparkle.IP.PQC.Proof.TopMemView.mv_next
#print axioms Sparkle.IP.PQC.Proof.TopMemView.mv_init
#print axioms Sparkle.IP.PQC.Proof.TopMemView.mv_same
