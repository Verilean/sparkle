/-
  IP.PQC.Proof.TopExtView — a FIFTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for the
  connection of the sequencer's command lets to the top's EXTERNAL inputs (notes/pqc/shared-sponge.md, section 15.15).

  `sq_comb` (TopSeqView) gives the command lets in terms of `idle`, `seedFull` and `keyValidR`; `seedFull` is a let of
  the seed counter `seedCntR`, which no earlier view exposes. Read BY NAME from the binders in scope at the generated
  `return` (TopSeqView's `#cdo_widen_rl`; nothing copied): the registers `stR`, `seedCntR`; the lets `idle`,
  `seedFull`, `cmdClr`, `cmdKgAny`. Every fact is `Eq.refl`, checked by the kernel against the generated text:
  * `ev_regs` / `ev_next` / `ev_init`: `seedCntR` is state slot 15; `seedCntR <~ (cmdClr | cmdKgAny) ? 0 :
    (idle & loadEn & !seedFull) ? seedCntR + 1 : seedCntR`; reset value 0;
  * `ev_comb`: `seedFull` = (`seedCntR` == 32);
  * `ev_same`: `stR`, `idle`, `seedFull`, `cmdClr`, `cmdKgAny` are the sequencer view's.
-/
import IP.PQC.Proof.TopSeqView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopExtView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)

noncomputable section

/-- The external-input view of the top. -/
structure TEv (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  seedCntR : Signal dom (BitVec 6)
  idle : Signal dom Bool
  seedFull : Signal dom Bool
  cmdClr : Signal dom Bool
  cmdKgAny : Signal dom Bool
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTEv {dom : DomainConfig} : Sparkle.Core.HasDomain (TEv dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyE TEv
  stR seedCntR |
  idle seedFull cmdClr cmdKgAny

variable {dom : DomainConfig}

abbrev tBE (x : TIn dom) := topBodyE x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The external-input view of the top's body at a state signal `live`. -/
abbrev eV (x : TIn dom) (live : Signal dom (HList TS)) : TEv dom := viewOf (tI x) (tBE x) live
/-- The external-input view at the top's own state loop. -/
abbrev tEv (x : TIn dom) : TEv dom := eV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slot 15 (`seedCntR`) of the top (`TS_eq`). -/
def slSc (s : HList TS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register `seedCntR` of the view is state slot 15. -/
theorem ev_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (eV x live).seedCntR.val t = slSc (live.val t) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next value of `seedCntR` (the generated register line). -/
theorem ev_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := eV x live
    slSc ((tN x live).val (t + 1)) =
      (if (V.cmdClr.val t || V.cmdKgAny.val t) then 0#6 else
       if ((V.idle.val t && x.loadEn.val t) && !V.seedFull.val t) then V.seedCntR.val t + 1#6 else V.seedCntR.val t) := by
  intro V
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset value of `seedCntR`. -/
theorem ev_init (x : TIn dom) (live : Signal dom (HList TS)) : slSc ((tN x live).val 0) = 0#6 := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `seedFull` = (`seedCntR` == 32). -/
theorem ev_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (eV x live).seedFull.val t = ((eV x live).seedCntR.val t == 32#6) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The external-input view and the sequencer view are views of the same body. -/
theorem ev_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (eV x live).stR = (sV x live).stR ∧ (eV x live).idle = (sV x live).idle ∧
    (eV x live).seedFull = (sV x live).seedFull ∧ (eV x live).cmdClr = (sV x live).cmdClr ∧
    (eV x live).cmdKgAny = (sV x live).cmdKgAny := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `seedCntR` along the top's run: reset value and the generated register line, with `seedFull` unfolded. -/
theorem ev_run (x : TIn dom) (t : Nat) :
    (tEv x).seedCntR.val 0 = 0#6 ∧ (tEv x).seedFull.val t = ((tEv x).seedCntR.val t == 32#6) ∧
    (tEv x).seedCntR.val (t + 1) =
      (if ((tEv x).cmdClr.val t || (tEv x).cmdKgAny.val t) then 0#6 else
       if (((tEv x).idle.val t && x.loadEn.val t) && !(tEv x).seedFull.val t) then (tEv x).seedCntR.val t + 1#6
       else (tEv x).seedCntR.val t) := by
  have l0 := congrArg slSc (loop_fixS x 0)
  have l1 := congrArg slSc (loop_fixS x (t + 1))
  have r0 := ev_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := ev_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := ev_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := ev_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r0.trans (l0.trans i0), ev_comb x _ t, r1.trans (l1.trans n1)⟩

end

end Sparkle.IP.PQC.Proof.TopExtView

#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_regs
#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_next
#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_init
#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_comb
#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_same
#print axioms Sparkle.IP.PQC.Proof.TopExtView.ev_run
