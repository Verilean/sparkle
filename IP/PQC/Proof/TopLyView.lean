/-
  IP.PQC.Proof.TopLyView — a SIXTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for the
  layer counter `lyR` that drives the last-layer flag at `CP_L` (notes/pqc/shared-sponge.md, section 15.19).

  `sq_comb` (TopSeqView) gives the sequencer's next state with the flag `lyR == 2`; the register line of `lyR` itself
  is exposed by no earlier view. Read BY NAME from the binders in scope at the generated `return` (TopSeqView's
  `#cdo_widen_rl`; nothing copied): the registers `stR`, `lyR`; the lets `isCP_L`, `cpEnd`, `cmdSign`. Every fact is
  `Eq.refl`, checked by the kernel against the generated text:
  * `ly_regs` / `ly_next` / `ly_init`: `lyR` is state slot 7; `lyR <~ cmdSign ? 0 : (isCP_L & cpEnd) ? lyR + 1 :
    lyR`; reset value 0;
  * `ly_comb`: `isCP_L` = (`stR` == 17);
  * `ly_same`: `stR`, `lyR`, `cpEnd`, `cmdSign` are the sequencer view's.
-/
import IP.PQC.Proof.TopSeqView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopLyView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)

noncomputable section

/-- The layer-counter view of the top. -/
structure TLy (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  lyR : Signal dom (BitVec 2)
  isCP_L : Signal dom Bool
  cpEnd : Signal dom Bool
  cmdSign : Signal dom Bool
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTLy {dom : DomainConfig} : Sparkle.Core.HasDomain (TLy dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyL TLy
  stR lyR |
  isCP_L cpEnd cmdSign

variable {dom : DomainConfig}

abbrev tBL (x : TIn dom) := topBodyL x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The layer-counter view of the top's body at a state signal `live`. -/
abbrev yV (x : TIn dom) (live : Signal dom (HList TS)) : TLy dom := viewOf (tI x) (tBL x) live
/-- The layer-counter view at the top's own state loop. -/
abbrev tLy (x : TIn dom) : TLy dom := yV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slot 7 (`lyR`) of the top (`TS_eq`). -/
def slLy (s : HList TS) : BitVec 2 := s.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register `lyR` of the view is state slot 7. -/
theorem ly_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (yV x live).lyR.val t = slLy (live.val t) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next value of `lyR` (the generated register line). -/
theorem ly_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := yV x live
    slLy ((tN x live).val (t + 1)) =
      (if V.cmdSign.val t then 0#2 else if (V.isCP_L.val t && V.cpEnd.val t) then V.lyR.val t + 1#2
       else V.lyR.val t) := by
  intro V
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset value of `lyR`. -/
theorem ly_init (x : TIn dom) (live : Signal dom (HList TS)) : slLy ((tN x live).val 0) = 0#2 := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `isCP_L` = (`stR` == 17). -/
theorem ly_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (yV x live).isCP_L.val t = ((yV x live).stR.val t == 17#5) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The layer-counter view and the sequencer view are views of the same body. -/
theorem ly_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (yV x live).stR = (sV x live).stR ∧ (yV x live).lyR = (sV x live).lyR ∧
    (yV x live).cpEnd = (sV x live).cpEnd ∧ (yV x live).cmdSign = (sV x live).cmdSign := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `lyR` along the top's run, in terms of the sequencer view: reset value and the generated register line. -/
theorem ly_run (x : TIn dom) (t : Nat) :
    (tSeq x).lyR.val 0 = 0#2 ∧
    (tSeq x).lyR.val (t + 1) =
      (if (tSeq x).cmdSign.val t then 0#2 else
       if (((tSeq x).stR.val t == 17#5) && (tSeq x).cpEnd.val t) then (tSeq x).lyR.val t + 1#2
       else (tSeq x).lyR.val t) := by
  obtain ⟨s1, s2, s3, s4⟩ := ly_same x (Signal.loop (nextOf (tI x) (tB x)))
  have l0 := congrArg slLy (loop_fixS x 0)
  have l1 := congrArg slLy (loop_fixS x (t + 1))
  have r0 := ly_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := ly_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := ly_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := ly_next x (Signal.loop (nextOf (tI x) (tB x))) t
  have c1 := ly_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  change (tLy x).lyR.val 0 = _ at r0
  change (tLy x).lyR.val (t + 1) = _ at r1
  rw [s2] at r0 r1
  rw [← s2, ← s1, ← s3, ← s4]
  refine ⟨r0.trans (l0.trans i0), r1.trans (l1.trans ?_)⟩
  rw [n1, c1]

end

end Sparkle.IP.PQC.Proof.TopLyView

#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_regs
#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_next
#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_init
#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_comb
#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_same
#print axioms Sparkle.IP.PQC.Proof.TopLyView.ly_run
