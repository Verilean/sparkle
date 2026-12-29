/-
  IP.PQC.Proof.TopHistView — a FOURTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for
  the command history (keygen's `bIn` register `bkR`) and the copy length (`lenR`, `cpEnd`) (notes/pqc/shared-sponge.md,
  section 15.13).

  Read BY NAME from the binders in scope at the generated `return` (TopSeqView's `#cdo_widen_rl`; nothing copied): the
  registers `stR`, `kphR`, `aR`, `lenR`, `lyR`, `bkR`, `hR`, `nTR`; the lets `isF_W`, `isL_W`, `isCP_F`, `isCP_L`,
  `kph3`, `cpEnd`, `fLen`, `lLen`, `cmdKg`; the unit instances `fors`, `lay`. Every fact is `Eq.refl`, checked by the
  kernel against the generated text:
  * `hv_regs` / `hv_next` / `hv_init`: `lenR`, `bkR` are state slots 6, 16; `lenR <~ (F_W & fors.done) ? fLen :
    (L_W & lay.done) ? lLen : lenR`, `bkR <~ cmdKg ? bIn : bkR`; reset values 0;
  * `hv_comb`: `isF_W` = (`stR` == 11), `isL_W` = (`stR` == 16), `cpEnd` = `(CP_F | CP_L) & kph3 & (aR + 1 == lenR)`,
    `fLen` = `fLenV nTR` (220 per tree, 0 for `nTR = 0`), `lLen` = `lLenV lyR hR`;
  * `hv_same`: the registers and lets shared with the sequencer view `TSeq` and the copy view `TCp` are theirs.
-/
import IP.PQC.Proof.TopCopyView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopHistView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq slSt loop_fixS)
open Sparkle.IP.PQC.Proof.TopCopyView (cV tCp)

noncomputable section

/-- The history / copy-length view of the top. -/
structure THv (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  kphR : Signal dom (BitVec 2)
  aR : Signal dom (BitVec 12)
  lenR : Signal dom (BitVec 12)
  lyR : Signal dom (BitVec 2)
  bkR : Signal dom (BitVec 4)
  hR : Signal dom (BitVec 5)
  nTR : Signal dom (BitVec 5)
  isF_W : Signal dom Bool
  isL_W : Signal dom Bool
  isCP_F : Signal dom Bool
  isCP_L : Signal dom Bool
  kph3 : Signal dom Bool
  cpEnd : Signal dom Bool
  fLen : Signal dom (BitVec 12)
  lLen : Signal dom (BitVec 12)
  cmdKg : Signal dom Bool
  fors : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom
  lay : Sparkle.IP.PQC.HtLayerHWPortMem.HtLayerOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTHv {dom : DomainConfig} : Sparkle.Core.HasDomain (THv dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyH THv
  stR kphR aR lenR lyR bkR hR nTR |
  isF_W isL_W isCP_F isCP_L kph3 cpEnd fLen lLen cmdKg fors lay

variable {dom : DomainConfig}

abbrev tBH (x : TIn dom) := topBodyH x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The history view of the top's body at a state signal `live`. -/
abbrev hV (x : TIn dom) (live : Signal dom (HList TS)) : THv dom := viewOf (tI x) (tBH x) live
/-- The history view at the top's own state loop. -/
abbrev tHv (x : TIn dom) : THv dom := hV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slots 6 (`lenR`) and 16 (`bkR`) of the top (`TS_eq`). -/
def slLen (s : HList TS) : BitVec 12 := s.2.2.2.2.2.2.1
def slBk (s : HList TS) : BitVec 4 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- FORS's signature length by the number of trees (transcription of the generated `fLen`; `hv_comb`). -/
def fLenV (n : BitVec 5) : BitVec 12 :=
  if n == 0#5 then 0#12 else if n == 1#5 then 220#12 else if n == 2#5 then 440#12 else if n == 3#5 then 660#12 else
  if n == 4#5 then 880#12 else if n == 5#5 then 1100#12 else if n == 6#5 then 1320#12 else if n == 7#5 then 1540#12 else
  if n == 8#5 then 1760#12 else if n == 9#5 then 1980#12 else if n == 10#5 then 2200#12 else
  if n == 11#5 then 2420#12 else if n == 12#5 then 2640#12 else if n == 13#5 then 2860#12 else
  if n == 14#5 then 3080#12 else if n == 15#5 then 3300#12 else if n == 16#5 then 3520#12 else 3740#12

/-- The layer's signature length by layer and height (transcription of the generated `lLen`; `hv_comb`). -/
def lLenV (ly : BitVec 2) (h : BitVec 5) : BitVec 12 :=
  if ly == 2#2 then 1204#12 else if h == 0#5 then 804#12 else if h == 1#5 then 824#12 else if h == 2#5 then 844#12 else
  if h == 3#5 then 864#12 else if h == 4#5 then 884#12 else 904#12

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The registers `stR`, `lenR`, `bkR` of the view are the state slots 0, 6, 16. -/
theorem hv_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (hV x live).stR.val t = slSt (live.val t) ∧ (hV x live).lenR.val t = slLen (live.val t) ∧
    (hV x live).bkR.val t = slBk (live.val t) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next values of `lenR`, `bkR` (the generated register lines). -/
theorem hv_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := hV x live
    slLen ((tN x live).val (t + 1)) =
      (if (V.isF_W.val t && V.fors.done.val t) then V.fLen.val t else
       if (V.isL_W.val t && V.lay.done.val t) then V.lLen.val t else V.lenR.val t) ∧
    slBk ((tN x live).val (t + 1)) = (if V.cmdKg.val t then x.bIn.val t else V.bkR.val t) := by
  intro V
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset values of `lenR`, `bkR`. -/
theorem hv_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slLen ((tN x live).val 0) = 0#12 ∧ slBk ((tN x live).val 0) = 0#4 := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode of `F_W` / `L_W`, `cpEnd`, `fLen`, `lLen`. -/
theorem hv_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := hV x live
    V.isF_W.val t = (V.stR.val t == 11#5) ∧ V.isL_W.val t = (V.stR.val t == 16#5) ∧
    V.isCP_F.val t = (V.stR.val t == 13#5) ∧ V.isCP_L.val t = (V.stR.val t == 17#5) ∧
    V.kph3.val t = (V.kphR.val t == 3#2) ∧
    V.cpEnd.val t = (((V.isCP_F.val t || V.isCP_L.val t) && V.kph3.val t) && (V.aR.val t + 1#12 == V.lenR.val t)) ∧
    V.fLen.val t = fLenV (V.nTR.val t) ∧ V.lLen.val t = lLenV (V.lyR.val t) (V.hR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The history view, the sequencer view and the copy view are views of the same body. -/
theorem hv_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (hV x live).stR = (sV x live).stR ∧ (hV x live).aR = (sV x live).aR ∧ (hV x live).kphR = (cV x live).kphR ∧
    (hV x live).cpEnd = (sV x live).cpEnd ∧ (hV x live).cmdKg = (sV x live).cmdKg ∧
    (hV x live).bkR = (sV x live).bkR ∧ (hV x live).fors = (sV x live).fors ∧ (hV x live).lay = (sV x live).lay ∧
    (hV x live).nTR = (sV x live).nTR ∧ (hV x live).lyR = (sV x live).lyR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `lenR` and `bkR` along the top's run: reset values and the generated register lines. -/
theorem hv_run (x : TIn dom) (t : Nat) :
    (tHv x).lenR.val 0 = 0#12 ∧ (tHv x).bkR.val 0 = 0#4 ∧
    (tHv x).lenR.val (t + 1) =
      (if ((tHv x).isF_W.val t && (tHv x).fors.done.val t) then (tHv x).fLen.val t else
       if ((tHv x).isL_W.val t && (tHv x).lay.done.val t) then (tHv x).lLen.val t else (tHv x).lenR.val t) ∧
    (tHv x).bkR.val (t + 1) = (if (tHv x).cmdKg.val t then x.bIn.val t else (tHv x).bkR.val t) := by
  have l0 := congrArg slLen (loop_fixS x 0)
  have b0 := congrArg slBk (loop_fixS x 0)
  have l1 := congrArg slLen (loop_fixS x (t + 1))
  have b1 := congrArg slBk (loop_fixS x (t + 1))
  have r0 := hv_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := hv_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := hv_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := hv_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r0.2.1.trans (l0.trans i0.1), r0.2.2.trans (b0.trans i0.2), r1.2.1.trans (l1.trans n1.1),
    r1.2.2.trans (b1.trans n1.2)⟩

end

end Sparkle.IP.PQC.Proof.TopHistView

#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_regs
#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_next
#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_init
#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_comb
#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_same
#print axioms Sparkle.IP.PQC.Proof.TopHistView.hv_run
