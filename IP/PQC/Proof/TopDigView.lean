/-
  IP.PQC.Proof.TopDigView — a SEVENTH widened view of the generated signer top (`signerTopHWSharedAllKept3Tm`), for
  the digest unit as the sequencer reads it at `D_W` (notes/pqc/shared-sponge.md, section 15.20, item 1).

  The sequencer's transition out of `D_W` (8) is `stNext` with `dig.found` / `dig.fail` (`sq_comb`, TopSeqView): found
  -> 9 (`LD_I`), else fail -> 19 (`ERR`), else stay. Which digest instance those are, and what drives it, is exposed
  by no earlier view. Read BY NAME from the binders in scope at the generated `return` (TopSeqView's
  `#cdo_widen_rl`; nothing copied): the registers `stR`, `bdR`, `capR`; the lets `isD_S`, `isLD_D`, `digByte`,
  `rdyD`, `ovD`, `dnD`, `shByte` and the instance `dig`. Every fact is `Eq.refl`, checked by the kernel against the
  generated text:
  * `dg_unit`: `dig = digestHWPortMem isD_S isLD_D digByte bdR capR rdyD ovD shByte dnD` (its `start` is `isD_S`, its
    `loadEn` is `isLD_D`, its data the message / key / randomizer bytes `digByte` and the latched `bdR` / `capR`);
  * `dg_comb`: `isD_S` = (`stR` == 7), `isLD_D` = (`stR` == 5);
  * `dg_same`: `stR` and `dig` are the sequencer view's, and `dig` is the first view's (`TInt`) instance;
  * `dg_port`: `rdyD` / `ovD` / `dnD` / `shByte` are the arbiter's view of client 1 (`PortOK`).
  Consequences along the top's run (`iD x`: the digest's explicit input record): `top_dig_unit` ((tInt x).dig =
  dU (iD x) with `PortOK`), `top_dig_seq` ((tSeq x).dig = dU (iD x)), `top_dig_start` (the digest's `start` at `t` is
  `st x t == 7`).
-/
import IP.PQC.Proof.TopSeqView
import IP.PQC.Proof.DigestStutter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopDigView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq)
open Sparkle.IP.PQC.Proof.DigestStutter (DIn dU)

noncomputable section

/-- The digest view of the top. -/
structure TDg (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  bdR : Signal dom (BitVec 5)
  capR : Signal dom (BitVec 33)
  isD_S : Signal dom Bool
  isLD_D : Signal dom Bool
  digByte : Signal dom (BitVec 8)
  rdyD : Signal dom Bool
  ovD : Signal dom Bool
  dnD : Signal dom Bool
  shByte : Signal dom (BitVec 8)
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTDg {dom : DomainConfig} : Sparkle.Core.HasDomain (TDg dom) dom := ⟨⟩

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyG TDg
  stR bdR capR |
  isD_S isLD_D digByte rdyD ovD dnD shByte dig

variable {dom : DomainConfig}

abbrev tBG (x : TIn dom) := topBodyG x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The digest view of the top's body at a state signal `live`. -/
abbrev gV (x : TIn dom) (live : Signal dom (HList TS)) : TDg dom := viewOf (tI x) (tBG x) live
/-- The digest view at the top's own state loop. -/
abbrev tDg (x : TIn dom) : TDg dom := gV x (Signal.loop (nextOf (tI x) (tB x)))

/-- The digest's explicit input record in the view. -/
def dInG (V : TDg dom) : DIn dom := ⟨V.isD_S, V.isLD_D, V.digByte, V.bdR, V.capR, V.rdyD, V.ovD, V.shByte, V.dnD⟩

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The digest instance of the view, with its explicit input record. -/
theorem dg_unit (x : TIn dom) (live : Signal dom (HList TS)) : (gV x live).dig = dU (dInG (gV x live)) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `isD_S` = (`stR` == 7), `isLD_D` = (`stR` == 5). -/
theorem dg_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (gV x live).isD_S.val t = ((gV x live).stR.val t == 7#5) ∧
    (gV x live).isLD_D.val t = ((gV x live).stR.val t == 5#5) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The digest view, the sequencer view and the first view are views of the same body. -/
theorem dg_same (x : TIn dom) (live : Signal dom (HList TS)) :
    (gV x live).stR = (sV x live).stR ∧ (gV x live).dig = (sV x live).dig ∧ (gV x live).dig = (tV x live).dig := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The digest's port arguments are the arbiter's view of client 1. -/
theorem dg_port (x : TIn dom) (live : Signal dom (HList TS)) :
    PortOK (tV x live) 1#3 (gV x live).rdyD (gV x live).ovD (gV x live).dnD (gV x live).shByte := by
  intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- The digest's input record along the top's run. -/
abbrev iD (x : TIn dom) : DIn dom := dInG (tDg x)

/-- THE TOP'S DIGEST INSTANCE with its explicit inputs and port wiring. -/
theorem top_dig_unit (x : TIn dom) :
    (tInt x).dig = dU (iD x) ∧ PortOK (tInt x) 1#3 (iD x).rdy (iD x).ov (iD x).dn (iD x).ob := by
  have h1 := (dg_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2
  have h2 := dg_unit x (Signal.loop (nextOf (tI x) (tB x)))
  have h3 := dg_port x (Signal.loop (nextOf (tI x) (tB x)))
  exact ⟨h1.symm.trans h2, h3⟩

/-- The digest instance the sequencer reads (`dig.found` / `dig.fail` in `stNext`). -/
theorem top_dig_seq (x : TIn dom) : (tSeq x).dig = dU (iD x) := by
  have h1 := (dg_same x (Signal.loop (nextOf (tI x) (tB x)))).2.1
  have h2 := dg_unit x (Signal.loop (nextOf (tI x) (tB x)))
  exact h1.symm.trans h2

/-- The digest's `start` is `D_S` (state 7). -/
theorem top_dig_start (x : TIn dom) (t : Nat) :
    (iD x).start.val t = ((tSeq x).stR.val t == 7#5) := by
  have h1 := (dg_same x (Signal.loop (nextOf (tI x) (tB x)))).1
  have h2 := (dg_comb x (Signal.loop (nextOf (tI x) (tB x))) t).1
  change (tDg x).isD_S.val t = _
  rw [h2, h1]

end

end Sparkle.IP.PQC.Proof.TopDigView

#print axioms Sparkle.IP.PQC.Proof.TopDigView.dg_unit
#print axioms Sparkle.IP.PQC.Proof.TopDigView.dg_comb
#print axioms Sparkle.IP.PQC.Proof.TopDigView.dg_same
#print axioms Sparkle.IP.PQC.Proof.TopDigView.dg_port
#print axioms Sparkle.IP.PQC.Proof.TopDigView.top_dig_unit
#print axioms Sparkle.IP.PQC.Proof.TopDigView.top_dig_seq
#print axioms Sparkle.IP.PQC.Proof.TopDigView.top_dig_start
