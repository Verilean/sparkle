/-
  IP.PQC.Proof.WencLink — the generated unit `wotsEncodeHWPort` (the WOTS+C encoding of the HT layer) as a pure state machine `wePhi` over the
  generated register function `weStep` (IP/PQC/Proof/WencStep.lean): registers, the adapter's registers.
  `we_run_eq`: for ANY input signals, the generated unit's state at every cycle IS the run of `wePhi` on its inputs
  (kernel `rfl` against the elaborated circuit; strict causality of its loop by the walker). `we_outs`: the outputs the
  HT layer reads are functions of that state. Written as KeygenModel / KeygenLink (notes section 15.10).
-/
import IP.PQC.Proof.WencStep
import IP.PQC.Proof.DigestStutter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.WencLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.WencStep Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.WotsEncodeHWPort (WotsEncodeOut wotsEncodeHWPort)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

/-- The unit's inputs at one cycle (port order). -/
structure WEInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  layerIn : BitVec 8
  treeIn : BitVec 64
  leafIn : BitVec 32
  attemptCap : BitVec 33
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The unit's whole state. -/
structure WESt where
  L : HList weS
  C : HList CS

@[reducible] def weg_stR (s : HList weS) : BitVec 3 := s.1
@[reducible] def weg_launchR (s : HList weS) : Bool := s.2.1
@[reducible] def weg_opRunR (s : HList weS) : Bool := s.2.2.1
@[reducible] def weg_idxR (s : HList weS) : BitVec 7 := s.2.2.2.1
@[reducible] def weg_phR (s : HList weS) : BitVec 2 := s.2.2.2.2.1
@[reducible] def weg_endR (s : HList weS) : Bool := s.2.2.2.2.2.1
@[reducible] def weg_pR (s : HList weS) : BitVec 160 := s.2.2.2.2.2.2.1
@[reducible] def weg_mR (s : HList weS) : BitVec 160 := s.2.2.2.2.2.2.2.1
@[reducible] def weg_adrsSh (s : HList weS) : BitVec 176 := s.2.2.2.2.2.2.2.2.1
@[reducible] def weg_layerR (s : HList weS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_treeR (s : HList weS) : BitVec 64 := s.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_leafR (s : HList weS) : BitVec 32 := s.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_cntR (s : HList weS) : BitVec 33 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_capR (s : HList weS) : BitVec 33 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_sumR (s : HList weS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_digR (s : HList weS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_foundR (s : HList weS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_failR (s : HList weS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def weg_doneR (s : HList weS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A transcribed let / port at one cycle, from the registers, the inputs and the memory outputs. -/
abbrev wepp {α : Type} (f : HList weS → Bool → Bool → BitVec 8 → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 33 → Bool → Bool → BitVec 8 → Bool → α) (L : HList weS) (x : WEInV) : α :=
  f L x.start x.loadEn x.loadData x.layerIn x.treeIn x.leafIn x.attemptCap x.rdy x.ov x.ob x.dn

/-- One cycle of the unit. -/
def wePhi (s : WESt) (x : WEInV) : WESt :=
  { L := weStep s.L x.start x.loadEn x.loadData x.layerIn x.treeIn x.leafIn x.attemptCap x.rdy x.ov x.ob x.dn
    C := clNext s.C s.L.2.1 1#8 20#16 x.dn
  }

def weL0 : HList weS := (0#3, false, false, 0#7, 0#2, false, 0#160, 0#160, 0#176, 0#8, 0#64, 0#32, 0#33, 0#33, 0#10, 0#160, false, false, false, ())

def weS0 : WESt := ⟨weL0, clInits⟩

noncomputable section

/-- The internal signals the proofs read: the adapter and the unit's output. -/
structure WEInt (dom : DomainConfig) where
  sp : SpCli dom
  out : WotsEncodeOut dom

#cdo_body' Sparkle.IP.PQC.WotsEncodeHWPort.wotsEncodeHWPort weBody weInits
#cdo_widen_into Sparkle.IP.PQC.WotsEncodeHWPort.wotsEncodeHWPort weBodyW WEInt sp

variable {dom : DomainConfig}

/-- The unit's inputs, in port order. -/
structure WEIn (dom : DomainConfig) where
  start : Signal dom (Bool)
  loadEn : Signal dom (Bool)
  loadData : Signal dom (BitVec 8)
  layerIn : Signal dom (BitVec 8)
  treeIn : Signal dom (BitVec 64)
  leafIn : Signal dom (BitVec 32)
  attemptCap : Signal dom (BitVec 33)
  rdy : Signal dom (Bool)
  ov : Signal dom (Bool)
  ob : Signal dom (BitVec 8)
  dn : Signal dom (Bool)

abbrev weB (i : WEIn dom) := weBody i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev weBW (i : WEIn dom) := weBodyW i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev weI (i : WEIn dom) := weInits i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev weN (i : WEIn dom) := nextOf (weI i) (weB i)
abbrev weLoop (i : WEIn dom) := Signal.loop (weN i)
abbrev weV (i : WEIn dom) (live : Signal dom (HList weS)) : WEInt dom := viewOf (weI i) (weBW i) live
abbrev weU (i : WEIn dom) := wotsEncodeHWPort i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.attemptCap i.rdy i.ov i.ob i.dn

theorem we_out (i : WEIn dom) : weU i = (weV i (weLoop i)).out := by kernel_rfl'

theorem we_body_causal (i : WEIn dom) :
    ∀ s1 s2 : Signal dom (HList weS),
      J dom (RL dom (fun _ => True) (HList weS) s1 s2) (HList weS) (weN i s1) (weN i s2) := by
  causal_body

theorem we_fix (i : WEIn dom) (t : Nat) : (weLoop i).val t = (weN i (weLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList weS) _ (we_body_causal i)) t

theorem we_init (i : WEIn dom) (live : Signal dom (HList weS)) : (weN i live).val 0 = weL0 := by kernel_rfl'

theorem we_step (i : WEIn dom) (live : Signal dom (HList weS)) (t : Nat) :
    (weN i live).val (t + 1) = weStep (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) := by
  kernel_rfl'

/-- The inputs at one cycle. -/
def weInAt (i : WEIn dom) (t : Nat) : WEInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.layerIn.val t, i.treeIn.val t, i.leafIn.val t, i.attemptCap.val t, i.rdy.val t, i.ov.val t, i.ob.val t, i.dn.val t⟩

/-- A transcribed let / port as a signal of the state signal `live` (memory outputs not read: 0). -/
abbrev weps0 {α : Type} (f : HList weS → Bool → Bool → BitVec 8 → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 33 → Bool → Bool → BitVec 8 → Bool → α) (i : WEIn dom) (live : Signal dom (HList weS)) : Signal dom α :=
  ⟨fun t => wepp f (live.val t) (weInAt i t) ⟩

def weStartSig (live : Signal dom (HList weS)) : Signal dom Bool := ⟨fun t => (live.val t).2.1⟩

theorem we_sp (i : WEIn dom) (live : Signal dom (HList weS)) :
    (weV i live).sp = spClient (weStartSig live) (Signal.pure 1#8) (Signal.pure 20#16) (weps0 weLet_inValidS i live) (weps0 weLet_theByte i live) (weps0 weLet_inLastS i live) i.rdy i.ov i.ob i.dn := by
  kernel_rfl'

theorem we_port (i : WEIn dom) (live : Signal dom (HList weS)) :
    (weV i live).out.spReq = (weV i live).sp.req ∧ (weV i live).out.spDs = (weV i live).sp.ds ∧
    (weV i live).out.spLen = (weV i live).sp.outLen ∧ (weV i live).out.spInValid = (weV i live).sp.inValid ∧
    (weV i live).out.spInByte = (weV i live).sp.inByte ∧ (weV i live).out.spInLast = (weV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev weCLoop (i : WEIn dom) (live : Signal dom (HList weS)) : Signal dom (HList CS) :=
  cLoop (weStartSig live) (Signal.pure 1#8) (Signal.pure 20#16) (weps0 weLet_inValidS i live) (weps0 weLet_theByte i live) (weps0 weLet_inLastS i live) i.rdy i.ov i.ob i.dn

/-- The unit's state at cycle `t`, read from its signals. -/
def weState (i : WEIn dom) (t : Nat) : WESt :=
  ⟨(weLoop i).val t, (weCLoop i (weLoop i)).val t
   ⟩

/-- THE MODEL: at every cycle the generated unit's state is the run of `wePhi` on its inputs. -/
theorem we_run_eq (i : WEIn dom) : ∀ t, run wePhi weS0 (weInAt i) t = weState i t := by
  intro t
  induction t with
  | zero =>
    show weS0 = weState i 0
    unfold weState
    rw [we_fix i 0, we_init, c_fix0]
    rfl
  | succ t ih =>
    show wePhi (run wePhi weS0 (weInAt i) t) (weInAt i t) = weState i (t + 1)
    rw [ih]
    unfold weState wePhi
    have hL : (weLoop i).val (t + 1) = weStep ((weLoop i).val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) := by
      rw [we_fix i (t + 1), we_step]
    have hC := c_fixS ((weStartSig (weLoop i))) ((Signal.pure 1#8)) ((Signal.pure 20#16)) ((weps0 weLet_inValidS i (weLoop i))) ((weps0 weLet_theByte i (weLoop i))) ((weps0 weLet_inLastS i (weLoop i))) i.rdy i.ov i.ob i.dn t
    rw [hL, hC]
    rfl

/-- The outputs the HT layer reads, at cycle `t`. -/
def weOuts (o : WotsEncodeOut dom) (t : Nat) :=
  (o.found.val t, o.fail.val t, o.counter.val t, o.dLo.val t, o.dMid.val t, o.dHi.val t)

/-- The same read from a state. -/
def weOutsS (s : WESt) :=
  (weg_foundR s.L, weg_failR s.L, (weg_cntR s.L).extractLsb' 0 32, (weg_digR s.L).extractLsb' 0 64, (weg_digR s.L).extractLsb' 64 64, (weg_digR s.L).extractLsb' 128 32)

/-- The outputs the HT layer reads are functions of the unit's state (kernel `rfl`). -/
theorem we_outs (i : WEIn dom) (t : Nat) : weOuts (weU i) t = weOutsS (weState i t) := by kernel_rfl'

end

end Sparkle.IP.PQC.Proof.WencLink

#print axioms Sparkle.IP.PQC.Proof.WencLink.we_out
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_body_causal
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_init
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_step
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_sp
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_port
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_run_eq
#print axioms Sparkle.IP.PQC.Proof.WencLink.we_outs
