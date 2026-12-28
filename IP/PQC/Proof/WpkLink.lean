/-
  IP.PQC.Proof.WpkLink — the generated unit `wotsHWPortMem` (the WOTS public-key unit of the HT layer) as a pure state machine `wpPhi` over the
  generated register function `wpStep` (IP/PQC/Proof/WpkStep.lean): registers, the adapter's registers, the memories and their read latches.
  `wp_run_eq`: for ANY input signals, the generated unit's state at every cycle IS the run of `wpPhi` on its inputs
  (kernel `rfl` against the elaborated circuit; strict causality of its loop by the walker). `wp_outs`: the outputs the
  HT layer reads are functions of that state. Written as KeygenModel / KeygenLink (notes section 15.10).
-/
import IP.PQC.Proof.WpkStep
import IP.PQC.Proof.DigestStutter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.WpkLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.WpkStep Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.WotsHWPortMem (WotsOut wotsHWPortMem)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

/-- The unit's inputs at one cycle (port order). -/
structure WPInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  layerIn : BitVec 8
  treeIn : BitVec 64
  leafIn : BitVec 32
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The unit's whole state. -/
structure WPSt where
  L : HList wpS
  C : HList CS
  MmemByte : BitVec 10 → BitVec 8
  MpsMem : BitVec 7 → BitVec 8
  DmemByte : BitVec 8
  DpsMem : BitVec 8

@[reducible] def wpg_stR (s : HList wpS) : BitVec 5 := s.1
@[reducible] def wpg_launchR (s : HList wpS) : Bool := s.2.1
@[reducible] def wpg_opRunR (s : HList wpS) : Bool := s.2.2.1
@[reducible] def wpg_freshR (s : HList wpS) : Bool := s.2.2.2.1
@[reducible] def wpg_kindR (s : HList wpS) : BitVec 3 := s.2.2.2.2.1
@[reducible] def wpg_segR (s : HList wpS) : BitVec 3 := s.2.2.2.2.2.1
@[reducible] def wpg_srcR (s : HList wpS) : BitVec 3 := s.2.2.2.2.2.2.1
@[reducible] def wpg_addrR (s : HList wpS) : BitVec 10 := s.2.2.2.2.2.2.2.1
@[reducible] def wpg_remR (s : HList wpS) : BitVec 10 := s.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_curR (s : HList wpS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_adrsSh (s : HList wpS) : BitVec 176 := s.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_layerR (s : HList wpS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_treeR (s : HList wpS) : BitVec 64 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_leafR (s : HList wpS) : BitVec 32 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_typeR (s : HList wpS) : BitVec 3 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_w2R (s : HList wpS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_hR (s : HList wpS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_ptrR (s : HList wpS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_wptrR (s : HList wpS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_sWenR (s : HList wpS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_sDataR (s : HList wpS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_doneR (s : HList wpS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_wpR (s : HList wpS) : BitVec 7 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_pPR (s : HList wpS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wpg_pSR (s : HList wpS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A transcribed let / port at one cycle, from the registers, the inputs and the memory outputs. -/
abbrev wppp {α : Type} (f : HList wpS → Bool → Bool → BitVec 8 → BitVec 8 → BitVec 64 → BitVec 32 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (L : HList wpS) (x : WPInV) (m0 : BitVec 8) (m1 : BitVec 8) : α :=
  f L x.start x.loadEn x.loadData x.layerIn x.treeIn x.leafIn x.rdy x.ov x.ob x.dn m0 m1

/-- One cycle of the unit. -/
def wpPhi (s : WPSt) (x : WPInV) : WPSt :=
  { L := wpStep s.L x.start x.loadEn x.loadData x.layerIn x.treeIn x.leafIn x.rdy x.ov x.ob x.dn s.DmemByte s.DpsMem
    C := clNext s.C (s.L.2.1 && wppp wpLet_isHash s.L x 0#8 0#8) (wppp wpLet_spDs s.L x 0#8 0#8) (wppp wpLet_spOutLen s.L x 0#8 0#8) x.dn
    MmemByte := fun a => if wppp wpPort_memByte_we s.L x 0#8 0#8 && a == wppp wpPort_memByte_wa s.L x 0#8 0#8 then wppp wpPort_memByte_wd s.L x 0#8 0#8 else s.MmemByte a
    MpsMem := fun a => if wppp wpPort_psMem_we s.L x 0#8 0#8 && a == wppp wpPort_psMem_wa s.L x 0#8 0#8 then wppp wpPort_psMem_wd s.L x 0#8 0#8 else s.MpsMem a
    DmemByte := s.MmemByte (wppp wpPort_memByte_ra s.L x 0#8 0#8)
    DpsMem := s.MpsMem (wppp wpPort_psMem_ra s.L x 0#8 0#8)
  }

def wpL0 : HList wpS := (0#5, false, false, false, 0#3, 0#3, 0#3, 0#10, 0#10, 0#160, 0#176, 0#8, 0#64, 0#32, 0#3, 0#6, 0#6, 0#10, 0#10, false, 0#8, false, 0#7, 0#5, 0#5, ())

def wpS0 : WPSt := ⟨wpL0, clInits, fun _ => 0#8, fun _ => 0#8, 0#8, 0#8⟩

noncomputable section

/-- The internal signals the proofs read: the adapter, the memories and the unit's output. -/
structure WPInt (dom : DomainConfig) where
  sp : SpCli dom
  memByte : Signal dom (BitVec 8)
  psMem : Signal dom (BitVec 8)
  out : WotsOut dom

#cdo_body' Sparkle.IP.PQC.WotsHWPortMem.wotsHWPortMem wpBody wpInits
#cdo_widen_into Sparkle.IP.PQC.WotsHWPortMem.wotsHWPortMem wpBodyW WPInt sp memByte psMem

variable {dom : DomainConfig}

/-- The unit's inputs, in port order. -/
structure WPIn (dom : DomainConfig) where
  start : Signal dom (Bool)
  loadEn : Signal dom (Bool)
  loadData : Signal dom (BitVec 8)
  layerIn : Signal dom (BitVec 8)
  treeIn : Signal dom (BitVec 64)
  leafIn : Signal dom (BitVec 32)
  rdy : Signal dom (Bool)
  ov : Signal dom (Bool)
  ob : Signal dom (BitVec 8)
  dn : Signal dom (Bool)

abbrev wpB (i : WPIn dom) := wpBody i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.rdy i.ov i.ob i.dn
abbrev wpBW (i : WPIn dom) := wpBodyW i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.rdy i.ov i.ob i.dn
abbrev wpI (i : WPIn dom) := wpInits i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.rdy i.ov i.ob i.dn
abbrev wpN (i : WPIn dom) := nextOf (wpI i) (wpB i)
abbrev wpLoop (i : WPIn dom) := Signal.loop (wpN i)
abbrev wpV (i : WPIn dom) (live : Signal dom (HList wpS)) : WPInt dom := viewOf (wpI i) (wpBW i) live
abbrev wpU (i : WPIn dom) := wotsHWPortMem i.start i.loadEn i.loadData i.layerIn i.treeIn i.leafIn i.rdy i.ov i.ob i.dn

theorem wp_out (i : WPIn dom) : wpU i = (wpV i (wpLoop i)).out := by kernel_rfl'

theorem wp_body_causal (i : WPIn dom) :
    ∀ s1 s2 : Signal dom (HList wpS),
      J dom (RL dom (fun _ => True) (HList wpS) s1 s2) (HList wpS) (wpN i s1) (wpN i s2) := by
  causal_body

theorem wp_fix (i : WPIn dom) (t : Nat) : (wpLoop i).val t = (wpN i (wpLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList wpS) _ (wp_body_causal i)) t

theorem wp_init (i : WPIn dom) (live : Signal dom (HList wpS)) : (wpN i live).val 0 = wpL0 := by kernel_rfl'

theorem wp_step (i : WPIn dom) (live : Signal dom (HList wpS)) (t : Nat) :
    (wpN i live).val (t + 1) = wpStep (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((wpV i live).memByte.val t) ((wpV i live).psMem.val t) := by
  kernel_rfl'

/-- The inputs at one cycle. -/
def wpInAt (i : WPIn dom) (t : Nat) : WPInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.layerIn.val t, i.treeIn.val t, i.leafIn.val t, i.rdy.val t, i.ov.val t, i.ob.val t, i.dn.val t⟩

/-- A transcribed let / port as a signal of the state signal `live` (memory outputs not read: 0). -/
abbrev wpps0 {α : Type} (f : HList wpS → Bool → Bool → BitVec 8 → BitVec 8 → BitVec 64 → BitVec 32 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (i : WPIn dom) (live : Signal dom (HList wpS)) : Signal dom α :=
  ⟨fun t => wppp f (live.val t) (wpInAt i t) 0#8 0#8⟩

/-- The same with the actual memory outputs of the view. -/
abbrev wppsM {α : Type} (f : HList wpS → Bool → Bool → BitVec 8 → BitVec 8 → BitVec 64 → BitVec 32 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (i : WPIn dom) (live : Signal dom (HList wpS)) : Signal dom α :=
  ⟨fun t => wppp f (live.val t) (wpInAt i t) ((wpV i live).memByte.val t) ((wpV i live).psMem.val t)⟩

theorem wp_mem (i : WPIn dom) (live : Signal dom (HList wpS)) :
    (wpV i live).memByte = Signal.memory (wpps0 wpPort_memByte_wa i live) (wpps0 wpPort_memByte_wd i live)
      (wpps0 wpPort_memByte_we i live) (wpps0 wpPort_memByte_ra i live) ∧
    (wpV i live).psMem = Signal.memory (wpps0 wpPort_psMem_wa i live) (wpps0 wpPort_psMem_wd i live)
      (wpps0 wpPort_psMem_we i live) (wpps0 wpPort_psMem_ra i live) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl'

def wpStartSig (i : WPIn dom) (live : Signal dom (HList wpS)) : Signal dom Bool :=
  ⟨fun t => (live.val t).2.1 && wppp wpLet_isHash (live.val t) (wpInAt i t) 0#8 0#8⟩

theorem wp_sp (i : WPIn dom) (live : Signal dom (HList wpS)) :
    (wpV i live).sp = spClient (wpStartSig i live) (wpps0 wpLet_spDs i live) (wpps0 wpLet_spOutLen i live) (wpps0 wpLet_inValidS i live) (wppsM wpLet_theByte i live) (wpps0 wpLet_inLastS i live) i.rdy i.ov i.ob i.dn := by
  kernel_rfl'

theorem wp_port (i : WPIn dom) (live : Signal dom (HList wpS)) :
    (wpV i live).out.spReq = (wpV i live).sp.req ∧ (wpV i live).out.spDs = (wpV i live).sp.ds ∧
    (wpV i live).out.spLen = (wpV i live).sp.outLen ∧ (wpV i live).out.spInValid = (wpV i live).sp.inValid ∧
    (wpV i live).out.spInByte = (wpV i live).sp.inByte ∧ (wpV i live).out.spInLast = (wpV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev wpCLoop (i : WPIn dom) (live : Signal dom (HList wpS)) : Signal dom (HList CS) :=
  cLoop (wpStartSig i live) (wpps0 wpLet_spDs i live) (wpps0 wpLet_spOutLen i live) (wpps0 wpLet_inValidS i live) (wppsM wpLet_theByte i live) (wpps0 wpLet_inLastS i live) i.rdy i.ov i.ob i.dn

/-- The unit's state at cycle `t`, read from its signals. -/
def wpState (i : WPIn dom) (t : Nat) : WPSt :=
  ⟨(wpLoop i).val t, (wpCLoop i (wpLoop i)).val t
   , Signal.memState (fun _ => 0#8) (wpps0 wpPort_memByte_wa i (wpLoop i)) (wpps0 wpPort_memByte_wd i (wpLoop i))
     (wpps0 wpPort_memByte_we i (wpLoop i)) t
   , Signal.memState (fun _ => 0#8) (wpps0 wpPort_psMem_wa i (wpLoop i)) (wpps0 wpPort_psMem_wd i (wpLoop i))
     (wpps0 wpPort_psMem_we i (wpLoop i)) t
   , (wpV i (wpLoop i)).memByte.val t
   , (wpV i (wpLoop i)).psMem.val t
   ⟩

/-- THE MODEL: at every cycle the generated unit's state is the run of `wpPhi` on its inputs. -/
theorem wp_run_eq (i : WPIn dom) : ∀ t, run wpPhi wpS0 (wpInAt i) t = wpState i t := by
  intro t
  induction t with
  | zero =>
    show wpS0 = wpState i 0
    unfold wpState
    obtain ⟨m0, m1⟩ := wp_mem i (wpLoop i)
    rw [wp_fix i 0, wp_init, m0, m1, c_fix0]
    rfl
  | succ t ih =>
    show wpPhi (run wpPhi wpS0 (wpInAt i) t) (wpInAt i t) = wpState i (t + 1)
    rw [ih]
    unfold wpState wpPhi
    obtain ⟨m0, m1⟩ := wp_mem i (wpLoop i)
    have hL : (wpLoop i).val (t + 1) = wpStep ((wpLoop i).val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((wpV i (wpLoop i)).memByte.val t) ((wpV i (wpLoop i)).psMem.val t) := by
      rw [wp_fix i (t + 1), wp_step]
    have hC := c_fixS ((wpStartSig i (wpLoop i))) ((wpps0 wpLet_spDs i (wpLoop i))) ((wpps0 wpLet_spOutLen i (wpLoop i))) ((wpps0 wpLet_inValidS i (wpLoop i))) ((wppsM wpLet_theByte i (wpLoop i))) ((wpps0 wpLet_inLastS i (wpLoop i))) i.rdy i.ov i.ob i.dn t
    have hD0 : (wpV i (wpLoop i)).memByte.val (t + 1) = Signal.memState (fun _ => 0#8) (wpps0 wpPort_memByte_wa i (wpLoop i))
        (wpps0 wpPort_memByte_wd i (wpLoop i)) (wpps0 wpPort_memByte_we i (wpLoop i)) t ((wpps0 wpPort_memByte_ra i (wpLoop i)).val t) := by
      rw [m0]; rfl
    have hD1 : (wpV i (wpLoop i)).psMem.val (t + 1) = Signal.memState (fun _ => 0#8) (wpps0 wpPort_psMem_wa i (wpLoop i))
        (wpps0 wpPort_psMem_wd i (wpLoop i)) (wpps0 wpPort_psMem_we i (wpLoop i)) t ((wpps0 wpPort_psMem_ra i (wpLoop i)).val t) := by
      rw [m1]; rfl
    rw [hL, hC, hD0, hD1]
    rfl

/-- The outputs the HT layer reads, at cycle `t`. -/
def wpOuts (o : WotsOut dom) (t : Nat) :=
  (o.done.val t, o.pkLo.val t, o.pkMid.val t, o.pkHi.val t)

/-- The same read from a state. -/
def wpOutsS (s : WPSt) :=
  (wpg_doneR s.L, (wpg_curR s.L).extractLsb' 0 64, (wpg_curR s.L).extractLsb' 64 64, (wpg_curR s.L).extractLsb' 128 32)

/-- The outputs the HT layer reads are functions of the unit's state (kernel `rfl`). -/
theorem wp_outs (i : WPIn dom) (t : Nat) : wpOuts (wpU i) t = wpOutsS (wpState i t) := by kernel_rfl'

end

end Sparkle.IP.PQC.Proof.WpkLink

#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_out
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_body_causal
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_init
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_step
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_mem
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_sp
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_port
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_run_eq
#print axioms Sparkle.IP.PQC.Proof.WpkLink.wp_outs
