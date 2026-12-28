/-
  IP.PQC.Proof.WsgnLink — the generated unit `wotsSignHWPortMem` (the WOTS sign unit of the HT layer) as a pure state machine `wsPhi` over the
  generated register function `wsStep` (IP/PQC/Proof/WsgnStep.lean): registers, the adapter's registers, the memories and their read latches.
  `ws_run_eq`: for ANY input signals, the generated unit's state at every cycle IS the run of `wsPhi` on its inputs
  (kernel `rfl` against the elaborated circuit; strict causality of its loop by the walker). `ws_outs`: the outputs the
  HT layer reads are functions of that state. Written as KeygenModel / KeygenLink (notes section 15.10).
-/
import IP.PQC.Proof.WsgnStep
import IP.PQC.Proof.DigestStutter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.WsgnLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.WsgnStep Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.WotsSignHWPortMem (WotsSignOut wotsSignHWPortMem)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

/-- The unit's inputs at one cycle (port order). -/
structure WSInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  loadDigEn : Bool
  layerIn : BitVec 8
  treeIn : BitVec 64
  leafIn : BitVec 32
  rdAddr : BitVec 10
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The unit's whole state. -/
structure WSSt where
  L : HList wsS
  C : HList CS
  MmemByte : BitVec 10 → BitVec 8
  MpsMem : BitVec 7 → BitVec 8
  DmemByte : BitVec 8
  DpsMem : BitVec 8

@[reducible] def wsr_stR (s : HList wsS) : BitVec 5 := s.1
@[reducible] def wsr_launchR (s : HList wsS) : Bool := s.2.1
@[reducible] def wsr_opRunR (s : HList wsS) : Bool := s.2.2.1
@[reducible] def wsr_freshR (s : HList wsS) : Bool := s.2.2.2.1
@[reducible] def wsr_kindR (s : HList wsS) : BitVec 3 := s.2.2.2.2.1
@[reducible] def wsr_segR (s : HList wsS) : BitVec 3 := s.2.2.2.2.2.1
@[reducible] def wsr_srcR (s : HList wsS) : BitVec 3 := s.2.2.2.2.2.2.1
@[reducible] def wsr_addrR (s : HList wsS) : BitVec 10 := s.2.2.2.2.2.2.2.1
@[reducible] def wsr_remR (s : HList wsS) : BitVec 10 := s.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_curR (s : HList wsS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_adrsSh (s : HList wsS) : BitVec 176 := s.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_layerR (s : HList wsS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_treeR (s : HList wsS) : BitVec 64 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_leafR (s : HList wsS) : BitVec 32 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_typeR (s : HList wsS) : BitVec 3 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_w2R (s : HList wsS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_hR (s : HList wsS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_ptrR (s : HList wsS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_wptrR (s : HList wsS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_sWenR (s : HList wsS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_sDataR (s : HList wsS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_doneR (s : HList wsS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_digR (s : HList wsS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_cntR (s : HList wsS) : BitVec 32 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_okR (s : HList wsS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_wpR (s : HList wsS) : BitVec 7 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_pPR (s : HList wsS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def wsr_pSR (s : HList wsS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A transcribed let / port at one cycle, from the registers, the inputs and the memory outputs. -/
abbrev wspp {α : Type} (f : HList wsS → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 10 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (L : HList wsS) (x : WSInV) (m0 : BitVec 8) (m1 : BitVec 8) : α :=
  f L x.start x.loadEn x.loadData x.loadDigEn x.layerIn x.treeIn x.leafIn x.rdAddr x.rdy x.ov x.ob x.dn m0 m1

/-- One cycle of the unit. -/
def wsPhi (s : WSSt) (x : WSInV) : WSSt :=
  { L := wsStep s.L x.start x.loadEn x.loadData x.loadDigEn x.layerIn x.treeIn x.leafIn x.rdAddr x.rdy x.ov x.ob x.dn s.DmemByte s.DpsMem
    C := clNext s.C (s.L.2.1 && wspp wsLet_isHash s.L x 0#8 0#8) (wspp wsLet_spDs s.L x 0#8 0#8) (wspp wsLet_spOutLen s.L x 0#8 0#8) x.dn
    MmemByte := fun a => if wspp wsPort_memByte_we s.L x 0#8 0#8 && a == wspp wsPort_memByte_wa s.L x 0#8 0#8 then wspp wsPort_memByte_wd s.L x 0#8 0#8 else s.MmemByte a
    MpsMem := fun a => if wspp wsPort_psMem_we s.L x 0#8 0#8 && a == wspp wsPort_psMem_wa s.L x 0#8 0#8 then wspp wsPort_psMem_wd s.L x 0#8 0#8 else s.MpsMem a
    DmemByte := s.MmemByte (wspp wsPort_memByte_ra s.L x 0#8 0#8)
    DpsMem := s.MpsMem (wspp wsPort_psMem_ra s.L x 0#8 0#8)
  }

def wsL0 : HList wsS := (0#5, false, false, false, 0#3, 0#3, 0#3, 0#10, 0#10, 0#160, 0#176, 0#8, 0#64, 0#32, 0#3, 0#6, 0#6, 0#10, 0#10, false, 0#8, false, 0#160, 0#32, false, 0#7, 0#5, 0#5, ())

def wsS0 : WSSt := ⟨wsL0, clInits, fun _ => 0#8, fun _ => 0#8, 0#8, 0#8⟩

noncomputable section

/-- The internal signals the proofs read: the adapter, the memories and the unit's output. -/
structure WSInt (dom : DomainConfig) where
  sp : SpCli dom
  memByte : Signal dom (BitVec 8)
  psMem : Signal dom (BitVec 8)
  out : WotsSignOut dom

#cdo_body' Sparkle.IP.PQC.WotsSignHWPortMem.wotsSignHWPortMem wsBody wsInits
#cdo_widen_into Sparkle.IP.PQC.WotsSignHWPortMem.wotsSignHWPortMem wsBodyW WSInt sp memByte psMem

variable {dom : DomainConfig}

/-- The unit's inputs, in port order. -/
structure WSIn (dom : DomainConfig) where
  start : Signal dom (Bool)
  loadEn : Signal dom (Bool)
  loadData : Signal dom (BitVec 8)
  loadDigEn : Signal dom (Bool)
  layerIn : Signal dom (BitVec 8)
  treeIn : Signal dom (BitVec 64)
  leafIn : Signal dom (BitVec 32)
  rdAddr : Signal dom (BitVec 10)
  rdy : Signal dom (Bool)
  ov : Signal dom (Bool)
  ob : Signal dom (BitVec 8)
  dn : Signal dom (Bool)

abbrev wsB (i : WSIn dom) := wsBody i.start i.loadEn i.loadData i.loadDigEn i.layerIn i.treeIn i.leafIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev wsBW (i : WSIn dom) := wsBodyW i.start i.loadEn i.loadData i.loadDigEn i.layerIn i.treeIn i.leafIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev wsI (i : WSIn dom) := wsInits i.start i.loadEn i.loadData i.loadDigEn i.layerIn i.treeIn i.leafIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev wsN (i : WSIn dom) := nextOf (wsI i) (wsB i)
abbrev wsLoop (i : WSIn dom) := Signal.loop (wsN i)
abbrev wsV (i : WSIn dom) (live : Signal dom (HList wsS)) : WSInt dom := viewOf (wsI i) (wsBW i) live
abbrev wsU (i : WSIn dom) := wotsSignHWPortMem i.start i.loadEn i.loadData i.loadDigEn i.layerIn i.treeIn i.leafIn i.rdAddr i.rdy i.ov i.ob i.dn

theorem ws_out (i : WSIn dom) : wsU i = (wsV i (wsLoop i)).out := by kernel_rfl'

theorem ws_body_causal (i : WSIn dom) :
    ∀ s1 s2 : Signal dom (HList wsS),
      J dom (RL dom (fun _ => True) (HList wsS) s1 s2) (HList wsS) (wsN i s1) (wsN i s2) := by
  causal_body

theorem ws_fix (i : WSIn dom) (t : Nat) : (wsLoop i).val t = (wsN i (wsLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList wsS) _ (ws_body_causal i)) t

theorem ws_init (i : WSIn dom) (live : Signal dom (HList wsS)) : (wsN i live).val 0 = wsL0 := by kernel_rfl'

theorem ws_step (i : WSIn dom) (live : Signal dom (HList wsS)) (t : Nat) :
    (wsN i live).val (t + 1) = wsStep (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.loadDigEn.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.rdAddr.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((wsV i live).memByte.val t) ((wsV i live).psMem.val t) := by
  kernel_rfl'

/-- The inputs at one cycle. -/
def wsInAt (i : WSIn dom) (t : Nat) : WSInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.loadDigEn.val t, i.layerIn.val t, i.treeIn.val t, i.leafIn.val t, i.rdAddr.val t, i.rdy.val t, i.ov.val t, i.ob.val t, i.dn.val t⟩

/-- A transcribed let / port as a signal of the state signal `live` (memory outputs not read: 0). -/
abbrev wsps0 {α : Type} (f : HList wsS → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 10 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (i : WSIn dom) (live : Signal dom (HList wsS)) : Signal dom α :=
  ⟨fun t => wspp f (live.val t) (wsInAt i t) 0#8 0#8⟩

/-- The same with the actual memory outputs of the view. -/
abbrev wspsM {α : Type} (f : HList wsS → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 10 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → α) (i : WSIn dom) (live : Signal dom (HList wsS)) : Signal dom α :=
  ⟨fun t => wspp f (live.val t) (wsInAt i t) ((wsV i live).memByte.val t) ((wsV i live).psMem.val t)⟩

theorem ws_mem (i : WSIn dom) (live : Signal dom (HList wsS)) :
    (wsV i live).memByte = Signal.memory (wsps0 wsPort_memByte_wa i live) (wsps0 wsPort_memByte_wd i live)
      (wsps0 wsPort_memByte_we i live) (wsps0 wsPort_memByte_ra i live) ∧
    (wsV i live).psMem = Signal.memory (wsps0 wsPort_psMem_wa i live) (wsps0 wsPort_psMem_wd i live)
      (wsps0 wsPort_psMem_we i live) (wsps0 wsPort_psMem_ra i live) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl'

def wsStartSig (i : WSIn dom) (live : Signal dom (HList wsS)) : Signal dom Bool :=
  ⟨fun t => (live.val t).2.1 && wspp wsLet_isHash (live.val t) (wsInAt i t) 0#8 0#8⟩

theorem ws_sp (i : WSIn dom) (live : Signal dom (HList wsS)) :
    (wsV i live).sp = spClient (wsStartSig i live) (wsps0 wsLet_spDs i live) (wsps0 wsLet_spOutLen i live) (wsps0 wsLet_inValidS i live) (wspsM wsLet_theByte i live) (wsps0 wsLet_inLastS i live) i.rdy i.ov i.ob i.dn := by
  kernel_rfl'

theorem ws_port (i : WSIn dom) (live : Signal dom (HList wsS)) :
    (wsV i live).out.spReq = (wsV i live).sp.req ∧ (wsV i live).out.spDs = (wsV i live).sp.ds ∧
    (wsV i live).out.spLen = (wsV i live).sp.outLen ∧ (wsV i live).out.spInValid = (wsV i live).sp.inValid ∧
    (wsV i live).out.spInByte = (wsV i live).sp.inByte ∧ (wsV i live).out.spInLast = (wsV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev wsCLoop (i : WSIn dom) (live : Signal dom (HList wsS)) : Signal dom (HList CS) :=
  cLoop (wsStartSig i live) (wsps0 wsLet_spDs i live) (wsps0 wsLet_spOutLen i live) (wsps0 wsLet_inValidS i live) (wspsM wsLet_theByte i live) (wsps0 wsLet_inLastS i live) i.rdy i.ov i.ob i.dn

/-- The unit's state at cycle `t`, read from its signals. -/
def wsState (i : WSIn dom) (t : Nat) : WSSt :=
  ⟨(wsLoop i).val t, (wsCLoop i (wsLoop i)).val t
   , Signal.memState (fun _ => 0#8) (wsps0 wsPort_memByte_wa i (wsLoop i)) (wsps0 wsPort_memByte_wd i (wsLoop i))
     (wsps0 wsPort_memByte_we i (wsLoop i)) t
   , Signal.memState (fun _ => 0#8) (wsps0 wsPort_psMem_wa i (wsLoop i)) (wsps0 wsPort_psMem_wd i (wsLoop i))
     (wsps0 wsPort_psMem_we i (wsLoop i)) t
   , (wsV i (wsLoop i)).memByte.val t
   , (wsV i (wsLoop i)).psMem.val t
   ⟩

/-- THE MODEL: at every cycle the generated unit's state is the run of `wsPhi` on its inputs. -/
theorem ws_run_eq (i : WSIn dom) : ∀ t, run wsPhi wsS0 (wsInAt i) t = wsState i t := by
  intro t
  induction t with
  | zero =>
    show wsS0 = wsState i 0
    unfold wsState
    obtain ⟨m0, m1⟩ := ws_mem i (wsLoop i)
    rw [ws_fix i 0, ws_init, m0, m1, c_fix0]
    rfl
  | succ t ih =>
    show wsPhi (run wsPhi wsS0 (wsInAt i) t) (wsInAt i t) = wsState i (t + 1)
    rw [ih]
    unfold wsState wsPhi
    obtain ⟨m0, m1⟩ := ws_mem i (wsLoop i)
    have hL : (wsLoop i).val (t + 1) = wsStep ((wsLoop i).val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.loadDigEn.val t) (i.layerIn.val t) (i.treeIn.val t) (i.leafIn.val t) (i.rdAddr.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((wsV i (wsLoop i)).memByte.val t) ((wsV i (wsLoop i)).psMem.val t) := by
      rw [ws_fix i (t + 1), ws_step]
    have hC := c_fixS ((wsStartSig i (wsLoop i))) ((wsps0 wsLet_spDs i (wsLoop i))) ((wsps0 wsLet_spOutLen i (wsLoop i))) ((wsps0 wsLet_inValidS i (wsLoop i))) ((wspsM wsLet_theByte i (wsLoop i))) ((wsps0 wsLet_inLastS i (wsLoop i))) i.rdy i.ov i.ob i.dn t
    have hD0 : (wsV i (wsLoop i)).memByte.val (t + 1) = Signal.memState (fun _ => 0#8) (wsps0 wsPort_memByte_wa i (wsLoop i))
        (wsps0 wsPort_memByte_wd i (wsLoop i)) (wsps0 wsPort_memByte_we i (wsLoop i)) t ((wsps0 wsPort_memByte_ra i (wsLoop i)).val t) := by
      rw [m0]; rfl
    have hD1 : (wsV i (wsLoop i)).psMem.val (t + 1) = Signal.memState (fun _ => 0#8) (wsps0 wsPort_psMem_wa i (wsLoop i))
        (wsps0 wsPort_psMem_wd i (wsLoop i)) (wsps0 wsPort_psMem_we i (wsLoop i)) t ((wsps0 wsPort_psMem_ra i (wsLoop i)).val t) := by
      rw [m1]; rfl
    rw [hL, hC, hD0, hD1]
    rfl

/-- The outputs the HT layer reads, at cycle `t`. -/
def wsOuts (o : WotsSignOut dom) (t : Nat) :=
  (o.counter.val t, o.rdOk.val t, o.rdData.val t)

/-- The same read from a state. -/
def wsOutsS (s : WSSt) :=
  (wsr_cntR s.L, wsr_okR s.L, vmux (wsr_okR s.L) s.DmemByte 0#8)

/-- The outputs the HT layer reads are functions of the unit's state (kernel `rfl`). -/
theorem ws_outs (i : WSIn dom) (t : Nat) : wsOuts (wsU i) t = wsOutsS (wsState i t) := by kernel_rfl'

end

end Sparkle.IP.PQC.Proof.WsgnLink

#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_out
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_body_causal
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_init
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_step
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_mem
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_sp
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_port
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_run_eq
#print axioms Sparkle.IP.PQC.Proof.WsgnLink.ws_outs
