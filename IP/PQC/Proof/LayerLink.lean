/-
  IP.PQC.Proof.LayerLink — the generated HT layer `htLayerHWPortMem` (IP/PQC/HtLayerHWPortMem.lean) as ONE pure state
  machine `lPhi` over its whole state: the layer's 34 registers (`lStep`, IP/PQC/Proof/LayerStep.lean, generated with the
  sub-units' outputs as parameters), its own adapter (client 6, the node hash), the signature memory and its read latch,
  and the whole states of its three sub-units: the WOTS+C encoding (`wePhi`, client 3), the WOTS sign unit (`wsPhi`,
  client 4, with its chain memory and P || S memory) and the WOTS public-key unit (`wpPhi`, client 5, likewise).
  The sub-units are called with inputs computed from the layer's registers, the layer's inputs and the other sub-units'
  outputs (`lSub_*`, generated); every sub-unit output the layer reads is a function of that sub-unit's state
  (`we_outs`, `ws_outs`, `wp_outs`).

  `l_subs`: the three sub-unit instances inside the generated layer ARE the generated sub-units applied to the signals
  `lEncIn` / `lSgnIn` / `lPkIn` (kernel `rfl`). `l_run_eq`: for ANY input signals, the generated layer's whole state at
  every cycle (including the three sub-units' states) IS the run of `lPhi` on its inputs (induction over cycles from the
  sub-units' own `*_run_eq`). Notes section 15.10.
-/
import IP.PQC.Proof.LayerStep
import IP.PQC.Proof.WencLink
import IP.PQC.Proof.WsgnLink
import IP.PQC.Proof.WpkLink

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.LayerLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.LayerStep Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.HtLayerHWPortMem (HtLayerOut htLayerHWPortMem)
open Sparkle.IP.PQC.WotsEncodeHWPort (WotsEncodeOut)
open Sparkle.IP.PQC.WotsSignHWPortMem (WotsSignOut)
open Sparkle.IP.PQC.WotsHWPortMem (WotsOut)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

/-- The layer's inputs at one cycle (port order). -/
structure LInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  mLoadEn : Bool
  layerIn : BitVec 8
  treeIn : BitVec 64
  leafIn : BitVec 32
  hIn : BitVec 5
  attemptCap : BitVec 33
  rdAddr : BitVec 11
  kRdData : BitVec 8
  eInReady : Bool
  eOutValid : Bool
  eOutByte : BitVec 8
  eDone : Bool
  sInReady : Bool
  sOutValid : Bool
  sOutByte : BitVec 8
  sDone : Bool
  pInReady : Bool
  pOutValid : Bool
  pOutByte : BitVec 8
  pDone : Bool
  lInReady : Bool
  lOutValid : Bool
  lOutByte : BitVec 8
  lDone : Bool

/-- The layer's whole state: its registers, its adapter, the signature memory and latch, the three sub-units. -/
structure LSt where
  L : HList lS
  C : HList CS
  Msig : BitVec 11 → BitVec 8
  Dsig : BitVec 8
  E : WESt
  G : WSSt
  K : WPSt

/-! The sub-units' outputs the layer reads, from the layer's state. -/
@[reducible] def LSt.eFound (s : LSt) := (weOutsS s.E).1
@[reducible] def LSt.eFail (s : LSt) := (weOutsS s.E).2.1
@[reducible] def LSt.eCounter (s : LSt) := (weOutsS s.E).2.2.1
@[reducible] def LSt.eDLo (s : LSt) := (weOutsS s.E).2.2.2.1
@[reducible] def LSt.eDMid (s : LSt) := (weOutsS s.E).2.2.2.2.1
@[reducible] def LSt.eDHi (s : LSt) := (weOutsS s.E).2.2.2.2.2
@[reducible] def LSt.gCounter (s : LSt) := (wsOutsS s.G).1
@[reducible] def LSt.gRdOk (s : LSt) := (wsOutsS s.G).2.1
@[reducible] def LSt.gRdData (s : LSt) := (wsOutsS s.G).2.2
@[reducible] def LSt.kDone (s : LSt) := (wpOutsS s.K).1
@[reducible] def LSt.kPkLo (s : LSt) := (wpOutsS s.K).2.1
@[reducible] def LSt.kPkMid (s : LSt) := (wpOutsS s.K).2.2.1
@[reducible] def LSt.kPkHi (s : LSt) := (wpOutsS s.K).2.2.2

@[reducible] def lg_stR (s : HList lS) : BitVec 5 := s.1
@[reducible] def lg_launchR (s : HList lS) : Bool := s.2.1
@[reducible] def lg_opRunR (s : HList lS) : Bool := s.2.2.1
@[reducible] def lg_idxR (s : HList lS) : BitVec 7 := s.2.2.2.1
@[reducible] def lg_phR (s : HList lS) : BitVec 2 := s.2.2.2.2.1
@[reducible] def lg_endR (s : HList lS) : Bool := s.2.2.2.2.2.1
@[reducible] def lg_pR (s : HList lS) : BitVec 160 := s.2.2.2.2.2.2.1
@[reducible] def lg_mR (s : HList lS) : BitVec 160 := s.2.2.2.2.2.2.2.1
@[reducible] def lg_leftR (s : HList lS) : BitVec 160 := s.2.2.2.2.2.2.2.2.1
@[reducible] def lg_valR (s : HList lS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_rootR (s : HList lS) : BitVec 160 := s.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_adrsSh (s : HList lS) : BitVec 176 := s.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_layerR (s : HList lS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_treeR (s : HList lS) : BitVec 64 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_leafR (s : HList lS) : BitVec 32 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_hR (s : HList lS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_capR (s : HList lS) : BitVec 33 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_jR (s : HList lS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_zR (s : HList lS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_iR (s : HList lS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_sjR (s : HList lS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_surR (s : HList lS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_cntR (s : HList lS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_lcR (s : HList lS) : BitVec 6 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_aR (s : HList lS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_vR (s : HList lS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_wAR (s : HList lS) : BitVec 11 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_kphR (s : HList lS) : BitVec 2 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_kLvR (s : HList lS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_kIxR (s : HList lS) : BitVec 10 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_kBR (s : HList lS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_failR (s : HList lS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_okR (s : HList lS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[reducible] def lg_doneR (s : HList lS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A transcribed let / port / sub-unit argument at one cycle, from the registers, the inputs, the signature memory's
    output and the sub-units' outputs (as the tuples `weOutsS`, `wsOutsS`, `wpOutsS`). -/
abbrev lpp {α : Type} (f : HList lS → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 5 → BitVec 33 → BitVec 11 → BitVec 8 → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → BitVec 8 → Bool → Bool → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Bool → BitVec 8 → Bool → BitVec 64 → BitVec 64 → BitVec 32 → α) (L : HList lS) (x : LInV) (m : BitVec 8)
    (eo : Bool × Bool × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32) (go : BitVec 32 × Bool × BitVec 8) (ko : Bool × BitVec 64 × BitVec 64 × BitVec 32) : α :=
  f L x.start x.loadEn x.loadData x.mLoadEn x.layerIn x.treeIn x.leafIn x.hIn x.attemptCap x.rdAddr x.kRdData x.eInReady x.eOutValid x.eOutByte x.eDone x.sInReady x.sOutValid x.sOutByte x.sDone x.pInReady x.pOutValid x.pOutByte x.pDone x.lInReady x.lOutValid x.lOutByte x.lDone m eo.1 eo.2.1 eo.2.2.1 eo.2.2.2.1 eo.2.2.2.2.1 eo.2.2.2.2.2 go.1 go.2.1 go.2.2 ko.1 ko.2.1 ko.2.2.1 ko.2.2.2

/-- The sub-units' inputs at one cycle. -/
def lEncX' (L : HList lS) (x : LInV) (eo : Bool × Bool × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32) (go : BitVec 32 × Bool × BitVec 8) (ko : Bool × BitVec 64 × BitVec 64 × BitVec 32) : WEInV :=
  ⟨lpp lSub_enc_0 L x 0#8 eo go ko, lpp lSub_enc_1 L x 0#8 eo go ko, lpp lSub_enc_2 L x 0#8 eo go ko, lpp lSub_enc_3 L x 0#8 eo go ko, lpp lSub_enc_4 L x 0#8 eo go ko, lpp lSub_enc_5 L x 0#8 eo go ko, lpp lSub_enc_6 L x 0#8 eo go ko, lpp lSub_enc_7 L x 0#8 eo go ko, lpp lSub_enc_8 L x 0#8 eo go ko, lpp lSub_enc_9 L x 0#8 eo go ko, lpp lSub_enc_10 L x 0#8 eo go ko⟩
def lSgnX' (L : HList lS) (x : LInV) (eo : Bool × Bool × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32) (go : BitVec 32 × Bool × BitVec 8) (ko : Bool × BitVec 64 × BitVec 64 × BitVec 32) : WSInV :=
  ⟨lpp lSub_sgn_0 L x 0#8 eo go ko, lpp lSub_sgn_1 L x 0#8 eo go ko, lpp lSub_sgn_2 L x 0#8 eo go ko, lpp lSub_sgn_3 L x 0#8 eo go ko, lpp lSub_sgn_4 L x 0#8 eo go ko, lpp lSub_sgn_5 L x 0#8 eo go ko, lpp lSub_sgn_6 L x 0#8 eo go ko, lpp lSub_sgn_7 L x 0#8 eo go ko, lpp lSub_sgn_8 L x 0#8 eo go ko, lpp lSub_sgn_9 L x 0#8 eo go ko, lpp lSub_sgn_10 L x 0#8 eo go ko, lpp lSub_sgn_11 L x 0#8 eo go ko⟩
def lPkX' (L : HList lS) (x : LInV) (eo : Bool × Bool × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32) (go : BitVec 32 × Bool × BitVec 8) (ko : Bool × BitVec 64 × BitVec 64 × BitVec 32) : WPInV :=
  ⟨lpp lSub_wpk_0 L x 0#8 eo go ko, lpp lSub_wpk_1 L x 0#8 eo go ko, lpp lSub_wpk_2 L x 0#8 eo go ko, lpp lSub_wpk_3 L x 0#8 eo go ko, lpp lSub_wpk_4 L x 0#8 eo go ko, lpp lSub_wpk_5 L x 0#8 eo go ko, lpp lSub_wpk_6 L x 0#8 eo go ko, lpp lSub_wpk_7 L x 0#8 eo go ko, lpp lSub_wpk_8 L x 0#8 eo go ko, lpp lSub_wpk_9 L x 0#8 eo go ko⟩
def lEncX (s : LSt) (x : LInV) : WEInV := lEncX' s.L x (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K)
def lSgnX (s : LSt) (x : LInV) : WSInV := lSgnX' s.L x (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K)
def lPkX (s : LSt) (x : LInV) : WPInV := lPkX' s.L x (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K)

/-- One cycle of the whole layer. -/
def lPhi (s : LSt) (x : LInV) : LSt :=
  { L := lpp lStep s.L x s.Dsig (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K)
    C := clNext s.C s.L.2.1 1#8 20#16 x.lDone
    Msig := fun a => if lpp lPort_sigByte_we s.L x 0#8 (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K) && a == lpp lPort_sigByte_wa s.L x 0#8 (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K) then lpp lPort_sigByte_wd s.L x 0#8 (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K) else s.Msig a
    Dsig := s.Msig (lpp lPort_sigByte_ra s.L x 0#8 (weOutsS s.E) (wsOutsS s.G) (wpOutsS s.K))
    E := wePhi s.E (lEncX s x)
    G := wsPhi s.G (lSgnX s x)
    K := wpPhi s.K (lPkX s x) }

def lL0 : HList lS := (0#5, false, false, 0#7, 0#2, false, 0#160, 0#160, 0#160, 0#160, 0#160, 0#176, 0#8, 0#64, 0#32, 0#5, 0#33, 0#6, 0#5, 0#10, 0#5, false, 0#6, 0#6, 0#10, false, 0#11, 0#2, 0#5, 0#10, 0#5, false, false, false, ())

def lS0 : LSt := ⟨lL0, clInits, fun _ => 0#8, 0#8, weS0, wsS0, wpS0⟩

noncomputable section

/-- The internal signals the proofs read: the adapter, the signature memory, the three sub-units. -/
structure LInt (dom : DomainConfig) where
  sp : SpCli dom
  sigByte : Signal dom (BitVec 8)
  enc : WotsEncodeOut dom
  sgn : WotsSignOut dom
  wpk : WotsOut dom
  out : HtLayerOut dom

#cdo_body' Sparkle.IP.PQC.HtLayerHWPortMem.htLayerHWPortMem lBody lInits
#cdo_widen_into Sparkle.IP.PQC.HtLayerHWPortMem.htLayerHWPortMem lBodyW LInt sp sigByte enc sgn wpk

variable {dom : DomainConfig}

/-- The layer's inputs, in port order. -/
structure LIn (dom : DomainConfig) where
  start : Signal dom (Bool)
  loadEn : Signal dom (Bool)
  loadData : Signal dom (BitVec 8)
  mLoadEn : Signal dom (Bool)
  layerIn : Signal dom (BitVec 8)
  treeIn : Signal dom (BitVec 64)
  leafIn : Signal dom (BitVec 32)
  hIn : Signal dom (BitVec 5)
  attemptCap : Signal dom (BitVec 33)
  rdAddr : Signal dom (BitVec 11)
  kRdData : Signal dom (BitVec 8)
  eInReady : Signal dom (Bool)
  eOutValid : Signal dom (Bool)
  eOutByte : Signal dom (BitVec 8)
  eDone : Signal dom (Bool)
  sInReady : Signal dom (Bool)
  sOutValid : Signal dom (Bool)
  sOutByte : Signal dom (BitVec 8)
  sDone : Signal dom (Bool)
  pInReady : Signal dom (Bool)
  pOutValid : Signal dom (Bool)
  pOutByte : Signal dom (BitVec 8)
  pDone : Signal dom (Bool)
  lInReady : Signal dom (Bool)
  lOutValid : Signal dom (Bool)
  lOutByte : Signal dom (BitVec 8)
  lDone : Signal dom (Bool)

abbrev lB (i : LIn dom) := lBody i.start i.loadEn i.loadData i.mLoadEn i.layerIn i.treeIn i.leafIn i.hIn i.attemptCap i.rdAddr i.kRdData i.eInReady i.eOutValid i.eOutByte i.eDone i.sInReady i.sOutValid i.sOutByte i.sDone i.pInReady i.pOutValid i.pOutByte i.pDone i.lInReady i.lOutValid i.lOutByte i.lDone
abbrev lBW (i : LIn dom) := lBodyW i.start i.loadEn i.loadData i.mLoadEn i.layerIn i.treeIn i.leafIn i.hIn i.attemptCap i.rdAddr i.kRdData i.eInReady i.eOutValid i.eOutByte i.eDone i.sInReady i.sOutValid i.sOutByte i.sDone i.pInReady i.pOutValid i.pOutByte i.pDone i.lInReady i.lOutValid i.lOutByte i.lDone
abbrev lI (i : LIn dom) := lInits i.start i.loadEn i.loadData i.mLoadEn i.layerIn i.treeIn i.leafIn i.hIn i.attemptCap i.rdAddr i.kRdData i.eInReady i.eOutValid i.eOutByte i.eDone i.sInReady i.sOutValid i.sOutByte i.sDone i.pInReady i.pOutValid i.pOutByte i.pDone i.lInReady i.lOutValid i.lOutByte i.lDone
abbrev lN (i : LIn dom) := nextOf (lI i) (lB i)
abbrev lLoop (i : LIn dom) := Signal.loop (lN i)
abbrev lV (i : LIn dom) (live : Signal dom (HList lS)) : LInt dom := viewOf (lI i) (lBW i) live
abbrev lU (i : LIn dom) := htLayerHWPortMem i.start i.loadEn i.loadData i.mLoadEn i.layerIn i.treeIn i.leafIn i.hIn i.attemptCap i.rdAddr i.kRdData i.eInReady i.eOutValid i.eOutByte i.eDone i.sInReady i.sOutValid i.sOutByte i.sDone i.pInReady i.pOutValid i.pOutByte i.pDone i.lInReady i.lOutValid i.lOutByte i.lDone

theorem l_out (i : LIn dom) : lU i = (lV i (lLoop i)).out := by kernel_rfl'

theorem l_body_causal (i : LIn dom) :
    ∀ s1 s2 : Signal dom (HList lS),
      J dom (RL dom (fun _ => True) (HList lS) s1 s2) (HList lS) (lN i s1) (lN i s2) := by
  causal_body

theorem l_fix (i : LIn dom) (t : Nat) : (lLoop i).val t = (lN i (lLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList lS) _ (l_body_causal i)) t

theorem l_init (i : LIn dom) (live : Signal dom (HList lS)) : (lN i live).val 0 = lL0 := by kernel_rfl'

/-- The inputs at one cycle. -/
def lInAt (i : LIn dom) (t : Nat) : LInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.mLoadEn.val t, i.layerIn.val t, i.treeIn.val t, i.leafIn.val t, i.hIn.val t, i.attemptCap.val t, i.rdAddr.val t, i.kRdData.val t, i.eInReady.val t, i.eOutValid.val t, i.eOutByte.val t, i.eDone.val t, i.sInReady.val t, i.sOutValid.val t, i.sOutByte.val t, i.sDone.val t, i.pInReady.val t, i.pOutValid.val t, i.pOutByte.val t, i.pDone.val t, i.lInReady.val t, i.lOutValid.val t, i.lOutByte.val t, i.lDone.val t⟩

/-- The sub-units' outputs of the view at one cycle. -/
abbrev lEo (i : LIn dom) (live : Signal dom (HList lS)) (t : Nat) := weOuts (lV i live).enc t
abbrev lGo (i : LIn dom) (live : Signal dom (HList lS)) (t : Nat) := wsOuts (lV i live).sgn t
abbrev lKo (i : LIn dom) (live : Signal dom (HList lS)) (t : Nat) := wpOuts (lV i live).wpk t

theorem l_step (i : LIn dom) (live : Signal dom (HList lS)) (t : Nat) :
    (lN i live).val (t + 1) = lpp lStep (live.val t) (lInAt i t) ((lV i live).sigByte.val t) (lEo i live t)
      (lGo i live t) (lKo i live t) := by
  kernel_rfl'

/-- A transcribed let / port / argument as a signal of the state signal `live` (signature memory output not read: 0). -/
abbrev lps {α : Type} (f : HList lS → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 64 → BitVec 32 → BitVec 5 → BitVec 33 → BitVec 11 → BitVec 8 → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → Bool → Bool → BitVec 8 → Bool → BitVec 8 → Bool → Bool → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Bool → BitVec 8 → Bool → BitVec 64 → BitVec 64 → BitVec 32 → α) (i : LIn dom) (live : Signal dom (HList lS)) : Signal dom α :=
  ⟨fun t => lpp f (live.val t) (lInAt i t) 0#8 (lEo i live t) (lGo i live t) (lKo i live t)⟩

def lEncIn (i : LIn dom) (live : Signal dom (HList lS)) : WEIn dom :=
  ⟨lps lSub_enc_0 i live, lps lSub_enc_1 i live, lps lSub_enc_2 i live, lps lSub_enc_3 i live, lps lSub_enc_4 i live, lps lSub_enc_5 i live, lps lSub_enc_6 i live, lps lSub_enc_7 i live, lps lSub_enc_8 i live, lps lSub_enc_9 i live, lps lSub_enc_10 i live⟩

def lSgnIn (i : LIn dom) (live : Signal dom (HList lS)) : WSIn dom :=
  ⟨lps lSub_sgn_0 i live, lps lSub_sgn_1 i live, lps lSub_sgn_2 i live, lps lSub_sgn_3 i live, lps lSub_sgn_4 i live, lps lSub_sgn_5 i live, lps lSub_sgn_6 i live, lps lSub_sgn_7 i live, lps lSub_sgn_8 i live, lps lSub_sgn_9 i live, lps lSub_sgn_10 i live, lps lSub_sgn_11 i live⟩

def lPkIn (i : LIn dom) (live : Signal dom (HList lS)) : WPIn dom :=
  ⟨lps lSub_wpk_0 i live, lps lSub_wpk_1 i live, lps lSub_wpk_2 i live, lps lSub_wpk_3 i live, lps lSub_wpk_4 i live, lps lSub_wpk_5 i live, lps lSub_wpk_6 i live, lps lSub_wpk_7 i live, lps lSub_wpk_8 i live, lps lSub_wpk_9 i live⟩

/-- The three sub-unit instances of the layer ARE the generated sub-units on these input signals (kernel `rfl`). -/
theorem l_subs (i : LIn dom) (live : Signal dom (HList lS)) :
    (lV i live).enc = weU (lEncIn i live) ∧ (lV i live).sgn = wsU (lSgnIn i live) ∧
    (lV i live).wpk = wpU (lPkIn i live) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl'

theorem l_mem (i : LIn dom) (live : Signal dom (HList lS)) :
    (lV i live).sigByte = Signal.memory (lps lPort_sigByte_wa i live) (lps lPort_sigByte_wd i live)
      (lps lPort_sigByte_we i live) (lps lPort_sigByte_ra i live) := by
  kernel_rfl'

theorem l_sp (i : LIn dom) (live : Signal dom (HList lS)) :
    (lV i live).sp = spClient ⟨fun t => (live.val t).2.1⟩ (Signal.pure 1#8) (Signal.pure 20#16) (lps lLet_inValidS i live)
      (lps lLet_theByte i live) (lps lLet_inLastS i live) i.lInReady i.lOutValid i.lOutByte i.lDone := by
  kernel_rfl'

theorem l_port (i : LIn dom) (live : Signal dom (HList lS)) :
    (lV i live).out.lReq = (lV i live).sp.req ∧ (lV i live).out.lDs = (lV i live).sp.ds ∧
    (lV i live).out.lLen = (lV i live).sp.outLen ∧ (lV i live).out.lInValid = (lV i live).sp.inValid ∧
    (lV i live).out.lInByte = (lV i live).sp.inByte ∧ (lV i live).out.lInLast = (lV i live).sp.inLast ∧
    (lV i live).out.eReq = (lV i live).enc.spReq ∧ (lV i live).out.eDs = (lV i live).enc.spDs ∧
    (lV i live).out.eLen = (lV i live).enc.spLen ∧ (lV i live).out.eInValid = (lV i live).enc.spInValid ∧
    (lV i live).out.eInByte = (lV i live).enc.spInByte ∧ (lV i live).out.eInLast = (lV i live).enc.spInLast ∧
    (lV i live).out.sReq = (lV i live).sgn.spReq ∧ (lV i live).out.sDs = (lV i live).sgn.spDs ∧
    (lV i live).out.sLen = (lV i live).sgn.spLen ∧ (lV i live).out.sInValid = (lV i live).sgn.spInValid ∧
    (lV i live).out.sInByte = (lV i live).sgn.spInByte ∧ (lV i live).out.sInLast = (lV i live).sgn.spInLast ∧
    (lV i live).out.pReq = (lV i live).wpk.spReq ∧ (lV i live).out.pDs = (lV i live).wpk.spDs ∧
    (lV i live).out.pLen = (lV i live).wpk.spLen ∧ (lV i live).out.pInValid = (lV i live).wpk.spInValid ∧
    (lV i live).out.pInByte = (lV i live).wpk.spInByte ∧ (lV i live).out.pInLast = (lV i live).wpk.spInLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev lCLoop (i : LIn dom) (live : Signal dom (HList lS)) : Signal dom (HList CS) :=
  cLoop ⟨fun t => (live.val t).2.1⟩ (Signal.pure 1#8) (Signal.pure 20#16) (lps lLet_inValidS i live)
    (lps lLet_theByte i live) (lps lLet_inLastS i live) i.lInReady i.lOutValid i.lOutByte i.lDone

/-- The layer's whole state at cycle `t`, read from its signals. -/
def lState (i : LIn dom) (t : Nat) : LSt :=
  ⟨(lLoop i).val t, (lCLoop i (lLoop i)).val t,
   Signal.memState (fun _ => 0#8) (lps lPort_sigByte_wa i (lLoop i)) (lps lPort_sigByte_wd i (lLoop i))
     (lps lPort_sigByte_we i (lLoop i)) t,
   (lV i (lLoop i)).sigByte.val t,
   weState (lEncIn i (lLoop i)) t, wsState (lSgnIn i (lLoop i)) t, wpState (lPkIn i (lLoop i)) t⟩

/-- The sub-units' outputs at cycle `t` are functions of their states in `lState`. -/
theorem l_outs (i : LIn dom) (t : Nat) :
    lEo i (lLoop i) t = weOutsS (lState i t).E ∧ lGo i (lLoop i) t = wsOutsS (lState i t).G ∧
    lKo i (lLoop i) t = wpOutsS (lState i t).K := by
  obtain ⟨h1, h2, h3⟩ := l_subs i (lLoop i)
  refine ⟨?_, ?_, ?_⟩
  · show weOuts (lV i (lLoop i)).enc t = _
    rw [h1]; exact we_outs _ t
  · show wsOuts (lV i (lLoop i)).sgn t = _
    rw [h2]; exact ws_outs _ t
  · show wpOuts (lV i (lLoop i)).wpk t = _
    rw [h3]; exact wp_outs _ t

/-- THE MODEL: at every cycle the generated layer's whole state (its registers, adapter, signature memory and latch,
    and the three sub-units' whole states) is the run of `lPhi` on its inputs. -/
theorem l_run_eq (i : LIn dom) : ∀ t, run lPhi lS0 (lInAt i) t = lState i t := by
  intro t
  induction t with
  | zero =>
    show lS0 = lState i 0
    unfold lState
    have hE := we_run_eq (lEncIn i (lLoop i)) 0
    have hG := ws_run_eq (lSgnIn i (lLoop i)) 0
    have hK := wp_run_eq (lPkIn i (lLoop i)) 0
    rw [l_fix i 0, l_init, l_mem, c_fix0, ← hE, ← hG, ← hK]
    rfl
  | succ t ih =>
    show lPhi (run lPhi lS0 (lInAt i) t) (lInAt i t) = lState i (t + 1)
    rw [ih]
    obtain ⟨o1, o2, o3⟩ := l_outs i t
    have hL : (lLoop i).val (t + 1) = lpp lStep ((lLoop i).val t) (lInAt i t) ((lV i (lLoop i)).sigByte.val t)
        (weOutsS (lState i t).E) (wsOutsS (lState i t).G) (wpOutsS (lState i t).K) := by
      rw [l_fix i (t + 1), l_step, o1, o2, o3]
    have hC := c_fixS ⟨fun t => ((lLoop i).val t).2.1⟩ (Signal.pure 1#8) (Signal.pure 20#16)
      (lps lLet_inValidS i (lLoop i)) (lps lLet_theByte i (lLoop i)) (lps lLet_inLastS i (lLoop i))
      i.lInReady i.lOutValid i.lOutByte i.lDone t
    have hD : (lV i (lLoop i)).sigByte.val (t + 1) = Signal.memState (fun _ => 0#8) (lps lPort_sigByte_wa i (lLoop i))
        (lps lPort_sigByte_wd i (lLoop i)) (lps lPort_sigByte_we i (lLoop i)) t ((lps lPort_sigByte_ra i (lLoop i)).val t) := by
      rw [l_mem]; rfl
    have hE : weState (lEncIn i (lLoop i)) (t + 1) = wePhi (weState (lEncIn i (lLoop i)) t) (weInAt (lEncIn i (lLoop i)) t) := by
      rw [← we_run_eq, ← we_run_eq]; rfl
    have hG : wsState (lSgnIn i (lLoop i)) (t + 1) = wsPhi (wsState (lSgnIn i (lLoop i)) t) (wsInAt (lSgnIn i (lLoop i)) t) := by
      rw [← ws_run_eq, ← ws_run_eq]; rfl
    have hK : wpState (lPkIn i (lLoop i)) (t + 1) = wpPhi (wpState (lPkIn i (lLoop i)) t) (wpInAt (lPkIn i (lLoop i)) t) := by
      rw [← wp_run_eq, ← wp_run_eq]; rfl
    have xE : weInAt (lEncIn i (lLoop i)) t = lEncX (lState i t) (lInAt i t) := by
      have e : weInAt (lEncIn i (lLoop i)) t = lEncX' ((lLoop i).val t) (lInAt i t) (lEo i (lLoop i) t) (lGo i (lLoop i) t) (lKo i (lLoop i) t) := rfl
      rw [e, o1, o2, o3]; rfl
    have xG : wsInAt (lSgnIn i (lLoop i)) t = lSgnX (lState i t) (lInAt i t) := by
      have e : wsInAt (lSgnIn i (lLoop i)) t = lSgnX' ((lLoop i).val t) (lInAt i t) (lEo i (lLoop i) t) (lGo i (lLoop i) t) (lKo i (lLoop i) t) := rfl
      rw [e, o1, o2, o3]; rfl
    have xK : wpInAt (lPkIn i (lLoop i)) t = lPkX (lState i t) (lInAt i t) := by
      have e : wpInAt (lPkIn i (lLoop i)) t = lPkX' ((lLoop i).val t) (lInAt i t) (lEo i (lLoop i) t) (lGo i (lLoop i) t) (lKo i (lLoop i) t) := rfl
      rw [e, o1, o2, o3]; rfl
    unfold lPhi
    conv => rhs; unfold lState
    rw [hL, hC, hD, hE, hG, hK, xE, xG, xK]
    rfl

end

end Sparkle.IP.PQC.Proof.LayerLink

#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_out
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_body_causal
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_init
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_step
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_subs
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_mem
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_sp
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_port
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_outs
#print axioms Sparkle.IP.PQC.Proof.LayerLink.l_run_eq
