/-
  IP.PQC.Proof.ForsLink — the generated FORS unit `forsSignHWPortMem` linked to its value-level transcription
  (IP/PQC/Proof/ForsStep.lean) by kernel `rfl`, and the strict causality of its register loop (walker), as for the
  digest (IP/PQC/Proof/DigestStutter.lean, part 1). Notes section 15.7.
-/
import IP.PQC.Proof.ForsStep
import IP.PQC.Proof.DigestStutter
import IP.PQC.Proof.ForsModel

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ForsLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS cB cI c_body_causal)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.ForsSignHWPortMem (ForsSignOut forsSignHWPortMem)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

noncomputable section

/-- The internal signals the proofs read: the adapter and the four memories. -/
structure FInt (dom : DomainConfig) where
  sp : SpCli dom
  secByte : Signal dom (BitVec 8)
  wkByte : Signal dom (BitVec 8)
  sigByte : Signal dom (BitVec 8)
  psMem : Signal dom (BitVec 8)
  out : ForsSignOut dom

#cdo_body' Sparkle.IP.PQC.ForsSignHWPortMem.forsSignHWPortMem fBody fInits
#cdo_widen_into Sparkle.IP.PQC.ForsSignHWPortMem.forsSignHWPortMem fBodyW FInt sp secByte wkByte sigByte psMem

variable {dom : DomainConfig}

/-- The FORS unit's inputs, in port order. -/
structure FIn (dom : DomainConfig) where
  start : Signal dom Bool
  loadEn : Signal dom Bool
  loadData : Signal dom (BitVec 8)
  loadIdxEn : Signal dom Bool
  loadIdx : Signal dom (BitVec 10)
  treeIn : Signal dom (BitVec 64)
  leafIn : Signal dom (BitVec 32)
  nTIn : Signal dom (BitVec 5)
  rdAddr : Signal dom (BitVec 12)
  rdy : Signal dom Bool
  ov : Signal dom Bool
  ob : Signal dom (BitVec 8)
  dn : Signal dom Bool

abbrev fB (i : FIn dom) := fBody i.start i.loadEn i.loadData i.loadIdxEn i.loadIdx i.treeIn i.leafIn i.nTIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev fBW (i : FIn dom) := fBodyW i.start i.loadEn i.loadData i.loadIdxEn i.loadIdx i.treeIn i.leafIn i.nTIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev fI (i : FIn dom) := fInits i.start i.loadEn i.loadData i.loadIdxEn i.loadIdx i.treeIn i.leafIn i.nTIn i.rdAddr i.rdy i.ov i.ob i.dn
abbrev fN (i : FIn dom) := nextOf (fI i) (fB i)
abbrev fLoop (i : FIn dom) := Signal.loop (fN i)
abbrev fV (i : FIn dom) (live : Signal dom (HList fS)) : FInt dom := viewOf (fI i) (fBW i) live
abbrev fU (i : FIn dom) :=
  forsSignHWPortMem i.start i.loadEn i.loadData i.loadIdxEn i.loadIdx i.treeIn i.leafIn i.nTIn i.rdAddr i.rdy i.ov i.ob i.dn

theorem f_out (i : FIn dom) : fU i = (fV i (fLoop i)).out := by kernel_rfl'

theorem f_body_causal (i : FIn dom) :
    ∀ s1 s2 : Signal dom (HList fS),
      J dom (RL dom (fun _ => True) (HList fS) s1 s2) (HList fS) (fN i s1) (fN i s2) := by
  causal_body

theorem f_fix (i : FIn dom) (t : Nat) : (fLoop i).val t = (fN i (fLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList fS) _ (f_body_causal i)) t

theorem f_init (i : FIn dom) (live : Signal dom (HList fS)) : (fN i live).val 0 = fL0 := by kernel_rfl'

theorem f_step (i : FIn dom) (live : Signal dom (HList fS)) (t : Nat) :
    (fN i live).val (t + 1) = fStep (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t)
      (i.loadIdxEn.val t) (i.loadIdx.val t) (i.treeIn.val t) (i.leafIn.val t) (i.nTIn.val t) (i.rdAddr.val t)
      (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((fV i live).secByte.val t) ((fV i live).wkByte.val t)
      ((fV i live).sigByte.val t) ((fV i live).psMem.val t) := by
  kernel_rfl'

/-- The inputs at one cycle. -/
def fInAt (i : FIn dom) (t : Nat) : FInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.loadIdxEn.val t, i.loadIdx.val t, i.treeIn.val t, i.leafIn.val t,
   i.nTIn.val t, i.rdAddr.val t, i.rdy.val t, i.ov.val t, i.ob.val t, i.dn.val t⟩

/-- A transcribed let/port at one cycle, as a function of the state, the inputs and the four memory outputs. -/
abbrev pp {α : Type} (f : HList fS → Bool → Bool → BitVec 8 → Bool → BitVec 10 → BitVec 64 → BitVec 32 → BitVec 5 →
    BitVec 12 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (L : HList fS) (x : FInV) (m1 m2 m3 m4 : BitVec 8) : α :=
  f L x.start x.loadEn x.loadData x.loadIdxEn x.loadIdx x.treeIn x.leafIn x.nTIn x.rdAddr x.rdy x.ov x.ob x.dn m1 m2 m3 m4

/-- The same as a signal of the state signal `live` (memory outputs not read: 0). -/
abbrev ps0 {α : Type} (f : HList fS → Bool → Bool → BitVec 8 → Bool → BitVec 10 → BitVec 64 → BitVec 32 → BitVec 5 →
    BitVec 12 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (i : FIn dom) (live : Signal dom (HList fS)) : Signal dom α :=
  ⟨fun t => pp f (live.val t) (fInAt i t) 0#8 0#8 0#8 0#8⟩

theorem f_mem (i : FIn dom) (live : Signal dom (HList fS)) :
    (fV i live).secByte = Signal.memory (ps0 fPort_secByte_wa i live) (ps0 fPort_secByte_wd i live)
      (ps0 fPort_secByte_we i live) (ps0 fPort_secByte_ra i live) ∧
    (fV i live).wkByte = Signal.memory (ps0 fPort_wkByte_wa i live) (ps0 fPort_wkByte_wd i live)
      (ps0 fPort_wkByte_we i live) (ps0 fPort_wkByte_ra i live) ∧
    (fV i live).sigByte = Signal.memory (ps0 fPort_sigByte_wa i live) (ps0 fPort_sigByte_wd i live)
      (ps0 fPort_sigByte_we i live) (ps0 fPort_sigByte_ra i live) ∧
    (fV i live).psMem = Signal.memory (ps0 fPort_psMem_wa i live) (ps0 fPort_psMem_wd i live)
      (ps0 fPort_psMem_we i live) (ps0 fPort_psMem_ra i live) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- A transcribed let at one cycle with the actual memory outputs of the view. -/
abbrev psM {α : Type} (f : HList fS → Bool → Bool → BitVec 8 → Bool → BitVec 10 → BitVec 64 → BitVec 32 → BitVec 5 →
    BitVec 12 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (i : FIn dom) (live : Signal dom (HList fS)) : Signal dom α :=
  ⟨fun t => pp f (live.val t) (fInAt i t) ((fV i live).secByte.val t) ((fV i live).wkByte.val t)
    ((fV i live).sigByte.val t) ((fV i live).psMem.val t)⟩

def fStartSig (i : FIn dom) (live : Signal dom (HList fS)) : Signal dom Bool :=
  ⟨fun t => (live.val t).2.1 && pp fLet_isHash (live.val t) (fInAt i t) 0#8 0#8 0#8 0#8⟩

theorem f_sp (i : FIn dom) (live : Signal dom (HList fS)) :
    (fV i live).sp = spClient (fStartSig i live) (ps0 fLet_spDs i live) (ps0 fLet_spOutLen i live)
      (ps0 fLet_inValidS i live) (psM fLet_theByte i live) (ps0 fLet_inLastS i live) i.rdy i.ov i.ob i.dn := by
  kernel_rfl'

theorem f_port (i : FIn dom) (live : Signal dom (HList fS)) :
    (fV i live).out.spReq = (fV i live).sp.req ∧ (fV i live).out.spDs = (fV i live).sp.ds ∧
    (fV i live).out.spLen = (fV i live).sp.outLen ∧ (fV i live).out.spInValid = (fV i live).sp.inValid ∧
    (fV i live).out.spInByte = (fV i live).sp.inByte ∧ (fV i live).out.spInLast = (fV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev fCLoop (i : FIn dom) (live : Signal dom (HList fS)) : Signal dom (HList CS) :=
  cLoop (fStartSig i live) (ps0 fLet_spDs i live) (ps0 fLet_spOutLen i live) (ps0 fLet_inValidS i live)
    (psM fLet_theByte i live) (ps0 fLet_inLastS i live) i.rdy i.ov i.ob i.dn

/-- The FORS unit's state at cycle `t`, read from its signals. -/
def fState (i : FIn dom) (t : Nat) : FSt :=
  ⟨(fLoop i).val t, (fCLoop i (fLoop i)).val t,
   Signal.memState (fun _ => 0#8) (ps0 fPort_secByte_wa i (fLoop i)) (ps0 fPort_secByte_wd i (fLoop i))
     (ps0 fPort_secByte_we i (fLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 fPort_wkByte_wa i (fLoop i)) (ps0 fPort_wkByte_wd i (fLoop i))
     (ps0 fPort_wkByte_we i (fLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 fPort_sigByte_wa i (fLoop i)) (ps0 fPort_sigByte_wd i (fLoop i))
     (ps0 fPort_sigByte_we i (fLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 fPort_psMem_wa i (fLoop i)) (ps0 fPort_psMem_wd i (fLoop i))
     (ps0 fPort_psMem_we i (fLoop i)) t,
   (fV i (fLoop i)).secByte.val t, (fV i (fLoop i)).wkByte.val t, (fV i (fLoop i)).sigByte.val t,
   (fV i (fLoop i)).psMem.val t⟩

/-- THE MODEL: at every cycle the generated FORS unit's state is the run of `fPhi` on its inputs. -/
theorem f_run_eq (i : FIn dom) : ∀ t, run fPhi fS0 (fInAt i) t = fState i t := by
  intro t
  induction t with
  | zero =>
    show fS0 = fState i 0
    unfold fState
    obtain ⟨m1, m2, m3, m4⟩ := f_mem i (fLoop i)
    rw [f_fix i 0, f_init, m1, m2, m3, m4, c_fix0]
    rfl
  | succ t ih =>
    show fPhi (run fPhi fS0 (fInAt i) t) (fInAt i t) = fState i (t + 1)
    rw [ih]
    unfold fState fPhi
    obtain ⟨m1, m2, m3, m4⟩ := f_mem i (fLoop i)
    have hL : (fLoop i).val (t + 1) = fStep ((fLoop i).val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t)
        (i.loadIdxEn.val t) (i.loadIdx.val t) (i.treeIn.val t) (i.leafIn.val t) (i.nTIn.val t) (i.rdAddr.val t)
        (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((fV i (fLoop i)).secByte.val t)
        ((fV i (fLoop i)).wkByte.val t) ((fV i (fLoop i)).sigByte.val t) ((fV i (fLoop i)).psMem.val t) := by
      rw [f_fix i (t + 1), f_step]
    have hC := c_fixS (fStartSig i (fLoop i)) (ps0 fLet_spDs i (fLoop i)) (ps0 fLet_spOutLen i (fLoop i))
      (ps0 fLet_inValidS i (fLoop i)) (psM fLet_theByte i (fLoop i)) (ps0 fLet_inLastS i (fLoop i)) i.rdy i.ov i.ob i.dn t
    have hD1 : (fV i (fLoop i)).secByte.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 fPort_secByte_wa i (fLoop i))
        (ps0 fPort_secByte_wd i (fLoop i)) (ps0 fPort_secByte_we i (fLoop i)) t ((ps0 fPort_secByte_ra i (fLoop i)).val t) := by
      rw [m1]; rfl
    have hD2 : (fV i (fLoop i)).wkByte.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 fPort_wkByte_wa i (fLoop i))
        (ps0 fPort_wkByte_wd i (fLoop i)) (ps0 fPort_wkByte_we i (fLoop i)) t ((ps0 fPort_wkByte_ra i (fLoop i)).val t) := by
      rw [m2]; rfl
    have hD3 : (fV i (fLoop i)).sigByte.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 fPort_sigByte_wa i (fLoop i))
        (ps0 fPort_sigByte_wd i (fLoop i)) (ps0 fPort_sigByte_we i (fLoop i)) t ((ps0 fPort_sigByte_ra i (fLoop i)).val t) := by
      rw [m3]; rfl
    have hD4 : (fV i (fLoop i)).psMem.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 fPort_psMem_wa i (fLoop i))
        (ps0 fPort_psMem_wd i (fLoop i)) (ps0 fPort_psMem_we i (fLoop i)) t ((ps0 fPort_psMem_ra i (fLoop i)).val t) := by
      rw [m4]; rfl
    rw [hL, hC, hD1, hD2, hD3, hD4]
    rfl

end

end Sparkle.IP.PQC.Proof.ForsLink

#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_out
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_body_causal
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_init
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_step
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_mem
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_sp
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_port
#print axioms Sparkle.IP.PQC.Proof.ForsLink.f_run_eq
