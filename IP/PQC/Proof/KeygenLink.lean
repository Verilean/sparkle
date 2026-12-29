/-
  IP.PQC.Proof.KeygenLink — the generated keygen unit `keygenHWKept3PortMem` linked to its value-level transcription
  (IP/PQC/Proof/KeygenStep.lean) by kernel `rfl`, and the strict causality of its register loop (walker), as for
  FORS (IP/PQC/Proof/ForsLink.lean). Notes section 15.9.
-/
import IP.PQC.Proof.KeygenStep
import IP.PQC.Proof.DigestStutter
import IP.PQC.Proof.KeygenModel

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.KeygenLink

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.Causal
open Sparkle.IP.PQC.Proof.DigestStutter (cLoop c_fix0 c_fixS cB cI c_body_causal)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext CS)
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.KeygenHWKept3PortMem (KeygenOut keygenHWKept3PortMem)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

noncomputable section

/-- The internal signals the proofs read: the adapter and the five memories. -/
structure KInt (dom : DomainConfig) where
  sp : SpCli dom
  memByte : Signal dom (BitVec 8)
  memK0 : Signal dom (BitVec 8)
  memK1 : Signal dom (BitVec 8)
  memK2 : Signal dom (BitVec 8)
  psMem : Signal dom (BitVec 8)
  out : KeygenOut dom

#cdo_body' Sparkle.IP.PQC.KeygenHWKept3PortMem.keygenHWKept3PortMem kBody kInits
#cdo_widen_into Sparkle.IP.PQC.KeygenHWKept3PortMem.keygenHWKept3PortMem kBodyW KInt sp memByte memK0 memK1 memK2 psMem

variable {dom : DomainConfig}

/-- The keygen unit's inputs, in port order. -/
structure KIn (dom : DomainConfig) where
  start : Signal dom Bool
  bIn : Signal dom (BitVec 4)
  loadEn : Signal dom Bool
  loadData : Signal dom (BitVec 8)
  rdLevel : Signal dom (BitVec 5)
  rdIdx : Signal dom (BitVec 10)
  rdByte : Signal dom (BitVec 5)
  rdy : Signal dom Bool
  ov : Signal dom Bool
  ob : Signal dom (BitVec 8)
  dn : Signal dom Bool

abbrev kB (i : KIn dom) := kBody i.start i.bIn i.loadEn i.loadData i.rdLevel i.rdIdx i.rdByte i.rdy i.ov i.ob i.dn
abbrev kBW (i : KIn dom) := kBodyW i.start i.bIn i.loadEn i.loadData i.rdLevel i.rdIdx i.rdByte i.rdy i.ov i.ob i.dn
abbrev kI (i : KIn dom) := kInits i.start i.bIn i.loadEn i.loadData i.rdLevel i.rdIdx i.rdByte i.rdy i.ov i.ob i.dn
abbrev kN (i : KIn dom) := nextOf (kI i) (kB i)
abbrev kLoop (i : KIn dom) := Signal.loop (kN i)
abbrev kV (i : KIn dom) (live : Signal dom (HList kS)) : KInt dom := viewOf (kI i) (kBW i) live
abbrev kU (i : KIn dom) :=
  keygenHWKept3PortMem i.start i.bIn i.loadEn i.loadData i.rdLevel i.rdIdx i.rdByte i.rdy i.ov i.ob i.dn

theorem k_out (i : KIn dom) : kU i = (kV i (kLoop i)).out := by kernel_rfl'

theorem k_body_causal (i : KIn dom) :
    ∀ s1 s2 : Signal dom (HList kS),
      J dom (RL dom (fun _ => True) (HList kS) s1 s2) (HList kS) (kN i s1) (kN i s2) := by
  causal_body

theorem k_fix (i : KIn dom) (t : Nat) : (kLoop i).val t = (kN i (kLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList kS) _ (k_body_causal i)) t

theorem k_init (i : KIn dom) (live : Signal dom (HList kS)) : (kN i live).val 0 = kL0 := by kernel_rfl'

theorem k_step (i : KIn dom) (live : Signal dom (HList kS)) (t : Nat) :
    (kN i live).val (t + 1) = kStep (live.val t) (i.start.val t) (i.bIn.val t) (i.loadEn.val t) (i.loadData.val t)
      (i.rdLevel.val t) (i.rdIdx.val t) (i.rdByte.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t)
      ((kV i live).memByte.val t) ((kV i live).memK0.val t) ((kV i live).memK1.val t) ((kV i live).memK2.val t)
      ((kV i live).psMem.val t) := by
  kernel_rfl'

/-- The inputs at one cycle. -/
def kInAt (i : KIn dom) (t : Nat) : KInV :=
  ⟨i.start.val t, i.bIn.val t, i.loadEn.val t, i.loadData.val t, i.rdLevel.val t, i.rdIdx.val t, i.rdByte.val t,
   i.rdy.val t, i.ov.val t, i.ob.val t, i.dn.val t⟩

/-- A transcribed let/port at one cycle, as a function of the state, the inputs and the five memory outputs. -/
abbrev pp {α : Type} (f : HList kS → Bool → BitVec 4 → Bool → BitVec 8 → BitVec 5 → BitVec 10 → BitVec 5 →
    Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (L : HList kS) (x : KInV) (m1 m2 m3 m4 m5 : BitVec 8) : α :=
  f L x.start x.bIn x.loadEn x.loadData x.rdLevel x.rdIdx x.rdByte x.rdy x.ov x.ob x.dn m1 m2 m3 m4 m5

/-- The same as a signal of the state signal `live` (memory outputs not read: 0). -/
abbrev ps0 {α : Type} (f : HList kS → Bool → BitVec 4 → Bool → BitVec 8 → BitVec 5 → BitVec 10 → BitVec 5 →
    Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (i : KIn dom) (live : Signal dom (HList kS)) : Signal dom α :=
  ⟨fun t => pp f (live.val t) (kInAt i t) 0#8 0#8 0#8 0#8 0#8⟩

theorem k_mem (i : KIn dom) (live : Signal dom (HList kS)) :
    (kV i live).memByte = Signal.memory (ps0 kPort_memByte_wa i live) (ps0 kPort_memByte_wd i live)
      (ps0 kPort_memByte_we i live) (ps0 kPort_memByte_ra i live) ∧
    (kV i live).memK0 = Signal.memory (ps0 kPort_memK0_wa i live) (ps0 kPort_memK0_wd i live)
      (ps0 kPort_memK0_we i live) (ps0 kPort_memK0_ra i live) ∧
    (kV i live).memK1 = Signal.memory (ps0 kPort_memK1_wa i live) (ps0 kPort_memK1_wd i live)
      (ps0 kPort_memK1_we i live) (ps0 kPort_memK1_ra i live) ∧
    (kV i live).memK2 = Signal.memory (ps0 kPort_memK2_wa i live) (ps0 kPort_memK2_wd i live)
      (ps0 kPort_memK2_we i live) (ps0 kPort_memK2_ra i live) ∧
    (kV i live).psMem = Signal.memory (ps0 kPort_psMem_wa i live) (ps0 kPort_psMem_wd i live)
      (ps0 kPort_psMem_we i live) (ps0 kPort_psMem_ra i live) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- A transcribed let at one cycle with the actual memory outputs of the view. -/
abbrev psM {α : Type} (f : HList kS → Bool → BitVec 4 → Bool → BitVec 8 → BitVec 5 → BitVec 10 → BitVec 5 →
    Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α)
    (i : KIn dom) (live : Signal dom (HList kS)) : Signal dom α :=
  ⟨fun t => pp f (live.val t) (kInAt i t) ((kV i live).memByte.val t) ((kV i live).memK0.val t)
    ((kV i live).memK1.val t) ((kV i live).memK2.val t) ((kV i live).psMem.val t)⟩

def kStartSig (i : KIn dom) (live : Signal dom (HList kS)) : Signal dom Bool :=
  ⟨fun t => (live.val t).2.1 && pp kLet_isHash (live.val t) (kInAt i t) 0#8 0#8 0#8 0#8 0#8⟩

theorem k_sp (i : KIn dom) (live : Signal dom (HList kS)) :
    (kV i live).sp = spClient (kStartSig i live) (ps0 kLet_spDs i live) (ps0 kLet_spOutLen i live)
      (ps0 kLet_inValidS i live) (psM kLet_theByte i live) (ps0 kLet_inLastS i live) i.rdy i.ov i.ob i.dn := by
  kernel_rfl'

theorem k_port (i : KIn dom) (live : Signal dom (HList kS)) :
    (kV i live).out.spReq = (kV i live).sp.req ∧ (kV i live).out.spDs = (kV i live).sp.ds ∧
    (kV i live).out.spLen = (kV i live).sp.outLen ∧ (kV i live).out.spInValid = (kV i live).sp.inValid ∧
    (kV i live).out.spInByte = (kV i live).sp.inByte ∧ (kV i live).out.spInLast = (kV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

abbrev kCLoop (i : KIn dom) (live : Signal dom (HList kS)) : Signal dom (HList CS) :=
  cLoop (kStartSig i live) (ps0 kLet_spDs i live) (ps0 kLet_spOutLen i live) (ps0 kLet_inValidS i live)
    (psM kLet_theByte i live) (ps0 kLet_inLastS i live) i.rdy i.ov i.ob i.dn

/-- The keygen unit's state at cycle `t`, read from its signals. -/
def kState (i : KIn dom) (t : Nat) : KSt :=
  ⟨(kLoop i).val t, (kCLoop i (kLoop i)).val t,
   Signal.memState (fun _ => 0#8) (ps0 kPort_memByte_wa i (kLoop i)) (ps0 kPort_memByte_wd i (kLoop i))
     (ps0 kPort_memByte_we i (kLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 kPort_memK0_wa i (kLoop i)) (ps0 kPort_memK0_wd i (kLoop i))
     (ps0 kPort_memK0_we i (kLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 kPort_memK1_wa i (kLoop i)) (ps0 kPort_memK1_wd i (kLoop i))
     (ps0 kPort_memK1_we i (kLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 kPort_memK2_wa i (kLoop i)) (ps0 kPort_memK2_wd i (kLoop i))
     (ps0 kPort_memK2_we i (kLoop i)) t,
   Signal.memState (fun _ => 0#8) (ps0 kPort_psMem_wa i (kLoop i)) (ps0 kPort_psMem_wd i (kLoop i))
     (ps0 kPort_psMem_we i (kLoop i)) t,
   (kV i (kLoop i)).memByte.val t, (kV i (kLoop i)).memK0.val t, (kV i (kLoop i)).memK1.val t,
   (kV i (kLoop i)).memK2.val t, (kV i (kLoop i)).psMem.val t⟩

/-- THE MODEL: at every cycle the generated keygen unit's state is the run of `kPhi` on its inputs. -/
theorem k_run_eq (i : KIn dom) : ∀ t, run kPhi kS0 (kInAt i) t = kState i t := by
  intro t
  induction t with
  | zero =>
    show kS0 = kState i 0
    unfold kState
    obtain ⟨m1, m2, m3, m4, m5⟩ := k_mem i (kLoop i)
    rw [k_fix i 0, k_init, m1, m2, m3, m4, m5, c_fix0]
    rfl
  | succ t ih =>
    show kPhi (run kPhi kS0 (kInAt i) t) (kInAt i t) = kState i (t + 1)
    rw [ih]
    unfold kState kPhi
    obtain ⟨m1, m2, m3, m4, m5⟩ := k_mem i (kLoop i)
    have hL : (kLoop i).val (t + 1) = kStep ((kLoop i).val t) (i.start.val t) (i.bIn.val t) (i.loadEn.val t)
        (i.loadData.val t) (i.rdLevel.val t) (i.rdIdx.val t) (i.rdByte.val t) (i.rdy.val t) (i.ov.val t)
        (i.ob.val t) (i.dn.val t) ((kV i (kLoop i)).memByte.val t) ((kV i (kLoop i)).memK0.val t)
        ((kV i (kLoop i)).memK1.val t) ((kV i (kLoop i)).memK2.val t) ((kV i (kLoop i)).psMem.val t) := by
      rw [k_fix i (t + 1), k_step]
    have hC := c_fixS (kStartSig i (kLoop i)) (ps0 kLet_spDs i (kLoop i)) (ps0 kLet_spOutLen i (kLoop i))
      (ps0 kLet_inValidS i (kLoop i)) (psM kLet_theByte i (kLoop i)) (ps0 kLet_inLastS i (kLoop i)) i.rdy i.ov i.ob i.dn t
    have hD1 : (kV i (kLoop i)).memByte.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 kPort_memByte_wa i (kLoop i))
        (ps0 kPort_memByte_wd i (kLoop i)) (ps0 kPort_memByte_we i (kLoop i)) t ((ps0 kPort_memByte_ra i (kLoop i)).val t) := by
      rw [m1]; rfl
    have hD2 : (kV i (kLoop i)).memK0.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 kPort_memK0_wa i (kLoop i))
        (ps0 kPort_memK0_wd i (kLoop i)) (ps0 kPort_memK0_we i (kLoop i)) t ((ps0 kPort_memK0_ra i (kLoop i)).val t) := by
      rw [m2]; rfl
    have hD3 : (kV i (kLoop i)).memK1.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 kPort_memK1_wa i (kLoop i))
        (ps0 kPort_memK1_wd i (kLoop i)) (ps0 kPort_memK1_we i (kLoop i)) t ((ps0 kPort_memK1_ra i (kLoop i)).val t) := by
      rw [m3]; rfl
    have hD4 : (kV i (kLoop i)).memK2.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 kPort_memK2_wa i (kLoop i))
        (ps0 kPort_memK2_wd i (kLoop i)) (ps0 kPort_memK2_we i (kLoop i)) t ((ps0 kPort_memK2_ra i (kLoop i)).val t) := by
      rw [m4]; rfl
    have hD5 : (kV i (kLoop i)).psMem.val (t + 1) = Signal.memState (fun _ => 0#8) (ps0 kPort_psMem_wa i (kLoop i))
        (ps0 kPort_psMem_wd i (kLoop i)) (ps0 kPort_psMem_we i (kLoop i)) t ((ps0 kPort_psMem_ra i (kLoop i)).val t) := by
      rw [m5]; rfl
    rw [hL, hC, hD1, hD2, hD3, hD4, hD5]
    rfl

end

end Sparkle.IP.PQC.Proof.KeygenLink

#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_out
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_body_causal
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_init
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_step
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_mem
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_sp
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_port
#print axioms Sparkle.IP.PQC.Proof.KeygenLink.k_run_eq
