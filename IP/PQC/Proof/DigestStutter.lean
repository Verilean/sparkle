/-
  IP.PQC.Proof.DigestStutter — the digest unit's transaction trace does not change when wait cycles are inserted
  (notes/pqc/shared-sponge.md, section 15).

  Part 1: the digest unit `digestHWPortMem` (generated, IP/PQC/DigestHWPortMem.lean) as a state machine: its state
  at cycle t is (its register state, the `spClient` register state, the memory contents, the memory read latch),
  and the state at t + 1 is `dPhi` of the state and the inputs at t (`d_run_eq`). Every link to the elaborated
  circuit is a kernel `rfl` or a causality lemma built by the walker (IP/PQC/Proof/CausalWalk.lean).
-/
import IP.PQC.Proof.DigestModel
import IP.PQC.Proof.CausalUnits
import IP.PQC.Proof.Stutter
import IP.PQC.Proof.SpArbiterBridge

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestStutter

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.Causal Sparkle.IP.PQC.Proof.Stutter
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf clInits clNext clshape CS)

open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.DigestHWPortMem (DigestOut digestHWPortMem)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

noncomputable section

/-- The internal signals the proof reads: the client adapter `sp`, the memory `dMem`, and the unit's output. -/
structure DInt (dom : DomainConfig) where
  sp : SpCli dom
  dMem : Signal dom (BitVec 8)
  out : DigestOut dom

#cdo_body' Sparkle.IP.PQC.DigestHWPortMem.digestHWPortMem dBody dInits
#cdo_body' Sparkle.IP.PQC.SpPort.spClient cBody cInits
#cdo_widen_into Sparkle.IP.PQC.DigestHWPortMem.digestHWPortMem dBodyW DInt sp dMem

variable {dom : DomainConfig}

/-- The digest's inputs, in port order. -/
structure DIn (dom : DomainConfig) where
  start : Signal dom Bool
  loadEn : Signal dom Bool
  loadData : Signal dom (BitVec 8)
  bIn : Signal dom (BitVec 5)
  attemptCap : Signal dom (BitVec 33)
  rdy : Signal dom Bool
  ov : Signal dom Bool
  ob : Signal dom (BitVec 8)
  dn : Signal dom Bool

abbrev dB (i : DIn dom) := dBody i.start i.loadEn i.loadData i.bIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev dBW (i : DIn dom) := dBodyW i.start i.loadEn i.loadData i.bIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev dI (i : DIn dom) := dInits i.start i.loadEn i.loadData i.bIn i.attemptCap i.rdy i.ov i.ob i.dn
abbrev dN (i : DIn dom) := nextOf (dI i) (dB i)
abbrev dLoop (i : DIn dom) := Signal.loop (dN i)
abbrev dV (i : DIn dom) (live : Signal dom (HList dS)) : DInt dom := viewOf (dI i) (dBW i) live
abbrev dU (i : DIn dom) := digestHWPortMem i.start i.loadEn i.loadData i.bIn i.attemptCap i.rdy i.ov i.ob i.dn

/-- The generated unit IS the `out` field of the widened view at its own state loop. -/
theorem d_out (i : DIn dom) : dU i = (dV i (dLoop i)).out := by kernel_rfl'

/-- The digest's next-state function is strictly causal (walker, kernel-checked). -/
theorem d_body_causal (i : DIn dom) :
    ∀ s1 s2 : Signal dom (HList dS),
      J dom (RL dom (fun _ => True) (HList dS) s1 s2) (HList dS) (dN i s1) (dN i s2) := by
  causal_body

theorem d_fix (i : DIn dom) (t : Nat) : (dLoop i).val t = (dN i (dLoop i)).val t :=
  SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList dS) _ (d_body_causal i)) t

/-- The register state at cycle 0. -/
theorem d_init (i : DIn dom) (live : Signal dom (HList dS)) :
    (dN i live).val 0 = (0#3, false, false, false, 0#7, 0#3, false, 0#160, 0#216, 0#5, 0#33, 0#33, false, false, false,
      0#7, 0#5, 0#5, 0#5, 0#6, ()) := by kernel_rfl'

/-- The register next-state function at cycle t + 1 IS `dStep` of the values at cycle t (kernel rfl). -/
theorem d_step (i : DIn dom) (live : Signal dom (HList dS)) (t : Nat) :
    (dN i live).val (t + 1) = dStep (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.bIn.val t)
      (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((dV i live).dMem.val t) := by
  kernel_rfl'

/-! ### The memory, the client adapter and the port outputs, read from the widened view (kernel rfl) -/

def inAt (i : DIn dom) (t : Nat) : DInV :=
  ⟨i.start.val t, i.loadEn.val t, i.loadData.val t, i.bIn.val t, i.attemptCap.val t, i.rdy.val t, i.ov.val t,
   i.ob.val t, i.dn.val t⟩

/-- The memory ports as signals of the register state (`dMem` is not read by them: 0 is passed). -/
def mWA (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom (BitVec 7) :=
  ⟨fun t => dPort_dMem_wa (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.bIn.val t)
    (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) 0#8⟩
def mWD (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom (BitVec 8) :=
  ⟨fun t => dPort_dMem_wd (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.bIn.val t)
    (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) 0#8⟩
def mWE (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom Bool :=
  ⟨fun t => dPort_dMem_we (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.bIn.val t)
    (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) 0#8⟩
def mRA (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom (BitVec 7) :=
  ⟨fun t => dPort_dMem_ra (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t) (i.bIn.val t)
    (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) 0#8⟩

/-- The memory of the view IS `Signal.memory` of these ports. -/
theorem d_mem (i : DIn dom) (live : Signal dom (HList dS)) :
    (dV i live).dMem = Signal.memory (mWA i live) (mWD i live) (mWE i live) (mRA i live) := by kernel_rfl'

/-- The adapter's arguments as signals of the register state. -/
def sigA (live : Signal dom (HList dS)) : Signal dom Bool := ⟨fun t => (live.val t).2.1⟩
def sigC (live : Signal dom (HList dS)) : Signal dom (BitVec 16) := ⟨fun t => vmux (live.val t).2.2.2.1 27#16 20#16⟩
def sigD (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom Bool :=
  ⟨fun t => dLet_inValidS (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t)
    (i.bIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((dV i live).dMem.val t)⟩
def sigE (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom (BitVec 8) :=
  ⟨fun t => dLet_theByte (live.val t) (i.start.val t) (i.loadEn.val t)
    (i.loadData.val t) (i.bIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t)
    ((dV i live).dMem.val t)⟩
def sigF (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom Bool :=
  ⟨fun t => dLet_inLastS (live.val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t)
    (i.bIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t) ((dV i live).dMem.val t)⟩

/-- The client adapter of the view, with the arguments it is called with. -/
theorem d_sp (i : DIn dom) (live : Signal dom (HList dS)) :
    (dV i live).sp = spClient (sigA live) (Signal.pure 1#8) (sigC live) (sigD i live) (sigE i live) (sigF i live)
      i.rdy i.ov i.ob i.dn := by kernel_rfl'

/-- The six port outputs of the unit are the adapter's. -/
theorem d_port (i : DIn dom) (live : Signal dom (HList dS)) :
    (dV i live).out.spReq = (dV i live).sp.req ∧ (dV i live).out.spDs = (dV i live).sp.ds ∧
    (dV i live).out.spLen = (dV i live).sp.outLen ∧ (dV i live).out.spInValid = (dV i live).sp.inValid ∧
    (dV i live).out.spInByte = (dV i live).sp.inByte ∧ (dV i live).out.spInLast = (dV i live).sp.inLast := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-! ### The client adapter as a loop -/

abbrev cB (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :=
  cBody a b c d e f g h k j
abbrev cI (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :=
  cInits a b c d e f g h k j

theorem c_run (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :
    spClient a b c d e f g h k j
      = viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) (Signal.loop (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j))) := by
  kernel_rfl'

theorem c_body_causal (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :
    ∀ s1 s2 : Signal dom (HList CS),
      J dom (RL dom (fun _ => True) (HList CS) s1 s2) (HList CS)
        (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) s1) (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) s2) := by
  causal_body

theorem c_step (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool)
    (live : Signal dom (HList CS)) (t : Nat) :
    (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).val 0 = clInits ∧
    (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).val (t + 1)
      = clNext (live.val t) (a.val t) (b.val t) (c.val t) (j.val t) := by
  constructor <;> kernel_rfl'

theorem c_view (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool)
    (live : Signal dom (HList CS)) (t : Nat) :
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).req.val t = (live.val t).1 ∧
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).ds.val t = (live.val t).2.1 ∧
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).outLen.val t = (live.val t).2.2.1 ∧
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).inValid = d ∧
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).inByte = e ∧
    (viewOf (cI a b c d e f g h k j) (cB a b c d e f g h k j) live).inLast = f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-! ## Part 2. The digest as a state machine `dPhi` -/

/-- The adapter's loop for given arguments. -/
abbrev cLoop (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :=
  Signal.loop (nextOf (cI a b c d e f g h k j) (cB a b c d e f g h k j))

theorem c_fix0 (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) :
    (cLoop a b c d e f g h k j).val 0 = clInits := by
  rw [SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList CS) _ (c_body_causal a b c d e f g h k j)) 0]
  exact (c_step a b c d e f g h k j _ 0).1

theorem c_fixS (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (k : Signal dom (BitVec 8)) (j : Signal dom Bool) (t : Nat) :
    (cLoop a b c d e f g h k j).val (t + 1) = clNext ((cLoop a b c d e f g h k j).val t) (a.val t) (b.val t) (c.val t) (j.val t) := by
  rw [SpArbiterBridge.loop_val_fix _ (strict_of_J dom (HList CS) _ (c_body_causal a b c d e f g h k j)) (t + 1)]
  exact (c_step a b c d e f g h k j _ t).2

/-- The adapter's loop inside the digest at state signal `live`. -/
abbrev cLoopOf (i : DIn dom) (live : Signal dom (HList dS)) : Signal dom (HList CS) :=
  cLoop (sigA live) (Signal.pure 1#8) (sigC live) (sigD i live) (sigE i live) (sigF i live) i.rdy i.ov i.ob i.dn

/-- The state of the generated digest at cycle `t`, read from its signals. -/
def dState (i : DIn dom) (t : Nat) : DSt :=
  ⟨(dLoop i).val t, (cLoopOf i (dLoop i)).val t,
   Signal.memState (fun _ => 0#8) (mWA i (dLoop i)) (mWD i (dLoop i)) (mWE i (dLoop i)) t,
   (dV i (dLoop i)).dMem.val t⟩

/-- THE MODEL: at every cycle the generated digest's state is the run of `dPhi` on its inputs. -/
theorem d_run_eq (i : DIn dom) : ∀ t, run dPhi dS0 (inAt i) t = dState i t := by
  intro t
  induction t with
  | zero =>
    show dS0 = dState i 0
    unfold dState
    rw [d_fix i 0, d_init, d_mem, c_fix0]
    rfl
  | succ t ih =>
    show dPhi (run dPhi dS0 (inAt i) t) (inAt i t) = dState i (t + 1)
    rw [ih]
    unfold dState dPhi
    have hL : (dLoop i).val (t + 1) = dStep ((dLoop i).val t) (i.start.val t) (i.loadEn.val t) (i.loadData.val t)
        (i.bIn.val t) (i.attemptCap.val t) (i.rdy.val t) (i.ov.val t) (i.ob.val t) (i.dn.val t)
        ((dV i (dLoop i)).dMem.val t) := by rw [d_fix i (t + 1), d_step]
    have hC : (cLoopOf i (dLoop i)).val (t + 1)
        = clNext ((cLoopOf i (dLoop i)).val t) ((dLoop i).val t).2.1 1#8 (vmux ((dLoop i).val t).2.2.2.1 27#16 20#16) (i.dn.val t) :=
      c_fixS _ _ _ _ _ _ _ _ _ _ t
    have hD : (dV i (dLoop i)).dMem.val (t + 1) = Signal.memState (fun _ => 0#8) (mWA i (dLoop i)) (mWD i (dLoop i))
        (mWE i (dLoop i)) t ((mRA i (dLoop i)).val t) := by rw [d_mem]; rfl
    rw [hL, hC, hD]
    rfl


/-! ## Part 4. The digest unit's transaction trace is unchanged by inserted wait cycles -/

/-- The digest's port outputs at cycle t, read from its state at t (definitional, kernel rfl). -/
theorem d_ports_state (i : DIn dom) (t : Nat) :
    (dU i).spReq.val t = (dState i t).C.1 ∧ (dU i).spDs.val t = (dState i t).C.2.1 ∧
    (dU i).spLen.val t = (dState i t).C.2.2.1 ∧
    (dU i).spInValid.val t = ((dState i t).L.2.2.1 && !(dState i t).L.2.2.2.2.2.2.1) ∧
    (dU i).spInByte.val t = dLet_theByte (dState i t).L (inAt i t).start (inAt i t).loadEn (inAt i t).loadData
      (inAt i t).bIn (inAt i t).attemptCap (inAt i t).rdy (inAt i t).ov (inAt i t).ob (inAt i t).dn (dState i t).D ∧
    (dU i).spInLast.val t = dLet_inLastS (dState i t).L (inAt i t).start (inAt i t).loadEn (inAt i t).loadData
      (inAt i t).bIn (inAt i t).attemptCap (inAt i t).rdy (inAt i t).ov (inAt i t).ob (inAt i t).dn (dState i t).D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- `theByte` and `inLastS` do not read the inputs of the cycle (definitional). -/
theorem d_byte_last_x (L : HList dS) (x y : DInV) (D : BitVec 8) :
    dLet_theByte L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn D
      = dLet_theByte L y.start y.loadEn y.loadData y.bIn y.attemptCap y.rdy y.ov y.ob y.dn D ∧
    dLet_inLastS L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn D
      = dLet_inLastS L y.start y.loadEn y.loadData y.bIn y.attemptCap y.rdy y.ov y.ob y.dn D :=
  ⟨rfl, rfl⟩

/-- THE DIGEST STUTTER THEOREM (the generated unit `digestHWPortMem`). Two runs of the digest from reset: `i1` (for
    example against a dedicated sponge) and `i2` (for example against its slice of the shared arbiter). Hypotheses:
    `i2` is `i1` with cycles inserted (`τ` strictly increasing, `τ 0 = 0`; all nine inputs of `i2` at `τ t` are those of
    `i1` at `t`); at every inserted cycle the digest of the first run is waiting on the sponge (`dWaitR`: state OW or
    RW, no launch / done pulse) and the port of the second run shows it no event (no accepted byte, no `outValid`, no
    `done`); its other inputs there are arbitrary. Conclusions: the digest's whole state (registers, adapter
    registers, memory, read latch) at `τ t` is the first run's at `t`; so are its six port outputs; and the list of
    accepted (byte, last) pairs, the list of received bytes and the list of requests (the `(ds, len)` latched at each
    launch) over `0 .. τ T - 1` of the second run are those over `0 .. T - 1` of the first run. In particular the digest
    cannot drop, add or reorder an input byte during a wait. -/
theorem digest_stutter (i1 i2 : DIn dom) (τ : Nat → Nat) (hτ0 : τ 0 = 0) (hτ : ∀ t, τ t < τ (t + 1))
    (hin : ∀ t, inAt i2 (τ t) = inAt i1 t)
    (hwait : ∀ t u, τ t < u → u < τ (t + 1) →
      dWaitR ((dLoop i1).val (t + 1)) ∧ ((dU i1).spInValid.val (t + 1) && i2.rdy.val u) = false ∧
      i2.ov.val u = false ∧ i2.dn.val u = false) :
    (∀ t, dState i2 (τ t) = dState i1 t) ∧
    (∀ t, (dU i2).spReq.val (τ t) = (dU i1).spReq.val t ∧ (dU i2).spDs.val (τ t) = (dU i1).spDs.val t ∧
      (dU i2).spLen.val (τ t) = (dU i1).spLen.val t ∧ (dU i2).spInValid.val (τ t) = (dU i1).spInValid.val t ∧
      (dU i2).spInByte.val (τ t) = (dU i1).spInByte.val t ∧ (dU i2).spInLast.val (τ t) = (dU i1).spInLast.val t) ∧
    (∀ T, Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => (dU i2).spInValid.val u && i2.rdy.val u)
            (fun u => ((dU i2).spInByte.val u, (dU i2).spInLast.val u)) 0 (τ T)
          = Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => (dU i1).spInValid.val u && i1.rdy.val u)
            (fun u => ((dU i1).spInByte.val u, (dU i1).spInLast.val u)) 0 T) ∧
    (∀ T, Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => i2.ov.val u) (fun u => i2.ob.val u) 0 (τ T)
          = Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => i1.ov.val u) (fun u => i1.ob.val u) 0 T) ∧
    (∀ T, Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => ((dLoop i2).val u).2.1) (fun u => (1#8, vmux ((dLoop i2).val u).2.2.2.1 27#16 20#16)) 0 (τ T)
          = Sparkle.IP.PQC.Proof.SpArbiter.acc (fun u => ((dLoop i1).val u).2.1) (fun u => (1#8, vmux ((dLoop i1).val u).2.2.2.1 27#16 20#16)) 0 T) := by
  -- the model: both runs are runs of `dPhi`
  have hr1 := d_run_eq i1
  have hr2 := d_run_eq i2
  have hw' : ∀ t u, τ t < u → u < τ (t + 1) →
      dWaitR (run dPhi dS0 (inAt i1) (t + 1)).L ∧ dNoEv (run dPhi dS0 (inAt i1) (t + 1)).L (inAt i2 u) := by
    intro t u h1 h2
    obtain ⟨hw, hacc, hov, hdn⟩ := hwait t u h1 h2
    rw [hr1]
    refine ⟨hw, ?_, hov, hdn⟩
    rw [(d_ports_state i1 (t + 1)).2.2.2.1] at hacc
    exact hacc
  obtain ⟨hM1, hM2⟩ := d_stutter_model (inAt i1) (inAt i2) τ hτ0 hτ hin hw'
  have hS : ∀ t, dState i2 (τ t) = dState i1 t := fun t => by rw [← hr1, ← hr2]; exact hM1 t
  have hG : ∀ t u, τ t < u → u < τ (t + 1) → dState i2 u = dState i1 (t + 1) := fun t u h1 h2 => by
    rw [← hr1, ← hr2]; exact hM2 t u h1 (Nat.le_of_lt h2)
  refine ⟨hS, fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, b1, c1, d1, e1, f1⟩ := d_ports_state i1 t
    obtain ⟨a2, b2, c2, d2, e2, f2⟩ := d_ports_state i2 (τ t)
    rw [a1, b1, c1, d1, e1, f1, a2, b2, c2, d2, e2, f2, hS t, hin t]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply Stutter.stutter_acc τ hτ0 hτ
    · intro t
      rw [(d_ports_state i1 t).2.2.2.1, (d_ports_state i2 (τ t)).2.2.2.1, hS t]
      show _ = (_ && (inAt i1 t).rdy)
      rw [← hin t]; rfl
    · intro t _
      rw [(d_ports_state i1 t).2.2.2.2.1, (d_ports_state i2 (τ t)).2.2.2.2.1, (d_ports_state i1 t).2.2.2.2.2,
        (d_ports_state i2 (τ t)).2.2.2.2.2, hS t, hin t]
    · intro t u h1 h2
      rw [(d_ports_state i2 u).2.2.2.1, hG t u h1 h2, ← (d_ports_state i1 (t + 1)).2.2.2.1]
      exact (hwait t u h1 h2).2.1
  · apply Stutter.stutter_acc τ hτ0 hτ
    · intro t; show (inAt i2 (τ t)).ov = (inAt i1 t).ov; rw [hin t]
    · intro t _; show (inAt i2 (τ t)).ob = (inAt i1 t).ob; rw [hin t]
    · intro t u h1 h2; exact (hwait t u h1 h2).2.2.1
  · apply Stutter.stutter_acc τ hτ0 hτ
    · intro t; show (dState i2 (τ t)).L.2.1 = (dState i1 t).L.2.1; rw [hS t]
    · intro t _; show (1#8, vmux (dState i2 (τ t)).L.2.2.2.1 27#16 20#16) = (1#8, vmux (dState i1 t).L.2.2.2.1 27#16 20#16)
      rw [hS t]
    · intro t u h1 h2
      show (dState i2 u).L.2.1 = false
      rw [hG t u h1 h2]
      exact (hwait t u h1 h2).1.2.1

end

end Sparkle.IP.PQC.Proof.DigestStutter

#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_out
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_body_causal
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_step
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_mem
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_sp
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_run_eq
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.d_ports_state
#print axioms Sparkle.IP.PQC.Proof.DigestStutter.digest_stutter
