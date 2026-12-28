/-
  IP.PQC.Proof.DigestModel — the digest unit `digestHWPortMem` as a pure state machine `dPhi` over the generated
  register function `dStep` (IP/PQC/Proof/DigestStep.lean), and the hold lemma: a waiting cycle in which the port
  shows no event leaves the whole state unchanged (notes/pqc/shared-sponge.md, section 15). That `dPhi` IS the
  generated circuit is proved in IP/PQC/Proof/DigestStutter.lean (`d_run_eq`).
-/
import IP.PQC.Proof.DigestStep
import IP.PQC.Proof.SpArbiterBridge
import IP.PQC.Proof.Stutter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run stutter)

/-- The value-level inputs at one cycle. -/
structure DInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  bIn : BitVec 5
  attemptCap : BitVec 33
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The digest's whole state: its registers, the adapter's registers, the memory contents, the memory read latch. -/
structure DSt where
  L : HList dS
  C : HList CS
  M : BitVec 7 → BitVec 8
  D : BitVec 8

/-- One cycle of the digest (the generated register functions, the adapter's `clNext`, one memory write port, the
    registered read). -/
def dPhi (s : DSt) (x : DInV) : DSt :=
  { L := dStep s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn s.D
    C := clNext s.C s.L.2.1 1#8 (vmux s.L.2.2.2.1 27#16 20#16) x.dn
    M := fun a =>
      if dPort_dMem_we s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8 &&
          a == dPort_dMem_wa s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8
      then dPort_dMem_wd s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8
      else s.M a
    D := s.M (dPort_dMem_ra s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8) }

def dL0 : HList dS := (0#3, false, false, false, 0#7, 0#3, false, 0#160, 0#216, 0#5, 0#33, 0#33, false, false, false,
  0#7, 0#5, 0#5, 0#5, 0#6, ())

def dS0 : DSt := ⟨dL0, clInits, fun _ => 0#8, 0#8⟩

/-! ## Part 3. Waiting with no port event holds the whole state -/

/-- The memory read address while the digest waits (the read port with no load and no accept). -/
def aRegs (L : HList dS) : BitVec 7 := dPort_dMem_ra L false false 0#8 0#5 0#33 false false 0#8 false 0#8

/-- The digest waits on the sponge: state OW (2) or RW (4), no launch pulse (`launchR`), no `doneR` pulse. -/
def dWaitR (L : HList dS) : Prop :=
  (L.1 = 2#3 ∨ L.1 = 4#3) ∧ L.2.1 = false ∧ L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = false

/-- The port shows the digest no event: no accepted byte (`inValid && inReady`), no `outValid`, no `done`.
    (`inValid` of the digest is `opRunR && !endR`.) -/
def dNoEv (L : HList dS) (x : DInV) : Prop :=
  (L.2.2.1 && !L.2.2.2.2.2.2.1 && x.rdy) = false ∧ x.ov = false ∧ x.dn = false

/-- The hold condition: waiting, the read latch holds the word at the waiting address, and no port event. -/
def dW (s : DSt) (x : DInV) : Prop := dWaitR s.L ∧ s.D = s.M (aRegs s.L) ∧ dNoEv s.L x

set_option maxHeartbeats 64000000 in
/-- THE HOLD LEMMA: a waiting cycle in which the port shows no event leaves the digest's whole state unchanged
    (registers, adapter registers, memory, read latch), whatever its other inputs (`start`, `loadEn`, `loadData`,
    `bIn`, `attemptCap`, `outByte`) are. -/
theorem d_hold (s : DSt) (x : DInV) (h : dW s x) : dPhi s x = s := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨⟨hst, hla, hdn⟩, hD, hacc, hov, hdn'⟩ := h
  simp only at hst hla hdn hD hacc hov hdn'
  subst hla hdn hov hdn' hD
  simp only [dPhi, DSt.mk.injEq]
  rcases hst with rfl | rfl <;> cases op <;> cases en <;> cases xr <;> simp at hacc <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp [dStep, vmux]; done)
    | (simp [clNext]; done)
    | (funext a; simp [dPort_dMem_we]; done)
    | (simp [aRegs, dPort_dMem_ra, vmux]; done)

set_option maxHeartbeats 64000000 in
/-- Into a waiting state: the cycle before writes no memory word, and its read address is the waiting address
    (the read port reads with the NEXT register values). -/
theorem d_pred (L : HList dS) (x : DInV) (D : BitVec 8)
    (h : dWaitR (dStep L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn D)) :
    dPort_dMem_we L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8 = false ∧
    dPort_dMem_ra L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn 0#8
      = aRegs (dStep L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn D) := by
  rcases L with ⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, -, -⟩ := h
  constructor
  · by_cases h0 : st = 0#3
    · subst h0
      exfalso
      revert hst
      simp only [dStep, vmux]
      cases xs <;> simp
    · simp [dPort_dMem_we, h0]
  · rcases hst with h2 | h4
    · simp only [aRegs, dPort_dMem_ra, h2]
      simp [dStep, vmux]
    · simp only [aRegs, dPort_dMem_ra, h4]
      simp [dStep, vmux]

/-- In every run from reset, whenever the digest waits, its read latch holds the word at the waiting address. -/
theorem d_latch (x : Nat → DInV) :
    ∀ t, dWaitR (run dPhi dS0 x t).L → (run dPhi dS0 x t).D = (run dPhi dS0 x t).M (aRegs (run dPhi dS0 x t).L) := by
  intro t
  cases t with
  | zero =>
    intro h
    exact absurd h.1 (by simp [run, dS0, dL0])
  | succ t =>
    intro h
    have hp := d_pred (run dPhi dS0 x t).L (x t) (run dPhi dS0 x t).D h
    show (dPhi (run dPhi dS0 x t) (x t)).D = (dPhi (run dPhi dS0 x t) (x t)).M (aRegs (dPhi (run dPhi dS0 x t) (x t)).L)
    simp only [dPhi, hp.1, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [hp.2]

/-- THE STUTTER THEOREM for the digest model: if the inputs `x2` are the inputs `x1` with cycles inserted (`τ`), and
    at every inserted cycle the first run is waiting (state OW/RW, no launch/done pulse) and the port shows no event in
    the second run, then the second run's state at `τ t` is the first run's state at `t`, and at the inserted cycles
    after `τ t` it is the first run's state at `t + 1`. The other inputs (`start`, `loadEn`, `loadData`, `bIn`,
    `attemptCap`, `outByte`) at the inserted cycles are arbitrary. -/
theorem d_stutter_model (x1 x2 : Nat → DInV) (τ : Nat → Nat) (hτ0 : τ 0 = 0) (hτ : ∀ t, τ t < τ (t + 1))
    (hin : ∀ t, x2 (τ t) = x1 t)
    (hwait : ∀ t u, τ t < u → u < τ (t + 1) →
      dWaitR (run dPhi dS0 x1 (t + 1)).L ∧ dNoEv (run dPhi dS0 x1 (t + 1)).L (x2 u)) :
    (∀ t, run dPhi dS0 x2 (τ t) = run dPhi dS0 x1 t) ∧
    (∀ t u, τ t < u → u ≤ τ (t + 1) → run dPhi dS0 x2 u = run dPhi dS0 x1 (t + 1)) :=
  stutter dPhi dW d_hold dS0 x1 x2 τ hτ0 hτ hin (fun t u h1 h2 =>
    ⟨(hwait t u h1 h2).1, d_latch x1 (t + 1) (hwait t u h1 h2).1, (hwait t u h1 h2).2⟩)

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_hold
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_pred
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_latch
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_stutter_model
