/-
  IP.PQC.Proof.DigestPhases — the digest model `dPhi` outside request windows (notes/pqc/shared-sponge.md, section
  15.6): the reachable control invariant `InvD`, the steps that read nothing (`d_det`), the idle steps that read only
  the command (`d_idle_det`) and hold otherwise (`d_idle_hold`), and the fact that `dPhi` never reads the memory read
  latch nor the `doneR` pulse (`d_insens`), so two states equal up to those two are interchangeable.
-/
import IP.PQC.Proof.DigestEvents

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

abbrev dSt (s : DSt) : BitVec 3 := s.L.1
abbrev dLaunch (s : DSt) : Bool := s.L.2.1
abbrev dOpRun (s : DSt) : Bool := s.L.2.2.1
abbrev dDoneR (s : DSt) : Bool := s.L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The register state with the `doneR` pulse cleared. -/
def clrDone (L : HList dS) : HList dS :=
  (L.1, L.2.1, L.2.2.1, L.2.2.2.1, L.2.2.2.2.1, L.2.2.2.2.2.1, L.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.1,
   L.2.2.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.2.2.2.2.1,
   L.2.2.2.2.2.2.2.2.2.2.2.2.2.1, false, L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())

/-- Equal up to the memory read latch and the `doneR` pulse (neither is read by `dPhi`). -/
def Sim (s s' : DSt) : Prop := clrDone s.L = clrDone s'.L ∧ s.C = s'.C ∧ s.M = s'.M

theorem sim_refl (s : DSt) : Sim s s := ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 64000000 in
/-- `dPhi` reads neither the read latch nor `doneR`. -/
theorem d_insens (s s' : DSt) (x : DInV) (h : Sim s s') : dPhi s x = dPhi s' x := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, C, M, D⟩
  rcases s' with ⟨⟨st', la', op', ki', ix', ph', en', rr', dd', bb', cn', cp', fo', fa', dn', wp', pf', pp', pt', pm', ⟨⟩⟩, C', M', D'⟩
  obtain ⟨hL, hC, hM⟩ := h
  simp only [clrDone, Prod.mk.injEq] at hL hC hM
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, -⟩ := hL
  subst hC hM
  rfl

/-- The reachable control invariant: a launch pulse only in OW/RW with no request running; a running request only in
    OW/RW with no launch and no `doneR` pulse. -/
def InvD (s : DSt) : Prop :=
  (dLaunch s = true → (dSt s = 2#3 ∨ dSt s = 4#3) ∧ dOpRun s = false ∧ dEnd s = false) ∧
  (dOpRun s = true → dWaitR s.L)

theorem invD_init : InvD dS0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [dS0, dL0, dLaunch, dOpRun] at h

set_option maxHeartbeats 64000000 in
/-- `InvD` is kept by every cycle in which, while no request runs, the port gives no `done`. -/
theorem invD_step (s : DSt) (x : DInV) (hI : InvD s) (hq : dOpRun s = false → x.dn = false) : InvD (dPhi s x) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, C, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨h1, h2⟩ := hI
  simp only [dLaunch, dOpRun, dSt, dWaitR, dEnd] at h1 h2 hq
  cases la <;> cases op
  · -- idle-ish: no launch, no request
    simp only [true_implies, false_implies] at hq h1 h2
    subst hq
    have hs : ∀ v : BitVec 3, v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by decide
    rcases hs st with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases xs <;>
      simp [InvD, dPhi, dStep, vmux, dLaunch, dOpRun, dSt, dWaitR, dEnd]
  · obtain ⟨hst, hla, hdn⟩ := h2 rfl
    subst hdn
    rcases hst with rfl | rfl <;> cases xdn <;> simp [InvD, dPhi, dStep, vmux, dLaunch, dOpRun, dSt, dWaitR, dEnd]
  · obtain ⟨hst, -, hen⟩ := h1 rfl
    simp only [true_implies, false_implies] at hq
    subst hq hen
    rcases hst with rfl | rfl <;> simp [InvD, dPhi, dStep, vmux, dLaunch, dOpRun, dSt, dWaitR, dEnd]
  · exact absurd (h1 rfl).2.1 (by simp)

/-- The quiet input (no command, no port event). -/
def quietX : DInV := ⟨false, false, 0#8, 0#5, 0#33, false, false, 0#8, false⟩

/-- The command of an idle cycle (`start` with `bIn`/`attemptCap`, `loadEn` with `loadData`). -/
def cmdX (x : DInV) : DInV :=
  ⟨x.start, x.loadEn, (if x.loadEn then x.loadData else 0#8), (if x.start then x.bIn else 0#5),
   (if x.start then x.attemptCap else 0#33), false, false, 0#8, false⟩

macro "dcase2" : tactic => `(tactic| first
    | (simp [dStep, vmux]; done)
    | (simp [clNext]; done)
    | (funext a; simp [dPort_dMem_we, dPort_dMem_wa, dPort_dMem_wd]; done)
    | (simp [dPort_dMem_ra, vmux]; done))

set_option maxHeartbeats 64000000 in
/-- Busy without a running request (OL, RL, RD, FE, FAIL, and the launch cycles): the step reads none of its inputs
    (when the port is quiet). -/
theorem d_det (s : DSt) (x : DInV) (hst : dSt s ≠ 0#3) (hop : dOpRun s = false) (hov : x.ov = false)
    (hdn : x.dn = false) : dPhi s x = dPhi s quietX := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  simp only [dSt, dOpRun] at hst hop hov hdn
  subst hop hov hdn
  simp only [dPhi, quietX, DSt.mk.injEq]
  have hs : ∀ v : BitVec 3, v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by decide
  rcases hs st with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hst <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dcase2

set_option maxHeartbeats 64000000 in
/-- Idle (no request running): the step reads only the command. -/
theorem d_idle_det (s : DSt) (x : DInV) (hst : dSt s = 0#3) (hop : dOpRun s = false) (hov : x.ov = false)
    (hdn : x.dn = false) : dPhi s x = dPhi s (cmdX x) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  simp only [dSt, dOpRun] at hst hop hov hdn
  subst hst hop hov hdn
  simp only [dPhi, cmdX, DSt.mk.injEq]
  cases xs <;> cases xl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dcase2

set_option maxHeartbeats 64000000 in
/-- Idle without a command: the state holds up to the read latch and the `doneR` pulse. -/
theorem d_idle_hold (s : DSt) (x : DInV) (hst : dSt s = 0#3) (hop : dOpRun s = false) (hla : dLaunch s = false)
    (hs : x.start = false) (hl : x.loadEn = false) (hov : x.ov = false) (hdn : x.dn = false) : Sim (dPhi s x) s := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  simp only [dSt, dOpRun, dLaunch] at hst hop hov hdn hs hl hla
  subst hst hop hov hdn hs hl hla
  refine ⟨?_, ?_, ?_⟩
  · simp [clrDone, dPhi, dStep, vmux]
  · simp [dPhi, clNext]
  · funext a; simp [dPhi, dPort_dMem_we]

set_option maxHeartbeats 64000000 in
/-- From a launch cycle (no `done`): the next state starts a request window (waiting, running, `endR` clear). -/
theorem d_launch_step (s : DSt) (x : DInV) (hI : InvD s) (hla : dLaunch s = true) (hdn : x.dn = false) :
    dWaitR (dPhi s x).L ∧ dOpRun (dPhi s x) = true ∧ dEnd (dPhi s x) = false := by
  obtain ⟨hst, hop, hen⟩ := hI.1 hla
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, C, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  simp only [dSt, dOpRun, dLaunch, dEnd] at hst hop hla hdn hen
  subst hop hla hdn hen
  rcases hst with rfl | rfl <;> simp [dPhi, dStep, vmux, dWaitR, dOpRun, dEnd]

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_insens
#print axioms Sparkle.IP.PQC.Proof.DigestModel.invD_step
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_det
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_idle_det
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_idle_hold
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_launch_step
