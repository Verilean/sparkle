/-
  IP.PQC.Proof.DigestChain — the digest's whole run, request after request (notes/pqc/shared-sponge.md, section 15.6).

  Two runs of the digest from reset (inputs `x1`, `x2`), each with a port that satisfies the run contract `RunOK`
  (quiet while no request runs; every request window from the cycle after the launch to its first `done` is a
  `ClientOK` window, same `F`), and the same command sequence (`cmds`: the `start`/`loadEn` commands presented while the
  digest is idle, with their data; nothing else is read outside request windows). Then for every `n`: after the `n`-th
  `done` of each run, the two digests are in the same state, and up to there they made the same requests (`reqs`: the
  `ds`/`len` latched at each launch), had the same pairs accepted (`ins`) and received the same bytes (`outs`) (`d_chain`).
  The launch -> grant wait, the waits inside a request and the idle cycles between commands are absorbed: the windows of
  the two runs may have any lengths, and the commands may come at any cycles.
-/
import IP.PQC.Proof.DigestPhases
import IP.PQC.Proof.DigestRequest

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

abbrev R (x : Nat → DInV) (t : Nat) : DSt := run dPhi dS0 x t

abbrev dsOf (s : DSt) : BitVec 8 := s.C.2.1
abbrev lenOf (s : DSt) : BitVec 16 := s.C.2.2.1

set_option maxHeartbeats 64000000 in
theorem d_opRun_step (s : DSt) (x : DInV) : dOpRun (dPhi s x) = (dLaunch s || (!x.dn && dOpRun s)) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, C, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  cases la <;> cases op <;> cases xdn <;> simp [dPhi, dStep, vmux, dOpRun, dLaunch]

/-- The run contract of the digest's port (the common contract of both environments, per run). -/
structure RunOK (x : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : Prop where
  quiet : ∀ t, dOpRun (R x t) = false → (x t).ov = false ∧ (x t).dn = false
  win : ∀ L d, dLaunch (R x L) = true → L + 1 ≤ d → (x d).dn = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).dn = false) →
    ClientOK (dPort x) F (dsOf (R x (L + 1))) (lenOf (R x (L + 1))) (L + 1) d

/-- An idle cycle with a command. -/
def isCmd (x : Nat → DInV) (t : Nat) : Bool := (dSt (R x t) == 0#3) && ((x t).start || (x t).loadEn)
/-- The commands presented while idle, with their data, up to cycle `T`. -/
def cmds (x : Nat → DInV) (T : Nat) : List DInV := acc (isCmd x) (fun t => cmdX (x t)) 0 T
/-- The requests made up to cycle `T`: the `ds`/`len` latched at each launch. -/
def reqs (x : Nat → DInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => dLaunch (R x t)) (fun t => (dsOf (R x (t + 1)), lenOf (R x (t + 1)))) 0 T
/-- The number of `done`s before cycle `T`. -/
def ndone (x : Nat → DInV) (T : Nat) : Nat := (acc (fun t => (x t).dn) (fun _ => ()) 0 T).length

theorem run_inv (x : Nat → DInV) (hq : ∀ t, dOpRun (R x t) = false → (x t).dn = false) : ∀ t, InvD (R x t)
  | 0 => invD_init
  | t + 1 => invD_step _ _ (run_inv x hq t) (hq t)

theorem sim_symm {s s' : DSt} (h : Sim s s') : Sim s' s := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem sim_trans {s s' s'' : DSt} (h : Sim s s') (h' : Sim s' s'') : Sim s s'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem sim_ctl {s s' : DSt} (h : Sim s s') : dSt s = dSt s' ∧ dLaunch s = dLaunch s' ∧ dOpRun s = dOpRun s' :=
  ⟨congrArg (fun L => L.1) h.1, congrArg (fun L => L.2.1) h.1, congrArg (fun L => L.2.2.1) h.1⟩

theorem acc_step {α : Type} (p : Nat → Bool) (v : Nat → α) (t : Nat) :
    acc p v 0 (t + 1) = acc p v 0 t ++ (if p t then [v t] else []) := by
  rw [acc_succ, Nat.zero_add]

/-- The relation kept between the two runs at the boundaries (no request running). -/
structure Rel (x1 x2 : Nat → DInV) (t1 t2 : Nat) : Prop where
  sim : Sim (R x1 t1) (R x2 t2)
  idle : dOpRun (R x1 t1) = false
  cmds : cmds x1 t1 = cmds x2 t2
  ins : (dPort x1).ins 0 t1 = (dPort x2).ins 0 t2
  outs : (dPort x1).outs 0 t1 = (dPort x2).outs 0 t2
  reqs : reqs x1 t1 = reqs x2 t2
  nd : ndone x1 t1 = ndone x2 t2

theorem rel_init (x1 x2 : Nat → DInV) : Rel x1 x2 0 0 :=
  ⟨sim_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A cycle with no accepted pair, no output, no done, no launch and no command keeps the lists. -/
theorem lists_quiet (x : Nat → DInV) (t : Nat) (hv : dInV (R x t) = false) (hov : (x t).ov = false)
    (hdn : (x t).dn = false) (hla : dLaunch (R x t) = false) (hc : isCmd x t = false) :
    cmds x (t + 1) = cmds x t ∧ (dPort x).ins 0 (t + 1) = (dPort x).ins 0 t ∧
    (dPort x).outs 0 (t + 1) = (dPort x).outs 0 t ∧ reqs x (t + 1) = reqs x t ∧ ndone x (t + 1) = ndone x t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cmds; rw [acc_step, hc]; simp
  · unfold Port.ins; rw [acc_step]; simp [dPort, hv]
  · unfold Port.outs; rw [acc_step]; simp [dPort, hov]
  · unfold reqs; rw [acc_step]; simp [hla]
  · unfold ndone; rw [acc_step]; simp [hdn]

theorem lists_quiet4 (x : Nat → DInV) (t : Nat) (hv : dInV (R x t) = false) (hov : (x t).ov = false)
    (hdn : (x t).dn = false) (hla : dLaunch (R x t) = false) :
    (dPort x).ins 0 (t + 1) = (dPort x).ins 0 t ∧
    (dPort x).outs 0 (t + 1) = (dPort x).outs 0 t ∧ reqs x (t + 1) = reqs x t ∧ ndone x (t + 1) = ndone x t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Port.ins; rw [acc_step]; simp [dPort, hv]
  · unfold Port.outs; rw [acc_step]; simp [dPort, hov]
  · unfold reqs; rw [acc_step]; simp [hla]
  · unfold ndone; rw [acc_step]; simp [hdn]

theorem prefix_last {α : Type} (l : List α) (a b : α) (h : l ++ [a] <+: l ++ [b] ∨ l ++ [b] <+: l ++ [a]) : a = b := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hl := congrArg List.length hu
    simp at hl
    subst hl
    simpa using hu
  · have hl := congrArg List.length hu
    simp at hl
    subst hl
    simpa using hu.symm

/-- Inside a request window (from the cycle after the launch to the first `done`), a request is running. -/
theorem win_running (x : Nat → DInV) (L d : Nat) (hla : dLaunch (R x L) = true)
    (hfirst : ∀ u, L + 1 ≤ u → u < d → (x u).dn = false) :
    ∀ k, L + 1 + k ≤ d → dOpRun (R x (L + 1 + k)) = true := by
  intro k
  induction k with
  | zero =>
    intro _
    show dOpRun (dPhi (R x L) (x L)) = true
    rw [d_opRun_step, hla]; rfl
  | succ k ih =>
    intro hk
    rw [show L + 1 + (k + 1) = (L + 1 + k) + 1 by omega]
    show dOpRun (dPhi (R x (L + 1 + k)) (x (L + 1 + k))) = true
    rw [d_opRun_step, hfirst (L + 1 + k) (by omega) (by omega), ih (by omega)]
    simp

theorem wait_st0 (L : HList dS) (h : dWaitR L) : L.1 ≠ 0#3 := by
  rcases h.1 with h | h <;> rw [h] <;> decide

theorem acc_split3 {α : Type} (p : Nat → Bool) (v : Nat → α) (t d : Nat) (h : t ≤ d) :
    acc p v 0 (d + 1) = acc p v 0 t ++ (if p t then [v t] else []) ++ acc p v (t + 1) (d - t) := by
  rw [show d + 1 = (t + 1) + (d - t) by omega, acc_append, acc_step, Nat.zero_add]

/-- The lists over a request window (launch at `t`, first `done` at `d`). -/
theorem window_lists (x : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : RunOK x F) (t d : Nat) (hl : dLaunch (R x t) = true) (ht : t < d) (hd : (x d).dn = true)
    (hf : ∀ u, t ≤ u → u < d → (x u).dn = false) :
    cmds x (d + 1) = cmds x t ∧ reqs x (d + 1) = reqs x t ++ [(dsOf (R x (t + 1)), lenOf (R x (t + 1)))] ∧
    ndone x (d + 1) = ndone x t + 1 ∧
    (dPort x).ins 0 (d + 1) = (dPort x).ins 0 t ++ (dPort x).ins (t + 1) (d + 1 - (t + 1)) ∧
    (dPort x).outs 0 (d + 1) = (dPort x).outs 0 t ++ (dPort x).outs (t + 1) (d + 1 - (t + 1)) := by
  have inv := run_inv x (fun t h => (ok.quiet t h).2)
  have run := win_running x t d hl (fun u a b => hf u (by omega) b)
  have hwait : ∀ u, t + 1 ≤ u → u ≤ d → dWaitR (R x u).L := fun u a b =>
    (inv u).2 (by have := run (u - (t + 1)) (by omega); rwa [show t + 1 + (u - (t + 1)) = u by omega] at this)
  have hop_t : dOpRun (R x t) = false := ((inv t).1 hl).2.1
  have hst_t : dSt (R x t) ≠ 0#3 := by
    rcases ((inv t).1 hl).1 with h | h <;> rw [h] <;> decide
  have hov_t : (x t).ov = false := (ok.quiet t hop_t).1
  have hdn_t : (x t).dn = false := (ok.quiet t hop_t).2
  have hd' : d + 1 - (t + 1) = d - t := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cmds
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), acc_nil (isCmd x) (fun t => cmdX (x t)) (t + 1) (d - t) (fun k hk => by
      have : dSt (R x (t + 1 + k)) ≠ 0#3 := wait_st0 _ (hwait (t + 1 + k) (by omega) (by omega))
      simp [isCmd, this])]
    simp [isCmd, hst_t]
  · unfold reqs
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), acc_nil (fun t => dLaunch (R x t)) _ (t + 1) (d - t)
      (fun k hk => (hwait (t + 1 + k) (by omega) (by omega)).2.1)]
    simp [hl]
  · unfold ndone
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), show d - t = (d - t - 1) + 1 by omega, acc_succ,
      acc_nil (fun t => (x t).dn) _ (t + 1) (d - t - 1) (fun k hk => hf (t + 1 + k) (by omega) (by omega)),
      show t + 1 + (d - t - 1) = d by omega]
    simp [hdn_t, hd]
  · unfold Port.ins
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), hd']
    simp [dPort, dInV, hop_t]
  · unfold Port.outs
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), hd']
    simp [dPort, hov_t]

set_option maxHeartbeats 4000000 in
/-- ONE MORE REQUEST: from related boundaries, up to the next `done` of each run. -/
theorem next_req (x1 x2 : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F)
    (hext : ∀ T1 T2, cmds x1 T1 <+: cmds x2 T2 ∨ cmds x2 T2 <+: cmds x1 T1) :
    ∀ m t1 t2 d1 d2, (d1 - t1) + (d2 - t2) = m → Rel x1 x2 t1 t2 → t1 ≤ d1 → t2 ≤ d2 →
      (x1 d1).dn = true → (∀ u, t1 ≤ u → u < d1 → (x1 u).dn = false) →
      (x2 d2).dn = true → (∀ u, t2 ≤ u → u < d2 → (x2 u).dn = false) →
      Rel x1 x2 (d1 + 1) (d2 + 1) ∧ R x1 (d1 + 1) = R x2 (d2 + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 d1 d2 hm hR h1 h2 hd1 hf1 hd2 hf2
  have inv1 := run_inv x1 (fun t h => (ok1.quiet t h).2)
  have inv2 := run_inv x2 (fun t h => (ok2.quiet t h).2)
  obtain ⟨hst, hla, hop⟩ := sim_ctl hR.sim
  have hop1 := hR.idle
  have hop2 : dOpRun (R x2 t2) = false := hop ▸ hop1
  obtain ⟨hov1, hdn1⟩ := ok1.quiet t1 hop1
  obtain ⟨hov2, hdn2⟩ := ok2.quiet t2 hop2
  have hlt1 : t1 < d1 := by
    rcases Nat.lt_or_ge t1 d1 with h | h
    · exact h
    · have : t1 = d1 := by omega
      subst this; rw [hd1] at hdn1; exact absurd hdn1 (by simp)
  have hlt2 : t2 < d2 := by
    rcases Nat.lt_or_ge t2 d2 with h | h
    · exact h
    · have : t2 = d2 := by omega
      subst this; rw [hd2] at hdn2; exact absurd hdn2 (by simp)
  have hv1 : dInV (R x1 t1) = false := by simp [dInV, hop1]
  have hv2 : dInV (R x2 t2) = false := by simp [dInV, hop2]
  have hstep1 : R x1 (t1 + 1) = dPhi (R x1 t1) (x1 t1) := rfl
  have hstep2 : R x2 (t2 + 1) = dPhi (R x2 t2) (x2 t2) := rfl
  -- the request is not running after a quiet step from a boundary without a launch
  have hidle1 : dLaunch (R x1 t1) = false → dOpRun (R x1 (t1 + 1)) = false := fun h => by
    rw [hstep1, d_opRun_step, h, hop1]; simp
  have hidle2 : dLaunch (R x2 t2) = false → dOpRun (R x2 (t2 + 1)) = false := fun h => by
    rw [hstep2, d_opRun_step, h, hop2]; simp
  by_cases hL : dLaunch (R x1 t1) = true
  · -- a launch: the request window
    have hL2 : dLaunch (R x2 t2) = true := hla ▸ hL
    obtain ⟨hstw, -⟩ := (inv1 t1).1 hL
    have hst0 : dSt (R x1 t1) ≠ 0#3 := by
      show (R x1 t1).L.1 ≠ 0#3
      rcases hstw with h | h <;> rw [show (R x1 t1).L.1 = dSt (R x1 t1) from rfl, h] <;> decide
    have heq : R x1 (t1 + 1) = R x2 (t2 + 1) := by
      rw [hstep1, hstep2, d_det _ _ hst0 hop1 hov1 hdn1, d_insens _ _ quietX hR.sim,
        ← d_det _ _ (hst ▸ hst0) hop2 hov2 hdn2]
    obtain ⟨hw, -, hfresh⟩ := d_launch_step _ (x1 t1) (inv1 t1) hL hdn1
    have ok1w := ok1.win t1 d1 hL (by omega) hd1 (fun u a b => hf1 u (by omega) b)
    have ok2w := ok2.win t2 d2 hL2 (by omega) hd2 (fun u a b => hf2 u (by omega) b)
    rw [← heq] at ok2w
    obtain ⟨hins, houts, -, hpost⟩ := d_request2 x1 x2 (t1 + 1) d1 (t2 + 1) d2 F _ _ ok1w ok2w hw hfresh heq
    obtain ⟨c1, r1, n1, i1, o1⟩ := window_lists x1 F ok1 t1 d1 hL hlt1 hd1 hf1
    obtain ⟨c2, r2, n2, i2, o2⟩ := window_lists x2 F ok2 t2 d2 hL2 hlt2 hd2 hf2
    -- after the done no request is running
    have hopd : dOpRun (R x1 (d1 + 1)) = false := by
      have hrun : dOpRun (R x1 d1) = true := by
        cases h : dOpRun (R x1 d1)
        · rw [(ok1.quiet d1 h).2] at hd1; exact absurd hd1 (by simp)
        · rfl
      have hla_d : dLaunch (R x1 d1) = false := ((inv1 d1).2 hrun).2.1
      show dOpRun (dPhi (R x1 d1) (x1 d1)) = false
      rw [d_opRun_step, hla_d, hd1]; simp
    refine ⟨⟨by show Sim (run dPhi dS0 x1 (d1 + 1)) (run dPhi dS0 x2 (d2 + 1)); rw [hpost]; exact sim_refl _,
      hopd, ?_, ?_, ?_, ?_, ?_⟩, hpost⟩
    · rw [c1, c2]; exact hR.cmds
    · rw [i1, i2, hR.ins, hins]
    · rw [o1, o2, hR.outs, houts]
    · rw [r1, r2, hR.reqs, heq]
    · rw [n1, n2, hR.nd]
  · have hL' : dLaunch (R x1 t1) = false := by simpa using hL
    have hL2' : dLaunch (R x2 t2) = false := hla ▸ hL'
    by_cases hS : dSt (R x1 t1) = 0#3
    · -- idle
      have hS2 : dSt (R x2 t2) = 0#3 := hst ▸ hS
      by_cases hc1 : isCmd x1 t1 = true
      · by_cases hc2 : isCmd x2 t2 = true
        · -- both present a command: the same one
          have hcm : cmdX (x1 t1) = cmdX (x2 t2) := by
            have e1 : cmds x1 (t1 + 1) = cmds x1 t1 ++ [cmdX (x1 t1)] := by unfold cmds; rw [acc_step, hc1]; rfl
            have e2 : cmds x2 (t2 + 1) = cmds x2 t2 ++ [cmdX (x2 t2)] := by
              unfold cmds; rw [acc_step, hc2]; rfl
            have := hext (t1 + 1) (t2 + 1)
            rw [e1, e2, ← hR.cmds] at this
            exact prefix_last _ _ _ this
          have heq : R x1 (t1 + 1) = R x2 (t2 + 1) := by
            rw [hstep1, hstep2, d_idle_det _ _ hS hop1 hov1 hdn1, hcm, d_insens _ _ _ hR.sim,
              ← d_idle_det _ _ hS2 hop2 hov2 hdn2]
          obtain ⟨i, o, r, n⟩ := lists_quiet4 x1 t1 hv1 hov1 hdn1 hL'
          obtain ⟨i', o', r', n'⟩ := lists_quiet4 x2 t2 hv2 hov2 hdn2 hL2'
          have hR' : Rel x1 x2 (t1 + 1) (t2 + 1) := by
            refine ⟨by rw [heq]; exact sim_refl _, hidle1 hL', ?_, by rw [i, i']; exact hR.ins,
              by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
            have e1 : cmds x1 (t1 + 1) = cmds x1 t1 ++ [cmdX (x1 t1)] := by unfold cmds; rw [acc_step, hc1]; rfl
            have e2 : cmds x2 (t2 + 1) = cmds x2 t2 ++ [cmdX (x2 t2)] := by unfold cmds; rw [acc_step, hc2]; rfl
            rw [e1, e2, hcm, hR.cmds]
          exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 rfl hR' (by omega) (by omega) hd1
            (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b)
        · -- only the first run has a command now: the second holds
          have hc2' : isCmd x2 t2 = false := by simpa using hc2
          have hcmd2 : (x2 t2).start = false ∧ (x2 t2).loadEn = false := by
            simp [isCmd, hS2] at hc2'; exact hc2'
          have hhold := d_idle_hold _ (x2 t2) hS2 hop2 hL2' hcmd2.1 hcmd2.2 hov2 hdn2
          obtain ⟨c, i, o, r, n⟩ := lists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2'
          have hR' : Rel x1 x2 t1 (t2 + 1) :=
            ⟨sim_trans hR.sim (sim_symm (hstep2 ▸ hhold)), hop1, by rw [c]; exact hR.cmds, by rw [i]; exact hR.ins,
             by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
          exact ih _ (by omega) t1 (t2 + 1) d1 d2 rfl hR' h1 (by omega) hd1 hf1 hd2
            (fun u a b => hf2 u (by omega) b)
      · -- the first run holds
        have hc1' : isCmd x1 t1 = false := by simpa using hc1
        have hcmd1 : (x1 t1).start = false ∧ (x1 t1).loadEn = false := by
          simp [isCmd, hS] at hc1'; exact hc1'
        have hhold := d_idle_hold _ (x1 t1) hS hop1 hL' hcmd1.1 hcmd1.2 hov1 hdn1
        obtain ⟨c, i, o, r, n⟩ := lists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1'
        have hR' : Rel x1 x2 (t1 + 1) t2 :=
          ⟨sim_trans (hstep1 ▸ hhold) hR.sim, by rw [hstep1]; exact hidle1 hL', by rw [c]; exact hR.cmds,
           by rw [i]; exact hR.ins, by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
        exact ih _ (by omega) (t1 + 1) t2 d1 d2 rfl hR' (by omega) h2 hd1
          (fun u a b => hf1 u (by omega) b) hd2 hf2
    · -- busy without a running request: the step reads nothing
      have hS2 : dSt (R x2 t2) ≠ 0#3 := hst ▸ hS
      have heq : R x1 (t1 + 1) = R x2 (t2 + 1) := by
        rw [hstep1, hstep2, d_det _ _ hS hop1 hov1 hdn1, d_insens _ _ quietX hR.sim, ← d_det _ _ hS2 hop2 hov2 hdn2]
      have hc1 : isCmd x1 t1 = false := by simp [isCmd, hS]
      have hc2 : isCmd x2 t2 = false := by simp [isCmd, hS2]
      obtain ⟨c, i, o, r, n⟩ := lists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1
      obtain ⟨c', i', o', r', n'⟩ := lists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2
      have hR' : Rel x1 x2 (t1 + 1) (t2 + 1) :=
        ⟨by rw [heq]; exact sim_refl _, hidle1 hL', by rw [c, c']; exact hR.cmds, by rw [i, i']; exact hR.ins,
         by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
      exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 rfl hR' (by omega) (by omega) hd1
        (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b)

theorem ndone_zero (x : Nat → DInV) : ∀ d, ndone x d = 0 → ∀ u, u < d → (x u).dn = false := by
  intro d
  induction d with
  | zero => intro _ u h; omega
  | succ d ih =>
    intro h u hu
    unfold ndone at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    have h1 : ndone x d = 0 := by unfold ndone; omega
    by_cases hud : u < d
    · exact ih h1 u hud
    · have : u = d := by omega
      subst this
      cases hx : (x u).dn
      · rfl
      · rw [hx] at h; simp at h

theorem ndone_last (x : Nat → DInV) : ∀ d j, ndone x d = j + 1 →
    ∃ p, p < d ∧ (x p).dn = true ∧ ndone x p = j ∧ ∀ u, p < u → u < d → (x u).dn = false := by
  intro d
  induction d with
  | zero => intro j h; simp [ndone, acc] at h
  | succ d ih =>
    intro j h
    unfold ndone at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    by_cases hx : (x d).dn = true
    · rw [if_pos hx] at h
      refine ⟨d, by omega, hx, by unfold ndone; simp at h; omega, fun u a b => by omega⟩
    · rw [if_neg hx] at h
      simp only [List.length_nil, Nat.add_zero] at h
      obtain ⟨p, hp, hpd, hpn, hpf⟩ := ih j h
      refine ⟨p, by omega, hpd, hpn, fun u a b => ?_⟩
      by_cases hud : u < d
      · exact hpf u a hud
      · have : u = d := by omega
        subst this; simpa using hx

/-- THE DIGEST, REQUEST AFTER REQUEST (see the header): for every `n`, after the `n`-th `done` of each run the two
    digests are in the same state, and up to there they made the same requests, had the same pairs accepted and received
    the same bytes. -/
theorem d_chain (x1 x2 : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F)
    (hext : ∀ T1 T2, cmds x1 T1 <+: cmds x2 T2 ∨ cmds x2 T2 <+: cmds x1 T1) :
    ∀ d1 d2, (x1 d1).dn = true → (x2 d2).dn = true → ndone x1 d1 = ndone x2 d2 →
      R x1 (d1 + 1) = R x2 (d2 + 1) ∧ reqs x1 (d1 + 1) = reqs x2 (d2 + 1) ∧
      (dPort x1).ins 0 (d1 + 1) = (dPort x2).ins 0 (d2 + 1) ∧
      (dPort x1).outs 0 (d1 + 1) = (dPort x2).outs 0 (d2 + 1) := by
  have key : ∀ d1 d2, (x1 d1).dn = true → (x2 d2).dn = true → ndone x1 d1 = ndone x2 d2 →
      Rel x1 x2 (d1 + 1) (d2 + 1) ∧ R x1 (d1 + 1) = R x2 (d2 + 1) := by
    intro d1
    induction d1 using Nat.strongRecOn with
    | _ d1 ih =>
    intro d2 hd1 hd2 hn
    cases hk : ndone x1 d1 with
    | zero =>
      have z1 := ndone_zero x1 d1 hk
      have z2 := ndone_zero x2 d2 (hn ▸ hk)
      exact next_req x1 x2 F ok1 ok2 hext _ 0 0 d1 d2 rfl (rel_init x1 x2) (Nat.zero_le _) (Nat.zero_le _)
        hd1 (fun u _ b => z1 u b) hd2 (fun u _ b => z2 u b)
    | succ j =>
      obtain ⟨p1, hp1, hpd1, hpn1, hpf1⟩ := ndone_last x1 d1 j hk
      obtain ⟨p2, hp2, hpd2, hpn2, hpf2⟩ := ndone_last x2 d2 j (hn ▸ hk)
      have hR := (ih p1 hp1 p2 hpd1 hpd2 (by rw [hpn1, hpn2])).1
      exact next_req x1 x2 F ok1 ok2 hext _ (p1 + 1) (p2 + 1) d1 d2 rfl hR (by omega) (by omega)
        hd1 (fun u a b => hpf1 u (by omega) b) hd2 (fun u a b => hpf2 u (by omega) b)
  intro d1 d2 hd1 hd2 hn
  obtain ⟨hR, heq⟩ := key d1 d2 hd1 hd2 hn
  exact ⟨heq, hR.reqs, hR.ins, hR.outs⟩

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.next_req
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_chain
