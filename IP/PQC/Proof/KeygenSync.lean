/-
  IP.PQC.Proof.KeygenSync — the NUMBER OF KEYGEN PORT `done`s AT IDLE CYCLES is determined by the commands keygen
  accepted (notes/pqc/shared-sponge.md, section 15.13, item 1).

  Two keygen runs with the run contract `KRunOK` (same `F`) and prefix-compatible idle commands. At two cycles `s1`, `s2`
  where both keygens are IDLE and have accepted the SAME command list (`kcmds x1 s1 = kcmds x2 s2`), they have had the
  same number of port `done`s (`kndone_sync`; localized to bounds `s1 <= B1`, `s2 <= B2` in `kndone_sync_loc`).
  Proof: after the `j`-th port `done`s of both runs (`j` = the smaller count) the runs are related (`KRel`, the
  boundary relation of `k_chain`, re-derived here as `krel_after`); if one run had one more port `done` before its
  idle cycle, `kstall` derives a contradiction: from related boundaries, the run without a further `done` stays
  without a hash launch (a launch opens a request window that is not idle until its `done`, `win_wait`), so it steps
  in lockstep with the other run, which therefore launches no hash either and cannot receive a `done` (quiet), unless
  it accepts a command the first run never accepted (excluded by the equal command lists).
-/
import IP.PQC.Proof.KeygenLoc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSync

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestModel (acc_step prefix_last)
open Sparkle.IP.PQC.Proof.KeygenLoc (KCmdPre ktr ktr_ok ktr_R ktr_cmds ktr_ndone)
open Sparkle.IP.PQC.Proof.CmdTrunc (pre_all)

/-! ## Counting lemmas -/

theorem pre_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) : l1 <+: l2 := h ▸ List.prefix_refl _

theorem kcmds_succ (x : Nat → KInV) (t : Nat) :
    kcmds x (t + 1) = kcmds x t ++ (if kIsCmd x t then [cmdX (x t)] else []) := by
  unfold kcmds; rw [acc_step]

theorem kcmds_mono (x : Nat → KInV) (a : Nat) : ∀ n, kcmds x a <+: kcmds x (a + n)
  | 0 => List.prefix_refl _
  | n + 1 => by
    rw [show a + (n + 1) = (a + n) + 1 by omega, kcmds_succ]
    exact (kcmds_mono x a n).trans (List.prefix_append _ _)

theorem kcmds_le (x : Nat → KInV) (a b : Nat) (h : a ≤ b) : kcmds x a <+: kcmds x b := by
  have := kcmds_mono x a (b - a); rwa [show a + (b - a) = b by omega] at this

theorem kndone_succ (x : Nat → KInV) (t : Nat) :
    kndone x (t + 1) = kndone x t + (if (x t).dn then 1 else 0) := by
  unfold kndone; rw [acc_step]; cases (x t).dn <;> simp

theorem kndone_mono (x : Nat → KInV) (a : Nat) : ∀ n, kndone x a ≤ kndone x (a + n)
  | 0 => Nat.le_refl _
  | n + 1 => by
    rw [show a + (n + 1) = (a + n) + 1 by omega, kndone_succ]
    have := kndone_mono x a n; omega

theorem kndone_le (x : Nat → KInV) (a b : Nat) (h : a ≤ b) : kndone x a ≤ kndone x b := by
  have := kndone_mono x a (b - a); rwa [show a + (b - a) = b by omega] at this

/-- Equal counts at `a <= b`: no port `done` in between. -/
theorem nodn_of_eq (x : Nat → KInV) (a b : Nat) (h : a ≤ b) (he : kndone x a = kndone x b) :
    ∀ u, a ≤ u → u < b → (x u).dn = false := by
  intro u h1 h2
  cases hd : (x u).dn
  · rfl
  · have e1 := kndone_le x a u h1
    have e2 := kndone_succ x u
    have e3 := kndone_le x (u + 1) b h2
    rw [hd] at e2; simp at e2; omega

/-- A count above `j` at `s`: the port `done` of rank `j` (index from 0) comes before `s`. -/
theorem kndone_reach (x : Nat → KInV) : ∀ s j, j < kndone x s → ∃ p, p < s ∧ (x p).dn = true ∧ kndone x p = j := by
  intro s
  induction s with
  | zero => intro j h; simp [kndone, acc] at h
  | succ s ih =>
    intro j h
    rw [kndone_succ] at h
    by_cases hj : j < kndone x s
    · obtain ⟨p, a, b, c⟩ := ih j hj
      exact ⟨p, by omega, b, c⟩
    · cases hd : (x s).dn
      · rw [hd] at h; simp at h; omega
      · rw [hd] at h; simp at h
        exact ⟨s, by omega, hd, by omega⟩

/-! ## Related boundaries after matched `done`s (the `key` step of `k_chain`) -/

theorem krel_after (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) :
    ∀ d1 d2, (x1 d1).dn = true → (x2 d2).dn = true → kndone x1 d1 = kndone x2 d2 →
      KRel x1 x2 (d1 + 1) (d2 + 1) := by
  intro d1
  induction d1 using Nat.strongRecOn with
  | _ d1 ih =>
  intro d2 hd1 hd2 hn
  cases hk : kndone x1 d1 with
  | zero =>
    have z1 := kndone_zero x1 d1 hk
    have z2 := kndone_zero x2 d2 (hn ▸ hk)
    exact knext_req x1 x2 F ok1 ok2 hext _ 0 0 d1 d2 rfl (krel_init x1 x2) (Nat.zero_le _) (Nat.zero_le _)
      hd1 (fun u _ b => z1 u b) hd2 (fun u _ b => z2 u b)
  | succ j =>
    obtain ⟨p1, hp1, hpd1, hpn1, hpf1⟩ := kndone_last x1 d1 j hk
    obtain ⟨p2, hp2, hpd2, hpn2, hpf2⟩ := kndone_last x2 d2 j (hn ▸ hk)
    have hR := ih p1 hp1 p2 hpd1 hpd2 (by rw [hpn1, hpn2])
    exact knext_req x1 x2 F ok1 ok2 hext _ (p1 + 1) (p2 + 1) d1 d2 rfl hR (by omega) (by omega)
      hd1 (fun u a b => hpf1 u (by omega) b) hd2 (fun u a b => hpf2 u (by omega) b)

/-! ## The stall contradiction -/

theorem idle_la_op (x : Nat → KInV) (t : Nat) (hI : InvK (R x t)) (h0 : kr_stR (R x t) = 0#6) :
    kr_launchR (R x t) = false ∧ kr_opRunR (R x t) = false := by
  refine ⟨?_, ?_⟩
  · cases hx : kr_launchR (R x t)
    · rfl
    · exact absurd h0 (w_noidle (hI.la hx).1)
  · cases hx : kr_opRunR (R x t)
    · rfl
    · exact absurd h0 (w_noidle (hI.op hx).1)

set_option maxHeartbeats 4000000 in
/-- THE STALL CONTRADICTION: from related boundaries `t1`, `t2`, run 1 gets no port `done` up to an idle cycle `s1`,
    while run 2 gets its next port `done` at `d2` having accepted only commands run 1 also accepted by `s1`:
    impossible. -/
theorem kstall (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) :
    ∀ m t1 t2 s1 d2, (s1 - t1) + (d2 - t2) = m → KRel x1 x2 t1 t2 → t1 ≤ s1 → t2 ≤ d2 →
      (∀ u, t1 ≤ u → u < s1 → (x1 u).dn = false) → kr_stR (R x1 s1) = 0#6 →
      (x2 d2).dn = true → (∀ u, t2 ≤ u → u < d2 → (x2 u).dn = false) →
      kcmds x2 (d2 + 1) <+: kcmds x1 s1 → False := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 s1 d2 hm hR h1 h2 hf1 hs1 hd2 hf2 hpre
  have hq1 : ∀ t, kReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  have inv1 := run_invK x1 hq1
  have inv2 := run_invK x2 hq2
  have lat1 := run_lat x1 hq1
  have lat2 := run_lat x2 hq2
  have hst : kr_stR (R x1 t1) = kr_stR (R x2 t2) := by have := congrArg kr_stR hR.sim; exact this
  have hla : kr_launchR (R x1 t1) = kr_launchR (R x2 t2) := by have := congrArg kr_launchR hR.sim; exact this
  have hhs : kl_isHash (R x1 t1) = kl_isHash (R x2 t2) := by have := congrArg kl_isHash hR.sim; exact this
  have hrq : kReq (R x1 t1) = kReq (R x2 t2) := by have := congrArg kReq hR.sim; exact this
  have hrq1 := hR.idle
  have hrq2 : kReq (R x2 t2) = false := hrq ▸ hrq1
  obtain ⟨hov1, hdn1⟩ := ok1.quiet t1 hrq1
  obtain ⟨hov2, hdn2⟩ := ok2.quiet t2 hrq2
  have hlt2 : t2 < d2 := by
    rcases Nat.lt_or_ge t2 d2 with h | h
    · exact h
    · have : t2 = d2 := by omega
      subst this; rw [hd2] at hdn2; exact absurd hdn2 (by simp)
  have hv1 : kl_inValidS (R x1 t1) = false := inV_noreq _ (inv1 t1) hrq1
  have hv2 : kl_inValidS (R x2 t2) = false := inV_noreq _ (inv2 t2) hrq2
  have hstep1 : R x1 (t1 + 1) = kP (R x1 t1) (x1 t1) := rfl
  have hstep2 : R x2 (t2 + 1) = kP (R x2 t2) (x2 t2) := rfl
  have hreqn1 : kLaunchH (R x1 t1) = false → kReq (R x1 (t1 + 1)) = false := fun h => by
    rw [hstep1, req_step]; simp only [kLaunchH] at h; rw [h, hrq1]; simp
  have hrh1 : (kr_opRunR (R x1 t1) && kl_isHash (R x1 t1)) = false := by rw [← (inv1 t1).req]; exact hrq1
  have hrh2 : (kr_opRunR (R x2 t2) && kl_isHash (R x2 t2)) = false := by rw [← (inv2 t2).req]; exact hrq2
  by_cases hL : kLaunchH (R x1 t1) = true
  · -- a hash launch of run 1: its request window is not idle before a `done`
    have ht1 : t1 < s1 := by
      rcases Nat.lt_or_ge t1 s1 with h | h
      · exact h
      · have e : t1 = s1 := by omega
        subst e
        have := (idle_la_op x1 t1 (inv1 t1) hs1).1
        simp only [kLaunchH, this, Bool.false_and] at hL; exact absurd hL (by decide)
    have hw := win_wait x1 hq1 t1 s1 hL (fun u a b => hf1 u (by omega) b) hdn1 (s1 - (t1 + 1)) (by omega)
    rw [show t1 + 1 + (s1 - (t1 + 1)) = s1 by omega] at hw
    exact absurd hs1 (w_noidle hw.1)
  have hL' : kLaunchH (R x1 t1) = false := by simpa using hL
  have hL2' : kLaunchH (R x2 t2) = false := by simp only [kLaunchH] at hL' ⊢; rw [← hla, ← hhs]; exact hL'
  by_cases hS : kr_stR (R x1 t1) = 0#6
  · have hS2 : kr_stR (R x2 t2) = 0#6 := hst ▸ hS
    obtain ⟨hla1, hop1⟩ := idle_la_op x1 t1 (inv1 t1) hS
    obtain ⟨hla2, hop2⟩ := idle_la_op x2 t2 (inv2 t2) hS2
    by_cases hc2 : kIsCmd x2 t2 = true
    · have e2 : kcmds x2 (t2 + 1) = kcmds x2 t2 ++ [cmdX (x2 t2)] := by rw [kcmds_succ, hc2]; rfl
      by_cases ht1 : t1 < s1
      · by_cases hc1 : kIsCmd x1 t1 = true
        · -- both accept a command: the same one
          have e1 : kcmds x1 (t1 + 1) = kcmds x1 t1 ++ [cmdX (x1 t1)] := by rw [kcmds_succ, hc1]; rfl
          have hcm : cmdX (x1 t1) = cmdX (x2 t2) := by
            have := hext (t1 + 1) (t2 + 1)
            rw [e1, e2, ← hR.cmds] at this
            exact prefix_last _ _ _ this
          have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
            rw [hstep1, hstep2, k_idle_det _ _ hS hla1 hop1 hdn1, hcm,
              congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim, ← k_idle_det _ _ hS2 hla2 hop2 hdn2]
          obtain ⟨i, o, r, n⟩ := klists_quiet4 x1 t1 hv1 hov1 hdn1 hL'
          obtain ⟨i', o', r', n'⟩ := klists_quiet4 x2 t2 hv2 hov2 hdn2 hL2'
          have hR' : KRel x1 x2 (t1 + 1) (t2 + 1) :=
            ⟨heq, hreqn1 hL', by rw [e1, e2, hcm, hR.cmds], by rw [i, i']; exact hR.ins,
              by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
          exact ih _ (by omega) (t1 + 1) (t2 + 1) s1 d2 rfl hR' (by omega) (by omega)
            (fun u a b => hf1 u (by omega) b) hs1 hd2 (fun u a b => hf2 u (by omega) b) hpre
        · -- run 1 holds
          have hc1' : kIsCmd x1 t1 = false := by simpa using hc1
          have hcmd1 : (x1 t1).start = false ∧ (x1 t1).loadEn = false := by
            simp [kIsCmd, hS] at hc1'; exact hc1'
          have hhold := k_idle_hold _ (x1 t1) hS hla1 hop1 (run_sw x1 hq1 t1 hS) (run_sw2 x1 hq1 t1 hS)
            (inv1 t1).kwb hrq1 hcmd1.1 hcmd1.2 hdn1
          obtain ⟨c, i, o, r, n⟩ := klists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1'
          have hR' : KRel x1 x2 (t1 + 1) t2 :=
            ⟨(hstep1 ▸ hhold).trans hR.sim, hreqn1 hL', by rw [c]; exact hR.cmds,
             by rw [i]; exact hR.ins, by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
          exact ih _ (by omega) (t1 + 1) t2 s1 d2 rfl hR' (by omega) h2
            (fun u a b => hf1 u (by omega) b) hs1 hd2 hf2 hpre
      · -- run 1 is at its end: run 2 would accept a command run 1 never accepted
        have e : t1 = s1 := by omega
        subst e
        have l0 : kcmds x2 (t2 + 1) <+: kcmds x2 t2 :=
          (kcmds_le x2 (t2 + 1) (d2 + 1) (by omega)).trans (hpre.trans (pre_eq hR.cmds))
        rw [e2] at l0
        have := l0.length_le
        simp only [List.length_append, List.length_singleton] at this
        omega
    · -- run 2 holds
      have hc2' : kIsCmd x2 t2 = false := by simpa using hc2
      have hcmd2 : (x2 t2).start = false ∧ (x2 t2).loadEn = false := by
        simp [kIsCmd, hS2] at hc2'; exact hc2'
      have hhold := k_idle_hold _ (x2 t2) hS2 hla2 hop2 (run_sw x2 hq2 t2 hS2) (run_sw2 x2 hq2 t2 hS2)
        (inv2 t2).kwb hrq2 hcmd2.1 hcmd2.2 hdn2
      obtain ⟨c, i, o, r, n⟩ := klists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2'
      have hR' : KRel x1 x2 t1 (t2 + 1) :=
        ⟨hR.sim.trans (hstep2 ▸ hhold).symm, hrq1, by rw [c]; exact hR.cmds, by rw [i]; exact hR.ins,
         by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
      exact ih _ (by omega) t1 (t2 + 1) s1 d2 rfl hR' h1 (by omega) hf1 hs1 hd2
        (fun u a b => hf2 u (by omega) b) hpre
  · -- busy without a hash request running: both step (run 1 is not at its idle end)
    have ht1 : t1 < s1 := by
      rcases Nat.lt_or_ge t1 s1 with h | h
      · exact h
      · have e : t1 = s1 := by omega
        subst e; exact absurd hs1 hS
    have hS2 : kr_stR (R x2 t2) ≠ 0#6 := hst ▸ hS
    have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
      rw [hstep1, hstep2, k_det _ _ hS hrh1 hdn1, congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim noX,
        ← k_det _ _ hS2 hrh2 hdn2]
    have hc1 : kIsCmd x1 t1 = false := by simp [kIsCmd, hS]
    have hc2 : kIsCmd x2 t2 = false := by simp [kIsCmd, hS2]
    obtain ⟨c, i, o, r, n⟩ := klists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1
    obtain ⟨c', i', o', r', n'⟩ := klists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2
    have hR' : KRel x1 x2 (t1 + 1) (t2 + 1) :=
      ⟨heq, hreqn1 hL', by rw [c, c']; exact hR.cmds, by rw [i, i']; exact hR.ins,
       by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
    exact ih _ (by omega) (t1 + 1) (t2 + 1) s1 d2 rfl hR' (by omega) (by omega)
      (fun u a b => hf1 u (by omega) b) hs1 hd2 (fun u a b => hf2 u (by omega) b) hpre

/-- One direction of `kndone_sync`: run 1 cannot have FEWER port `done`s at its idle cycle. -/
theorem kndone_not_lt (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) (s1 s2 : Nat)
    (h1 : kr_stR (R x1 s1) = 0#6) (hc : kcmds x1 s1 = kcmds x2 s2) (hlt : kndone x1 s1 < kndone x2 s2) : False := by
  -- the boundary after the matched `done`s of rank below `kndone x1 s1`
  have hb : ∃ b1 b2, KRel x1 x2 b1 b2 ∧ b1 ≤ s1 ∧ b2 ≤ s2 ∧ kndone x1 b1 = kndone x1 s1 ∧
      kndone x2 b2 = kndone x1 s1 := by
    cases hk : kndone x1 s1 with
    | zero => exact ⟨0, 0, krel_init x1 x2, Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
    | succ j =>
      obtain ⟨p1, hp1, hpd1, hpn1, -⟩ := kndone_last x1 s1 j hk
      obtain ⟨p2, hp2, hpd2, hpn2⟩ := kndone_reach x2 s2 j (by omega)
      refine ⟨p1 + 1, p2 + 1, krel_after x1 x2 F ok1 ok2 hext p1 p2 hpd1 hpd2 (by rw [hpn1, hpn2]), by omega,
        by omega, ?_, ?_⟩
      · rw [kndone_succ, hpd1, hpn1]; rfl
      · rw [kndone_succ, hpd2, hpn2]; rfl
  obtain ⟨b1, b2, hR, hb1, hb2, hn1, hn2⟩ := hb
  obtain ⟨p, hps, hpd, hpn⟩ := kndone_reach x2 s2 (kndone x1 s1) hlt
  have hbp : b2 ≤ p := by
    apply Classical.byContradiction; intro c
    have e1 := kndone_le x2 (p + 1) b2 (by omega)
    rw [kndone_succ, hpd] at e1; simp at e1; omega
  exact kstall x1 x2 F ok1 ok2 hext _ b1 b2 s1 p rfl hR hb1 hbp
    (nodn_of_eq x1 b1 s1 hb1 hn1) h1 hpd (nodn_of_eq x2 b2 p hbp (by rw [hn2, hpn]))
    ((kcmds_le x2 (p + 1) s2 (by omega)).trans (pre_eq hc.symm))

/-- THE PORT-`done` COUNT AT IDLE CYCLES: two keygen runs with the run contract and prefix-compatible idle commands,
    idle at `s1` / `s2` with the same accepted command list, have had the same number of port `done`s. -/
theorem kndone_sync (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) (s1 s2 : Nat)
    (h1 : kr_stR (R x1 s1) = 0#6) (h2 : kr_stR (R x2 s2) = 0#6) (hc : kcmds x1 s1 = kcmds x2 s2) :
    kndone x1 s1 = kndone x2 s2 := by
  rcases Nat.lt_trichotomy (kndone x1 s1) (kndone x2 s2) with h | h | h
  · exact (kndone_not_lt x1 x2 F ok1 ok2 hext s1 s2 h1 hc h).elim
  · exact h
  · exact (kndone_not_lt x2 x1 F ok2 ok1 (fun T1 T2 => (hext T2 T1).symm) s2 s1 h2 hc.symm h).elim

/-- `kndone_sync` with the commands compared only up to bounds `B1 >= s1`, `B2 >= s2` (`KCmdPre`). -/
theorem kndone_sync_loc (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F) (B1 B2 : Nat) (hext : KCmdPre x1 x2 B1 B2) (s1 s2 : Nat)
    (hs1 : s1 ≤ B1) (hs2 : s2 ≤ B2)
    (h1 : kr_stR (R x1 s1) = 0#6) (h2 : kr_stR (R x2 s2) = 0#6) (hc : kcmds x1 s1 = kcmds x2 s2) :
    kndone x1 s1 = kndone x2 s2 := by
  have H := kndone_sync (ktr x1 B1) (ktr x2 B2) F (ktr_ok x1 F ok1 B1) (ktr_ok x2 F ok2 B2)
    (pre_all _ _ _ _ B1 B2 (ktr_cmds x1 B1) (ktr_cmds x2 B2) hext) s1 s2
    (by rw [ktr_R x1 B1 s1 hs1]; exact h1) (by rw [ktr_R x2 B2 s2 hs2]; exact h2)
    (by rw [ktr_cmds, ktr_cmds, Nat.min_eq_left hs1, Nat.min_eq_left hs2]; exact hc)
  rwa [ktr_ndone x1 B1 s1 hs1, ktr_ndone x2 B2 s2 hs2] at H

end Sparkle.IP.PQC.Proof.KeygenSync

#print axioms Sparkle.IP.PQC.Proof.KeygenSync.krel_after
#print axioms Sparkle.IP.PQC.Proof.KeygenSync.kstall
#print axioms Sparkle.IP.PQC.Proof.KeygenSync.kndone_sync
#print axioms Sparkle.IP.PQC.Proof.KeygenSync.kndone_sync_loc
