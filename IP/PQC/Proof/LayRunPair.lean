/-
  IP.PQC.Proof.LayRunPair — TWO COMPLETED LAYER RUNS, THE MATCHED COMPLETIONS DERIVED (notes/pqc/shared-sponge.md,
  section 15.35, items 1-2).

  1. GENERIC (two layer input sequences with the run contract):
     * `l_run_half2` / `l_run_out2`: LayerRun's `l_run_half` / `l_run_out` with the lockstep's timing exported. For two
       runs started at `u1` / `u2` (idle, `start`) with EQUAL completion counts `lnd` there, busy up to their first idle
       cycles `e1` / `e2` (within the bounds of `LCmdPre` / `LKAgree`): there are completions `d1` (the LAST one of the
       first run) and `d2` (one of the second run) with EQUAL `lnd`, and `d2 + (e1 - d1) = e2` (the two runs are in
       lockstep from the completion to the idle cycle); register outputs and completion counts agree at `e1` / `e2`.
  2. THE SEQUENCER LEVEL (`run_pair_m`, the dedicated configuration of LayResX's `layer_result_m` vs the top): two
     `L_W` stretches entered from `L_S` at `s1` / `s2` and left at their FIRST exits `c1` / `c2` (the sequencer waits
     in `L_W` over `(s, c]` and is not in `L_W` at `c + 1`), with `LCmdPre` and `EPre` up to `c1` / `c2` and EQUAL
     `lnd` at `s1` / `s2`: the keygen reads agree up to `c1` / `c2` (`BPre8` / `BPre17` / `BPre` / `LKAgree` derived as
     in `layer_result_m`, RunHist's `lka_ext`), the run of each side is RunHist's `run_shape` (layer idle at `s`, busy
     over `(s, c)`, idle at `c`), and `l_run_out2` gives the matched completions: the closed run's last completion `d1`,
     the top's completion `d2` with the same `lnd`, `d2 + (c1 - d1) = c2`, equal `lnd` at the exits. `run_pair_x`: the
     same for the closed model `cxR (liveSponge F) ext g`, every wiring / feeder / model condition discharged.
  3. `first_exit`: for any sequencer, an `L_S` cycle `s` with SOME later cycle outside `L_W` has a first `L_W` exit
     `c` (waits over `(s, c]`, not in `L_W` at `c + 1`). So "the sequencer waits in `L_W` up to `c` and leaves at
     `c + 1`" is only the EXISTENCE of the exit; no liveness is claimed.
  4. `epre_ext`: `EPre` up to `a1` / `a2` extends to `b1` / `b2` when neither side is in `IDLE` over `[a, b)` (the
     offers are recorded only at `IDLE` cycles).
-/
import IP.PQC.Proof.LayResX

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayRunPair

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerRun

/-! ## 1. Generic: two runs with the lockstep's timing -/

set_option maxHeartbeats 1000000 in
/-- `l_run_half` with the counterpart `p` of the leader's last completion and the timing `p + (e1 - d1) = e2`. -/
theorem l_run_half2 (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) (hk : LKAgree x1 x2 B1 B2)
    (u1 e1 u2 e2 d1 : Nat) (he1 : e1 ≤ B1) (he2 : e2 ≤ B2)
    (hud1 : u1 < d1) (hde1 : d1 < e1) (hd1 : lDn (x1 d1) = true) (hlast : ∀ t, d1 < t → t < e1 → lDn (x1 t) = false)
    (busy1 : ∀ t, u1 < t → t < e1 → lr_stR (R x1 t) ≠ 0#5) (id1 : lr_stR (R x1 e1) = 0#5)
    (hue2 : u2 < e2) (i2 : lr_stR (R x2 u2) = 0#5) (busy2 : ∀ t, u2 < t → t < e2 → lr_stR (R x2 t) ≠ 0#5)
    (id2 : lr_stR (R x2 e2) = 0#5) (hn : lnd x1 u1 = lnd x2 u2) (hlt : lnd x1 d1 < lnd x2 e2) :
    ∃ p, u2 < p ∧ p < e2 ∧ lDn (x2 p) = true ∧ lnd x2 p = lnd x1 d1 ∧ p + (e1 - d1) = e2 ∧
      lOutR (R x1 e1) = lOutR (R x2 e2) ∧ lnd x1 e1 = lnd x2 e2 := by
  obtain ⟨p, hp, hdp, hpn⟩ := lnd_at x2 e2 (lnd x1 d1) hlt
  have hle1 : lnd x1 u1 ≤ lnd x1 d1 := lnd_le x1 (by omega)
  have hup : u2 < p := by
    rcases Nat.lt_or_ge u2 p with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_ge p u2 with h' | h'
      · have a := lnd_le x2 (show p + 1 ≤ u2 by omega)
        rw [lnd_succ, hdp] at a; simp at a; omega
      · have : p = u2 := by omega
        subst this; rw [idle_nodn x2 F ok2 p i2] at hdp; exact absurd hdp (by decide)
  obtain ⟨hS, hn1, -, -, hc⟩ := l_chain_loc x1 x2 F ok1 ok2 B1 B2 hext d1 p (by omega) (by omega) hd1 hdp hpn.symm
    (lkagree_mono hk (by omega) (by omega))
  have hW : lWait (R x1 d1) := done_wait _ _ (run_inv x1 F ok1 d1).1 (ok1.quiet d1) hd1
  have hne : lr_stR (R x1 (d1 + 1)) ≠ 0#5 := l_wait_next (R x1 d1) (x1 d1) hW
  have hlt1 : d1 + 1 < e1 := by
    rcases Nat.lt_or_ge (d1 + 1) e1 with h | h
    · exact h
    · have : e1 = d1 + 1 := by omega
      subst this; exact absurd id1 hne
  have hj : ∀ k, k ≤ e1 - (d1 + 1) → ∀ j, j < k → eL (R x1 (d1 + 1 + j)) = false ∧ gL (R x1 (d1 + 1 + j)) = false ∧
      kL (R x1 (d1 + 1 + j)) = false ∧ nL (R x1 (d1 + 1 + j)) = false ∧ lr_stR (R x1 (d1 + 1 + j)) ≠ 0#5 :=
    fun k hk' j hjk => by
      obtain ⟨a, b, c, d⟩ := launch_none x1 F ok1 (d1 + 1 + j) e1 (by omega) (fun v a b => hlast v (by omega) b) id1
      exact ⟨a, b, c, d, busy1 _ (by omega) (by omega)⟩
  have hge : p + (e1 - d1) ≤ e2 := by
    refine Classical.byContradiction fun hc' => ?_
    have hk' : e2 - (p + 1) ≤ e1 - (d1 + 1) := by omega
    obtain ⟨h1, -, -, -⟩ := l_lock x1 x2 F ok1 ok2 B1 B2 hk (d1 + 1) p.succ hS hn1 hc (e2 - (p + 1)) (by omega)
      (by omega) (hj _ hk')
    have q : p.succ + (e2 - (p + 1)) = e2 := by omega
    rw [q] at h1
    have := lsim_st h1
    rw [id2] at this
    exact busy1 _ (by omega) (by omega) this
  obtain ⟨h1, -, -, h3⟩ := l_lock x1 x2 F ok1 ok2 B1 B2 hk (d1 + 1) (p + 1) hS hn1 hc (e1 - (d1 + 1)) (by omega)
    (by omega) (hj _ (Nat.le_refl _))
  have q1 : d1 + 1 + (e1 - (d1 + 1)) = e1 := by omega
  have q2 : p + 1 + (e1 - (d1 + 1)) = p + (e1 - d1) := by omega
  rw [q1, q2] at h1 h3
  have hL := h3 (by omega)
  have hid : lr_stR (R x2 (p + (e1 - d1))) = 0#5 := by
    show (R x2 (p + (e1 - d1))).L.1 = 0#5
    rw [← hL]; exact id1
  have heq : p + (e1 - d1) = e2 := by
    rcases Nat.lt_or_ge (p + (e1 - d1)) e2 with h | h
    · exact absurd hid (busy2 _ (by omega) h)
    · omega
  rw [heq] at hL
  refine ⟨p, hup, hp, hdp, hpn, heq, lout_L hL, ?_⟩
  have n1 : lnd x1 e1 = lnd x1 d1 + 1 := by
    rw [lnd_const' x1 (show d1 + 1 ≤ e1 by omega) (fun t a b => hlast t (by omega) b), lnd_succ, hd1]; rfl
  have n2 : lnd x2 e2 = lnd x2 p + 1 := by
    rw [lnd_const' x2 (show p + 1 ≤ e2 by omega) (fun t a b => ?_), lnd_succ, hdp]
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j, t = p + 1 + j := ⟨t - (p + 1), by omega⟩
      obtain ⟨g1, g2, -, -⟩ := l_lock x1 x2 F ok1 ok2 B1 B2 hk (d1 + 1) (p + 1) hS hn1 hc j (by omega) (by omega)
        (hj j (by omega))
      exact ldn_q _ _ (lsim_noreq g1 g2) (ok2.quiet _)
  rw [n1, n2, hpn]

/-- TWO RUNS, START TO RESULT, WITH THE MATCHED COMPLETIONS: `l_run_out` plus the first run's LAST completion `d1`, a
    completion `d2` of the second run with the same `lnd`, and `d2 + (e1 - d1) = e2`. -/
theorem l_run_out2 (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) (hk : LKAgree x1 x2 B1 B2)
    (u1 e1 u2 e2 : Nat) (he1 : e1 ≤ B1) (he2 : e2 ≤ B2)
    (hue1 : u1 < e1) (i1 : lr_stR (R x1 u1) = 0#5) (s1 : (x1 u1).start = true)
    (busy1 : ∀ t, u1 < t → t < e1 → lr_stR (R x1 t) ≠ 0#5) (id1 : lr_stR (R x1 e1) = 0#5)
    (hue2 : u2 < e2) (i2 : lr_stR (R x2 u2) = 0#5) (s2 : (x2 u2).start = true)
    (busy2 : ∀ t, u2 < t → t < e2 → lr_stR (R x2 t) ≠ 0#5) (id2 : lr_stR (R x2 e2) = 0#5)
    (hn : lnd x1 u1 = lnd x2 u2) :
    ∃ d1 d2, u1 < d1 ∧ d1 < e1 ∧ lDn (x1 d1) = true ∧ (∀ t, d1 < t → t < e1 → lDn (x1 t) = false) ∧
      u2 < d2 ∧ d2 < e2 ∧ lDn (x2 d2) = true ∧ lnd x1 d1 = lnd x2 d2 ∧ d2 + (e1 - d1) = e2 ∧
      lOutR (R x1 e1) = lOutR (R x2 e2) ∧ lnd x1 e1 = lnd x2 e2 := by
  have last : ∀ (y : Nat → LInV) (ok : LRunOK y F) (u e : Nat), u < e → lr_stR (R y u) = 0#5 → (y u).start = true →
      (∀ t, u < t → t < e → lr_stR (R y t) ≠ 0#5) → lr_stR (R y e) = 0#5 →
      ∃ d, u < d ∧ d < e ∧ lDn (y d) = true ∧ (∀ t, d < t → t < e → lDn (y t) = false) ∧ lnd y e = lnd y d + 1 := by
    intro y ok u e hue i s busy id
    obtain ⟨d0, a0, b0, c0⟩ := run_dn y F ok u e hue i s busy id
    have hpos : 0 < lnd y e := by
      have := lnd_le y (show d0 + 1 ≤ e by omega); rw [lnd_succ, c0] at this; simp at this; omega
    obtain ⟨j, hj⟩ : ∃ j, lnd y e = j + 1 := ⟨lnd y e - 1, by omega⟩
    obtain ⟨d, a, b, c, f⟩ := lnd_last y e j hj
    have hd0 : d0 ≤ d := by
      rcases Nat.lt_or_ge d d0 with h | h
      · rw [f d0 h b0] at c0; exact absurd c0 (by decide)
      · exact h
    exact ⟨d, by omega, a, b, f, by omega⟩
  obtain ⟨d1, a1, b1, c1, f1, n1⟩ := last x1 ok1 u1 e1 hue1 i1 s1 busy1 id1
  obtain ⟨d2, a2, b2, c2, f2, n2⟩ := last x2 ok2 u2 e2 hue2 i2 s2 busy2 id2
  by_cases h : lnd x1 d1 < lnd x2 e2
  · obtain ⟨p, hp1, hp2, hp3, hp4, hp5, o, l⟩ :=
      l_run_half2 x1 x2 F ok1 ok2 B1 B2 hext hk u1 e1 u2 e2 d1 he1 he2 a1 b1 c1 f1 busy1 id1 hue2 i2 busy2 id2 hn h
    exact ⟨d1, p, a1, b1, c1, f1, hp1, hp2, hp3, hp4.symm, hp5, o, l⟩
  · have h' : lnd x2 d2 < lnd x1 e1 := by omega
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5, o, l⟩ := l_run_half2 x2 x1 F ok2 ok1 B2 B1 (lcmdpre_symm hext)
      (lkagree_symm hk) u2 e2 u1 e1 d2 he2 he1 a2 b2 c2 f2 busy2 id2 hue1 i1 busy1 id1 hn.symm h'
    have hql : ∀ t, q < t → t < e1 → lDn (x1 t) = false := by
      intro t a b
      cases hc : lDn (x1 t)
      · rfl
      · exfalso
        have m1 := lnd_le x1 (show q + 1 ≤ t by omega)
        have m2 := lnd_le x1 (show t + 1 ≤ e1 by omega)
        rw [lnd_succ, hq3] at m1; rw [lnd_succ, hc] at m2; simp at m1 m2
        omega
    exact ⟨q, d2, hq1, hq2, hq3, hql, a2, b2, c2, hq4, by omega, o.symm, l.symm⟩

end Sparkle.IP.PQC.Proof.LayRunPair

namespace Sparkle.IP.PQC.Proof.LayRunPair

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerRun Sparkle.IP.PQC.Proof.RunHist
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LCmdExt Sparkle.IP.PQC.Proof.LyCount
open Sparkle.IP.PQC.Proof.Bpre8 Sparkle.IP.PQC.Proof.BpreD Sparkle.IP.PQC.Proof.Bpre17
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 kI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt kState)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed WinPre)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed eoff_const)
open Sparkle.IP.PQC.Proof.DcmdFeed (dcmdpre_top)
open Sparkle.IP.PQC.Proof.WinFeed (KeyPairD winpre_ded)
open Sparkle.IP.PQC.Proof.KeyHist (keypaird_ext)

variable {dom : DomainConfig}

/-! ## 3. The first `L_W` exit, `EPre` over non-`IDLE` stretches -/

/-- THE FIRST `L_W` EXIT EXISTS once SOME later cycle is outside `L_W` (any sequencer): the waiting part of a run is
    determined by the existence of the exit. -/
theorem first_exit {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (hW : SeqOK W kx lx) (s : Nat)
    (h15 : W.st s = 15#5) (hex : ∃ v, s < v ∧ W.st v ≠ 16#5) :
    ∃ c, s < c ∧ (∀ v, s < v → v ≤ c → W.st v = 16#5) ∧ W.st (c + 1) ≠ 16#5 := by
  have h16 : W.st (s + 1) = 16#5 := by
    rw [g_st_step hW s (by rw [h15]; decide) (by rw [h15]; decide), h15]
    exact Sparkle.IP.PQC.Proof.TopSeqInv.nx15 _ _ _ _ _ _ _ _ _ _
  have key : ∀ n, (∀ m, m ≤ n → W.st (s + 1 + m) = 16#5) ∨
      ∃ c, s < c ∧ (∀ v, s < v → v ≤ c → W.st v = 16#5) ∧ W.st (c + 1) ≠ 16#5 := by
    intro n
    induction n with
    | zero => left; intro m hm; rw [show m = 0 by omega]; exact h16
    | succ n ih =>
      rcases ih with a | b
      · by_cases c : W.st (s + 1 + (n + 1)) = 16#5
        · left; intro m hm
          rcases Nat.lt_or_ge m (n + 1) with h | h
          · exact a m (by omega)
          · rw [show m = n + 1 by omega]; exact c
        · right
          refine ⟨s + 1 + n, by omega, fun v h1 h2 => ?_, by rw [show s + 1 + n + 1 = s + 1 + (n + 1) by omega]; exact c⟩
          have := a (v - (s + 1)) (by omega); rwa [show s + 1 + (v - (s + 1)) = v by omega] at this
      · right; exact b
  obtain ⟨v, hv, hne⟩ := hex
  rcases key (v - (s + 1)) with a | b
  · exfalso; have := a (v - (s + 1)) (Nat.le_refl _); rw [show s + 1 + (v - (s + 1)) = v by omega] at this
    exact hne this
  · exact b

/-- `EPre` EXTENDED over stretches outside `IDLE` on both sides. -/
theorem epre_ext {W1 W2 : SeqW} {E1 E2 : Nat → EIn} {a1 a2 b1 b2 : Nat} (h : EPre W1 E1 W2 E2 a1 a2)
    (hab1 : a1 ≤ b1) (hab2 : a2 ≤ b2) (n1 : ∀ v, a1 ≤ v → v < b1 → W1.st v ≠ 1#5)
    (n2 : ∀ v, a2 ≤ v → v < b2 → W2.st v ≠ 1#5) : EPre W1 E1 W2 E2 b1 b2 := by
  have c1 : ∀ T, T ≤ b1 → ∃ T', T' ≤ a1 ∧ eoff W1 E1 T = eoff W1 E1 T' := by
    intro T hT
    by_cases c : T ≤ a1
    · exact ⟨T, c, rfl⟩
    · refine ⟨a1, Nat.le_refl _, ?_⟩
      have := eoff_const W1 E1 a1 (T - a1) (fun v p q => n1 v p (by omega))
      rwa [show a1 + (T - a1) = T by omega] at this
  have c2 : ∀ T, T ≤ b2 → ∃ T', T' ≤ a2 ∧ eoff W2 E2 T = eoff W2 E2 T' := by
    intro T hT
    by_cases c : T ≤ a2
    · exact ⟨T, c, rfl⟩
    · refine ⟨a2, Nat.le_refl _, ?_⟩
      have := eoff_const W2 E2 a2 (T - a2) (fun v p q => n2 v p (by omega))
      rwa [show a2 + (T - a2) = T by omega] at this
  intro T1 T2 h1 h2
  obtain ⟨T1', p1, q1⟩ := c1 T1 h1
  obtain ⟨T2', p2, q2⟩ := c2 T2 h2
  rw [q1, q2]; exact h T1' T2' p1 p2

/-! ## 4. Two completed runs at the sequencer level -/

set_option maxHeartbeats 4000000 in
/-- TWO COMPLETED LAYER RUNS, THE MATCHED COMPLETIONS DERIVED (see the header, item 2). -/
theorem run_pair_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (s1 c1 s2 c2 : Nat)
    (hsc1 : s1 < c1) (a1 : W.st s1 = 15#5) (w1 : ∀ v, s1 < v → v ≤ c1 → W.st v = 16#5) (x1' : W.st (c1 + 1) ≠ 16#5)
    (hsc2 : s2 < c2) (a2 : (topW x).st s2 = 15#5) (w2 : ∀ v, s2 < v → v ≤ c2 → (topW x).st v = 16#5)
    (x2' : (topW x).st (c2 + 1) ≠ 16#5)
    (hext : LCmdPre x1 (lInAt (lI0 x)) c1 c2) (hep : EPre W E (topW x) (topE x) c1 c2)
    (hn : lnd x1 s1 = lnd (lInAt (lI0 x)) s2) :
    ∃ d1 d2, s1 < d1 ∧ d1 < c1 ∧ lDn (x1 d1) = true ∧ (∀ t, d1 < t → t < c1 → lDn (x1 t) = false) ∧
      s2 < d2 ∧ d2 < c2 ∧ lDn (lInAt (lI0 x) d2) = true ∧ lnd x1 d1 = lnd (lInAt (lI0 x)) d2 ∧
      d2 + (c1 - d1) = c2 ∧ lr_stR (R x1 c1) = 0#5 ∧ (∀ t, s1 < t → t < c1 → lr_stR (R x1 t) ≠ 0#5) ∧
      lr_stR (R (lInAt (lI0 x)) c2) = 0#5 ∧ lnd x1 c1 = lnd (lInAt (lI0 x)) c2 := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have hok1 : LRunOK x1 F := fE ▸ hok
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  have hW2 := top_seqOK x
  have hl2 := top_linv2 x
  -- the keygen reads agree up to the exits (as in `layer_result_m`)
  have hkp := keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf c1 c2 hep
  have hw := winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm c1 c2 hep hkp
  have hdc := dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hdg.2.2.2.2 FD hf c1 c2 hep hw
  have h8 := bpre8_ext x busy F hS hO W (kInAt i1) x1 hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 c1
    c2 hdc
  have h17 := bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF
    W D E sc hW hD hX hly c1 c2 hext hep h8
  have hb := bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX c1 c2 hext hep h8 h17
  have hka := lka_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
    sc hW hD hX c1 c2 hext hep hb
  -- the two runs (`run_shape`), entered at `s1` / `s2`
  have o1 : isOutS 16#5 W c1 = true := by
    simp only [isOutS, w1 c1 hsc1 (Nat.le_refl _), beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]; exact x1'
  have o2 : isOutS 16#5 (topW x) c2 = true := by
    simp only [isOutS, w2 c2 hsc2 (Nat.le_refl _), beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]; exact x2'
  obtain ⟨u1, hu1, b1, r1, i1', s1', busy1, id1⟩ := run_shape hW hq1 hl1 o1
  obtain ⟨u2, hu2, b2, r2, i2', s2', busy2, id2⟩ := run_shape hW2 hq2 hl2 o2
  have e1 : u1 = s1 := by
    rcases Nat.lt_trichotomy u1 s1 with h | h | h
    · have := r1 s1 h (by omega); rw [a1] at this; exact absurd this (by decide)
    · exact h
    · have := w1 u1 h (by omega); rw [b1] at this; exact absurd this (by decide)
  have e2 : u2 = s2 := by
    rcases Nat.lt_trichotomy u2 s2 with h | h | h
    · have := r2 s2 h (by omega); rw [a2] at this; exact absurd this (by decide)
    · exact h
    · have := w2 u2 h (by omega); rw [b2] at this; exact absurd this (by decide)
  subst e1; subst e2
  obtain ⟨d1, d2, p1, p2, p3, p4, q1, q2, q3, hnd, htm, -, hlnd⟩ :=
    l_run_out2 x1 (lInAt (lI0 x)) F hok1 hok2 c1 c2 hext hka u1 c1 u2 c2 (Nat.le_refl _) (Nat.le_refl _) hu1 i1' s1'
      busy1 id1 hu2 i2' s2' busy2 id2 hn
  exact ⟨d1, d2, p1, p2, p3, p4, q1, q2, q3, hnd, htm, id1, busy1, id2, hlnd⟩

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay

set_option maxHeartbeats 4000000 in
/-- `run_pair_m` FOR THE CLOSED MODEL `cxR (liveSponge F) ext g` (every condition of the dedicated side
    discharged, as LayResX's `layer_result_x`). -/
theorem run_pair_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (s1 c1 s2 c2 : Nat)
    (hsc1 : s1 < c1) (a1 : (WX (liveSponge F) ext g).st s1 = 15#5)
    (w1 : ∀ v, s1 < v → v ≤ c1 → (WX (liveSponge F) ext g).st v = 16#5)
    (x1' : (WX (liveSponge F) ext g).st (c1 + 1) ≠ 16#5)
    (hsc2 : s2 < c2) (a2 : (topW x).st s2 = 15#5) (w2 : ∀ v, s2 < v → v ≤ c2 → (topW x).st v = 16#5)
    (x2' : (topW x).st (c2 + 1) ≠ 16#5)
    (hext : LCmdPre (lxX (liveSponge F) ext g) (lInAt (lI0 x)) c1 c2)
    (hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) c1 c2)
    (hn : lnd (lxX (liveSponge F) ext g) s1 = lnd (lInAt (lI0 x)) s2) :
    ∃ d1 d2, s1 < d1 ∧ d1 < c1 ∧ lDn (lxX (liveSponge F) ext g d1) = true ∧
      (∀ t, d1 < t → t < c1 → lDn (lxX (liveSponge F) ext g t) = false) ∧
      s2 < d2 ∧ d2 < c2 ∧ lDn (lInAt (lI0 x) d2) = true ∧
      lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2 ∧
      d2 + (c1 - d1) = c2 ∧ lr_stR (R (lxX (liveSponge F) ext g) c1) = 0#5 ∧
      (∀ t, s1 < t → t < c1 → lr_stR (R (lxX (liveSponge F) ext g) t) ≠ 0#5) ∧
      lr_stR (R (lInAt (lI0 x)) c2) = 0#5 ∧ lnd (lxX (liveSponge F) ext g) c1 = lnd (lInAt (lI0 x)) c2 := by
  let e' := extG (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (extF (liveSponge F) e' g)
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F (extF (liveSponge F) e' g)
  exact run_pair_m x busy F hS hO _ _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom (liveSponge F) (extF (liveSponge F) e' g)) _ hK oK hWk fK _
    (DD (liveSponge F) (extF (liveSponge F) e' g)) (dE (extF (liveSponge F) e' g) g) _ hW hD
    (ded_seqE (liveSponge F) (extF (liveSponge F) e' g) g) (ded_lyOK_F (liveSponge F) e' g)
    (xDf (liveSponge F) e' g) (svcF dom (liveSponge F) F e' g)
    (ded_digCfg_F (liveSponge F) e' g dom F (liveSponge_ok dom F)) (FDc (liveSponge F) e' g)
    (dfeed_F (liveSponge F) e' g) (MDc (liveSponge F) e' g) (mfeed_F (liveSponge F) e' g) s1 c1 s2 c2
    hsc1 a1 w1 x1' hsc2 a2 w2 x2' hext hep hn

end Sparkle.IP.PQC.Proof.LayRunPair

#print axioms Sparkle.IP.PQC.Proof.LayRunPair.l_run_half2
#print axioms Sparkle.IP.PQC.Proof.LayRunPair.l_run_out2
#print axioms Sparkle.IP.PQC.Proof.LayRunPair.first_exit
#print axioms Sparkle.IP.PQC.Proof.LayRunPair.epre_ext
#print axioms Sparkle.IP.PQC.Proof.LayRunPair.run_pair_m
#print axioms Sparkle.IP.PQC.Proof.LayRunPair.run_pair_x
