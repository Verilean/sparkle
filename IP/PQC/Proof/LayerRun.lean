/-
  IP.PQC.Proof.LayerRun — one whole layer run, start to result, compared between two layer runs
  (notes/pqc/shared-sponge.md, section 15.18).

  Generic in two layer input sequences with the run contract (`LRunOK`):
  1. THE SHAPE OF A RUN (`ln_stR` facts, from the generated step): a started layer goes to `E_LD` (1), stays in
     `E_LD` or goes to `E_ST` (2); `E_ST` starts the encoder sub-unit and goes to `E_W` (3); the encoder goes to its
     launch state and launches its sponge request while the layer waits in `E_W`. So every run that returns to `IDLE`
     contains a launch, hence (`launch_none`) a port completion before its result cycle (`run_dn`). The first idle
     cycle after a busy one shows `done` or `fail` (`first_idle_out`: only `FE` (20) and `FAIL` (21) step to `IDLE`).
  2. `l_run_out`: two runs started at `u1` / `u2` with the same completion count `lnd` there, busy up to their first
     idle cycles `e1` / `e2` (below the bounds of `LCmdPre` / `LKAgree`), end with EQUAL register outputs (`lOutR`:
     `done`, `fail`, ...) and equal completion counts at `e1` / `e2`. Proof: each run has a last completion `d1` /
     `d2`; the side with the smaller completion index leads: the other side has a completion of that index inside
     its run (the counts agree at the start), `l_chain_loc` relates the two states after it, and the lockstep
     (`l_lock`, launch-free since a launch would delay the idle cycle past a further completion) reaches the leader's
     idle cycle; the follower cannot be idle earlier (equal states in the lockstep) and is idle there, so that is its
     first idle cycle. Failed runs and runs without captures are included (only completions are used).
-/
import IP.PQC.Proof.LayerResult

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerRun

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)

/-! ## 1. The shape of a run -/

theorem R_succ (x : Nat → LInV) (t : Nat) : R x (t + 1) = lP (R x t) (x t) := rfl

theorem st_start (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hs : x.start = true) : ln_stR s x = 1#5 := by
  simp [ln_stR, ll_isIDLE, h0, hs, vmux]

theorem st_eld (s : LSt) (x : LInV) (h1 : lr_stR s = 1#5) : ln_stR s x = 1#5 ∨ ln_stR s x = 2#5 := by
  by_cases hc : lr_cntR s = 39#6
  · right
    simp [ln_stR, ll_isIDLE, ll_isE_LD, h1, hc, vmux]
  · left
    simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M,
      ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
      ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h1, hc, vmux]

theorem st_est (s : LSt) (x : LInV) (h2 : lr_stR s = 2#5) : ln_stR s x = 3#5 := by
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, h2, vmux]

theorem enc_start (s : LSt) (x : LInV) (hI : LInv s) (h2 : lr_stR s = 2#5) :
    wer_stR (lP s x).E = 1#3 := by
  have h0 : wer_stR s.E = 0#3 := Classical.byContradiction fun c => by
    have := hI.eB c; rw [h2] at this; exact absurd this (by decide)
  show wen_stR s.E (lEncU s x) = 1#3
  simp [wen_stR, wel_isIDLE, h0, vmux, lEncU, lu_enc_0, ll_isE_ST, h2]

theorem enc_launch (e : WESt) (y : WEInV) (h1 : wer_stR e = 1#3) :
    wer_launchR (weP e y) = true ∧ wer_stR (weP e y) = 2#3 := by
  refine ⟨?_, ?_⟩
  · show wen_launchR e y = true
    simp [wen_launchR, wel_isL, h1]
  · show wen_stR e y = 2#3
    simp [wen_stR, wel_isIDLE, wel_isL, h1, vmux]

theorem ite_ne {c : Prop} [Decidable c] {a b : BitVec 5} (ha : a ≠ 0#5) (hb : b ≠ 0#5) :
    (if c then a else b) ≠ 0#5 := by
  split <;> assumption

/-- Only `FE` (20) and `FAIL` (21) step into `IDLE` from a busy state. -/
theorem st_to_idle (s : LSt) (x : LInV) (h0 : lr_stR s ≠ 0#5) (h : ln_stR s x = 0#5) :
    lr_stR s = 20#5 ∨ lr_stR s = 21#5 := by
  refine Classical.byContradiction fun c => ?_
  have h20 : (lr_stR s == 20#5) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => c (Or.inl e)
  have h21 : (lr_stR s == 21#5) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => c (Or.inr e)
  have hi : (lr_stR s == 0#5) = false := by simpa using h0
  simp only [ln_stR, ll_isIDLE, ll_isFE, ll_isFAIL, h20, h21, hi, vmux, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ite_false] at h
  refine absurd h ?_
  repeat (refine ite_ne (by decide) ?_)
  exact h0

/-- THE FIRST IDLE CYCLE AFTER A BUSY ONE SHOWS `done` OR `fail`. -/
theorem first_idle_out (s : LSt) (x : LInV) (h0 : lr_stR s ≠ 0#5) (h : lr_stR (lP s x) = 0#5) :
    lr_doneR (lP s x) = true ∨ lr_failR (lP s x) = true := by
  rcases st_to_idle s x h0 h with e | e
  · left; show ln_doneR s x = true; simp [ln_doneR, ll_isFE, e]
  · right; show ln_failR s x = true; simp [ln_failR, ll_isIDLE, ll_isFAIL, e, vmux]

theorem wait_ne0 {s : LSt} (h : lWait s) : lr_stR s ≠ 0#5 := by
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- No completion while the layer is idle (a completion comes in a wait state). -/
theorem idle_nodn (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (t : Nat) (h0 : lr_stR (R x t) = 0#5) : lDn (x t) = false := by
  cases hd : lDn (x t)
  · rfl
  · exact absurd h0 (wait_ne0 (done_wait _ _ (run_inv x F ok t).1 (ok.quiet t) hd))

/-- EVERY RUN HAS A COMPLETION: a run started at `u` (idle, `start`), busy up to its first idle cycle `e`, has a port
    completion in `(u, e)`: it passes `E_ST`, which starts the encoder, whose sponge request is launched while the layer
    waits in `E_W`; a launch without a later completion would keep the layer busy at `e` (`launch_none`). -/
theorem run_dn (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (u e : Nat) (hue : u < e) (i0 : lr_stR (R x u) = 0#5) (hs : (x u).start = true)
    (busy : ∀ t, u < t → t < e → lr_stR (R x t) ≠ 0#5) (he : lr_stR (R x e) = 0#5) :
    ∃ d, u < d ∧ d < e ∧ lDn (x d) = true := by
  have h1 : lr_stR (R x (u + 1)) = 1#5 := st_start _ _ i0 hs
  have hw : ∃ w, u < w ∧ w < e ∧ lr_stR (R x w) = 2#5 := by
    refine Classical.byContradiction fun hn => ?_
    have key : ∀ k, u + 1 + k ≤ e → lr_stR (R x (u + 1 + k)) = 1#5 := by
      intro k
      induction k with
      | zero => intro _; exact h1
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        rcases st_eld (R x (u + 1 + k)) (x (u + 1 + k)) ih' with e1 | e2
        · exact e1
        · have h2 : lr_stR (R x (u + 1 + (k + 1))) = 2#5 := e2
          rcases Nat.lt_or_ge (u + 1 + (k + 1)) e with hlt | hge
          · exact absurd ⟨_, by omega, hlt, h2⟩ hn
          · have : u + 1 + (k + 1) = e := by omega
            rw [this, he] at h2; exact absurd h2 (by decide)
    have := key (e - (u + 1)) (by omega)
    rw [show u + 1 + (e - (u + 1)) = e by omega, he] at this; exact absurd this (by decide)
  obtain ⟨w, hw1, hw2, hw3⟩ := hw
  have hI := (run_inv x F ok w).1
  have s1 : lr_stR (R x (w + 1)) = 3#5 := st_est _ _ hw3
  have es : wer_stR (R x (w + 1)).E = 1#3 := enc_start _ _ hI hw3
  have hI1 := (run_inv x F ok (w + 1)).1
  have s2 : lr_stR (R x (w + 2)) = 3#5 := l_stay_E _ _ hI1 (by rw [es]; decide)
  have hl : eL (R x (w + 2)) = true := (enc_launch _ (lEncU (R x (w + 1)) (x (w + 1))) es).1
  have hw2' : w + 2 < e := by
    rcases Nat.lt_or_ge (w + 2) e with h | h
    · exact h
    · exfalso
      rcases (show e = w + 1 ∨ e = w + 2 by omega) with q | q
      · rw [q, s1] at he; exact absurd he (by decide)
      · rw [q, s2] at he; exact absurd he (by decide)
  refine Classical.byContradiction fun hn => ?_
  have hnd : ∀ v, w + 2 ≤ v → v < e → lDn (x v) = false := fun v a b => by
    cases h : lDn (x v)
    · rfl
    · exact absurd ⟨v, by omega, b, h⟩ hn
  have := (launch_none x F ok (w + 2) e hw2' hnd he).1
  rw [hl] at this; exact absurd this (by decide)

/-! ## Completion counts -/

theorem lnd_succ (x : Nat → LInV) (t : Nat) : lnd x (t + 1) = lnd x t + (if lDn (x t) then 1 else 0) := by
  unfold lnd ltags
  rw [Sparkle.IP.PQC.Proof.SpArbiter.acc_succ, Nat.zero_add]
  cases lDn (x t) <;> simp

theorem lnd_mono (x : Nat → LInV) (a : Nat) : ∀ k, lnd x a ≤ lnd x (a + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [← Nat.add_assoc, lnd_succ]; have := lnd_mono x a k; omega

theorem lnd_le (x : Nat → LInV) {a b : Nat} (h : a ≤ b) : lnd x a ≤ lnd x b := by
  have := lnd_mono x a (b - a); rwa [Nat.add_sub_cancel' h] at this

theorem lnd_const (x : Nat → LInV) (a : Nat) : ∀ k, (∀ t, a ≤ t → t < a + k → lDn (x t) = false) →
    lnd x (a + k) = lnd x a
  | 0 => fun _ => rfl
  | k + 1 => fun h => by
    rw [← Nat.add_assoc, lnd_succ, h (a + k) (by omega) (by omega), lnd_const x a k (fun t u v => h t u (by omega))]
    rfl

theorem lnd_const' (x : Nat → LInV) {a b : Nat} (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → lDn (x t) = false) :
    lnd x b = lnd x a := by
  have := lnd_const x a (b - a) (fun t u v => h t u (by omega)); rwa [Nat.add_sub_cancel' hab] at this

theorem lnd_at (x : Nat → LInV) : ∀ T m, m < lnd x T → ∃ p, p < T ∧ lDn (x p) = true ∧ lnd x p = m := by
  intro T
  induction T with
  | zero => intro m h; simp [lnd, ltags, Sparkle.IP.PQC.Proof.SpArbiter.acc] at h
  | succ T ih =>
    intro m h
    rw [lnd_succ] at h
    by_cases hm : m < lnd x T
    · obtain ⟨p, a, b, c⟩ := ih m hm; exact ⟨p, by omega, b, c⟩
    · cases hd : lDn (x T)
      · rw [hd] at h; simp at h; omega
      · rw [hd] at h; simp at h; exact ⟨T, by omega, hd, by omega⟩

/-! ## 2. Two runs, start to result -/

theorem lcmdpre_symm {x1 x2 : Nat → LInV} {B1 B2 : Nat} (h : LCmdPre x1 x2 B1 B2) : LCmdPre x2 x1 B2 B1 :=
  fun T2 T1 a b => (h T1 T2 b a).symm

theorem lkagree_symm {x1 x2 : Nat → LInV} {B1 B2 : Nat} (h : LKAgree x1 x2 B1 B2) : LKAgree x2 x1 B2 B1 :=
  fun t2 t1 a b c2 c1 hn ha => (h t1 t2 b a c1 c2 hn.symm ha.symm).symm

set_option maxHeartbeats 1000000 in
/-- ONE SIDE LEADS: the first run's last completion `d1` (index `lnd x1 d1`) has a counterpart in the second run's
    run (the second run has more completions by its idle cycle, and the counts agree at the starts): from there the
    two runs are in lockstep up to the first run's idle cycle, which is the second run's first idle cycle. -/
theorem l_run_half (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) (hk : LKAgree x1 x2 B1 B2)
    (u1 e1 u2 e2 d1 : Nat) (he1 : e1 ≤ B1) (he2 : e2 ≤ B2)
    (hud1 : u1 < d1) (hde1 : d1 < e1) (hd1 : lDn (x1 d1) = true) (hlast : ∀ t, d1 < t → t < e1 → lDn (x1 t) = false)
    (busy1 : ∀ t, u1 < t → t < e1 → lr_stR (R x1 t) ≠ 0#5) (id1 : lr_stR (R x1 e1) = 0#5)
    (hue2 : u2 < e2) (i2 : lr_stR (R x2 u2) = 0#5) (busy2 : ∀ t, u2 < t → t < e2 → lr_stR (R x2 t) ≠ 0#5)
    (id2 : lr_stR (R x2 e2) = 0#5) (hn : lnd x1 u1 = lnd x2 u2) (hlt : lnd x1 d1 < lnd x2 e2) :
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
  -- the second run is not idle before `p + (e1 - d1)`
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
  refine ⟨lout_L hL, ?_⟩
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

/-- TWO RUNS, START TO RESULT: runs started at `u1` / `u2` (idle, `start`) with equal completion counts there, busy up
    to their first idle cycles `e1` / `e2` (within the bounds of `LCmdPre` / `LKAgree`), end with EQUAL register outputs
    (`lOutR`: `done`, `fail`, `rdOk`, root, ...) and equal completion counts. Failed runs and runs without captures
    are included. -/
theorem l_run_out (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) (hk : LKAgree x1 x2 B1 B2)
    (u1 e1 u2 e2 : Nat) (he1 : e1 ≤ B1) (he2 : e2 ≤ B2)
    (hue1 : u1 < e1) (i1 : lr_stR (R x1 u1) = 0#5) (s1 : (x1 u1).start = true)
    (busy1 : ∀ t, u1 < t → t < e1 → lr_stR (R x1 t) ≠ 0#5) (id1 : lr_stR (R x1 e1) = 0#5)
    (hue2 : u2 < e2) (i2 : lr_stR (R x2 u2) = 0#5) (s2 : (x2 u2).start = true)
    (busy2 : ∀ t, u2 < t → t < e2 → lr_stR (R x2 t) ≠ 0#5) (id2 : lr_stR (R x2 e2) = 0#5)
    (hn : lnd x1 u1 = lnd x2 u2) :
    lOutR (R x1 e1) = lOutR (R x2 e2) ∧ lnd x1 e1 = lnd x2 e2 := by
  -- the last completion of each run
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
  · exact l_run_half x1 x2 F ok1 ok2 B1 B2 hext hk u1 e1 u2 e2 d1 he1 he2 a1 b1 c1 f1 busy1 id1 hue2 i2 busy2 id2 hn h
  · have h' : lnd x2 d2 < lnd x1 e1 := by omega
    obtain ⟨o, l⟩ := l_run_half x2 x1 F ok2 ok1 B2 B1 (lcmdpre_symm hext) (lkagree_symm hk) u2 e2 u1 e1 d2 he2 he1
      a2 b2 c2 f2 busy2 id2 hue1 i1 busy1 id1 hn.symm h'
    exact ⟨o.symm, l.symm⟩

end Sparkle.IP.PQC.Proof.LayerRun

#print axioms Sparkle.IP.PQC.Proof.LayerRun.st_to_idle
#print axioms Sparkle.IP.PQC.Proof.LayerRun.first_idle_out
#print axioms Sparkle.IP.PQC.Proof.LayerRun.run_dn
#print axioms Sparkle.IP.PQC.Proof.LayerRun.l_run_half
#print axioms Sparkle.IP.PQC.Proof.LayerRun.l_run_out
