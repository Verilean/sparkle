/-
  IP.PQC.Proof.DigRun — ONE DIGEST RUN, start to result, for any input stream with the run contract `RunOK`, and two
  runs compared (notes/pqc/shared-sponge.md, section 15.20, item 2).

  The digest (`digestHWPortMem`): `start` while idle -> OL (1) -> OW (2) -> [port `done`] RL (3) -> RW (4) -> [port
  `done`] RD (5) -> FE (6) (accepted) / FAIL (7) (cap reached) / RL (retry); FE / FAIL -> IDLE. `foundR` / `failR` are
  cleared by the accepted `start` and set by FE / FAIL, so they become visible on the first idle cycle and stay until
  the next `start`.
  * Value-level step facts (`fo_step`, `fa_step` by `rfl`; `d_st0` .. `d_st7` from the generated step):
    `d_busy_idle`: from a busy state the digest becomes idle only from FE / FAIL; `d_ff`: in every run, while busy,
    `found` = `fail` = false; `found_fn`: the unit's `found` / `fail` outputs ARE the two registers of its state.
  * With `RunOK` (`d_idle_q`): while idle no request runs, no launch, no port `done`.
  * A run `u .. e` (idle with `start` at `u`, busy over `u + 1 .. e - 1`, idle at `e`): `run_has_done` (it contains
    a port `done`: OL / OW cannot be left without one), `last_done` (its last `done` `d`), `after_last` (after `d`
    neither idle nor a launch before `e`: a launch would open a window that only a `done` closes).
  * `d_run_out` (TWO RUNS, generic in two input streams with `RunOK` and `DCmdPre` up to the bounds `B1 >= e1`,
    `B2 >= e2`): runs with equal `ndone` at their starts end with the SAME STATE at their first idle cycles `e1` / `e2`
    (so the same `found` / `fail`, and all 18 outputs) and equal `ndone`. Proof: the side whose last `done` has the
    smaller rank leads; the other side has a `done` of that rank inside its run (`ndone_hit`); `d_chain_loc` gives
    equal states after the two; the leader's stretch to its idle cycle is launch-free and busy, so `d_after` runs the
    two in lockstep; the follower is busy there and idle at its end, so that end is its first idle cycle.
  This is the argument of `top_digest_result_loc` (DigestLoc) for two arbitrary runs; it uses only the digest's own
  history (`ndone` at the starts) and its idle commands up to the result cycles.
-/
import IP.PQC.Proof.DigestLoc

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigRun

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.DigestResult Sparkle.IP.PQC.Proof.DigestLoc
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)

set_option maxHeartbeats 4000000

/-! ## 1. Step facts -/

/-- `foundR` of a state. -/
abbrev dFo (s : DSt) : Bool := s.L.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `failR` of a state. -/
abbrev dFa (s : DSt) : Bool := s.L.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem fo_step (s : DSt) (x : DInV) :
    dFo (dPhi s x) = (if (dSt s == 0#3 && x.start) then false else if dSt s == 6#3 then true else dFo s) := rfl
theorem fa_step (s : DSt) (x : DInV) :
    dFa (dPhi s x) = (if (dSt s == 0#3 && x.start) then false else if dSt s == 7#3 then true else dFa s) := rfl

theorem st_eq (s : DSt) (x : DInV) : dSt (dPhi s x) =
    (dStep s.L x.start x.loadEn x.loadData x.bIn x.attemptCap x.rdy x.ov x.ob x.dn s.D).1 := rfl

theorem d_st0 (s : DSt) (x : DInV) (h : dSt s = 0#3) : dSt (dPhi s x) = if x.start then 1#3 else 0#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp only [dStep, vmux, h]; cases x.start <;> simp
theorem d_st1 (s : DSt) (x : DInV) (h : dSt s = 1#3) : dSt (dPhi s x) = 2#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp [dStep, vmux, h]
theorem d_st2 (s : DSt) (x : DInV) (h : dSt s = 2#3) : dSt (dPhi s x) = if x.dn then 3#3 else 2#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp only [dStep, vmux, h]; cases x.dn <;> simp
theorem d_st3 (s : DSt) (x : DInV) (h : dSt s = 3#3) : dSt (dPhi s x) = 4#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp [dStep, vmux, h]
theorem d_st4 (s : DSt) (x : DInV) (h : dSt s = 4#3) : dSt (dPhi s x) = if x.dn then 5#3 else 4#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp only [dStep, vmux, h]; cases x.dn <;> simp

theorem v673 (b c : Bool) : vmux b 6#3 (vmux c 7#3 3#3) ≠ 0#3 := by cases b <;> cases c <;> decide

theorem d_st5 (s : DSt) (x : DInV) (h : dSt s = 5#3) : dSt (dPhi s x) ≠ 0#3 := by
  rcases s with ⟨⟨st, L⟩, C, M, D⟩
  simp only [dSt] at h
  subst h
  rw [st_eq]
  exact v673 _ _
theorem d_st6 (s : DSt) (x : DInV) (h : dSt s = 6#3) : dSt (dPhi s x) = 0#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp [dStep, vmux, h]
theorem d_st7 (s : DSt) (x : DInV) (h : dSt s = 7#3) : dSt (dPhi s x) = 0#3 := by
  rw [st_eq]; simp only [dSt] at h
  simp [dStep, vmux, h]

theorem bv3_cases (v : BitVec 3) : v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  revert v; decide

/-- From a busy state the digest becomes idle only from FE (6) or FAIL (7). -/
theorem d_busy_idle (s : DSt) (x : DInV) (h : dSt s ≠ 0#3) (h0 : dSt (dPhi s x) = 0#3) :
    dSt s = 6#3 ∨ dSt s = 7#3 := by
  rcases bv3_cases (dSt s) with e | e | e | e | e | e | e | e
  · exact absurd e h
  · rw [d_st1 s x e] at h0; exact absurd h0 (by decide)
  · rw [d_st2 s x e] at h0; split at h0 <;> exact absurd h0 (by decide)
  · rw [d_st3 s x e] at h0; exact absurd h0 (by decide)
  · rw [d_st4 s x e] at h0; split at h0 <;> exact absurd h0 (by decide)
  · exact absurd h0 (d_st5 s x e)
  · exact Or.inl e
  · exact Or.inr e

/-- IN EVERY RUN, while the digest is busy, `found` and `fail` are clear (any inputs). -/
theorem d_ff (x : Nat → DInV) : ∀ t, dSt (R x t) ≠ 0#3 → dFo (R x t) = false ∧ dFa (R x t) = false
  | 0 => fun h => absurd rfl h
  | t + 1 => fun h => by
    show dFo (dPhi (R x t) (x t)) = false ∧ dFa (dPhi (R x t) (x t)) = false
    change dSt (dPhi (R x t) (x t)) ≠ 0#3 at h
    rw [fo_step, fa_step]
    by_cases h0 : dSt (R x t) = 0#3
    · rw [d_st0 _ _ h0] at h
      have hs : (x t).start = true := by cases q : (x t).start <;> simp_all
      simp [h0, hs]
    · have n6 : dSt (R x t) ≠ 6#3 := fun e => h (d_st6 _ _ e)
      have n7 : dSt (R x t) ≠ 7#3 := fun e => h (d_st7 _ _ e)
      have e0 : (dSt (R x t) == 0#3) = false := by simpa using h0
      have e6 : (dSt (R x t) == 6#3) = false := by simpa using n6
      have e7 : (dSt (R x t) == 7#3) = false := by simpa using n7
      rw [e0, e6, e7]
      simpa using d_ff x t h0

/-- The unit's `found` / `fail` outputs are the two registers of its state. -/
theorem found_fn {dom : DomainConfig} (i : DIn dom) (t : Nat) :
    (dU i).found.val t = dFo (dState i t) ∧ (dU i).fail.val t = dFa (dState i t) := by
  have h := d_out_fn i t
  have h3 := congrArg (fun p => p.2.2.1) h
  have h4 := congrArg (fun p => p.2.2.2.1) h
  simp only [dOuts] at h3 h4
  refine ⟨h3.trans ?_, h4.trans ?_⟩ <;> rfl

/-! ## 2. With the run contract -/

section Run

variable {x : Nat → DInV} {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

theorem inv_of (ok : RunOK x F) : ∀ t, InvD (R x t) := run_inv x (fun t h => (ok.quiet t h).2)

/-- While idle: no request runs, no launch, no port `done`. -/
theorem d_idle_q (ok : RunOK x F) (t : Nat) (h : dSt (R x t) = 0#3) :
    dOpRun (R x t) = false ∧ dLaunch (R x t) = false ∧ (x t).dn = false := by
  have hI := inv_of ok t
  have hop : dOpRun (R x t) = false := by
    cases q : dOpRun (R x t)
    · rfl
    · exact absurd h (wait_st0 _ (hI.2 q))
  have hla : dLaunch (R x t) = false := by
    cases q : dLaunch (R x t)
    · rfl
    · rcases (hI.1 q).1 with e | e <;> rw [e] at h <;> exact absurd h (by decide)
  exact ⟨hop, hla, (ok.quiet t hop).2⟩

theorem ndone_succ (x : Nat → DInV) (t : Nat) : ndone x (t + 1) = ndone x t + (if (x t).dn then 1 else 0) := by
  unfold ndone; rw [acc_step]; cases (x t).dn <;> simp

theorem ndone_flat (x : Nat → DInV) (a : Nat) : ∀ n, (∀ t, a ≤ t → t < a + n → (x t).dn = false) →
    ndone x (a + n) = ndone x a
  | 0, _ => rfl
  | n + 1, h => by
    rw [← Nat.add_assoc, ndone_succ, h (a + n) (by omega) (by omega), ndone_flat x a n (fun t p q => h t p (by omega))]
    rfl

theorem ndone_flat' (x : Nat → DInV) {a b : Nat} (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → (x t).dn = false) :
    ndone x b = ndone x a := by
  have := ndone_flat x a (b - a) (fun t p q => h t p (by omega)); rwa [Nat.add_sub_cancel' hab] at this

theorem ndone_mono (x : Nat → DInV) (a : Nat) : ∀ n, ndone x a ≤ ndone x (a + n)
  | 0 => Nat.le_refl _
  | n + 1 => by rw [← Nat.add_assoc, ndone_succ]; have := ndone_mono x a n; omega

theorem ndone_mono' (x : Nat → DInV) {a b : Nat} (h : a ≤ b) : ndone x a ≤ ndone x b := by
  have := ndone_mono x a (b - a); rwa [Nat.add_sub_cancel' h] at this

/-- A `done` of each rank between two counts. -/
theorem ndone_hit (x : Nat → DInV) (a j : Nat) : ∀ n, ndone x a ≤ j → j < ndone x (a + n) →
    ∃ p, a ≤ p ∧ p < a + n ∧ (x p).dn = true ∧ ndone x p = j
  | 0, h1, h2 => by rw [Nat.add_zero] at h2; omega
  | n + 1, h1, h2 => by
    by_cases hj : j < ndone x (a + n)
    · obtain ⟨p, a1, a2, a3, a4⟩ := ndone_hit x a j n h1 hj
      exact ⟨p, a1, by omega, a3, a4⟩
    · rw [← Nat.add_assoc, ndone_succ] at h2
      cases q : (x (a + n)).dn
      · rw [q] at h2; simp at h2; omega
      · rw [q] at h2; simp at h2
        exact ⟨a + n, by omega, by omega, q, by omega⟩

theorem wait_hold (x : Nat → DInV) (a : Nat) (hw : dWaitR (R x a).L) : ∀ n,
    (∀ t, a ≤ t → t < a + n → (x t).dn = false) → dWaitR (R x (a + n)).L
  | 0, _ => hw
  | n + 1, h => by
    rw [← Nat.add_assoc]
    exact d_wait_step _ _ (wait_hold x a hw n (fun t p q => h t p (by omega))) (h (a + n) (by omega) (by omega))

/-- A run `u .. e` (idle with `start` at `u`, busy in between, idle at `e`). -/
structure DRun (x : Nat → DInV) (u e : Nat) : Prop where
  lt : u < e
  idle0 : dSt (R x u) = 0#3
  start : (x u).start = true
  busy : ∀ t, u < t → t < e → dSt (R x t) ≠ 0#3
  idle1 : dSt (R x e) = 0#3

/-- EVERY RUN CONTAINS A PORT `done` (OL / OW are left only through one). -/
theorem run_has_done {u e : Nat} (r : DRun x u e) : ∃ d, u < d ∧ d < e ∧ (x d).dn = true := by
  apply Classical.byContradiction
  intro hno
  have hn : ∀ t, u < t → t < e → (x t).dn = false := fun t a b => by
    cases q : (x t).dn
    · rfl
    · exact absurd ⟨t, a, b, q⟩ hno
  have h1 : dSt (R x (u + 1)) = 1#3 := by
    show dSt (dPhi (R x u) (x u)) = 1#3
    rw [d_st0 _ _ r.idle0, r.start]; rfl
  have key : ∀ n, u + 1 + n ≤ e → dSt (R x (u + 1 + n)) = 1#3 ∨ dSt (R x (u + 1 + n)) = 2#3 := by
    intro n
    induction n with
    | zero => intro _; exact Or.inl h1
    | succ n ih =>
      intro hn'
      rw [← Nat.add_assoc]
      show dSt (dPhi (R x (u + 1 + n)) (x (u + 1 + n))) = 1#3 ∨ dSt (dPhi (R x (u + 1 + n)) (x (u + 1 + n))) = 2#3
      rcases ih (by omega) with e1 | e2
      · exact Or.inr (d_st1 _ _ e1)
      · rw [d_st2 _ _ e2, hn _ (by omega) (by omega)]; exact Or.inr rfl
  have := key (e - (u + 1)) (by have := r.lt; omega)
  rw [show u + 1 + (e - (u + 1)) = e by have := r.lt; omega, r.idle1] at this
  rcases this with c | c <;> exact absurd c (by decide)

/-- The last port `done` of a run. -/
theorem last_done {u e : Nat} (r : DRun x u e) :
    ∃ d, u < d ∧ d < e ∧ (x d).dn = true ∧ ∀ v, d < v → v < e → (x v).dn = false := by
  obtain ⟨d0, a0, b0, c0⟩ := run_has_done r
  have hpos : 0 < ndone x e := by
    have m := ndone_mono' x (show d0 + 1 ≤ e by omega)
    rw [ndone_succ, c0] at m; simp at m; omega
  obtain ⟨p, hp, hpd, -, hpf⟩ := ndone_last x e (ndone x e - 1) (by omega)
  have hle : d0 ≤ p := by
    apply Classical.byContradiction; intro c
    rw [hpf d0 (by omega) b0] at c0; exact absurd c0 (by decide)
  exact ⟨p, by omega, hp, hpd, hpf⟩

/-- After the last `done`, up to the run's idle cycle: busy and no launch. -/
theorem after_last (ok : RunOK x F) {u e d : Nat} (r : DRun x u e) (hud : u < d) (hde : d < e)
    (hlast : ∀ v, d < v → v < e → (x v).dn = false) :
    ∀ j, j < e - d - 1 → dSt (R x (d + 1 + j)) ≠ 0#3 ∧ dLaunch (R x (d + 1 + j)) = false := by
  intro j hj
  refine ⟨r.busy _ (by omega) (by omega), ?_⟩
  cases hl : dLaunch (R x (d + 1 + j))
  · rfl
  · exfalso
    have hI := inv_of ok (d + 1 + j)
    have hop := (hI.1 hl).2.1
    have hdn := (ok.quiet _ hop).2
    have hw := (d_launch_step _ _ hI hl hdn).1
    have hw' := wait_hold x (d + 1 + j + 1) hw (e - (d + 1 + j + 1)) (fun t p q => hlast t (by omega) (by omega))
    rw [show d + 1 + j + 1 + (e - (d + 1 + j + 1)) = e by omega] at hw'
    exact wait_st0 _ hw' r.idle1

/-- No request runs just after a port `done`. -/
theorem op_after (ok : RunOK x F) (d : Nat) (hd : (x d).dn = true) : dOpRun (R x (d + 1)) = false := by
  have hrun : dOpRun (R x d) = true := by
    cases h : dOpRun (R x d)
    · rw [(ok.quiet d h).2] at hd; exact absurd hd (by simp)
    · rfl
  have hla : dLaunch (R x d) = false := by
    cases q : dLaunch (R x d)
    · rfl
    · rw [((inv_of ok d).1 q).2.1] at hrun; exact absurd hrun (by decide)
  show dOpRun (dPhi (R x d) (x d)) = false
  rw [d_opRun_step, hla, hd]; rfl

end Run

/-! ## 3. Two runs -/

theorem dcmdpre_symm {x1 x2 : Nat → DInV} {B1 B2 : Nat} (h : DCmdPre x1 x2 B1 B2) : DCmdPre x2 x1 B2 B1 :=
  fun T2 T1 a b => (h T1 T2 b a).symm

section Two

variable {x1 x2 : Nat → DInV} {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

theorem d_run_half (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) {B1 B2 : Nat} (hc : DCmdPre x1 x2 B1 B2)
    {u1 e1 u2 e2 : Nat} (r1 : DRun x1 u1 e1) (r2 : DRun x2 u2 e2) (hb1 : e1 ≤ B1) (hb2 : e2 ≤ B2)
    (hn : ndone x1 u1 = ndone x2 u2) {d1 d2 : Nat} (a1 : u1 < d1) (b1 : d1 < e1) (c1 : (x1 d1).dn = true)
    (f1 : ∀ v, d1 < v → v < e1 → (x1 v).dn = false) (a2 : u2 < d2) (b2 : d2 < e2) (c2 : (x2 d2).dn = true)
    (hle : ndone x1 d1 ≤ ndone x2 d2) :
    R x1 e1 = R x2 e2 ∧ ndone x1 e1 = ndone x2 e2 := by
  -- a `done` of the same rank inside the second run
  have m1 := ndone_mono' x1 (show u1 ≤ d1 by omega)
  have hlt : ndone x1 d1 < ndone x2 (u2 + (d2 + 1 - u2)) := by
    rw [show u2 + (d2 + 1 - u2) = d2 + 1 by omega, ndone_succ, c2]; simp; omega
  obtain ⟨p, p1, p2, p3, p4⟩ := ndone_hit x2 u2 (ndone x1 d1) (d2 + 1 - u2) (by omega) hlt
  have hpu : u2 < p := by
    rcases Nat.eq_or_lt_of_le p1 with e | e
    · subst e; rw [(d_idle_q ok2 u2 r2.idle0).2.2] at p3; exact absurd p3 (by decide)
    · exact e
  obtain ⟨heq, -, -, -⟩ := d_chain_loc x1 x2 F ok1 ok2 B1 B2 hc d1 p (by omega) (by omega) c1 p3 p4.symm
  have hop := op_after ok1 d1 c1
  have hal := after_last ok1 r1 a1 b1 f1
  have lock : ∀ k, k ≤ e1 - d1 - 1 → R x1 (d1 + 1 + k) = R x2 (p + 1 + k) ∧ dOpRun (R x1 (d1 + 1 + k)) = false :=
    fun k hk => d_after x1 x2 F ok1 ok2 (d1 + 1) (p + 1) heq hop k (fun j hj => hal j (by omega))
  have hK1 : d1 + 1 + (e1 - d1 - 1) = e1 := by omega
  obtain ⟨eK, -⟩ := lock (e1 - d1 - 1) (Nat.le_refl _)
  rw [hK1] at eK
  -- the end of the lockstep is the second run's idle cycle
  have he2 : p + 1 + (e1 - d1 - 1) = e2 := by
    rcases Nat.lt_trichotomy (p + 1 + (e1 - d1 - 1)) e2 with q | q | q
    · exfalso; have := r2.busy (p + 1 + (e1 - d1 - 1)) (by omega) q; rw [← eK] at this; exact this r1.idle1
    · exact q
    · exfalso
      obtain ⟨ek, -⟩ := lock (e2 - p - 1) (by omega)
      rw [show p + 1 + (e2 - p - 1) = e2 by omega] at ek
      have := hal (e2 - p - 1) (by omega)
      rw [ek] at this; exact this.1 r2.idle1
  refine ⟨by rw [eK, he2], ?_⟩
  -- the counts
  have n1 : ndone x1 e1 = ndone x1 d1 + 1 := by
    rw [ndone_flat' x1 (show d1 + 1 ≤ e1 by omega) (fun t a b => f1 t (by omega) b), ndone_succ, c1]; rfl
  have n2 : ndone x2 e2 = ndone x2 p + 1 := by
    rw [ndone_flat' x2 (show p + 1 ≤ e2 by omega) (fun t a b => ?_), ndone_succ, p3]
    · rfl
    · obtain ⟨ek, ok'⟩ := lock (t - (p + 1)) (by omega)
      rw [ek, show p + 1 + (t - (p + 1)) = t by omega] at ok'
      exact (ok2.quiet t ok').2
  rw [n1, n2, p4]

/-- TWO DIGEST RUNS with equal `ndone` at their starts end with the SAME STATE at their first idle cycles and equal
    `ndone` there (idle commands compared only up to `B1 >= e1`, `B2 >= e2`). -/
theorem d_run_out (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) {B1 B2 : Nat} (hc : DCmdPre x1 x2 B1 B2)
    {u1 e1 u2 e2 : Nat} (r1 : DRun x1 u1 e1) (r2 : DRun x2 u2 e2) (hb1 : e1 ≤ B1) (hb2 : e2 ≤ B2)
    (hn : ndone x1 u1 = ndone x2 u2) :
    R x1 e1 = R x2 e2 ∧ ndone x1 e1 = ndone x2 e2 := by
  obtain ⟨d1, a1, b1, c1, f1⟩ := last_done r1
  obtain ⟨d2, a2, b2, c2, f2⟩ := last_done r2
  by_cases hle : ndone x1 d1 ≤ ndone x2 d2
  · exact d_run_half ok1 ok2 hc r1 r2 hb1 hb2 hn a1 b1 c1 f1 a2 b2 c2 hle
  · obtain ⟨e, n⟩ := d_run_half ok2 ok1 (dcmdpre_symm hc) r2 r1 hb2 hb1 hn.symm a2 b2 c2 f2 a1 b1 c1 (by omega)
    exact ⟨e.symm, n.symm⟩

end Two

end Sparkle.IP.PQC.Proof.DigRun

#print axioms Sparkle.IP.PQC.Proof.DigRun.d_busy_idle
#print axioms Sparkle.IP.PQC.Proof.DigRun.d_ff
#print axioms Sparkle.IP.PQC.Proof.DigRun.found_fn
#print axioms Sparkle.IP.PQC.Proof.DigRun.d_idle_q
#print axioms Sparkle.IP.PQC.Proof.DigRun.ndone_hit
#print axioms Sparkle.IP.PQC.Proof.DigRun.run_has_done
#print axioms Sparkle.IP.PQC.Proof.DigRun.last_done
#print axioms Sparkle.IP.PQC.Proof.DigRun.after_last
#print axioms Sparkle.IP.PQC.Proof.DigRun.d_run_out
