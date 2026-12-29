/-
  IP.PQC.Proof.Bpre8 — the digest part of `BPre` (`BPre8`, the transitions out of `D_W`) DISCHARGED, given that the
  dedicated sequencer reads a dedicated digest unit the way the top reads its own (`DigOK`), and the two digests are
  given the same idle commands up to the bounds (`DCmdPre`) (notes/pqc/shared-sponge.md, section 15.20).

  1. WHAT DECIDES THE BRANCH. In the top, `D_W` (8) steps to 9 on `dig.found`, else to 19 on `dig.fail`, else stays
     (`stNext8`, `st8`); `D_W` is entered only from `D_S` (7), which steps to 8 unconditionally (`stNext_8_in`, `st7`).
     The digest instance read there is started by `isD_S` = (`stR` == 7) and its `found` / `fail` outputs are the two
     registers of its state (TopDigView, TopDigRun: `top_df`, `top_dstart`). THE CONDITION ON A SEQUENCER `W` AND A
     DIGEST INPUT STREAM `x` (`DigOK W x`): the digest is started exactly at state 7, and `W.df` / `W.dfl` are the
     `found` / `fail` registers of the digest run on `x`. `top_digOK`: the top satisfies it with its own digest.
  2. THE RUNS IN THE SEQUENCER (any `W` with `SeqOK`, `x` with `DigOK` and `RunOK`). `dig_inv`: outside `D_W` the
     digest is idle; in `D_W` it is busy or shows `found` / `fail` (the registers are cleared by the `start` at 7 and
     set only on entering idle, `d_ff`). `run8`: the run ending with the transition out of `D_W` at `c` starts at the
     entry `u` (state 7, digest idle, `start`), is busy over `u + 1 .. c - 1` and idle at `c` (`DRun x u c`; the
     sequencer leaves `D_W` at the digest's first idle cycle). `nd_entry`: between the previous transition out of
     `D_W` (or reset) and the entry the digest is idle, so no port `done`: `ndone` at the entry = `ndone` at the
     previous exit (0 for the first run).
  3. THE INDUCTION OVER THE EXITS (`exits8`, two configurations, strong induction on the exit index `k`), using only
     the EARLIER exits: at the `k`-th exits `c1 < B1` / `c2 < B2` the `ndone` at the entries agree (the previous exits'
     `ndone`, induction hypothesis, or 0); `DigRun.d_run_out` with the idle commands compared only up to `c1` / `c2`
     (`DCmdPre` localized to the current exit) gives the SAME DIGEST STATE at `c1` / `c2`, so the same `found` /
     `fail`, so (`DigOK`) the same `df` / `dfl`, so the same transition; and equal `ndone` at `c1` / `c2` for the next
     run. No sequencer history, no `LCmdPre`, no `EPre` and no other branch outcome is used: the digest's outcome
     depends only on its idle commands and its own sponge responses, and the transition decided by the current
     result is not assumed. `bpre8_of`: `BPre8` up to the bounds. `bpre8_ext`: dedicated `W` with a dedicated digest
     `xD` on its own sponge (`DedWired`, `Svc.OK`, `SvcOrdered`, same `F`) vs the top: `BPre8` from `DigOK W xD` and
     `DCmdPre xD (inAt (iD x))` up to the bounds.
  4. THE FORMS WITH `BPre` REMOVED (`bpre_ext_d`, `top_layer_chain_d`, `layer_outcome_d`, `top_layer_chain_elive_d`):
     the hypotheses on outcomes are gone; what remains is `EPre`, `LCmdPre`, `DCmdPre` and the explicit model
     conditions `LyOK W`, `DigOK W xD` (with the dedicated digest's sponge contract).
-/
import IP.PQC.Proof.TopDigRun
import IP.PQC.Proof.Bpre17

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.Bpre8

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt dPhi RunOK ndone dSt)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre dcmdpre_mono)
open Sparkle.IP.PQC.Proof.DigRun

/-- The digest's run on inputs `x`. -/
abbrev DR (x : Nat → DInV) (t : Nat) : DSt := Sparkle.IP.PQC.Proof.DigestModel.R x t

/-! ## 1. The condition, and the top -/

/-- THE CONDITION ON A SEQUENCER AND A DIGEST INPUT STREAM: the digest is started exactly in `D_S` (7), and the
    sequencer's `dig.found` / `dig.fail` are the `found` / `fail` registers of the digest run on `x`. -/
structure DigOK (W : SeqW) (x : Nat → DInV) : Prop where
  start : ∀ t, (x t).start = (W.st t == 7#5)
  fo : ∀ t, W.df t = dFo (DR x t)
  fa : ∀ t, W.dfl t = dFa (DR x t)

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.TopDigRun
open Sparkle.IP.PQC.Proof.TopDigView (iD)
variable {dom : DomainConfig}

/-- The top satisfies `DigOK` with its own digest instance. -/
theorem top_digOK (x : TIn dom) : DigOK (topW x) (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) :=
  ⟨top_dstart x, fun t => (top_df x t).1, fun t => (top_df x t).2⟩
end Top

/-! ## 2. The sequencer at `D_S` / `D_W` -/

theorem ite_split {α : Type} {c : Prop} [Decidable c] {v w z : α} (h : (if c then v else w) = z) :
    (c ∧ v = z) ∨ (¬c ∧ w = z) := by
  by_cases hc : c
  · have e : (if c then v else w) = v := by simp [hc]
    rw [e] at h; exact Or.inl ⟨hc, h⟩
  · have e : (if c then v else w) = w := by simp [hc]
    rw [e] at h; exact Or.inr ⟨hc, h⟩

/-- `D_W` is entered only from `D_S` (any command lets). -/
theorem stNext_8_in (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 8#5) : s = 7#5 ∨ s = 8#5 := by
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simpa using hc)))
  exact Or.inr hx

theorem stNext8 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 8#5 sw false false false false false kd se df dfl fd cp ld lf l2 false =
      (if df then 9#5 else if dfl then 19#5 else 8#5) := by
  cases df <;> cases dfl <;> rfl

theorem stNext7 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 7#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = 8#5 := rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem st8 (h : SeqOK W kx lx) (t : Nat) (h8 : W.st t = 8#5) :
    W.st (t + 1) = (if W.df t then 9#5 else if W.dfl t then 19#5 else 8#5) := by
  rw [g_st_step h t (by rw [h8]; decide) (by rw [h8]; decide), h8, stNext8]

theorem st7 (h : SeqOK W kx lx) (t : Nat) (h7 : W.st t = 7#5) : W.st (t + 1) = 8#5 := by
  rw [g_st_step h t (by rw [h7]; decide) (by rw [h7]; decide), h7, stNext7]

theorem st_into8 (h : SeqOK W kx lx) (t : Nat) (hn : W.st t ≠ 8#5) (h8 : W.st (t + 1) = 8#5) : W.st t = 7#5 := by
  rw [h.step] at h8
  rcases stNext_8_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8 with e | e
  · exact e
  · exact absurd e hn

theorem out8_ne {d f : Bool} (h : (if d then 9#5 else if f then 19#5 else 8#5) ≠ 8#5) : d = true ∨ f = true := by
  cases d <;> cases f <;> simp_all

theorem isOut8 {c : Nat} (hc : isOutS 8#5 W c = true) : W.st c = 8#5 ∧ W.st (c + 1) ≠ 8#5 := by
  simp only [isOutS, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  exact ⟨hc.1, fun e => hc.2 (e.trans hc.1.symm)⟩

variable {x : Nat → DInV} {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE DIGEST IN THE SEQUENCER: outside `D_W` the digest is idle; in `D_W` it is busy or shows `found` / `fail`. -/
theorem dig_inv (h : SeqOK W kx lx) (hd : DigOK W x) : ∀ t,
    (W.st t ≠ 8#5 → dSt (DR x t) = 0#3) ∧ (W.st t = 8#5 → dSt (DR x t) ≠ 0#3 ∨ W.df t = true ∨ W.dfl t = true)
  | 0 => ⟨fun _ => rfl, fun e => by rw [h.st0] at e; exact absurd e (by decide)⟩
  | t + 1 => by
    obtain ⟨iA, iB⟩ := dig_inv h hd t
    have hstep : DR x (t + 1) = dPhi (DR x t) (x t) := rfl
    refine ⟨fun hn => ?_, fun h8 => ?_⟩
    · by_cases ht : W.st t = 8#5
      · have hx := st8 h t ht
        rw [hx] at hn
        have hdf := out8_ne hn
        have i0 : dSt (DR x t) = 0#3 := Classical.byContradiction fun c => by
          obtain ⟨a, b⟩ := d_ff x t c
          rcases hdf with q | q
          · rw [hd.fo t, a] at q; exact absurd q (by decide)
          · rw [hd.fa t, b] at q; exact absurd q (by decide)
        rw [hstep, d_st0 _ _ i0, hd.start t, ht]; rfl
      · have i0 := iA ht
        have n7 : W.st t ≠ 7#5 := fun e => hn (st7 h t e)
        rw [hstep, d_st0 _ _ i0, hd.start t]
        simp [n7]
    · by_cases ht : W.st t = 8#5
      · have hx := st8 h t ht
        rw [h8] at hx
        have hdf : W.df t = false ∧ W.dfl t = false := by
          revert hx; cases W.df t <;> cases W.dfl t <;> decide
        have hb : dSt (DR x t) ≠ 0#3 := by
          rcases iB ht with q | q | q
          · exact q
          · rw [hdf.1] at q; exact absurd q (by decide)
          · rw [hdf.2] at q; exact absurd q (by decide)
        by_cases h0 : dSt (DR x (t + 1)) = 0#3
        · right
          rw [hstep] at h0
          have e0 : (dSt (DR x t) == 0#3) = false := by simpa using hb
          rcases d_busy_idle _ _ hb h0 with q | q
          · left; rw [hd.fo, hstep, fo_step, e0]; simp [q]
          · right; rw [hd.fa, hstep, fa_step, e0]; simp [q]
        · exact Or.inl h0
      · have h7 := st_into8 h t ht h8
        left
        rw [hstep, d_st0 _ _ (iA ht), hd.start t, h7]; decide

/-- `D_W` is entered from `D_S`: the last cycle before a `D_W` cycle outside `D_W` is in state 7. -/
theorem enter8 (h : SeqOK W kx lx) : ∀ c, W.st c = 8#5 → ∃ u, u < c ∧ W.st u = 7#5 ∧ ∀ v, u < v → v ≤ c → W.st v = 8#5
  | 0, e => by rw [h.st0] at e; exact absurd e (by decide)
  | c + 1, e => by
    by_cases hc : W.st c = 8#5
    · obtain ⟨u, a, b, r⟩ := enter8 h c hc
      exact ⟨u, by omega, b, fun v p q => by
        rcases Nat.lt_or_ge v (c + 1) with l | l
        · exact r v p (by omega)
        · rw [show v = c + 1 by omega]; exact e⟩
    · exact ⟨c, by omega, st_into8 h c hc e, fun v p q => by rw [show v = c + 1 by omega]; exact e⟩

/-- THE SHAPE OF A DIGEST RUN in the sequencer: the run ending with the transition out of `D_W` at `c`. -/
theorem run8 (h : SeqOK W kx lx) (hd : DigOK W x) {c : Nat} (hc : isOutS 8#5 W c = true) :
    ∃ u, u < c ∧ W.st u = 7#5 ∧ (∀ v, u < v → v ≤ c → W.st v = 8#5) ∧ DRun x u c := by
  obtain ⟨h8, hne⟩ := isOut8 hc
  obtain ⟨u, hu, a, r⟩ := enter8 h c h8
  refine ⟨u, hu, a, r, ⟨hu, (dig_inv h hd u).1 (by rw [a]; decide), by rw [hd.start u, a]; rfl, fun t p q => ?_, ?_⟩⟩
  · have e1 := r t p (by omega)
    have hx := st8 h t e1
    rw [r (t + 1) (by omega) (by omega)] at hx
    have hdf : W.df t = false ∧ W.dfl t = false := by
      revert hx; cases W.df t <;> cases W.dfl t <;> decide
    rcases (dig_inv h hd t).2 e1 with q | q | q
    · exact q
    · rw [hdf.1] at q; exact absurd q (by decide)
    · rw [hdf.2] at q; exact absurd q (by decide)
  · have hx := st8 h c h8
    rw [hx] at hne
    have hdf := out8_ne hne
    exact Classical.byContradiction fun c' => by
      obtain ⟨p, q⟩ := d_ff x c c'
      rcases hdf with s | s
      · rw [hd.fo c, p] at s; exact absurd s (by decide)
      · rw [hd.fa c, q] at s; exact absurd s (by decide)

/-- No port `done` while the sequencer is outside `D_W`. -/
theorem nd_gap (h : SeqOK W kx lx) (hd : DigOK W x) (ok : RunOK x F) {a b : Nat} (hab : a ≤ b)
    (hn : ∀ t, a ≤ t → t < b → W.st t ≠ 8#5) : ndone x b = ndone x a :=
  ndone_flat' x hab (fun t p q => (d_idle_q ok t ((dig_inv h hd t).1 (hn t p q))).2.2)

theorem exit_between8 (a : Nat) (ha : W.st a = 8#5) :
    ∀ n, W.st (a + n) ≠ 8#5 → ∃ z, a ≤ z ∧ z < a + n ∧ isOutS 8#5 W z = true := by
  intro n
  induction n with
  | zero => intro h0; exact absurd ha h0
  | succ n ih =>
    intro hn
    by_cases hm : W.st (a + n) = 8#5
    · refine ⟨a + n, by omega, by omega, ?_⟩
      simp only [isOutS, hm, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]
      rw [← Nat.add_assoc] at hn; exact hn
    · obtain ⟨z, p, q, s⟩ := ih hm; exact ⟨z, p, by omega, s⟩

/-- THE DIGEST'S COUNT AT A RUN'S ENTRY: 0 for the first run; for a later run, the count at the previous transition
    out of `D_W` (the digest is idle in between). -/
theorem nd_entry (h : SeqOK W kx lx) (hd : DigOK W x) (ok : RunOK x F) {c u : Nat} (hc : isOutS 8#5 W c = true)
    (hu : u < c) (hu7 : W.st u = 7#5) (h8 : ∀ v, u < v → v ≤ c → W.st v = 8#5) :
    ((boutS 8#5 W c).length = 0 → ndone x u = 0) ∧
    (∀ j, (boutS 8#5 W c).length = j + 1 → ∃ y, y < c ∧ isOutS 8#5 W y = true ∧ (boutS 8#5 W y).length = j ∧
      boutS 8#5 W c = boutS 8#5 W (y + 1) ∧ ndone x u = ndone x y) := by
  have hu8 : W.st u ≠ 8#5 := by rw [hu7]; decide
  refine ⟨fun h0 => ?_, fun j hj => ?_⟩
  · have hn : ∀ t, 0 ≤ t → t < u → W.st t ≠ 8#5 := fun t _ ht e => by
      obtain ⟨z, p, q, s⟩ := exit_between8 t e (u - t) (by rw [show t + (u - t) = u by omega]; exact hu8)
      have : (boutS 8#5 W 0).length = (boutS 8#5 W c).length := by rw [h0]; rfl
      rw [boutS_none 8#5 W this (Nat.zero_le z) (by omega)] at s; exact absurd s (by decide)
    rw [nd_gap h hd ok (Nat.zero_le u) hn]; rfl
  · obtain ⟨y, hy, oy, ny, ey⟩ := boutS_last 8#5 W c j hj
    have hyu : y < u := by
      apply Classical.byContradiction; intro q
      exact (isOut8 oy).2 (h8 (y + 1) (by omega) (by omega))
    have hn : ∀ t, y + 1 ≤ t → t < u → W.st t ≠ 8#5 := fun t p q e => by
      obtain ⟨z, p', q', s⟩ := exit_between8 t e (u - t) (by rw [show t + (u - t) = u by omega]; exact hu8)
      have : (boutS 8#5 W (y + 1)).length = (boutS 8#5 W c).length := by rw [ey]
      rw [boutS_none 8#5 W this (show y + 1 ≤ z by omega) (by omega)] at s; exact absurd s (by decide)
    refine ⟨y, hy, oy, ny, ey, ?_⟩
    rw [nd_gap h hd ok (show y + 1 ≤ u by omega) hn, ndone_succ]
    obtain ⟨_, _, _, _, ry⟩ := run8 h hd oy
    rw [(d_idle_q ok y ry.idle1).2.2]; rfl

end G

/-! ## 3. The induction over the exits from `D_W` -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {x1 x2 : Nat → DInV}
  {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

set_option maxHeartbeats 1000000 in
/-- THE INDUCTION OVER THE TRANSITIONS OUT OF `D_W`: at the `k`-th transitions out of 8 (below the bounds) the
    outcome lists up to and including them are EQUAL, and the digests' `ndone` agree there. Uses `DCmdPre` only up to
    the current exits. -/
theorem exits8 (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hd1 : DigOK W1 x1) (hd2 : DigOK W2 x2)
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) (B1 B2 : Nat) (hc : DCmdPre x1 x2 B1 B2) :
    ∀ k c1 c2, c1 < B1 → c2 < B2 → isOutS 8#5 W1 c1 = true → isOutS 8#5 W2 c2 = true →
      (boutS 8#5 W1 c1).length = k → (boutS 8#5 W2 c2).length = k →
      boutS 8#5 W1 (c1 + 1) = boutS 8#5 W2 (c2 + 1) ∧ ndone x1 c1 = ndone x2 c2 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro c1 c2 hb1 hb2 o1 o2 n1 n2
  obtain ⟨u1, hu1, s1, r1, run1⟩ := run8 h1 hd1 o1
  obtain ⟨u2, hu2, s2, r2, run2⟩ := run8 h2 hd2 o2
  have e1 := nd_entry h1 hd1 ok1 o1 hu1 s1 r1
  have e2 := nd_entry h2 hd2 ok2 o2 hu2 s2 r2
  -- the counts at the entries (earlier exits only)
  have hn : ndone x1 u1 = ndone x2 u2 := by
    cases k with
    | zero => rw [e1.1 n1, e2.1 n2]
    | succ j =>
      obtain ⟨y1, p1, q1, m1, -, f1⟩ := e1.2 j n1
      obtain ⟨y2, p2, q2, m2, -, f2⟩ := e2.2 j n2
      rw [f1, f2]; exact (ih j (by omega) y1 y2 (by omega) (by omega) q1 q2 m1 m2).2
  -- the two runs: same state at the exits (idle commands compared up to the exits only)
  obtain ⟨heq, hnd⟩ := d_run_out ok1 ok2 (dcmdpre_mono x1 x2 B1 B2 c1 c2 (by omega) (by omega) hc) run1 run2
    (Nat.le_refl _) (Nat.le_refl _) hn
  have heq' : DR x1 c1 = DR x2 c2 := heq
  have hf : W1.df c1 = W2.df c2 := by rw [hd1.fo, hd2.fo, heq']
  have hl : W1.dfl c1 = W2.dfl c2 := by rw [hd1.fa, hd2.fa, heq']
  have a1 := (isOut8 o1).1
  have a2 := (isOut8 o2).1
  have hnx : W1.st (c1 + 1) = W2.st (c2 + 1) := by rw [st8 h1 c1 a1, st8 h2 c2 a2, hf, hl]
  have hpre : boutS 8#5 W1 c1 = boutS 8#5 W2 c2 := by
    cases k with
    | zero => rw [List.length_eq_zero_iff.mp n1, List.length_eq_zero_iff.mp n2]
    | succ j =>
      obtain ⟨y1, p1, q1, r1', f1⟩ := boutS_last 8#5 W1 c1 j n1
      obtain ⟨y2, p2, q2, r2', f2⟩ := boutS_last 8#5 W2 c2 j n2
      rw [f1, f2]; exact (ih j (by omega) y1 y2 (by omega) (by omega) q1 q2 r1' r2').1
  refine ⟨?_, hnd⟩
  rw [boutS_succ, boutS_succ, o1, o2, hpre, a1, a2, hnx]

/-- `BPre8` (THE DIGEST'S FOUND / FAIL) up to the bounds, for two configurations with `DigOK` / `RunOK` and the same
    idle digest commands up to the bounds. -/
theorem bpre8_of (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hd1 : DigOK W1 x1) (hd2 : DigOK W2 x2)
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) (B1 B2 : Nat) (hc : DCmdPre x1 x2 B1 B2) : BPre8 W1 W2 B1 B2 :=
  bpreS_of_exits 8#5 W1 W2 B1 B2 (fun j c1 c2 a b p q r s =>
    (exits8 h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc j c1 c2 a b p q r s).1)

end Two

section TopB
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.TopDigRun
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
variable {dom : DomainConfig}

/-- `BPre8` DISCHARGED for a dedicated sequencer `W` reading a dedicated digest `xD` on its own sponge (`DigOK`,
    `DedWired`, sponge contract, same `F`) vs the top, from the same idle digest commands up to the bounds. -/
theorem bpre8_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (W : SeqW) (kx : Nat → KInV) (lx : Nat → LInV) (hW : SeqOK W kx lx)
    (xD : Nat → DInV) (SD : Svc dom) (hSD : SD.OK) (hOD : SvcOrdered SD)
    (hWD : Sparkle.IP.PQC.Proof.DigestModel.DedWired xD SD) (hFD : SD.F = F) (hd : DigOK W xD) (B1 B2 : Nat)
    (hc : DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2) : BPre8 W (topW x) B1 B2 :=
  bpre8_of hW (top_seqOK x) hd (top_digOK x) (hFD ▸ Sparkle.IP.PQC.Proof.DigestModel.ded_runOK xD SD hSD hOD hWD)
    (top_dig_runOK x busy F hS hO) B1 B2 hc

end TopB

end Sparkle.IP.PQC.Proof.Bpre8

#print axioms Sparkle.IP.PQC.Proof.Bpre8.top_digOK
#print axioms Sparkle.IP.PQC.Proof.Bpre8.stNext_8_in
#print axioms Sparkle.IP.PQC.Proof.Bpre8.st8
#print axioms Sparkle.IP.PQC.Proof.Bpre8.dig_inv
#print axioms Sparkle.IP.PQC.Proof.Bpre8.run8
#print axioms Sparkle.IP.PQC.Proof.Bpre8.nd_entry
#print axioms Sparkle.IP.PQC.Proof.Bpre8.exits8
#print axioms Sparkle.IP.PQC.Proof.Bpre8.bpre8_of
#print axioms Sparkle.IP.PQC.Proof.Bpre8.bpre8_ext
