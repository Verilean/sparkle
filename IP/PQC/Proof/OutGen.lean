/-
  IP.PQC.Proof.OutGen — GENERIC FACTS FOR THE SIGNATURE BUFFER AND THE OUTPUT PHASE (any sequencer with `SeqOK`;
  notes/pqc/shared-sponge.md, section 15.31).

  1. FOUND EXITS AND `F_W` EXITS (`fnd_inv`, `last_fnd`): the `D_W -> LD_I` transitions (digest found) before `T`
     are the `F_W` exits before `T` plus one while the sequencer is in `LD_I` / `F_S` / `F_W` (9 / 10 / 11). So every
     `F_W` exit `d` has a last found exit `c < d` (states 9 .. 11 over `c + 1 .. d`) with as many found exits before
     `c` as `F_W` exits before `d` (`exit_fnd`).
  2. THE `R` REGISTER (`RRFeed`: 0 in `SWP`, the digest's `R` outputs `dRS` at `D_W` with `df`, rotated left by one
     byte in `CP_R`, else held). `rr_exit`: at an `F_W` exit `d`, `rR (d + 1)` is `dRS` of the digest state at the last
     found exit. `cpr_bytes`: with the `CP_R` timing (`RFeed`, `cpr_run`) and writes `wData = rR[159:152]` in `CP_R`,
     the 20 bytes written over `d + 1 .. d + 20` are the top byte of `R` rotated `j` times, `j = 0 .. 19`.
  3. `count_pos`: two prefix-compatible lists `A1 ++ [p]`, `A2 ++ [p]` with equally many `p` in `A1`, `A2` have
     `|A1| = |A2|`; `cnt89`: the found exits are the `(8, 9)` entries of `boutS 8`.
  4. THE WRITE POINTER (`DRFeed`: 0 at a sign command, + 1 at a write outside `SWP`; writes only in `SWP` / `CP_R` /
     copy states): `dr_zero`: `dR = 0` in states 4 .. 11 (from the sign command through `F_W`).
  5. THE BUFFER FROM A WRITE SEQUENCE (`wr_buf`): for any memory updated as `Signal.memState` (write at `wA` when
     `wEn`), if over `a .. a + n - 1` every write is at `dR`, `dR` counts the writes and `dR a = 0`, and at most 8192
     bytes are written, then the memory at `a + n` at addresses `0 .. L - 1` IS the list of written bytes (`L` its
     length) and `dR (a + n) = L`.
  6. THE OUTPUT PHASE OF TWO SEQUENCERS (`OutF`: the top's `outValidR`, `oaR`, `totR`, `kphR` in `OUT`, the buffer's
     registered read at `oaR`, no write in `OUT`, `doneLast = outAcc & outLastV`). `out_agree`: entered together with
     the same `totR = N` (`1 <= N < 8192`), buffers equal at `0 .. N - 1` and the same `outReady` stream, both stay in
     `OUT` with equal `outValid`, `oaR` (the accepted count, `< N`), `kphR`, `outAcc`, `outLast`, `doneLast` and
     `outData` up to the first `doneLast`, and both are in `SWP` just after it.
-/
import IP.PQC.Proof.OutPhase
import IP.PQC.Proof.TopRView
import IP.PQC.Proof.ForsBlk

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutGen

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LayerLink (LInV)
open Sparkle.IP.PQC.Proof.ForsFeed (w_st8 w_st9 w_st10 w_st11 stNext_9_in stNext_10_in stNext_11_in)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.ForsFin (cnt cnt_succ)
open Sparkle.IP.PQC.Proof.DigFeed (itn sgn_off into4 into5 into6 into7)
open Sparkle.IP.PQC.Proof.Bpre8 (DR ite_split)
open Sparkle.IP.PQC.Proof.DigestModel (DInV)
open Sparkle.IP.PQC.Proof.TopRView (dRS)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.CprFeed (RFeed cpr_run)
open Sparkle.IP.PQC.Proof.OutPhase (out_step)

/-! ## 0. Small facts -/

theorem into8 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 8#5) : s = 7#5 ∨ s = 8#5 := by into_tac

theorem acc_add {α : Type} (p : Nat → Bool) (v : Nat → α) (a : Nat) :
    ∀ n m, acc p v a (n + m) = acc p v a n ++ acc p v (a + n) m
  | n, 0 => by simp [acc]
  | n, m + 1 => by
    rw [← Nat.add_assoc, acc_succ, acc_succ, acc_add p v a n m, List.append_assoc, Nat.add_assoc a n m]

theorem acc_nil {α : Type} (p : Nat → Bool) (v : Nat → α) (a : Nat) :
    ∀ n, (∀ m, m < n → p (a + m) = false) → acc p v a n = []
  | 0, _ => rfl
  | n + 1, h => by rw [acc_succ, acc_nil p v a n (fun m hm => h m (by omega)), h n (by omega)]; rfl

theorem cnt_const (p : Nat → Bool) (a : Nat) :
    ∀ n, (∀ m, m < n → p (a + m) = false) → cnt p (a + n) = cnt p a
  | 0, _ => rfl
  | n + 1, h => by rw [← Nat.add_assoc, cnt_succ, cnt_const p a n (fun m hm => h m (by omega)), h n (by omega)]; rfl

/-! ## 1. Found exits and `F_W` exits -/

/-- A found exit of `D_W` at `t`: `D_W -> LD_I`. -/
def isFnd (W : SeqW) (t : Nat) : Bool := (W.st t == 8#5) && (W.st (t + 1) == 9#5)
/-- The found exits before `T`. -/
def nfnd (W : SeqW) (T : Nat) : Nat := cnt (isFnd W) T
/-- The states `LD_I`, `F_S`, `F_W`. -/
def in911 (s : BitVec 5) : Bool := (s == 9#5 || s == 10#5) || s == 11#5

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem into911 (hW : SeqOK W kx lx) (t : Nat) (h : in911 (W.st (t + 1)) = true) :
    W.st t = 8#5 ∨ in911 (W.st t) = true := by
  simp only [in911, Bool.or_eq_true, beq_iff_eq] at h
  have hs := hW.step t
  rcases h with (h | h) | h
  · rw [h] at hs
    rcases stNext_9_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e
    · exact Or.inl e
    · right; simp [in911, e]
  · rw [h] at hs
    rcases stNext_10_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e
    · right; simp [in911, e]
    · right; simp [in911, e]
  · rw [h] at hs
    rcases stNext_11_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e
    · right; simp [in911, e]
    · right; simp [in911, e]

/-- THE FOUND EXITS ARE THE `F_W` EXITS plus one while in `LD_I` / `F_S` / `F_W`. -/
theorem fnd_inv (hW : SeqOK W kx lx) : ∀ T, nfnd W T = nexit W T + (if in911 (W.st T) = true then 1 else 0)
  | 0 => by
    have : in911 (W.st 0) = false := by rw [hW.st0]; rfl
    simp [nfnd, nexit, cnt, acc, this]
  | T + 1 => by
    have ih := fnd_inv hW T
    unfold nfnd nexit at ih ⊢
    rw [cnt_succ, cnt_succ, ih]
    unfold isFnd isExit
    by_cases h8 : W.st T = 8#5
    · have hs := w_st8 hW T h8
      have hi : in911 (W.st T) = false := by rw [h8]; rfl
      rw [hi, h8]
      by_cases hd : W.df T
      · rw [hd] at hs; rw [hs]; simp [in911]
      · simp only [hd] at hs
        have : in911 (W.st (T + 1)) = false := by
          rw [hs]; cases W.dfl T <;> rfl
        rw [this]
        have h9 : (W.st (T + 1) == 9#5) = false := by
          rw [hs]; cases W.dfl T <;> rfl
        rw [h9]; simp
    by_cases h11 : W.st T = 11#5
    · have hs := w_st11 hW T h11
      rw [h11]
      cases hf : W.fd T
      · rw [hf] at hs; rw [hs]; simp [in911]
      · rw [hf] at hs; rw [hs]; simp [in911]
    by_cases h910 : W.st T = 9#5 ∨ W.st T = 10#5
    · have hn : in911 (W.st (T + 1)) = true := by
        rcases h910 with h | h
        · rw [w_st9 hW T h]; cases W.se T <;> rfl
        · rw [w_st10 hW T h]; rfl
      have hi : in911 (W.st T) = true := by rcases h910 with h | h <;> rw [h] <;> rfl
      have a : (W.st T == 8#5) = false := by simpa using h8
      have b : (W.st T == 11#5) = false := by simpa using h11
      rw [hn, hi, a, b]; simp
    · have hi : in911 (W.st T) = false := by
        simp only [in911, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨fun e => h910 (Or.inl e), fun e => h910 (Or.inr e)⟩, h11⟩
      have hn : in911 (W.st (T + 1)) = false := by
        cases e : in911 (W.st (T + 1))
        · rfl
        · rcases into911 hW T e with c | c
          · exact absurd c h8
          · rw [hi] at c; exact absurd c (by decide)
      have a : (W.st T == 8#5) = false := by simpa using h8
      have b : (W.st T == 11#5) = false := by simpa using h11
      rw [hn, hi, a, b]; simp

/-- THE LAST FOUND EXIT before a cycle in `LD_I` / `F_S` / `F_W`. -/
theorem last_fnd (hW : SeqOK W kx lx) : ∀ t, in911 (W.st t) = true →
    ∃ c, c < t ∧ W.st c = 8#5 ∧ W.st (c + 1) = 9#5 ∧ ∀ v, c < v → v ≤ t → in911 (W.st v) = true
  | 0, h => by rw [hW.st0] at h; exact absurd h (by decide)
  | t + 1, h => by
    rcases into911 hW t h with h8 | h9
    · refine ⟨t, by omega, h8, ?_, fun v h1 h2 => by rw [show v = t + 1 by omega]; exact h⟩
      have hs := w_st8 hW t h8
      rw [hs]
      cases hd : W.df t
      · simp only [hd] at hs
        have : in911 (W.st (t + 1)) = false := by rw [hs]; cases W.dfl t <;> rfl
        rw [h] at this; exact absurd this (by decide)
      · rfl
    · obtain ⟨c, hc, a, b, hv⟩ := last_fnd hW t h9
      refine ⟨c, by omega, a, b, fun v h1 h2 => ?_⟩
      by_cases e : v = t + 1
      · rw [e]; exact h
      · exact hv v h1 (by omega)

/-- AT AN `F_W` EXIT `d`: its last found exit `c` (states 9 .. 11 over `c + 1 .. d`), with as many found exits before
    `c` as `F_W` exits before `d`. -/
theorem exit_fnd (hW : SeqOK W kx lx) (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    ∃ c, c < d ∧ W.st c = 8#5 ∧ W.st (c + 1) = 9#5 ∧ W.df c = true ∧
      (∀ v, c < v → v ≤ d → in911 (W.st v) = true) ∧ nfnd W c = nexit W d := by
  obtain ⟨c, hc, a, b, hv⟩ := last_fnd hW d (by rw [h11]; rfl)
  have hdf : W.df c = true := by
    have hs := w_st8 hW c a
    rw [b] at hs
    cases hd : W.df c
    · simp only [hd] at hs
      cases hl : W.dfl c <;> rw [hl] at hs <;> exact absurd hs (by decide)
    · rfl
  refine ⟨c, hc, a, b, hdf, hv, ?_⟩
  have i1 := fnd_inv hW c
  rw [a] at i1
  simp only [show in911 8#5 = false from rfl] at i1
  rw [i1]
  unfold nexit
  have := cnt_const (isExit W) c (d - c) (fun m hm => by
    unfold isExit
    rcases Nat.eq_zero_or_pos m with e | e
    · subst e; rw [Nat.add_zero, a]; rfl
    · cases hf : W.fd (c + m)
      · simp
      · have h1 := hv (c + m) (by omega) (by omega)
        have h2 := hv (c + m + 1) (by omega) (by omega)
        by_cases e11 : W.st (c + m) = 11#5
        · rw [w_st11 hW _ e11, hf] at h2; exact absurd h2 (by decide)
        · simp [e11])
  rw [show c + (d - c) = d by omega] at this
  exact this.symm

end G

/-! ## 2. The `R` register and the `CP_R` bytes -/

/-- Rotation of `R` by one byte (the `CP_R` line). -/
def rotB (v : BitVec 160) : BitVec 160 := v.extractLsb' 0 152 ++ v.extractLsb' 152 8

/-- THE `R` REGISTER as generated: 0 in `SWP`, the digest's `R` at `D_W` with `df`, rotated in `CP_R`, else held. -/
structure RRFeed (W : SeqW) (xD : Nat → DInV) (rR : Nat → BitVec 160) : Prop where
  step : ∀ t, rR (t + 1) = (if W.st t == 0#5 then 0#160 else if (W.st t == 8#5 && W.df t) then dRS (DR xD t) else
    if W.st t == 12#5 then rotB (rR t) else rR t)

/-- The 20 `CP_R` bytes of `R`: the top byte of `R` rotated `j` times. -/
def rBytes (R : BitVec 160) : List (BitVec 8) := (List.range 20).map (fun j => (itn rotB j R).extractLsb' 152 8)

section G2
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {xD : Nat → DInV} {rR : Nat → BitVec 160}

/-- AT AN `F_W` EXIT `d`, `rR (d + 1)` is `dRS` of the digest state at the last found exit `c`. -/
theorem rr_exit (hW : SeqOK W kx lx) (hr : RRFeed W xD rR) (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    ∃ c, c < d ∧ W.st c = 8#5 ∧ W.st (c + 1) = 9#5 ∧ nfnd W c = nexit W d ∧ rR (d + 1) = dRS (DR xD c) := by
  obtain ⟨c, hc, a, b, hdf, hv, hn⟩ := exit_fnd hW d h11 hfd
  refine ⟨c, hc, a, b, hn, ?_⟩
  have h0 : rR (c + 1) = dRS (DR xD c) := by rw [hr.step, a, hdf]; rfl
  have key : ∀ m, c + 1 + m ≤ d + 1 → rR (c + 1 + m) = dRS (DR xD c) := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have hi := hv (c + 1 + m) (by omega) (by omega)
      have e0 : (W.st (c + 1 + m) == 0#5) = false := by
        simp only [in911, Bool.or_eq_true, beq_iff_eq] at hi; rcases hi with (e | e) | e <;> rw [e] <;> rfl
      have e8 : (W.st (c + 1 + m) == 8#5) = false := by
        simp only [in911, Bool.or_eq_true, beq_iff_eq] at hi; rcases hi with (e | e) | e <;> rw [e] <;> rfl
      have e12 : (W.st (c + 1 + m) == 12#5) = false := by
        simp only [in911, Bool.or_eq_true, beq_iff_eq] at hi; rcases hi with (e | e) | e <;> rw [e] <;> rfl
      rw [← Nat.add_assoc, hr.step, e0, e8, e12]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih (by omega)
  have := key (d - c) (by omega)
  rwa [show c + 1 + (d - c) = d + 1 by omega] at this

/-- THE `CP_R` BYTES: after an `F_W` exit `d` (`RFeed`: `CP_R` over `d + 1 .. d + 20`), with writes `wData = rR[159:152]`
    at every `CP_R` cycle, the bytes written over `d + 1 .. d + 20` are `rBytes (rR (d + 1))`, and `rR` there is `R`
    rotated `r` times. -/
theorem cpr_bytes {F : Sparkle.IP.PQC.Proof.DigFeed.FdS} (hW : SeqOK W kx lx) (hrf : RFeed W F) (hr : RRFeed W xD rR)
    (wEn : Nat → Bool) (wData : Nat → BitVec 8)
    (hw : ∀ t, W.st t = 12#5 → wEn t = true ∧ wData t = (rR t).extractLsb' 152 8)
    (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    (∀ r, r ≤ 20 → rR (d + 1 + r) = itn rotB r (rR (d + 1))) ∧ acc wEn wData (d + 1) 20 = rBytes (rR (d + 1)) := by
  obtain ⟨h12, -⟩ := cpr_run hW hrf d h11 hfd
  have hrot : ∀ r, r ≤ 20 → rR (d + 1 + r) = itn rotB r (rR (d + 1)) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr'
      rw [← Nat.add_assoc, hr.step, h12 r (by omega)]
      simp only [show (12#5 == 0#5) = false from rfl, show (12#5 == 8#5) = false from rfl, Bool.false_and,
        Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
      rw [ih (by omega)]; rfl
  refine ⟨hrot, ?_⟩
  have key : ∀ n, n ≤ 20 → acc wEn wData (d + 1) n =
      (List.range n).map (fun j => (itn rotB j (rR (d + 1))).extractLsb' 152 8) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      obtain ⟨a, b⟩ := hw (d + 1 + n) (h12 n (by omega))
      rw [acc_succ, ih (by omega), a, b, hrot n (by omega), List.range_succ, List.map_append]
      rfl
  exact key 20 (Nat.le_refl _)

end G2

/-! ## 3. Counting positions in compatible lists -/

theorem count_pos {α : Type} [BEq α] [LawfulBEq α] (p : α) (A1 A2 : List α) (h : Compat (A1 ++ [p]) (A2 ++ [p]))
    (hc : A1.count p = A2.count p) : A1.length = A2.length := by
  have one : ∀ (B1 B2 : List α), B1 ++ [p] <+: B2 ++ [p] → B1.count p = B2.count p → B1.length = B2.length := by
    intro B1 B2 hp hc'
    have hl := hp.length_le
    simp only [List.length_append, List.length_singleton] at hl
    apply Nat.le_antisymm (by omega)
    apply Classical.byContradiction
    intro hlt
    have hpre : B1 ++ [p] <+: B2 := by
      obtain ⟨r, hr⟩ := hp
      have ht := congrArg (List.take (B1.length + 1)) hr
      rw [List.take_left' (by simp)] at ht
      rw [List.take_append_of_le_length (by omega)] at ht
      rw [ht]; exact List.take_prefix _ _
    have := hpre.sublist.count_le p
    simp only [List.count_append, List.count_singleton_self] at this
    omega
  rcases h with hp | hp
  · exact one A1 A2 hp hc
  · exact (one A2 A1 hp hc.symm).symm

section G3
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- THE FOUND EXITS ARE THE `(8, 9)` ENTRIES OF `boutS 8`. -/
theorem cnt89 (W : SeqW) : ∀ T, (boutS 8#5 W T).count (8#5, 9#5) = nfnd W T
  | 0 => rfl
  | T + 1 => by
    have ih := cnt89 W T
    unfold boutS nfnd at ih ⊢
    rw [acc_succ, cnt_succ, List.count_append, Nat.zero_add, ih]
    unfold isOutS isFnd
    by_cases a : W.st T = 8#5
    · by_cases b : W.st (T + 1) = 9#5
      · simp [a, b]
      · by_cases c : W.st (T + 1) = 8#5
        · simp [a, b, c]
        · have : (W.st (T + 1) != 8#5) = true := by simpa using c
          simp [a, b, this]
    · simp [a]

end G3

/-! ## 4. The write pointer is 0 from the sign command through `F_W` -/

/-- The states `RD` .. `F_W`. -/
def in411 (s : BitVec 5) : Bool :=
  (((s == 4#5 || s == 5#5) || (s == 6#5 || s == 7#5)) || ((s == 8#5 || s == 9#5) || (s == 10#5 || s == 11#5)))

/-- THE WRITE POINTER as generated: 0 at a sign command, + 1 at a write outside `SWP`; writes only in `SWP`, `CP_R`,
    `CP_F`, `CP_L`. -/
structure DRFeed (W : SeqW) (wEn : Nat → Bool) (dR : Nat → BitVec 13) : Prop where
  step : ∀ t, dR (t + 1) = (if (W.cSOk t || W.cSNo t) then 0#13 else
    if (wEn t && !(W.st t == 0#5)) then dR t + 1#13 else dR t)
  wen : ∀ t, wEn t = true → W.st t = 0#5 ∨ W.st t = 12#5 ∨ W.st t = 13#5 ∨ W.st t = 17#5

section G4
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {wEn : Nat → Bool} {dR : Nat → BitVec 13}

theorem into411 (hW : SeqOK W kx lx) (t : Nat) (h : in411 (W.st (t + 1)) = true) :
    in411 (W.st t) = true ∨ W.cSOk t = true := by
  have hs := hW.step t
  simp only [in411, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;> rw [h] at hs
  · rcases into4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e
    · exact Or.inr e
    · left; simp [in411, e]
  · rcases into5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases into6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases into7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases into8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases stNext_9_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases stNext_10_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])
  · rcases stNext_11_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with e | e <;> (left; simp [in411, e])

/-- THE WRITE POINTER IS 0 in `RD` .. `F_W` (entered only by an accepted sign command, which resets it; no write in
    those states). -/
theorem dr_zero (hW : SeqOK W kx lx) (hd : DRFeed W wEn dR) : ∀ t, in411 (W.st t) = true → dR t = 0#13
  | 0, h => by rw [hW.st0] at h; exact absurd h (by decide)
  | t + 1, h => by
    rw [hd.step]
    rcases into411 hW t h with a | a
    · have h1 : W.st t ≠ 1#5 := fun e => by rw [e] at a; exact absurd a (by decide)
      rw [sgn_off hW t h1]
      have hw : wEn t = false := by
        cases e : wEn t
        · rfl
        · rcases hd.wen t e with b | b | b | b <;> rw [b] at a <;> exact absurd a (by decide)
      rw [hw]; simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      exact dr_zero hW hd t a
    · rw [a]; rfl

end G4

/-! ## 5. The buffer from a write sequence -/

theorem ofNat13_ne (i j : Nat) (hi : i < 8192) (hj : j < 8192) (h : i ≠ j) :
    (BitVec.ofNat 13 i == BitVec.ofNat 13 j) = false := by
  have : BitVec.ofNat 13 i ≠ BitVec.ofNat 13 j := fun e => by
    have := congrArg BitVec.toNat e; simp at this; omega
  simpa using this

/-- THE BUFFER FROM A WRITE SEQUENCE (see the header, item 5). -/
theorem wr_buf (Mb : Nat → BitVec 13 → BitVec 8) (wEn : Nat → Bool) (wA : Nat → BitVec 13) (wD : Nat → BitVec 8)
    (dR : Nat → BitVec 13)
    (hM : ∀ t a, Mb (t + 1) a = if (wEn t && a == wA t) then wD t else Mb t a) (a : Nat) :
    ∀ n, (∀ m, m < n → wEn (a + m) = true → wA (a + m) = dR (a + m)) →
      (∀ m, m < n → dR (a + m + 1) = if wEn (a + m) then dR (a + m) + 1#13 else dR (a + m)) →
      dR a = 0#13 → (acc wEn wD a n).length ≤ 8192 →
      dR (a + n) = BitVec.ofNat 13 (acc wEn wD a n).length ∧
      (List.range (acc wEn wD a n).length).map (fun j => Mb (a + n) (BitVec.ofNat 13 j)) = acc wEn wD a n
  | 0, _, _, h0, _ => by simp [acc, h0]
  | n + 1, hA, hD, h0, hl => by
    have hl' : (acc wEn wD a n).length ≤ 8192 := by
      rw [acc_succ, List.length_append] at hl; omega
    obtain ⟨ih1, ih2⟩ := wr_buf Mb wEn wA wD dR hM a n (fun m hm => hA m (by omega)) (fun m hm => hD m (by omega))
      h0 hl'
    rw [← Nat.add_assoc, hD n (by omega), acc_succ]
    cases hw : wEn (a + n)
    · simp only [Bool.false_eq_true, ite_false, List.append_nil]
      refine ⟨ih1, Eq.trans (List.map_congr_left (fun j _ => by rw [hM, hw]; rfl)) ih2⟩
    · have hlt : (acc wEn wD a n).length < 8192 := by
        rw [acc_succ, hw, List.length_append] at hl; simp at hl; omega
      simp only [ite_true, List.length_append, List.length_singleton]
      refine ⟨by rw [ih1]; exact (Sparkle.IP.PQC.Proof.OutPhase.ofNat13_succ _).symm, ?_⟩
      rw [List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · refine Eq.trans (List.map_congr_left (fun j hj => ?_)) ih2
        have hj' := List.mem_range.mp hj
        rw [hM, hw, hA n (by omega) hw, ih1, ofNat13_ne _ _ (by omega) hlt (by omega)]
        rfl
      · rw [hM, hw, hA n (by omega) hw, ih1]; simp

/-! ## 6. The output phase, two sequencers -/

/-- The accepted bytes (`outAcc = OUT & outValid & outReady`), the shown data and `outLast`. -/
def oacc (W : SeqW) (ov : Nat → Bool) (ordy : Nat → Bool) (t : Nat) : Bool := ((W.st t == 18#5) && ov t) && ordy t
def oData (ov : Nat → Bool) (rd : Nat → BitVec 8) (t : Nat) : BitVec 8 := if ov t then rd t else 0#8
def oLast (ov : Nat → Bool) (oa tot : Nat → BitVec 13) (t : Nat) : Bool := ov t && (oa t + 1#13 == tot t)

/-- THE OUTPUT REGISTERS as generated (the top's `outValidR`, `oaR`, `totR`, `kphR` in `OUT`, the buffer's registered
    read at `oaR`, no buffer write in `OUT`, `doneLast = outAcc & outLastV`). -/
structure OutF (W : SeqW) (ov : Nat → Bool) (oa tot : Nat → BitVec 13) (kph : Nat → BitVec 2)
    (Mb : Nat → BitVec 13 → BitVec 8) (rd : Nat → BitVec 8) (ordy : Nat → Bool) : Prop where
  rdL : ∀ t, rd (t + 1) = Mb t (oa t)
  holdL : ∀ t, W.st t = 18#5 → Mb (t + 1) = Mb t
  ovL : ∀ t, ov (t + 1) =
    (if W.st t == 18#5 then (if oacc W ov ordy t then false else (ov t || kph t == 3#2)) else false)
  oaL : ∀ t, oa (t + 1) = (if !(W.st (t + 1) == W.st t) then 0#13 else if oacc W ov ordy t then oa t + 1#13 else oa t)
  kphL : ∀ t, W.st t = 18#5 → W.st (t + 1) = 18#5 →
    kph (t + 1) = (if oacc W ov ordy t then 0#2 else if kph t == 3#2 then kph t else kph t + 1#2)
  kph0 : ∀ t, W.st (t + 1) ≠ W.st t → kph (t + 1) = 0#2
  totL : ∀ t, W.st t = 18#5 → tot (t + 1) = tot t
  dlL : ∀ t, W.dl t = (oacc W ov ordy t && oLast ov oa tot t)

section G6
variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV}
  {ov1 ov2 : Nat → Bool} {oa1 oa2 tot1 tot2 : Nat → BitVec 13} {kph1 kph2 : Nat → BitVec 2}
  {Mb1 Mb2 : Nat → BitVec 13 → BitVec 8} {rd1 rd2 : Nat → BitVec 8} {or1 or2 : Nat → Bool}

theorem memF_hold (Mb : Nat → BitVec 13 → BitVec 8) (a : Nat) (h : ∀ i, i < a → Mb (i + 1) = Mb i) :
    ∀ k, k ≤ a → Mb a = Mb k := by
  intro k hk
  induction a with
  | zero => rw [show k = 0 by omega]
  | succ a ih =>
    by_cases e : k = a + 1
    · rw [e]
    · rw [h a (by omega)]; exact ih (fun i hi => h i (by omega)) (by omega)

set_option maxHeartbeats 4000000 in
/-- THE OUTPUT PHASE OF TWO SEQUENCERS: entered at `u1 + 1` / `u2 + 1` (from states other than `OUT`), with the same
    `totR = N` (`1 <= N < 8192`), buffers equal at addresses `0 .. N - 1` at the entry, and the same `outReady`
    stream: at every offset `m` up to the first `doneLast` both are in `OUT` with equal `outValid`, `oaR` (the
    accepted count, `< N`), `kphR`, `outAcc`, `outLast`, `doneLast` and `outData`; just after the first `doneLast`
    both are in `SWP`. -/
theorem out_agree (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2)
    (o1 : OutF W1 ov1 oa1 tot1 kph1 Mb1 rd1 or1) (o2 : OutF W2 ov2 oa2 tot2 kph2 Mb2 rd2 or2)
    (u1 u2 N : Nat) (n1 : W1.st u1 ≠ 18#5) (n2 : W2.st u2 ≠ 18#5) (e1 : W1.st (u1 + 1) = 18#5)
    (e2 : W2.st (u2 + 1) = 18#5) (hN1 : 1 ≤ N) (hN2 : N < 8192) (ht1 : (tot1 (u1 + 1)).toNat = N)
    (ht : tot1 (u1 + 1) = tot2 (u2 + 1))
    (hM : ∀ j, j < N → Mb1 (u1 + 1) (BitVec.ofNat 13 j) = Mb2 (u2 + 1) (BitVec.ofNat 13 j))
    (hr : ∀ m, or1 (u1 + 1 + m) = or2 (u2 + 1 + m)) :
    ∀ m, (∀ i, i < m → W1.dl (u1 + 1 + i) = false) →
      W1.st (u1 + 1 + m) = 18#5 ∧ W2.st (u2 + 1 + m) = 18#5 ∧
      ov1 (u1 + 1 + m) = ov2 (u2 + 1 + m) ∧ oa1 (u1 + 1 + m) = oa2 (u2 + 1 + m) ∧
      (oa1 (u1 + 1 + m)).toNat < N ∧ kph1 (u1 + 1 + m) = kph2 (u2 + 1 + m) ∧
      tot1 (u1 + 1 + m) = tot1 (u1 + 1) ∧ tot2 (u2 + 1 + m) = tot2 (u2 + 1) ∧
      oacc W1 ov1 or1 (u1 + 1 + m) = oacc W2 ov2 or2 (u2 + 1 + m) ∧
      oLast ov1 oa1 tot1 (u1 + 1 + m) = oLast ov2 oa2 tot2 (u2 + 1 + m) ∧
      W1.dl (u1 + 1 + m) = W2.dl (u2 + 1 + m) ∧
      oData ov1 rd1 (u1 + 1 + m) = oData ov2 rd2 (u2 + 1 + m) ∧
      (W1.dl (u1 + 1 + m) = true → W1.st (u1 + 1 + m + 1) = 0#5 ∧ W2.st (u2 + 1 + m + 1) = 0#5) := by
  -- the register invariant
  have P : ∀ m, (∀ i, i < m → W1.dl (u1 + 1 + i) = false) →
      W1.st (u1 + 1 + m) = 18#5 ∧ W2.st (u2 + 1 + m) = 18#5 ∧
      ov1 (u1 + 1 + m) = ov2 (u2 + 1 + m) ∧ oa1 (u1 + 1 + m) = oa2 (u2 + 1 + m) ∧
      (oa1 (u1 + 1 + m)).toNat < N ∧ kph1 (u1 + 1 + m) = kph2 (u2 + 1 + m) ∧
      tot1 (u1 + 1 + m) = tot1 (u1 + 1) ∧ tot2 (u2 + 1 + m) = tot2 (u2 + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have v1 : ov1 (u1 + 1) = false := by
        rw [o1.ovL]; have : (W1.st u1 == 18#5) = false := by simpa using n1
        rw [this]; rfl
      have v2 : ov2 (u2 + 1) = false := by
        rw [o2.ovL]; have : (W2.st u2 == 18#5) = false := by simpa using n2
        rw [this]; rfl
      have a1 : oa1 (u1 + 1) = 0#13 := by
        rw [o1.oaL]; have : (W1.st (u1 + 1) == W1.st u1) = false := by rw [e1]; simpa using (Ne.symm n1)
        rw [this]; rfl
      have a2 : oa2 (u2 + 1) = 0#13 := by
        rw [o2.oaL]; have : (W2.st (u2 + 1) == W2.st u2) = false := by rw [e2]; simpa using (Ne.symm n2)
        rw [this]; rfl
      have k1 := o1.kph0 u1 (by rw [e1]; exact Ne.symm n1)
      have k2 := o2.kph0 u2 (by rw [e2]; exact Ne.symm n2)
      simp only [Nat.add_zero]
      refine ⟨e1, e2, by rw [v1, v2], by rw [a1, a2], by rw [a1]; simp; omega, by rw [k1, k2], trivial, trivial⟩
    | succ m ih =>
      intro hb
      obtain ⟨s1, s2, v, a, alt, k, t1, t2⟩ := ih (fun i hi => hb i (by omega))
      have hd1 := hb m (by omega)
      have hacc : oacc W1 ov1 or1 (u1 + 1 + m) = oacc W2 ov2 or2 (u2 + 1 + m) := by
        unfold oacc; rw [s1, s2, v, hr m]
      have hlast : oLast ov1 oa1 tot1 (u1 + 1 + m) = oLast ov2 oa2 tot2 (u2 + 1 + m) := by
        unfold oLast; rw [v, a, t1, t2, ht]
      have hd2 : W2.dl (u2 + 1 + m) = false := by rw [o2.dlL, ← hacc, ← hlast, ← o1.dlL]; exact hd1
      have s1' : W1.st (u1 + 1 + m + 1) = 18#5 := by rw [out_step h1 _ s1, hd1]; rfl
      have s2' : W2.st (u2 + 1 + m + 1) = 18#5 := by rw [out_step h2 _ s2, hd2]; rfl
      have q1 : (W1.st (u1 + 1 + m + 1) == W1.st (u1 + 1 + m)) = true := by rw [s1', s1]; rfl
      have q2 : (W2.st (u2 + 1 + m + 1) == W2.st (u2 + 1 + m)) = true := by rw [s2', s2]; rfl
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      refine ⟨s1', s2', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [o1.ovL, o2.ovL, s1, s2, hacc, v, k]
      · rw [o1.oaL, o2.oaL, q1, q2, hacc, a]
      · rw [o1.oaL, q1]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        cases hc : oacc W1 ov1 or1 (u1 + 1 + m)
        · exact alt
        · simp only [ite_true]
          have hv : ov1 (u1 + 1 + m) = true := by
            unfold oacc at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.2
          have hne : (oa1 (u1 + 1 + m) + 1#13 == tot1 (u1 + 1 + m)) = false := by
            rw [o1.dlL, hc, Bool.true_and] at hd1; unfold oLast at hd1; rw [hv, Bool.true_and] at hd1; exact hd1
          rw [t1] at hne
          have hne' : (oa1 (u1 + 1 + m) + 1#13).toNat ≠ N := by
            intro c; rw [← ht1] at c
            have : oa1 (u1 + 1 + m) + 1#13 = tot1 (u1 + 1) := BitVec.eq_of_toNat_eq c
            rw [this] at hne; simp at hne
          have hv' : (oa1 (u1 + 1 + m) + 1#13).toNat = (oa1 (u1 + 1 + m)).toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          omega
      · rw [o1.kphL _ s1 s1', o2.kphL _ s2 s2', hacc, k]
      · rw [o1.totL _ s1]; exact t1
      · rw [o2.totL _ s2]; exact t2
  intro m hb
  obtain ⟨s1, s2, v, a, alt, k, t1, t2⟩ := P m hb
  have hacc : oacc W1 ov1 or1 (u1 + 1 + m) = oacc W2 ov2 or2 (u2 + 1 + m) := by
    unfold oacc; rw [s1, s2, v, hr m]
  have hlast : oLast ov1 oa1 tot1 (u1 + 1 + m) = oLast ov2 oa2 tot2 (u2 + 1 + m) := by
    unfold oLast; rw [v, a, t1, t2, ht]
  have hdl : W1.dl (u1 + 1 + m) = W2.dl (u2 + 1 + m) := by rw [o1.dlL, o2.dlL, hacc, hlast]
  refine ⟨s1, s2, v, a, alt, k, t1, t2, hacc, hlast, hdl, ?_, fun hd => ?_⟩
  · -- the shown byte
    unfold oData
    rw [← v]
    cases hv : ov1 (u1 + 1 + m)
    · rfl
    · simp only [ite_true]
      have hm : 1 ≤ m := by
        apply Classical.byContradiction; intro c
        rw [show m = 0 by omega, Nat.add_zero, o1.ovL] at hv
        have : (W1.st u1 == 18#5) = false := by simpa using n1
        rw [this] at hv; simp at hv
      obtain ⟨-, -, -, a', alt', -, -, -⟩ := P (m - 1) (fun i hi => hb i (by omega))
      rw [show u1 + 1 + m = u1 + 1 + (m - 1) + 1 by omega, show u2 + 1 + m = u2 + 1 + (m - 1) + 1 by omega,
        o1.rdL, o2.rdL, ← a']
      have hh1 : Mb1 (u1 + 1 + (m - 1)) = Mb1 (u1 + 1) := by
        have := memF_hold (fun i => Mb1 (u1 + 1 + i)) (m - 1) (fun i hi => by
          show Mb1 (u1 + 1 + (i + 1)) = Mb1 (u1 + 1 + i)
          rw [← Nat.add_assoc]; exact o1.holdL _ (P i (fun i' hi' => hb i' (by omega))).1) 0 (by omega)
        simpa using this
      have hh2 : Mb2 (u2 + 1 + (m - 1)) = Mb2 (u2 + 1) := by
        have := memF_hold (fun i => Mb2 (u2 + 1 + i)) (m - 1) (fun i hi => by
          show Mb2 (u2 + 1 + (i + 1)) = Mb2 (u2 + 1 + i)
          rw [← Nat.add_assoc]; exact o2.holdL _ (P i (fun i' hi' => hb i' (by omega))).2.1) 0 (by omega)
        simpa using this
      rw [hh1, hh2]
      have := hM _ alt'
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have hd2 : W2.dl (u2 + 1 + m) = true := by rw [← hdl]; exact hd
    rw [out_step h1 _ s1, out_step h2 _ s2, hd, hd2]; exact ⟨rfl, rfl⟩

end G6

end Sparkle.IP.PQC.Proof.OutGen

#print axioms Sparkle.IP.PQC.Proof.OutGen.acc_add
#print axioms Sparkle.IP.PQC.Proof.OutGen.fnd_inv
#print axioms Sparkle.IP.PQC.Proof.OutGen.last_fnd
#print axioms Sparkle.IP.PQC.Proof.OutGen.exit_fnd
#print axioms Sparkle.IP.PQC.Proof.OutGen.rr_exit
#print axioms Sparkle.IP.PQC.Proof.OutGen.cpr_bytes
#print axioms Sparkle.IP.PQC.Proof.OutGen.count_pos
#print axioms Sparkle.IP.PQC.Proof.OutGen.cnt89
#print axioms Sparkle.IP.PQC.Proof.OutGen.dr_zero
#print axioms Sparkle.IP.PQC.Proof.OutGen.wr_buf
#print axioms Sparkle.IP.PQC.Proof.OutGen.out_agree
