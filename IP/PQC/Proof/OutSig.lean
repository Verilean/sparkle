/-
  IP.PQC.Proof.OutSig — GENERIC FACTS FOR ONE SIGNATURE'S WRITE SEQUENCE (any sequencer with `SeqOK`;
  notes/pqc/shared-sponge.md, section 15.31, item 3).

  * `seg_states`: over a signature's stretch from the `F_W` exit `d` to the last `CP_L` cycle (`CP_R` 20 cycles,
    `CP_F` `4 * 3740`, `LD_L` 72, `L_S`, `L_W` up to the first result cycle, then per layer `CP_L` `4 L_j`, `LD_L` 72,
    `L_S`, `L_W` up to the next result cycle) every state is one of 12 .. 17 (no `SWP`, no `IDLE`).
  * `acc_whole`: the write list over that stretch is the concatenation of the `CP_R`, `CP_F` and three `CP_L` lists
    when nothing is written in the gaps (`LD_L` / `L_S` / `L_W`).
  * `side_buf`: with OutGen's `DRFeed` and a `Signal.memState`-shaped buffer written at `dR` outside `SWP`, the buffer
    after the stretch at addresses `0 .. L - 1` IS that write list (OutGen's `wr_buf`; `dR = 0` at the `F_W` exit by
    `dr_zero`), and `dR` is its length `L`.
  * `side_tot`: at the `CP_L -> OUT` step `U -> U + 1`, `tot (U + 1) = dR (U + 1)` for a `tot` line
    `dR + 1` at `CP_L & cp & ly2` when the copy end is a write.
  * `lyc_zero`: the copy-end count is 0 in `RD` .. `F_W` (reset by the accepted sign command).
-/
import IP.PQC.Proof.OutHist

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutSig

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LayerLink (LInV)
open Sparkle.IP.PQC.Proof.LyCount (lyc sgn cpl cp17)
open Sparkle.IP.PQC.Proof.DigFeed (sgn_off)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.OutGen

/-! ## 1. The states over a signature -/

/-- The states `CP_R` .. `CP_L`. -/
def in1217 (s : BitVec 5) : Prop := s = 12#5 ∨ s = 13#5 ∨ s = 14#5 ∨ s = 15#5 ∨ s = 16#5 ∨ s = 17#5

theorem in1217_ne {s : BitVec 5} (h : in1217 s) : s ≠ 0#5 ∧ s ≠ 1#5 ∧ s ≠ 11#5 := by
  rcases h with h | h | h | h | h | h <;> subst h <;> decide

/-- THE STATES OVER ONE SIGNATURE (see the header). -/
theorem seg_states (S : Nat → BitVec 5) (d : Nat) (e Lf : Nat → Nat)
    (h12 : ∀ r, r < 20 → S (d + 1 + r) = 12#5)
    (h13 : ∀ m, m < 4 * 3740 → S (d + 21 + m) = 13#5)
    (h14 : ∀ r, r < 72 → S (d + 21 + 4 * 3740 + r) = 14#5)
    (h15 : S (d + 21 + 4 * 3740 + 72) = 15#5)
    (ho : d + 21 + 4 * 3740 + 72 < e 0)
    (hw0 : ∀ v, d + 21 + 4 * 3740 + 72 < v → v ≤ e 0 → S v = 16#5)
    (hc : ∀ j, j ≤ 2 → ∀ m, m < 4 * Lf j → S (e j + 1 + m) = 17#5)
    (hl : ∀ j, j < 2 → ∀ r, r < 72 → S (e j + 1 + 4 * Lf j + r) = 14#5)
    (hs : ∀ j, j < 2 → S (e j + 1 + 4 * Lf j + 72) = 15#5)
    (ho' : ∀ j, j < 2 → e j + 1 + 4 * Lf j + 72 < e (j + 1))
    (hw : ∀ j, j < 2 → ∀ v, e j + 1 + 4 * Lf j + 72 < v → v ≤ e (j + 1) → S v = 16#5) :
    ∀ t, d + 1 ≤ t → t ≤ e 2 + 4 * Lf 2 → in1217 (S t) := by
  intro t a b
  have o0 : e 0 + 1 + 4 * Lf 0 + 72 < e 1 := ho' 0 (by decide)
  have o1 : e 1 + 1 + 4 * Lf 1 + 72 < e 2 := ho' 1 (by decide)
  unfold in1217
  by_cases c1 : t < d + 21
  · have := h12 (t - (d + 1)) (by omega); rw [show d + 1 + (t - (d + 1)) = t by omega] at this; simp [this]
  by_cases c2 : t < d + 21 + 4 * 3740
  · have := h13 (t - (d + 21)) (by omega); rw [show d + 21 + (t - (d + 21)) = t by omega] at this; simp [this]
  by_cases c3 : t < d + 21 + 4 * 3740 + 72
  · have := h14 (t - (d + 21 + 4 * 3740)) (by omega)
    rw [show d + 21 + 4 * 3740 + (t - (d + 21 + 4 * 3740)) = t by omega] at this; simp [this]
  by_cases c4 : t = d + 21 + 4 * 3740 + 72
  · rw [c4, h15]; simp
  by_cases c5 : t ≤ e 0
  · rw [hw0 t (by omega) c5]; simp
  -- the layer runs
  have run : ∀ j, j ≤ 2 → e j < t → t ≤ e j + 4 * Lf j → in1217 (S t) := by
    intro j hj h1 h2
    have := hc j hj (t - (e j + 1)) (by omega); rw [show e j + 1 + (t - (e j + 1)) = t by omega] at this
    unfold in1217; simp [this]
  have gap : ∀ j, j < 2 → e j + 4 * Lf j < t → t ≤ e (j + 1) → in1217 (S t) := by
    intro j hj h1 h2
    unfold in1217
    by_cases g1 : t < e j + 1 + 4 * Lf j + 72
    · have := hl j hj (t - (e j + 1 + 4 * Lf j)) (by omega)
      rw [show e j + 1 + 4 * Lf j + (t - (e j + 1 + 4 * Lf j)) = t by omega] at this; simp [this]
    by_cases g2 : t = e j + 1 + 4 * Lf j + 72
    · rw [g2, hs j hj]; simp
    · rw [hw j hj t (by omega) h2]; simp
  by_cases c6 : t ≤ e 0 + 4 * Lf 0
  · exact run 0 (by decide) (by omega) c6
  by_cases c7 : t ≤ e 1
  · exact gap 0 (by decide) (by omega) c7
  by_cases c8 : t ≤ e 1 + 4 * Lf 1
  · exact run 1 (by decide) (by omega) c8
  by_cases c9 : t ≤ e 2
  · exact gap 1 (by decide) (by omega) c9
  · exact run 2 (by decide) (by omega) b

/-! ## 2. The write list over a signature -/

theorem acc_split {α : Type} (p : Nat → Bool) (v : Nat → α) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    acc p v a (c - a) = acc p v a (b - a) ++ acc p v b (c - b) := by
  have := acc_add p v a (b - a) (c - b)
  rw [show b - a + (c - b) = c - a by omega, show a + (b - a) = b by omega] at this
  exact this

theorem acc_gap {α : Type} (p : Nat → Bool) (v : Nat → α) (a b : Nat) (h : ∀ t, a ≤ t → t < b → p t = false) :
    acc p v a (b - a) = [] :=
  acc_nil p v a (b - a) (fun m hm => h (a + m) (by omega) (by omega))

/-- THE WRITE LIST OVER ONE SIGNATURE (see the header). -/
theorem acc_whole {α : Type} (p : Nat → Bool) (v : Nat → α) (d : Nat) (e Lf : Nat → Nat)
    (ho : d + 21 + 4 * 3740 + 72 < e 0) (ho' : ∀ j, j < 2 → e j + 1 + 4 * Lf j + 72 < e (j + 1))
    (g0 : ∀ t, d + 21 + 4 * 3740 ≤ t → t ≤ e 0 → p t = false)
    (g : ∀ j, j < 2 → ∀ t, e j + 1 + 4 * Lf j ≤ t → t ≤ e (j + 1) → p t = false) :
    acc p v (d + 1) (e 2 + 1 + 4 * Lf 2 - (d + 1)) =
      acc p v (d + 1) 20 ++ acc p v (d + 21) (4 * 3740) ++ acc p v (e 0 + 1) (4 * Lf 0) ++
        acc p v (e 1 + 1) (4 * Lf 1) ++ acc p v (e 2 + 1) (4 * Lf 2) := by
  have o0 : e 0 + 1 + 4 * Lf 0 + 72 < e 1 := ho' 0 (by decide)
  have o1 : e 1 + 1 + 4 * Lf 1 + 72 < e 2 := ho' 1 (by decide)
  rw [acc_split p v (d + 1) (d + 21) _ (by omega) (by omega),
    acc_split p v (d + 21) (d + 21 + 4 * 3740) _ (by omega) (by omega),
    acc_split p v (d + 21 + 4 * 3740) (e 0 + 1) _ (by omega) (by omega),
    acc_gap p v (d + 21 + 4 * 3740) (e 0 + 1) (fun t h1 h2 => g0 t h1 (by omega)),
    acc_split p v (e 0 + 1) (e 0 + 1 + 4 * Lf 0) _ (by omega) (by omega),
    acc_split p v (e 0 + 1 + 4 * Lf 0) (e 1 + 1) _ (by omega) (by omega),
    acc_gap p v (e 0 + 1 + 4 * Lf 0) (e 1 + 1) (fun t h1 h2 => g 0 (by decide) t h1 (show t ≤ e 1 by omega)),
    acc_split p v (e 1 + 1) (e 1 + 1 + 4 * Lf 1) _ (by omega) (by omega),
    acc_split p v (e 1 + 1 + 4 * Lf 1) (e 2 + 1) _ (by omega) (by omega),
    acc_gap p v (e 1 + 1 + 4 * Lf 1) (e 2 + 1) (fun t h1 h2 => g 1 (by decide) t h1 (show t ≤ e 2 by omega))]
  rw [show d + 21 - (d + 1) = 20 by omega, show d + 21 + 4 * 3740 - (d + 21) = 4 * 3740 by omega,
    show e 0 + 1 + 4 * Lf 0 - (e 0 + 1) = 4 * Lf 0 by omega, show e 1 + 1 + 4 * Lf 1 - (e 1 + 1) = 4 * Lf 1 by omega,
    show e 2 + 1 + 4 * Lf 2 - (e 2 + 1) = 4 * Lf 2 by omega]
  simp only [List.nil_append, List.append_nil, List.append_assoc]

/-! ## 3. The buffer and `tot` on one side -/

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- THE BUFFER AFTER ONE SIGNATURE'S WRITES (see the header). -/
theorem side_buf (hW : SeqOK W kx lx) (wEn : Nat → Bool) (wA : Nat → BitVec 13) (wD : Nat → BitVec 8)
    (dR : Nat → BitVec 13) (Mb : Nat → BitVec 13 → BitVec 8) (hd : DRFeed W wEn dR)
    (hM : ∀ t a, Mb (t + 1) a = if (wEn t && a == wA t) then wD t else Mb t a)
    (hA : ∀ t, W.st t ≠ 0#5 → wA t = dR t) (d U : Nat) (h11 : W.st d = 11#5) (hdU : d ≤ U)
    (hS : ∀ t, d + 1 ≤ t → t ≤ U → W.st t ≠ 0#5 ∧ W.st t ≠ 1#5)
    (hl : (acc wEn wD (d + 1) (U + 1 - (d + 1))).length ≤ 8192) :
    dR (U + 1) = BitVec.ofNat 13 (acc wEn wD (d + 1) (U + 1 - (d + 1))).length ∧
    (List.range (acc wEn wD (d + 1) (U + 1 - (d + 1))).length).map (fun j => Mb (U + 1) (BitVec.ofNat 13 j)) =
      acc wEn wD (d + 1) (U + 1 - (d + 1)) := by
  have h0 : dR (d + 1) = 0#13 := by
    rw [hd.step, sgn_off hW d (by rw [h11]; decide)]
    have hw : wEn d = false := by
      cases e : wEn d
      · rfl
      · rcases hd.wen d e with h | h | h | h <;> rw [h11] at h <;> exact absurd h (by decide)
    rw [hw]; simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    exact dr_zero hW hd d (by rw [h11]; rfl)
  have := wr_buf Mb wEn wA wD dR hM (d + 1) (U + 1 - (d + 1))
    (fun m hm _ => hA _ (hS _ (by omega) (by omega)).1)
    (fun m hm => by
      obtain ⟨n0, n1⟩ := hS (d + 1 + m) (by omega) (by omega)
      rw [hd.step, sgn_off hW _ n1]
      have : (W.st (d + 1 + m) == 0#5) = false := by simpa using n0
      rw [this]; cases wEn (d + 1 + m) <;> rfl)
    h0 hl
  rwa [show d + 1 + (U + 1 - (d + 1)) = U + 1 by omega] at this

/-- `tot` AT THE `OUT` ENTRY is `dR` there (see the header). -/
theorem side_tot (hW : SeqOK W kx lx) (wEn : Nat → Bool) (dR tot : Nat → BitVec 13) (hd : DRFeed W wEn dR)
    (ht : ∀ t, tot (t + 1) = if ((W.st t == 17#5 && W.cp t) && W.ly2 t) then dR t + 1#13 else tot t)
    (U : Nat) (h17 : W.st U = 17#5) (h18 : W.st (U + 1) = 18#5) (hw : W.cp U = true → wEn U = true) :
    tot (U + 1) = dR (U + 1) := by
  have hs := cp17 hW U h17
  rw [h18] at hs
  have hc : W.cp U = true ∧ W.ly2 U = true := by
    cases a : W.cp U <;> cases b : W.ly2 U <;> rw [a, b] at hs <;> simp at hs <;> exact ⟨rfl, rfl⟩
  rw [ht, h17, hc.1, hc.2, hd.step, sgn_off hW U (by rw [h17]; decide), hw hc.1, h17]; rfl

/-- THE COPY-END COUNT IS 0 in `RD` .. `F_W`. -/
theorem lyc_zero (hW : SeqOK W kx lx) : ∀ t, in411 (W.st t) = true → lyc W t = 0
  | 0, _ => rfl
  | t + 1, h => by
    show (if sgn W t then 0 else if cpl W t then lyc W t + 1 else lyc W t) = 0
    rcases into411 hW t h with a | a
    · have h1 : W.st t ≠ 1#5 := fun e => by rw [e] at a; exact absurd a (by decide)
      have hs : sgn W t = false := sgn_off hW t h1
      have hc : cpl W t = false := by
        unfold cpl
        have : (W.st t == 17#5) = false := by
          cases e : (W.st t == 17#5)
          · rfl
          · simp only [beq_iff_eq] at e; rw [e] at a; exact absurd a (by decide)
        rw [this]; rfl
      rw [hs, hc]; simp only [Bool.false_eq_true, ite_false]
      exact lyc_zero hW t a
    · have : sgn W t = true := by unfold sgn; rw [a]; rfl
      rw [this]; rfl

end G

end Sparkle.IP.PQC.Proof.OutSig

#print axioms Sparkle.IP.PQC.Proof.OutSig.seg_states
#print axioms Sparkle.IP.PQC.Proof.OutSig.acc_whole
#print axioms Sparkle.IP.PQC.Proof.OutSig.side_buf
#print axioms Sparkle.IP.PQC.Proof.OutSig.side_tot
#print axioms Sparkle.IP.PQC.Proof.OutSig.lyc_zero
