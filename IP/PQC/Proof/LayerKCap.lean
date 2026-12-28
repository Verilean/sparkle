/-
  IP.PQC.Proof.LayerKCap — every capture of the layer's keygen read port is preceded by its own address phase
  (notes section 15.10; reviewer note on the capture connection).

  `l_kaddr_hold` / `l_knx` (LayerKRead.lean) describe one step. Here, along ANY run of the layer state machine `lP`
  (`S (t + 1) = lP (S t) (X t)`) that starts with `kphR = 0` (as the reset state does):
  * `l_enter_rd`: the layer enters `T_RD` / `R_RD` only from `T_NX` / `R_NX` / `T_RD` / `R_RD`;
  * `l_rd_hist`: at every cycle `t` in `T_RD` / `R_RD` with `kphR = k`, the `k` cycles before were in the same state with
    `kphR` = `0 .. k - 1` and the same read address (`kLvR`, `kIxR`, `kBR`);
  * `l_cap_hist`: at every capture cycle `t` (`lCap`), `t >= 3` and the cycle `c = t - 3` has `kphR = 0`, and from `c`
    to `t` the state (`T_RD` or `R_RD`) and the read address are constant. So no capture happens without a preceding
    phase-0 address cycle three edges earlier, on each side separately (each configuration has its own `c`).
  The top-side part of the connection (the layer's address reaches keygen only when the top is not in its own read
  state `isRD`, `kdR <~ kg.rdData`, keygen idle) is stated as an obligation in the notes, section 15.10.
-/
import IP.PQC.Proof.LayerKRead

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerKCap

open Sparkle.Core
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.LayerKRead
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

/-- The read states `T_RD` (17) / `R_RD` (19). -/
def isRd (s : LSt) : Prop := lr_stR s = 17#5 ∨ lr_stR s = 19#5

theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b v : α} (h : (if c then a else b) = v) :
    a = v ∨ b = v := by
  by_cases hc : c
  · left; rw [if_pos hc] at h; exact h
  · right; rw [if_neg hc] at h; exact h

set_option maxHeartbeats 8000000 in
/-- The read states are entered only from `T_NX`, `T_RD`, `R_NX`, `R_RD`. -/
theorem l_enter_rd (s : LSt) (x : LInV) (h : isRd (lP s x)) :
    lr_stR s = 16#5 ∨ lr_stR s = 17#5 ∨ lr_stR s = 18#5 ∨ lr_stR s = 19#5 := by
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  obtain ⟨h16, h17, h18, h19⟩ := hn
  have f1 : ll_isT_NX s = false := by simp [ll_isT_NX, h16]
  have f2 : ll_isT_RD s = false := by simp [ll_isT_RD, h17]
  have f3 : ll_isR_NX s = false := by simp [ll_isR_NX, h18]
  have f4 : ll_isR_RD s = false := by simp [ll_isR_RD, h19]
  have e : lr_stR (lP s x) = ln_stR s x := rfl
  unfold isRd at h
  rw [e] at h
  simp only [ln_stR, f1, f2, f3, f4, vmux, Bool.and_false, Bool.false_and, band_def, Bool.false_eq_true, ↓reduceIte] at h
  rcases h with h | h <;>
    repeat' (first | contradiction | exact absurd h (by decide) | (rcases ite_cases h with h | h))

/-- The history of a read state: at `t` in `T_RD` / `R_RD` with `kphR = k`, for every `j <= k` the cycle `t - j` is in
    the same state, with `kphR = k - j` and the same read address. -/
def RdHist (S : Nat → LSt) (t : Nat) : Prop :=
  isRd (S t) → (lr_kphR (S t)).toNat ≤ t ∧ ∀ j, j ≤ (lr_kphR (S t)).toNat →
    lr_stR (S (t - j)) = lr_stR (S t) ∧ (lr_kphR (S (t - j))).toNat = (lr_kphR (S t)).toNat - j ∧
    lr_kLvR (S (t - j)) = lr_kLvR (S t) ∧ lr_kIxR (S (t - j)) = lr_kIxR (S t) ∧ lr_kBR (S (t - j)) = lr_kBR (S t)

theorem rdHist_zero (S : Nat → LSt) (t : Nat) (h : lr_kphR (S t) = 0#2) : RdHist S t := by
  intro _
  rw [h]
  refine ⟨by simp, fun j hj => ?_⟩
  have : j = 0 := by simpa using hj
  subst this
  simp [h]

set_option maxHeartbeats 4000000 in
/-- `RdHist` along any run of the layer that starts with `kphR = 0`. -/
theorem l_rd_hist (S : Nat → LSt) (X : Nat → LInV) (hS : ∀ t, S (t + 1) = lP (S t) (X t))
    (h0 : lr_kphR (S 0) = 0#2) : ∀ t, RdHist S t
  | 0 => rdHist_zero S 0 h0
  | t + 1 => by
    intro hrd
    have hrd' := hrd
    rw [hS t] at hrd'
    have ih := l_rd_hist S X hS h0 t
    rcases l_enter_rd (S t) (X t) hrd' with h | h | h | h
    · exact rdHist_zero S (t + 1) (by rw [hS t]; exact ((l_knx (S t) (X t)).1 h).2) hrd
    · by_cases hk : ll_kCap (S t) = true
      · refine rdHist_zero S (t + 1) ?_ hrd
        rw [hS t]
        show ln_kphR (S t) (X t) = 0#2
        simp [ln_kphR, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, vmux, h, hk]
      · have hk' : ll_kCap (S t) = false := by simpa using hk
        obtain ⟨a1, a2, a3, a4, a5⟩ := l_kaddr_hold (S t) (X t) (Or.inl (by simp [ll_isT_RD, h])) hk'
        rw [← hS t] at a1 a2 a3 a4 a5
        exact hist_succ S t a1 a2 a3 a4 a5 hk' (ih (Or.inl h))
    · exact rdHist_zero S (t + 1) (by rw [hS t]; exact ((l_knx (S t) (X t)).2 h).2) hrd
    · by_cases hk : ll_kCap (S t) = true
      · refine rdHist_zero S (t + 1) ?_ hrd
        rw [hS t]
        show ln_kphR (S t) (X t) = 0#2
        simp [ln_kphR, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, vmux, h, hk]
      · have hk' : ll_kCap (S t) = false := by simpa using hk
        obtain ⟨a1, a2, a3, a4, a5⟩ := l_kaddr_hold (S t) (X t) (Or.inr (by simp [ll_isR_RD, h])) hk'
        rw [← hS t] at a1 a2 a3 a4 a5
        exact hist_succ S t a1 a2 a3 a4 a5 hk' (ih (Or.inr h))
where
  hist_succ (S : Nat → LSt) (t : Nat) (a1 : lr_stR (S (t + 1)) = lr_stR (S t))
      (a2 : lr_kphR (S (t + 1)) = lr_kphR (S t) + 1#2) (a3 : lr_kLvR (S (t + 1)) = lr_kLvR (S t))
      (a4 : lr_kIxR (S (t + 1)) = lr_kIxR (S t)) (a5 : lr_kBR (S (t + 1)) = lr_kBR (S t))
      (hk : ll_kCap (S t) = false)
      (ih : (lr_kphR (S t)).toNat ≤ t ∧ ∀ j, j ≤ (lr_kphR (S t)).toNat →
        lr_stR (S (t - j)) = lr_stR (S t) ∧ (lr_kphR (S (t - j))).toNat = (lr_kphR (S t)).toNat - j ∧
        lr_kLvR (S (t - j)) = lr_kLvR (S t) ∧ lr_kIxR (S (t - j)) = lr_kIxR (S t) ∧
        lr_kBR (S (t - j)) = lr_kBR (S t)) :
      (lr_kphR (S (t + 1))).toNat ≤ t + 1 ∧ ∀ j, j ≤ (lr_kphR (S (t + 1))).toNat →
        lr_stR (S (t + 1 - j)) = lr_stR (S (t + 1)) ∧
        (lr_kphR (S (t + 1 - j))).toNat = (lr_kphR (S (t + 1))).toNat - j ∧
        lr_kLvR (S (t + 1 - j)) = lr_kLvR (S (t + 1)) ∧ lr_kIxR (S (t + 1 - j)) = lr_kIxR (S (t + 1)) ∧
        lr_kBR (S (t + 1 - j)) = lr_kBR (S (t + 1)) := by
    have hk3 : lr_kphR (S t) ≠ 3#2 := by simpa [ll_kCap] using hk
    have hn : (lr_kphR (S (t + 1))).toNat = (lr_kphR (S t)).toNat + 1 := by
      rw [a2]
      generalize lr_kphR (S t) = v at hk3
      have hv : v.toNat < 4 := v.isLt
      have hv3 : v.toNat ≠ 3 := fun h => hk3 (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by omega, fun j hj => ?_⟩
    rw [a1, a3, a4, a5, hn]
    cases j with
    | zero => simp [a1, a3, a4, a5, hn]
    | succ j =>
      have e : t + 1 - (j + 1) = t - j := by omega
      rw [e]
      obtain ⟨b1, b2, b3, b4, b5⟩ := ih2 j (by omega)
      exact ⟨b1, by rw [b2]; omega, b3, b4, b5⟩

/-- EVERY CAPTURE HAS ITS ADDRESS PHASE: along any run of the layer starting with `kphR = 0`, at a capture cycle `t`
    (`lCap`), `t >= 3`, the cycle `t - 3` has `kphR = 0`, and over `t - 3 .. t` the state (`T_RD` or `R_RD`) and the
    keygen read address (`kLvR`, `kIxR`, `kBR`) are those of `t`. -/
theorem l_cap_hist (S : Nat → LSt) (X : Nat → LInV) (hS : ∀ t, S (t + 1) = lP (S t) (X t))
    (h0 : lr_kphR (S 0) = 0#2) (t : Nat) (hc : lCap (S t) = true) :
    3 ≤ t ∧ lr_kphR (S (t - 3)) = 0#2 ∧ ∀ j, j ≤ 3 →
      lr_stR (S (t - j)) = lr_stR (S t) ∧ lr_kLvR (S (t - j)) = lr_kLvR (S t) ∧
      lr_kIxR (S (t - j)) = lr_kIxR (S t) ∧ lr_kBR (S (t - j)) = lr_kBR (S t) := by
  simp only [lCap, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hst, hk⟩ := hc
  have hrd : isRd (S t) := by
    rcases hst with h | h
    · left; simpa [ll_isT_RD] using h
    · right; simpa [ll_isR_RD] using h
  have h3 : lr_kphR (S t) = 3#2 := by simpa [ll_kCap] using hk
  obtain ⟨hle, hh⟩ := l_rd_hist S X hS h0 t hrd
  rw [h3] at hle hh
  simp only [BitVec.toNat_ofNat] at hle hh
  refine ⟨by simpa using hle, ?_, fun j hj => ?_⟩
  · obtain ⟨-, b, -⟩ := hh 3 (by decide)
    exact BitVec.eq_of_toNat_eq (by simpa using b)
  · obtain ⟨b1, -, b3, b4, b5⟩ := hh j (by simpa using hj)
    exact ⟨b1, b3, b4, b5⟩

open Sparkle.IP.PQC.Proof.Stutter (run) in
/-- `l_cap_hist` for the generated layer circuit on ANY inputs (its state is the run of `lP` from reset,
    `l_run_eq`, `l_run_split`; the reset state has `kphR = 0`). -/
theorem l_cap_circuit {dom : Sparkle.Core.Domain.DomainConfig} (i : LIn dom) (t : Nat) (hc : lCap (lState i t) = true) :
    3 ≤ t ∧ lr_kphR (lState i (t - 3)) = 0#2 ∧ ∀ j, j ≤ 3 →
      lr_stR (lState i (t - j)) = lr_stR (lState i t) ∧ lr_kLvR (lState i (t - j)) = lr_kLvR (lState i t) ∧
      lr_kIxR (lState i (t - j)) = lr_kIxR (lState i t) ∧ lr_kBR (lState i (t - j)) = lr_kBR (lState i t) := by
  have e : ∀ t, lState i t = run lP lS0 (lInAt i) t := fun t => by rw [← l_run_eq, l_run_split]
  simp only [e] at hc ⊢
  exact l_cap_hist (run lP lS0 (lInAt i)) (lInAt i) (fun _ => rfl) rfl t hc

end Sparkle.IP.PQC.Proof.LayerKCap

#print axioms Sparkle.IP.PQC.Proof.LayerKCap.l_enter_rd
#print axioms Sparkle.IP.PQC.Proof.LayerKCap.l_rd_hist
#print axioms Sparkle.IP.PQC.Proof.LayerKCap.l_cap_hist
#print axioms Sparkle.IP.PQC.Proof.LayerKCap.l_cap_circuit
