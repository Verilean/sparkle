/-
  IP.PQC.Proof.CmdTrunc — TRUNCATION of an input stream at a bound, the tool that localizes the command
  prefix-compatibility of the unit chain theorems (notes/pqc/shared-sponge.md, section 15.12).

  The chain theorems of keygen, FORS and the digest (`k_chain`, `f_chain`, `d_chain`) take the idle command sequences
  of the two runs prefix-compatible for ALL lengths. Their proofs compare a command only at a cycle before the target
  `done`. Instead of re-proving them, each unit's `_loc` module (KeygenLoc / ForsLoc / DigestLoc) applies the
  all-lengths theorem to the two runs TRUNCATED at bounds `B1` / `B2` beyond the target `done`s: from the bound on,
  the truncated stream carries no command and no response (`start`, `loadEn`, ... , `ov`, `dn` low). Then
  * the run of the truncated stream equals the original run up to the bound (`run_congr`, the run reads its input
    only before the cycle);
  * the run contract (`quiet`, the request windows) holds for the truncated stream (a window ending at or after the
    bound has no `done` there; a window before the bound is the original one: `clientOK_congr`);
  * the command list of the truncated stream up to `T` is the original one up to `min T B`, so prefix-compatibility
    up to the bounds gives prefix-compatibility for all lengths.
  This module has the unit-independent parts.
-/
import IP.PQC.Proof.ClientContract
import IP.PQC.Proof.Stutter

namespace Sparkle.IP.PQC.Proof.CmdTrunc

open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_congr)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- A run reads its input only before the cycle: two inputs that agree before `B` give the same states up to `B`. -/
theorem run_congr {σ ι : Type} (Φ : σ → ι → σ) (s0 : σ) (x x' : Nat → ι) (B : Nat) (h : ∀ t, t < B → x' t = x t) :
    ∀ t, t ≤ B → run Φ s0 x' t = run Φ s0 x t
  | 0 => fun _ => rfl
  | t + 1 => fun ht => by
    show Φ (run Φ s0 x' t) (x' t) = Φ (run Φ s0 x t) (x t)
    rw [run_congr Φ s0 x x' B h t (by omega), h t (by omega)]

/-- `acc` over `a .. a + n - 1` depends only on the stream there. -/
theorem acc_congr_on {α : Type} (p q : Nat → Bool) (v w : Nat → α) (a n : Nat)
    (h : ∀ t, a ≤ t → t < a + n → p t = q t ∧ v t = w t) : acc p v a n = acc q w a n :=
  acc_congr p q v w a n (fun k hk => ⟨(h (a + k) (by omega) (by omega)).1, fun _ => (h (a + k) (by omega) (by omega)).2⟩)

/-- Two ports that agree on every signal over `w .. d`. -/
def PortEqOn (P Q : Port) (w d : Nat) : Prop :=
  ∀ t, w ≤ t → t ≤ d → P.inV t = Q.inV t ∧ P.inB t = Q.inB t ∧ P.inL t = Q.inL t ∧ P.rdy t = Q.rdy t ∧
    P.ov t = Q.ov t ∧ P.ob t = Q.ob t ∧ P.dn t = Q.dn t

/-- `ClientOK` over `w .. d` depends only on the port signals there. -/
theorem clientOK_congr (P Q : Port) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ds : BitVec 8) (len : BitVec 16) (w d : Nat) (h : PortEqOn P Q w d) (hc : ClientOK P F ds len w d) :
    ClientOK Q F ds len w d := by
  have hins : P.ins w (d + 1 - w) = Q.ins w (d + 1 - w) := by
    unfold Port.ins
    apply acc_congr_on
    intro t h1 h2
    obtain ⟨a1, a2, a3, a4, -, -, -⟩ := h t h1 (by omega)
    rw [a1, a2, a3, a4]; exact ⟨rfl, rfl⟩
  have houts : P.outs w (d + 1 - w) = Q.outs w (d + 1 - w) := by
    unfold Port.outs
    apply acc_congr_on
    intro t h1 h2
    obtain ⟨-, -, -, -, a5, a6, -⟩ := h t h1 (by omega)
    exact ⟨a5, a6⟩
  have hacc : ∀ v, w ≤ v → v ≤ d → P.accLast v = Q.accLast v := by
    intro v h1 h2
    obtain ⟨a1, -, a3, a4, -, -, -⟩ := h v h1 h2
    simp only [Port.accLast, a1, a3, a4]
  refine ⟨hc.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (h d hc.le (Nat.le_refl _)).2.2.2.2.2.2]; exact hc.done
  · intro t h1 h2; rw [← (h t h1 (by omega)).2.2.2.2.2.2]; exact hc.first t h1 h2
  · intro hwf; rw [← hins] at hwf ⊢; rw [← houts]; exact hc.func hwf
  · intro u h1 h2 hov
    rw [← (h u h1 h2).2.2.2.2.1] at hov
    obtain ⟨v, a, b, c⟩ := hc.ordered u h1 h2 hov
    exact ⟨v, a, b, by rw [← hacc v a (by omega)]; exact c⟩
  · rw [← (h d hc.le (Nat.le_refl _)).2.2.2.2.1]; exact hc.doneByte
  · intro v u h1 h2 h3 hl
    rw [← hacc v h1 (by omega)] at hl
    obtain ⟨a1, -, -, a4, -, -, -⟩ := h u (by omega) h3
    rw [← a1, ← a4]; exact hc.afterLast v u h1 h2 h3 hl

/-- A list of commands truncated at `B`: the command list up to `T` of a stream whose commands stop at `B`. -/
theorem acc_trunc {α : Type} (p q : Nat → Bool) (v w : Nat → α) (B : Nat)
    (hlt : ∀ t, t < B → p t = q t ∧ v t = w t) (hge : ∀ t, B ≤ t → p t = false) :
    ∀ T, acc p v 0 T = acc q w 0 (min T B)
  | 0 => by simp [acc]
  | T + 1 => by
    rw [acc_succ]
    by_cases hT : T < B
    · rw [show min (T + 1) B = min T B + 1 by omega, acc_succ, acc_trunc p q v w B hlt hge T,
        show 0 + min T B = 0 + T by omega]
      obtain ⟨a, b⟩ := hlt (0 + T) (by omega)
      rw [a, b]
    · rw [hge (0 + T) (by omega), show min (T + 1) B = min T B by omega, acc_trunc p q v w B hlt hge T]
      simp

/-- Prefix-compatibility for all lengths from prefix-compatibility up to the bounds, through truncation. -/
theorem pre_all {α : Type} (c1 c2 c1' c2' : Nat → List α) (B1 B2 : Nat)
    (e1 : ∀ T, c1' T = c1 (min T B1)) (e2 : ∀ T, c2' T = c2 (min T B2))
    (h : ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → c1 T1 <+: c2 T2 ∨ c2 T2 <+: c1 T1) :
    ∀ T1 T2, c1' T1 <+: c2' T2 ∨ c2' T2 <+: c1' T1 := by
  intro T1 T2
  rw [e1, e2]
  exact h _ _ (Nat.min_le_right _ _) (Nat.min_le_right _ _)

end Sparkle.IP.PQC.Proof.CmdTrunc

#print axioms Sparkle.IP.PQC.Proof.CmdTrunc.run_congr
#print axioms Sparkle.IP.PQC.Proof.CmdTrunc.clientOK_congr
#print axioms Sparkle.IP.PQC.Proof.CmdTrunc.acc_trunc
#print axioms Sparkle.IP.PQC.Proof.CmdTrunc.pre_all
