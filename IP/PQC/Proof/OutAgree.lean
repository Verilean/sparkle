/-
  IP.PQC.Proof.OutAgree — THE OUTPUT BYTE STREAM OF ONE SIGNATURE, TOP vs CLOSED MODEL (notes/pqc/shared-sponge.md,
  section 15.31, item 3).

  `sig_out_agree`: for the closed model with the output feeder (OutClosed's `coR`, sequencer `WO`, its closed
  component CopyLay's `cxR` on `extO`) and the generated top, at the `k`-th `F_W` exits `d1` / `d2` of one sign
  (`EPre` up to the exits), with the three layer runs of that sign given by `RunH` each (the hypotheses of
  `cpl_copy_agree`, up to their own bounds), the closed model's run order (after each `L_S` it waits in `L_W` up to its
  next result cycle; `hord0`, `hnext`) and the profile's `nTIn = 17`:
  * THE COUNT: `lyc (e1 0) = 0` on the closed side is DERIVED (0 from the sign command through `F_W`, `lyc_zero`; no
    `CP_L` up to `e1 0`), so `cpl_chain` applies without its `h0`;
  * THE SHARED SIDE BETWEEN THE RUNS (the reviewer's point): the top is in `L_S` after the `CP_F` / `CP_L` stretch
    and then stays in `L_W` up to its own next result cycle `e2 (j + 1)` (OutHist's `gap_gen`: equal histories at
    the `F_W` exits, `hist_exit`, and at the result cycles, `hist_eq_x`, with the same state sequence in between) —
    so no other state and no buffer write lies in between on the top's side either;
  * THE BUFFER AT THE `OUT` ENTRY `U + 1` (`U` the last `CP_L` cycle): on both sides, at addresses `0 .. N - 1`,
    `N = 20 + 3740 + L0 + L1 + L2`, the buffer IS the list `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` of the bytes
    written since the `F_W` exit (`side_buf`; the `CP_R` bytes are `R` from the digest, CprAgree), the two lists are
    EQUAL, and `totR = dR = N` on both sides (`side_tot`); `N <= 7372 < 8192` (`lLenV <= 1204`; the official
    profile's lengths 904 / 904 / 1204 give `N = 6772`), so the 13-bit addresses do not wrap;
  * THE STREAM: with EQUAL `outReady` streams from the `OUT` entries on, at every offset up to the first `doneLast`
    both are in `OUT` with equal `outValid`, `oaR` (the accepted count, `< N`), `outAcc`, `outLast`, `doneLast` and
    `outData`, and both are in `SWP` just after the first `doneLast` (OutGen's `out_agree`). The closed model's `dl`
    is its own `doneLast` (OutClosed's `dlWO`): `OPre` (`dlIn` = the top's `doneLast`) is DERIVED, not assumed.
-/
import IP.PQC.Proof.OutSig

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutAgree

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LayerLink (LInV)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (stNext tSeq)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopHistView (lLenV)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL cpl_next_x cpl_chain lyc_hold)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.ForsFin (cnt cnt_succ cnt_mono)
open Sparkle.IP.PQC.Proof.Bpre8 (DR)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.TopRView (dRS tRv)
open Sparkle.IP.PQC.Proof.TopOutView (tOv)
open Sparkle.IP.PQC.Proof.OutPhase (oBuf)
open Sparkle.IP.PQC.Proof.OutGen
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.TopOutFeed
open Sparkle.IP.PQC.Proof.OutHist
open Sparkle.IP.PQC.Proof.OutSig
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_congr)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

/-! ## 1. Small generic facts -/

theorem w_st15 {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 15#5) :
    W.st (t + 1) = 16#5 := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h]; simp [stNext]

/-- The same states after an `F_W` exit on two sides (`CP_R`, `CP_F`, `LD_L`, `L_S`, then `L_W`). -/
theorem same_cp (S1 S2 : Nat → BitVec 5) (a1 a2 : Nat) (h0 : S1 a1 = 11#5 ∧ S2 a2 = 11#5)
    (h12 : ∀ r, r < 20 → S1 (a1 + 1 + r) = 12#5 ∧ S2 (a2 + 1 + r) = 12#5)
    (h13 : ∀ m, m < 4 * 3740 → S1 (a1 + 21 + m) = 13#5 ∧ S2 (a2 + 21 + m) = 13#5)
    (h14 : ∀ r, r < 72 → S1 (a1 + 21 + 4 * 3740 + r) = 14#5 ∧ S2 (a2 + 21 + 4 * 3740 + r) = 14#5)
    (h15 : S1 (a1 + 21 + 4 * 3740 + 72) = 15#5 ∧ S2 (a2 + 21 + 4 * 3740 + 72) = 15#5)
    (h16 : S1 (a1 + 21 + 4 * 3740 + 72 + 1) = 16#5 ∧ S2 (a2 + 21 + 4 * 3740 + 72 + 1) = 16#5) :
    ∀ m, m ≤ 21 + 4 * 3740 + 72 + 1 → S1 (a1 + m) = S2 (a2 + m) ∧ S1 (a1 + m) ≠ 1#5 := by
  intro m hm
  by_cases c0 : m = 0
  · subst c0; simp only [Nat.add_zero]; rw [h0.1, h0.2]; exact ⟨rfl, by decide⟩
  by_cases c1 : m ≤ 20
  · obtain ⟨a, b⟩ := h12 (m - 1) (by omega)
    rw [show a1 + 1 + (m - 1) = a1 + m by omega] at a; rw [show a2 + 1 + (m - 1) = a2 + m by omega] at b
    rw [a, b]; exact ⟨rfl, by decide⟩
  by_cases c2 : m < 21 + 4 * 3740
  · obtain ⟨a, b⟩ := h13 (m - 21) (by omega)
    rw [show a1 + 21 + (m - 21) = a1 + m by omega] at a; rw [show a2 + 21 + (m - 21) = a2 + m by omega] at b
    rw [a, b]; exact ⟨rfl, by decide⟩
  by_cases c3 : m < 21 + 4 * 3740 + 72
  · obtain ⟨a, b⟩ := h14 (m - (21 + 4 * 3740)) (by omega)
    rw [show a1 + 21 + 4 * 3740 + (m - (21 + 4 * 3740)) = a1 + m by omega] at a
    rw [show a2 + 21 + 4 * 3740 + (m - (21 + 4 * 3740)) = a2 + m by omega] at b
    rw [a, b]; exact ⟨rfl, by decide⟩
  by_cases c4 : m = 21 + 4 * 3740 + 72
  · rw [c4, show a1 + (21 + 4 * 3740 + 72) = a1 + 21 + 4 * 3740 + 72 by omega,
      show a2 + (21 + 4 * 3740 + 72) = a2 + 21 + 4 * 3740 + 72 by omega, h15.1, h15.2]
    exact ⟨rfl, by decide⟩
  · rw [show m = 21 + 4 * 3740 + 72 + 1 by omega,
      show a1 + (21 + 4 * 3740 + 72 + 1) = a1 + 21 + 4 * 3740 + 72 + 1 by omega,
      show a2 + (21 + 4 * 3740 + 72 + 1) = a2 + 21 + 4 * 3740 + 72 + 1 by omega, h16.1, h16.2]
    exact ⟨rfl, by decide⟩

/-- The same states after a layer result cycle on two sides (`CP_L`, `LD_L`, `L_S`, then `L_W`). -/
theorem same_run (S1 S2 : Nat → BitVec 5) (a1 a2 L : Nat) (h0 : S1 a1 = 16#5 ∧ S2 a2 = 16#5)
    (h17 : ∀ m, m < 4 * L → S1 (a1 + 1 + m) = 17#5 ∧ S2 (a2 + 1 + m) = 17#5)
    (h14 : ∀ r, r < 72 → S1 (a1 + 1 + 4 * L + r) = 14#5 ∧ S2 (a2 + 1 + 4 * L + r) = 14#5)
    (h15 : S1 (a1 + 1 + 4 * L + 72) = 15#5 ∧ S2 (a2 + 1 + 4 * L + 72) = 15#5)
    (h16 : S1 (a1 + 1 + 4 * L + 72 + 1) = 16#5 ∧ S2 (a2 + 1 + 4 * L + 72 + 1) = 16#5) :
    ∀ m, m ≤ 1 + 4 * L + 72 + 1 → S1 (a1 + m) = S2 (a2 + m) ∧ S1 (a1 + m) ≠ 1#5 := by
  intro m hm
  by_cases c0 : m = 0
  · subst c0; simp only [Nat.add_zero]; rw [h0.1, h0.2]; exact ⟨rfl, by decide⟩
  by_cases c1 : m ≤ 4 * L
  · obtain ⟨a, b⟩ := h17 (m - 1) (by omega)
    rw [show a1 + 1 + (m - 1) = a1 + m by omega] at a; rw [show a2 + 1 + (m - 1) = a2 + m by omega] at b
    rw [a, b]; exact ⟨rfl, by decide⟩
  by_cases c2 : m < 1 + 4 * L + 72
  · obtain ⟨a, b⟩ := h14 (m - (1 + 4 * L)) (by omega)
    rw [show a1 + 1 + 4 * L + (m - (1 + 4 * L)) = a1 + m by omega] at a
    rw [show a2 + 1 + 4 * L + (m - (1 + 4 * L)) = a2 + m by omega] at b
    rw [a, b]; exact ⟨rfl, by decide⟩
  by_cases c3 : m = 1 + 4 * L + 72
  · rw [c3, show a1 + (1 + 4 * L + 72) = a1 + 1 + 4 * L + 72 by omega,
      show a2 + (1 + 4 * L + 72) = a2 + 1 + 4 * L + 72 by omega, h15.1, h15.2]; exact ⟨rfl, by decide⟩
  · rw [show m = 1 + 4 * L + 72 + 1 by omega, show a1 + (1 + 4 * L + 72 + 1) = a1 + 1 + 4 * L + 72 + 1 by omega,
      show a2 + (1 + 4 * L + 72 + 1) = a2 + 1 + 4 * L + 72 + 1 by omega, h16.1, h16.2]; exact ⟨rfl, by decide⟩


/-- The states from an `F_W` exit to the first result cycle are 12 .. 16 (no `IDLE`, no `CP_L`, no `SWP`). -/
theorem pre_states (S : Nat → BitVec 5) (d e0 : Nat)
    (h12 : ∀ q, q < 20 → S (d + 1 + q) = 12#5)
    (h13 : ∀ m, m < 4 * 3740 → S (d + 21 + m) = 13#5)
    (h14 : ∀ q, q < 72 → S (d + 21 + 4 * 3740 + q) = 14#5)
    (h15 : S (d + 21 + 4 * 3740 + 72) = 15#5)
    (hw0 : ∀ v, d + 21 + 4 * 3740 + 72 < v → v ≤ e0 → S v = 16#5) :
    ∀ t, d < t → t ≤ e0 → (S t = 12#5 ∨ S t = 13#5 ∨ S t = 14#5 ∨ S t = 15#5 ∨ S t = 16#5) := by
  intro t a b
  by_cases c1 : t < d + 21
  · have := h12 (t - (d + 1)) (by omega); rw [show d + 1 + (t - (d + 1)) = t by omega] at this; simp [this]
  by_cases c2 : t < d + 21 + 4 * 3740
  · have := h13 (t - (d + 21)) (by omega); rw [show d + 21 + (t - (d + 21)) = t by omega] at this; simp [this]
  by_cases c3 : t < d + 21 + 4 * 3740 + 72
  · have := h14 (t - (d + 21 + 4 * 3740)) (by omega)
    rw [show d + 21 + 4 * 3740 + (t - (d + 21 + 4 * 3740)) = t by omega] at this; simp [this]
  by_cases c4 : t = d + 21 + 4 * 3740 + 72
  · rw [c4, h15]; simp
  · rw [hw0 t (by omega) b]; simp

/-- The states over an `LD_L` phase, `L_S` and the following `L_W` stretch are 14 .. 16. -/
theorem gap_states (S : Nat → BitVec 5) (a e : Nat)
    (h14 : ∀ q, q < 72 → S (a + q) = 14#5) (h15 : S (a + 72) = 15#5)
    (hw : ∀ v, a + 72 < v → v ≤ e → S v = 16#5) :
    ∀ t, a ≤ t → t ≤ e → (S t = 14#5 ∨ S t = 15#5 ∨ S t = 16#5 ∨ S t = 18#5) := by
  intro t h1 h2
  by_cases c1 : t < a + 72
  · have := h14 (t - a) (by omega); rw [show a + (t - a) = t by omega] at this; simp [this]
  by_cases c2 : t = a + 72
  · rw [c2, h15]; simp
  · rw [hw t (by omega) h2]; simp

variable {dom : DomainConfig}

noncomputable section

/-- The top's sequencer state (stated once, so that facts are converted by rewriting, not by unfolding the top's
    state stream at concrete times). -/
theorem topW_st (x : TIn dom) (t : Nat) : (topW x).st t = st x t := rfl

/-! ## 2. One layer run, both sides -/

set_option maxHeartbeats 8000000 in
/-- ONE MATCHED LAYER RUN (`RunH`) of the closed model with the output feeder and the top: both in `L_W` at the result
    cycles, the `CP_L` stretches, the equal written lists (on the buffer's write ports) of length `L`, `L <= 1204`,
    equal histories, equal counts, and the exit (`OUT` both or the `LD_L` phase and `L_S` both). -/
theorem run_facts (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 e1 : Nat)
    (H : RunH x F (extO (liveSponge F) ext g r) g d1 d2 e1) :
    stx (liveSponge F) (extO (liveSponge F) ext g r) g e1 = 16#5 ∧ st x (d2 + (e1 - d1)) = 16#5 ∧
    cL F (extO (liveSponge F) ext g r) g e1 = tL x d1 d2 e1 ∧ 804 ≤ tL x d1 d2 e1 ∧ tL x d1 d2 e1 ≤ 1204 ∧
    (∀ m, m < 4 * tL x d1 d2 e1 → stx (liveSponge F) (extO (liveSponge F) ext g r) g (e1 + 1 + m) = 17#5) ∧
    (∀ m, m < 4 * tL x d1 d2 e1 → st x (d2 + (e1 - d1) + 1 + m) = 17#5) ∧
    acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t)) (e1 + 1)
        (4 * tL x d1 d2 e1) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + (e1 - d1) + 1) (4 * tL x d1 d2 e1) ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + (e1 - d1) + 1)
      (4 * tL x d1 d2 e1)).length = tL x d1 d2 e1 ∧
    shist (WO (liveSponge F) ext g r) (DD (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g))
        (dE (extO (liveSponge F) ext g r) g) e1 = shist (topW x) (topD x) (topE x) (d2 + (e1 - d1)) ∧
    lyc (WO (liveSponge F) ext g r) e1 = lyc (topW x) (d2 + (e1 - d1)) ∧
    ((stx (liveSponge F) (extO (liveSponge F) ext g r) g (e1 + 1 + 4 * tL x d1 d2 e1) = 18#5 ∧
      st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1) = 18#5 ∧ lyc (topW x) (d2 + (e1 - d1)) % 4 = 2) ∨
     ((∀ q, q < 72 → stx (liveSponge F) (extO (liveSponge F) ext g r) g (e1 + 1 + 4 * tL x d1 d2 e1 + q) = 14#5) ∧
      (∀ q, q < 72 → st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1 + q) = 14#5) ∧
      stx (liveSponge F) (extO (liveSponge F) ext g r) g (e1 + 1 + 4 * tL x d1 d2 e1 + 72) = 15#5 ∧
      st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1 + 72) = 15#5 ∧
      lyc (topW x) (d2 + (e1 - d1)) % 4 ≠ 2)) := by
  have Hc := H
  obtain ⟨hext, hd1, hd2, hn, hde, hidle, hfirst, hlast, hep, hdone⟩ := Hc
  obtain ⟨hcl, hge, s1, s2, hacc, hlyc, -, -, -, -, hx⟩ :=
    cpl_next_x x busy F hS hO (extO (liveSponge F) ext g r) g d1 d2 e1 H
  obtain ⟨h16c, hldc, h16t, -, -⟩ := Sparkle.IP.PQC.Proof.CopyLExit.cpl_lyc_x x busy F hS hO
    (extO (liveSponge F) ext g r) g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hdone
  have hle : tL x d1 d2 e1 ≤ 1204 := Sparkle.IP.PQC.Proof.CopyProfile.lLenV_le _ _
  have hs := stX (liveSponge F) (extO (liveSponge F) ext g r) g
  -- the closed writes are CopyLay's
  have hc : acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t))
      (e1 + 1) (4 * tL x d1 d2 e1) =
      acc (wEnX (liveSponge F) (extO (liveSponge F) ext g r) g) (wDataX (liveSponge F) (extO (liveSponge F) ext g r) g)
        (e1 + 1) (4 * tL x d1 d2 e1) := by
    apply acc_congr
    intro k hk
    obtain ⟨a, b⟩ := wO_cpl (liveSponge F) ext g r (e1 + 1 + k) (by rw [hs]; exact s1 k hk)
    exact ⟨a, fun _ => b⟩
  have ht : acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + (e1 - d1) + 1) (4 * tL x d1 d2 e1) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + (e1 - d1) + 1) (4 * tL x d1 d2 e1) := by
    apply acc_congr
    intro k hk
    obtain ⟨a, b⟩ := top_wcp x (d2 + (e1 - d1) + 1 + k)
    exact ⟨a, fun _ => b⟩
  have hlen : (acc (wEnX (liveSponge F) (extO (liveSponge F) ext g r) g)
      (wDataX (liveSponge F) (extO (liveSponge F) ext g r) g) (e1 + 1) (4 * tL x d1 d2 e1)).length = tL x d1 d2 e1 := by
    obtain ⟨-, -, -, hl⟩ := cplX_seq dom F (extO (liveSponge F) ext g r) g e1 h16c hldc
    have : (lLenV (cxR (liveSponge F) (extO (liveSponge F) ext g r) g e1).c.q.c
      (cxR (liveSponge F) (extO (liveSponge F) ext g r) g e1).c.h).toNat = tL x d1 d2 e1 := hcl
    rw [this] at hl
    rw [hl]; simp
  refine ⟨h16c, h16t, hcl, hge, hle, s1, s2, by rw [hc, hacc, ht], by rw [ht, ← hacc, hlen],
    hist_eq_x x busy F hS hO (extO (liveSponge F) ext g r) g d1 d2 e1 H, hlyc, ?_⟩
  rcases hx with h | ⟨a, b, c, d, -, -, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, c, d, e⟩

/-! ## 3. From the `F_W` exit to the first layer run -/

set_option maxHeartbeats 16000000 in
/-- FROM THE `F_W` EXIT TO THE FIRST RESULT CYCLE: `CP_R`, `CP_F`, `LD_L`, `L_S` on both sides (CopyLAgree's
    `cpf_copy_agree_x` on `extO`) and the closed count 0 at the first result cycle (`lyc_zero`, `lyc_hold`). -/
theorem pre_facts (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 e0 : Nat)
    (hep : EPre (WO (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WO (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WO (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < e0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ e0 →
      stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5) :
    (∀ q, q < 20 → stx (liveSponge F) (extO (liveSponge F) ext g r) g (d1 + 1 + q) = 12#5) ∧
    (∀ q, q < 20 → st x (d2 + 1 + q) = 12#5) ∧
    (∀ m, m < 4 * 3740 → stx (liveSponge F) (extO (liveSponge F) ext g r) g (d1 + 21 + m) = 13#5) ∧
    (∀ m, m < 4 * 3740 → st x (d2 + 21 + m) = 13#5) ∧
    acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t)) (d1 + 21)
        (4 * 3740) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740)).length = 3740 ∧
    (∀ q, q < 72 → stx (liveSponge F) (extO (liveSponge F) ext g r) g (d1 + 21 + 4 * 3740 + q) = 14#5) ∧
    stx (liveSponge F) (extO (liveSponge F) ext g r) g (d1 + 21 + 4 * 3740 + 72) = 15#5 ∧
    (∀ q, q < 72 → st x (d2 + 21 + 4 * 3740 + q) = 14#5) ∧ st x (d2 + 21 + 4 * 3740 + 72) = 15#5 ∧
    lyc (WO (liveSponge F) ext g r) e0 = 0 := by
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) ext g r) g) (dE (extO (liveSponge F) ext g r) g) (topW x)
      (topE x) d1 d2 := by rw [dE_extO]; exact hep
  have hW1 := ded_seqOK (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g)
  have hs : ∀ t, (WO (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) ext g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) ext g r) g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  obtain ⟨p1, -, p2, -, f1, f2, fEq, fT, l1, m1, l2, m2⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17 (extO (liveSponge F) ext g r) g d1 d2 hep'
      hx1 hx2 hn
  have hc : acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t))
      (d1 + 21) (4 * 3740) =
      acc (wEnX (liveSponge F) (extO (liveSponge F) ext g r) g) (wDataX (liveSponge F) (extO (liveSponge F) ext g r) g)
        (d1 + 21) (4 * 3740) := by
    apply acc_congr
    intro k hk
    obtain ⟨a, b⟩ := wO_cpf (liveSponge F) ext g r (d1 + 21 + k) (by rw [hs]; exact f1 k hk)
    exact ⟨a, fun _ => b⟩
  have ht : acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + 21) (4 * 3740) := by
    apply acc_congr
    intro k hk
    obtain ⟨a, b⟩ := top_wcp x (d2 + 21 + k)
    exact ⟨a, fun _ => b⟩
  have PS1 := pre_states (stx (liveSponge F) (extO (liveSponge F) ext g r) g) d1 e0 p1 f1 l1 m1 hord0.2
  have hly0 : lyc (WO (liveSponge F) ext g r) e0 = 0 := by
    have z := lyc_zero hW1 d1 (by rw [hx1'.1]; rfl)
    have hh := lyc_hold hW1 d1 (e0 - d1) (fun m hm => by
      rw [hs]
      by_cases e : m = 0
      · subst e; rw [Nat.add_zero, ← hs, hx1'.1]; decide
      · rcases PS1 (d1 + m) (by omega) (by omega) with h | h | h | h | h <;> rw [h] <;> decide)
    rw [show d1 + (e0 - d1) = e0 by omega] at hh
    rw [hh, z]
  refine ⟨p1, p2, f1, f2, by rw [hc, fEq, ht], by rw [ht, fT]; simp, l1, m1, l2, m2, hly0⟩

/-! ## 4. The top between the layer runs -/

set_option maxHeartbeats 16000000 in
/-- THE TOP BETWEEN THE LAYER RUNS (the reviewer's point on `hnext`): after the `CP_F` stretch's `L_S` and after each
    `CP_L` stretch's `L_S`, the top stays in `L_W` up to its own next result cycle `e2 j`, derived from the equal
    histories (`hist_exit` at the `F_W` exits, `hist_eq_x` at the result cycles) and the closed run order. Also: the
    `LD_L` phases after runs 0 and 1 on both sides and the closed count 0 at the first result cycle. -/
theorem top_gaps (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WO (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WO (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WO (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (D1 D2 E1 : Nat → Nat) (H : ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) ext g r) g (D1 j) (D2 j) (E1 j))
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5) :
    lyc (WO (liveSponge F) ext g r) (E1 0) = 0 ∧
    (d2 + 21 + 4 * 3740 + 72 < D2 0 + (E1 0 - D1 0) ∧
      ∀ v, d2 + 21 + 4 * 3740 + 72 < v → v ≤ D2 0 + (E1 0 - D1 0) → st x v = 16#5) ∧
    (∀ j, j < 2 →
      (∀ q, q < 72 → stx (liveSponge F) (extO (liveSponge F) ext g r) g
        (E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + q) = 14#5) ∧
      (∀ q, q < 72 → st x (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + q) = 14#5) ∧
      stx (liveSponge F) (extO (liveSponge F) ext g r) g (E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72) = 15#5 ∧
      st x (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72) = 15#5) ∧
    (∀ j, j < 2 → E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5) ∧
    (∀ j, j < 2 → D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) ∧
      ∀ v, D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v →
        v ≤ D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) → st x v = 16#5) ∧
    (stx (liveSponge F) (extO (liveSponge F) ext g r) g (E1 2 + 1 + 4 * tL x (D1 2) (D2 2) (E1 2)) = 18#5 ∧
      st x (D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2)) = 18#5) := by
  have hW1 := ded_seqOK (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g)
  have hW2 := top_seqOK x
  have hX : SeqE (WO (liveSponge F) ext g r) (DD (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g))
      (dE (extO (liveSponge F) ext g r) g)
      (fun t => (dR (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g) t).sc) := by
    have h := ded_seqE (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g) g
    rw [dE_extG, dE_extC, dE_extX] at h
    exact h
  have hs : ∀ t, (WO (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) ext g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) ext g r) g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  obtain ⟨p1, p2, f1, f2, -, -, l1, m1, l2, m2, hly0⟩ :=
    pre_facts x busy F hS hO hn17 ext g r d1 d2 (E1 0) hep hx1 hx2 hn hord0
  have hch := cpl_chain x busy F hS hO (extO (liveSponge F) ext g r) g D1 D2 E1 2 (Nat.le_refl _) H hly0 hnext
  have R := fun j (hj : j ≤ 2) => run_facts x busy F hS hO ext g r (D1 j) (D2 j) (E1 j) (H j hj)
  have BR : ∀ j, j < 2 →
      (∀ q, q < 72 → stx (liveSponge F) (extO (liveSponge F) ext g r) g
        (E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + q) = 14#5) ∧
      (∀ q, q < 72 → st x (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + q) = 14#5) ∧
      stx (liveSponge F) (extO (liveSponge F) ext g r) g (E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72) = 15#5 ∧
      st x (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72) = 15#5 := by
    intro j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hx⟩ := R j (by omega)
    obtain ⟨-, hlt, -⟩ := hch j (by omega)
    rcases hx with ⟨-, -, h2⟩ | ⟨a, b, c, d, -⟩
    · rw [hlt] at h2; omega
    · exact ⟨a, b, c, d⟩
  have hnx : ∀ j, j < 2 → E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5 := by
    intro j hj
    obtain ⟨-, -, hcl, -⟩ := R j (by omega)
    rw [← hcl]; exact hnext j hj
  -- run 0
  have hlt0 : nexit (WO (liveSponge F) ext g r) d1 < nexit (WO (liveSponge F) ext g r) (E1 0) := by
    unfold nexit
    have a := cnt_succ (isExit (WO (liveSponge F) ext g r)) d1
    rw [hx1] at a
    have b := cnt_mono (isExit (WO (liveSponge F) ext g r)) (d1 + 1) (E1 0 - (d1 + 1))
    rw [show d1 + 1 + (E1 0 - (d1 + 1)) = E1 0 by omega] at b
    simp only [ite_true] at a
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hh0, -, -⟩ := R 0 (by decide)
  have sA0 := hist_exit hW1 hX hW2 (top_seqE x) hx1'.1 hx2'.1 (by omega) hh0 hn hlt0
  have t16 : (topW x).st (d2 + 21 + 4 * 3740 + 72 + 1) = 16#5 :=
    w_st15 hW2 (d2 + 21 + 4 * 3740 + 72) (by rw [topW_st]; exact m2)
  have SC := same_cp (WO (liveSponge F) ext g r).st (topW x).st d1 d2 ⟨hx1'.1, hx2'.1⟩
    (fun q hq => ⟨by rw [hs]; exact p1 q hq, by rw [topW_st]; exact p2 q hq⟩)
    (fun m hm => ⟨by rw [hs]; exact f1 m hm, by rw [topW_st]; exact f2 m hm⟩)
    (fun q hq => ⟨by rw [hs]; exact l1 q hq, by rw [topW_st]; exact l2 q hq⟩)
    ⟨by rw [hs]; exact m1, by rw [topW_st]; exact m2⟩
    ⟨by rw [hs]; exact hord0.2 _ (by omega) (by omega), t16⟩
  have G0 := gap_gen (D1 := DD (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g))
    (D2 := topD x) (E1 := dE (extO (liveSponge F) ext g r) g) (E2 := topE x) d1 d2 (21 + 4 * 3740 + 72 + 1) (E1 0)
    (D2 0 + (E1 0 - D1 0)) (by omega) sA0 (fun m hm => (SC m hm).1) (fun m hm => (SC m (by omega)).2)
    (by
      rw [show d2 + (21 + 4 * 3740 + 72 + 1) = d2 + 21 + 4 * 3740 + 72 + 1 by omega,
        show d2 + 21 + 4 * 3740 + 72 + 1 - 1 = d2 + 21 + 4 * 3740 + 72 by omega, t16, topW_st, m2]; decide)
    (by omega) hh0 (fun v h1 h2 => by rw [hs]; exact hord0.2 v (by omega) h2)
  -- run `j` to run `j + 1`
  have TG : ∀ j, j < 2 →
      D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) ∧
      ∀ v, D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v →
        v ≤ D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) → st x v = 16#5 := by
    intro j hj
    obtain ⟨c16, t16', -, hge, -, s17c, s17t, -, -, hhj, -, -⟩ := R j (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, hhj1, -, -⟩ := R (j + 1) (by omega)
    obtain ⟨q14c, q14t, q15c, q15t⟩ := BR j hj
    obtain ⟨o, w⟩ := hnx j hj
    have u16 : (topW x).st (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 + 1) = 16#5 :=
      w_st15 hW2 (D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72) (by rw [topW_st]; exact q15t)
    have SR := same_run (WO (liveSponge F) ext g r).st (topW x).st (E1 j)
      (D2 j + (E1 j - D1 j)) (tL x (D1 j) (D2 j) (E1 j)) ⟨by rw [hs]; exact c16, by rw [topW_st]; exact t16'⟩
      (fun m hm => ⟨by rw [hs]; exact s17c m hm, by rw [topW_st]; exact s17t m hm⟩)
      (fun q hq => ⟨by rw [hs]; exact q14c q hq, by rw [topW_st]; exact q14t q hq⟩)
      ⟨by rw [hs]; exact q15c, by rw [topW_st]; exact q15t⟩ ⟨by rw [hs]; exact w _ (by omega) (by omega), u16⟩
    have G := gap_gen (D1 := DD (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g))
      (D2 := topD x) (E1 := dE (extO (liveSponge F) ext g r) g) (E2 := topE x) (E1 j) (D2 j + (E1 j - D1 j))
      (1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 + 1) (E1 (j + 1)) (D2 (j + 1) + (E1 (j + 1) - D1 (j + 1))) (by omega)
      hhj (fun m hm => (SR m hm).1) (fun m hm => (SR m (by omega)).2)
      (by
        rw [show D2 j + (E1 j - D1 j) + (1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 + 1) =
            D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 + 1 by omega,
          show D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 + 1 - 1 =
            D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 by omega, u16, topW_st, q15t]
        decide)
      (by omega) hhj1 (fun v h1 h2 => by rw [hs]; exact w v (by omega) h2)
    exact ⟨by omega, fun v h1 h2 => by rw [← topW_st]; exact G.2 v (by omega) h2⟩
  obtain ⟨-, -, -, -, -, -, -, h18⟩ := hch 2 (Nat.le_refl _)
  exact ⟨hly0, ⟨by omega, fun v h1 h2 => by rw [← topW_st]; exact G0.2 v (by omega) h2⟩, BR, hnx, TG, h18 rfl⟩

/-! ## 5. The output byte stream of one signature -/

set_option maxHeartbeats 16000000 in
/-- THE OUTPUT BYTE STREAM OF ONE SIGNATURE, TOP vs CLOSED MODEL (see the header). Runs `j = 0, 1, 2` of the sign
    (`RunH`), `e2 j = D2 j + (E1 j - D1 j)`, `L j = tL x (D1 j) (D2 j) (E1 j)`, `U1 = E1 2 + 4 L 2`,
    `U2 = e2 2 + 4 L 2` (the last `CP_L` cycles), `N = 20 + 3740 + L 0 + L 1 + L 2`. -/
theorem sig_out_agree (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WO (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WO (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WO (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (D1 D2 E1 : Nat → Nat) (H : ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) ext g r) g (D1 j) (D2 j) (E1 j))
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
      x.outReady.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)) :
    lyc (WO (liveSponge F) ext g r) (E1 0) = 0 ∧
    (d2 + 21 + 4 * 3740 + 72 < D2 0 + (E1 0 - D1 0) ∧
      ∀ v, d2 + 21 + 4 * 3740 + 72 < v → v ≤ D2 0 + (E1 0 - D1 0) → st x v = 16#5) ∧
    (∀ j, j < 2 → D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) ∧
      ∀ v, D2 j + (E1 j - D1 j) + 1 + 4 * tL x (D1 j) (D2 j) (E1 j) + 72 < v →
        v ≤ D2 (j + 1) + (E1 (j + 1) - D1 (j + 1)) → st x v = 16#5) ∧
    20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ≤ 7372 ∧
    (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).Mb (BitVec.ofNat 13 j)) =
      (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j)) ∧
    (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j)) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 0 + (E1 0 - D1 0) + 1)
        (4 * tL x (D1 0) (D2 0) (E1 0)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 1 + (E1 1 - D1 1) + 1)
        (4 * tL x (D1 1) (D2 1) (E1 1)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 2 + (E1 2 - D1 2) + 1)
        (4 * tL x (D1 2) (D2 2) (E1 2)) ∧
    (∃ c, c < d2 ∧ st x c = 8#5 ∧ st x (c + 1) = 9#5 ∧
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 = rBytes (dRS (DR (inAt (iD x)) c))) ∧
    (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).tot =
      BitVec.ofNat 13 (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2)) ∧
    (tOv x).totR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) =
      BitVec.ofNat 13 (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2)) ∧
    (∀ m, (∀ i, i < m → (WO (liveSponge F) ext g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + i) = false) →
      (WO (liveSponge F) ext g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = 18#5 ∧
      (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = 18#5 ∧
      (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).ov =
        (tOv x).outValidR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).oa =
        (tOv x).oaR.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      ((coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m)).oa).toNat <
        20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ∧
      oacc (WO (liveSponge F) ext g r) (fun t => (coR (liveSponge F) ext g r t).ov) r
          (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oacc (topW x) (fun t => (tOv x).outValidR.val t) (fun t => x.outReady.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      oLast (fun t => (coR (liveSponge F) ext g r t).ov) (fun t => (coR (liveSponge F) ext g r t).oa)
          (fun t => (coR (liveSponge F) ext g r t).tot) (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oLast (fun t => (tOv x).outValidR.val t) (fun t => (tOv x).oaR.val t) (fun t => (tOv x).totR.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      (WO (liveSponge F) ext g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      oData (fun t => (coR (liveSponge F) ext g r t).ov) (fun t => (coR (liveSponge F) ext g r t).rd)
          (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
        oData (fun t => (tOv x).outValidR.val t) (fun t => (tOv x).sigByte.val t)
          (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) ∧
      ((WO (liveSponge F) ext g r).dl (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = true →
        (WO (liveSponge F) ext g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5 ∧
        (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5)) := by
  have hW1 := ded_seqOK (liveSponge F) (eX (liveSponge F) (extO (liveSponge F) ext g r) g)
  have hW2 := top_seqOK x
  have hs : ∀ t, (WO (liveSponge F) ext g r).st t = stx (liveSponge F) (extO (liveSponge F) ext g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) ext g r) g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  obtain ⟨c1, c2, -, hc2, -, -, a2', b2', -, -, -, -, -, lr1, lr2⟩ :=
    Sparkle.IP.PQC.Proof.CprAgree.cpr_agree x busy F hS hO ext g r d1 d2 hep hx1 hx2 hn
  obtain ⟨p1, p2, f1, f2, fEq, fLen, l1, m1, l2, m2, -⟩ :=
    pre_facts x busy F hS hO hn17 ext g r d1 d2 (E1 0) hep hx1 hx2 hn hord0
  obtain ⟨hly0, G0, BR, hnx, TG, h18c, h18t⟩ :=
    top_gaps x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn D1 D2 E1 H hord0 hnext
  have R := fun j (hj : j ≤ 2) => run_facts x busy F hS hO ext g r (D1 j) (D2 j) (E1 j) (H j hj)
  obtain ⟨-, -, -, g0', le0, s17c0, s17t0, lst0, len0, -, -, -⟩ := R 0 (by decide)
  obtain ⟨-, -, -, g1', le1, s17c1, s17t1, lst1, len1, -, -, -⟩ := R 1 (by decide)
  obtain ⟨-, -, -, g2', le2, s17c2, s17t2, lst2, len2, -, -, -⟩ := R 2 (by decide)
  have o0 : E1 0 + 1 + 4 * tL x (D1 0) (D2 0) (E1 0) + 72 < E1 1 := (hnx 0 (by decide)).1
  have o1 : E1 1 + 1 + 4 * tL x (D1 1) (D2 1) (E1 1) + 72 < E1 2 := (hnx 1 (by decide)).1
  have p0 : D2 0 + (E1 0 - D1 0) + 1 + 4 * tL x (D1 0) (D2 0) (E1 0) + 72 < D2 1 + (E1 1 - D1 1) :=
    (TG 0 (by decide)).1
  have p1' : D2 1 + (E1 1 - D1 1) + 1 + 4 * tL x (D1 1) (D2 1) (E1 1) + 72 < D2 2 + (E1 2 - D1 2) :=
    (TG 1 (by decide)).1
  -- the states over the signature, both sides
  have SS1 := seg_states (WO (liveSponge F) ext g r).st d1 E1 (fun j => tL x (D1 j) (D2 j) (E1 j))
    (fun q hq => by rw [hs]; exact p1 q hq) (fun m hm => by rw [hs]; exact f1 m hm)
    (fun q hq => by rw [hs]; exact l1 q hq) (by rw [hs]; exact m1) hord0.1
    (fun v a b => by rw [hs]; exact hord0.2 v a b)
    (fun j hj m hm => by rw [hs]; exact ((R j hj).2.2.2.2.2.1) m hm)
    (fun j hj q hq => by rw [hs]; exact (BR j hj).1 q hq) (fun j hj => by rw [hs]; exact (BR j hj).2.2.1)
    (fun j hj => (hnx j hj).1) (fun j hj v a b => by rw [hs]; exact (hnx j hj).2 v a b)
  have SS2 := seg_states (topW x).st d2 (fun j => D2 j + (E1 j - D1 j)) (fun j => tL x (D1 j) (D2 j) (E1 j))
    (fun q hq => by rw [topW_st]; exact p2 q hq) (fun m hm => by rw [topW_st]; exact f2 m hm)
    (fun q hq => by rw [topW_st]; exact l2 q hq) (by rw [topW_st]; exact m2) G0.1
    (fun v a b => by rw [topW_st]; exact G0.2 v a b)
    (fun j hj m hm => by rw [topW_st]; exact ((R j hj).2.2.2.2.2.2.1) m hm)
    (fun j hj q hq => by rw [topW_st]; exact (BR j hj).2.1 q hq) (fun j hj => by rw [topW_st]; exact (BR j hj).2.2.2)
    (fun j hj => (TG j hj).1) (fun j hj v a b => by rw [topW_st]; exact (TG j hj).2 v a b)
  -- the write lists
  have AW1 := acc_whole (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t))
    d1 E1 (fun j => tL x (D1 j) (D2 j) (E1 j)) hord0.1 (fun j hj => (hnx j hj).1)
    (fun t a b => wO_off (liveSponge F) ext g r t (by
      rw [hs]; exact gap_states _ (d1 + 21 + 4 * 3740) (E1 0) l1 m1 hord0.2 t a b))
    (fun j hj t a b => wO_off (liveSponge F) ext g r t (by
      rw [hs]; exact gap_states _ _ (E1 (j + 1)) (BR j hj).1 (BR j hj).2.2.1 (hnx j hj).2 t a b))
  have AW2 := acc_whole (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t)
    d2 (fun j => D2 j + (E1 j - D1 j)) (fun j => tL x (D1 j) (D2 j) (E1 j)) G0.1 (fun j hj => (TG j hj).1)
    (fun t a b => top_off x t (gap_states _ (d2 + 21 + 4 * 3740) _ l2 m2 G0.2 t a b))
    (fun j hj t a b => top_off x t (gap_states _ _ _ (BR j hj).2.1 (BR j hj).2.2.2 (TG j hj).2 t a b))
  have listEq : acc (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wDataO (coR (liveSponge F) ext g r t))
      (d1 + 1) (E1 2 + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d1 + 1)) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t)
      (d2 + 1) (D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d2 + 1)) := by
    rw [AW1, AW2, lr1, lr2, fEq, lst0, lst1, lst2]
  have hN : (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t)
      (d2 + 1) (D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d2 + 1))).length =
      20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) := by
    rw [AW2, List.length_append, List.length_append, List.length_append, List.length_append, lr2, fLen, len0, len1,
      len2]
    simp [rBytes]
  have hNle : 20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ≤ 7372 := by
    omega
  -- the buffers
  have SB1 := side_buf hW1 (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => wAddrO (coR (liveSponge F) ext g r t))
    (fun t => wDataO (coR (liveSponge F) ext g r t)) (fun t => (coR (liveSponge F) ext g r t).dR)
    (fun t => (coR (liveSponge F) ext g r t).Mb) (co_drfeed (liveSponge F) ext g r) (co_mem (liveSponge F) ext g r)
    (fun t h => co_addr (liveSponge F) ext g r t h) d1 (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2)) hx1'.1 (by omega)
    (fun t a b => ⟨(in1217_ne (SS1 t a b)).1, (in1217_ne (SS1 t a b)).2.1⟩)
    (by rw [show E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 - (d1 + 1) =
          E1 2 + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d1 + 1) by omega, listEq, hN]; omega)
  have SB2 := side_buf hW2 (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wAddr.val t) (fun t => (tOv x).wData.val t)
    (fun t => (tRv x).dR.val t) (fun t => oBuf x t) (top_drfeed x) (top_mem x)
    (fun t h => top_addr x t (by rw [← topW_st]; exact h)) d2 (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2))
    hx2'.1 (by omega) (fun t a b => ⟨(in1217_ne (SS2 t a b)).1, (in1217_ne (SS2 t a b)).2.1⟩)
    (by rw [show D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 - (d2 + 1) =
          D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d2 + 1) by omega, hN]; omega)
  rw [show E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 - (d1 + 1) =
    E1 2 + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d1 + 1) by omega, listEq, hN] at SB1
  rw [show D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 - (d2 + 1) =
    D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) - (d2 + 1) by omega, hN] at SB2
  -- the last `CP_L` cycles and the `OUT` entries
  have h17c : (WO (liveSponge F) ext g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2)) = 17#5 := by
    have := s17c2 (4 * tL x (D1 2) (D2 2) (E1 2) - 1) (by omega)
    rw [show E1 2 + 1 + (4 * tL x (D1 2) (D2 2) (E1 2) - 1) = E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) by omega] at this
    rw [hs]; exact this
  have h17t : (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2)) = 17#5 := by
    have := s17t2 (4 * tL x (D1 2) (D2 2) (E1 2) - 1) (by omega)
    rw [show D2 2 + (E1 2 - D1 2) + 1 + (4 * tL x (D1 2) (D2 2) (E1 2) - 1) =
      D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) by omega] at this
    rw [topW_st]; exact this
  have e18c : (WO (liveSponge F) ext g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) = 18#5 := by
    rw [show E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 = E1 2 + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) by omega, hs]
    exact h18c
  have e18t : (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) = 18#5 := by
    rw [show D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 =
      D2 2 + (E1 2 - D1 2) + 1 + 4 * tL x (D1 2) (D2 2) (E1 2) by omega, topW_st]
    exact h18t
  -- `tot`
  have T1 := side_tot hW1 (fun t => wEnO (coR (liveSponge F) ext g r t)) (fun t => (coR (liveSponge F) ext g r t).dR)
    (fun t => (coR (liveSponge F) ext g r t).tot) (co_drfeed (liveSponge F) ext g r) (co_tot (liveSponge F) ext g r)
    (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2)) h17c e18c (by
      intro hcp
      have hst : stx (liveSponge F) (extO (liveSponge F) ext g r) g (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2)) = 17#5 := by
        rw [← hs]; exact h17c
      rw [cpX17 (liveSponge F) (extO (liveSponge F) ext g r) g _ hst] at hcp
      have hst' : stO (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2))) = 17#5 := by
        unfold stO; rw [co_x]; exact hst
      have hk := kph_eq (liveSponge F) ext g r _ (by rw [hst']; decide)
      show wEnO _ = true
      unfold wEnO
      rw [hst', hk, co_x]
      unfold cpEndC at hcp
      simp only [Bool.and_eq_true] at hcp
      rw [hcp.1]; rfl)
  have T2 := side_tot hW2 (fun t => (tOv x).wEn.val t) (fun t => (tRv x).dR.val t) (fun t => (tOv x).totR.val t)
    (top_drfeed x) (top_tot x) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2)) h17t e18t (by
      intro hcp
      have hst : st x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2)) = 17#5 := by rw [← topW_st]; exact h17t
      have hc : (tSeq x).cpEnd.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2)) = true := hcp
      rw [Sparkle.IP.PQC.Proof.CopyLen.cpEnd_eq, hst] at hc
      simp only [Bool.and_eq_true] at hc
      show (tOv x).wEn.val _ = true
      rw [owen, hst, hc.1.2]; rfl)
  rw [SB1.1] at T1
  rw [SB2.1] at T2
  -- the stream
  have hbv : ((BitVec.ofNat 13 (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) +
      tL x (D1 2) (D2 2) (E1 2))).toNat) =
      20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hM : ∀ j, j < 20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) →
      (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).Mb (BitVec.ofNat 13 j) =
      oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j) := by
    intro j hj
    have e := SB1.2.trans SB2.2.symm
    exact List.map_inj_left.mp e j (List.mem_range.mpr hj)
  have OA := out_agree hW1 hW2 (co_outF (liveSponge F) ext g r) (top_outF x)
    (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2)) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2))
    (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))
    (by rw [h17c]; decide) (by rw [h17t]; decide) e18c e18t (by omega) (by omega)
    (by show ((coR (liveSponge F) ext g r _).tot).toNat = _; rw [T1]; exact hbv)
    (by show (coR (liveSponge F) ext g r _).tot = (tOv x).totR.val _; rw [T1, T2]) hM hr
  refine ⟨hly0, ⟨G0.1, fun v a b => by rw [← topW_st]; exact G0.2 v a b⟩,
    fun j hj => ⟨(TG j hj).1, fun v a b => by rw [← topW_st]; exact (TG j hj).2 v a b⟩, hNle,
    SB1.2.trans SB2.2.symm, SB2.2.trans AW2, ⟨c2, hc2, a2', b2', lr2⟩, T1, T2, fun m hb => ?_⟩
  obtain ⟨a, b, c, d, e, -, -, -, f, g', h, i, j⟩ := OA m hb
  exact ⟨a, b, c, d, e, f, g', h, i, j⟩

/-! ## 6. The official profile: `N = 6772` -/

open Sparkle.IP.PQC.Proof.TopHistView (tHv)
open Sparkle.IP.PQC.Proof.TopFView (tFv fv_same)

/-- THE PROFILE'S `h`: with `hIn` tied to 5, the top's latched `hR` is 5 at every cycle of a sign (states 4 .. 17). -/
theorem hR_profile (x : TIn dom) (hh : ∀ t, x.hIn.val t = 5#5) (t : Nat)
    (hs : Sparkle.IP.PQC.Proof.TopSeqInv.inSign (st x t)) : (tHv x).hR.val t = 5#5 := by
  obtain ⟨s0, hs0, hok, -⟩ := Sparkle.IP.PQC.Proof.TopSeqInv.sign_back x t hs
  have hsg : (tFv x).cmdSign.val s0 = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hso, -⟩ :=
      Sparkle.IP.PQC.Proof.TopSeqView.sq_comb x (Signal.loop (Sparkle.IP.PQC.Proof.SpArbiterBridge.nextOf (tI x) (tB x))) s0
    change (tSeq x).cmdSignOk.val s0 = true at hok
    rw [hso] at hok
    simp only [Bool.and_eq_true] at hok
    rw [(fv_same x (Signal.loop (Sparkle.IP.PQC.Proof.SpArbiterBridge.nextOf (tI x) (tB x)))).2.2.2.2.2.2.2.2.2.2.1]
    exact hok.1.1
  have key : ∀ n, (tFv x).hR.val (s0 + 1 + n) = 5#5 := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, (Sparkle.IP.PQC.Proof.TopForsFeed.top_fv_run x s0).2.1, hsg, hh]; rfl
    | succ n ih =>
      rw [← Nat.add_assoc, (Sparkle.IP.PQC.Proof.TopForsFeed.top_fv_run x _).2.1, hh, ih]
      cases (tFv x).cmdSign.val (s0 + 1 + n) <;> rfl
  rw [Sparkle.IP.PQC.Proof.CopyLAgree.top_hR]
  show (tFv x).hR.val t = 5#5
  have := key (t - (s0 + 1))
  rwa [show s0 + 1 + (t - (s0 + 1)) = t by omega] at this

set_option maxHeartbeats 16000000 in
/-- THE OFFICIAL PROFILE's LENGTHS (`nTIn = 17`, `hIn = 5`): the three `CP_L` lengths are 904, 904, 1204, so
    `N = 20 + 3740 + 904 + 904 + 1204 = 6772 < 8192` (`sig_out_agree`'s `N`, the buffer's `totR`). -/
theorem profile_len (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5) (hh5 : ∀ t, x.hIn.val t = 5#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WO (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WO (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WO (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (D1 D2 E1 : Nat → Nat) (H : ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) ext g r) g (D1 j) (D2 j) (E1 j))
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) ext g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) ext g r) g v = 16#5) :
    tL x (D1 0) (D2 0) (E1 0) = 904 ∧ tL x (D1 1) (D2 1) (E1 1) = 904 ∧ tL x (D1 2) (D2 2) (E1 2) = 1204 ∧
    20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) = 6772 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hly0⟩ :=
    pre_facts x busy F hS hO hn17 ext g r d1 d2 (E1 0) hep hx1 hx2 hn hord0
  have hch := cpl_chain x busy F hS hO (extO (liveSponge F) ext g r) g D1 D2 E1 2 (Nat.le_refl _) H hly0 hnext
  have L : ∀ j, j ≤ 2 → tL x (D1 j) (D2 j) (E1 j) = (lLenV (BitVec.ofNat 2 j) 5#5).toNat := by
    intro j hj
    obtain ⟨t16, -⟩ := (run_facts x busy F hS hO ext g r (D1 j) (D2 j) (E1 j) (H j hj)).2
    obtain ⟨-, -, -, hly, -⟩ := hch j hj
    have hR := hR_profile x hh5 _ (by rw [t16]; unfold Sparkle.IP.PQC.Proof.TopSeqInv.inSign; decide)
    show (lLenV ((tSeq x).lyR.val (D2 j + (E1 j - D1 j))) ((tHv x).hR.val (D2 j + (E1 j - D1 j)))).toNat = _
    rw [hly, hR]
  rw [L 0 (by decide), L 1 (by decide), L 2 (by decide)]
  decide

end

end Sparkle.IP.PQC.Proof.OutAgree

#print axioms Sparkle.IP.PQC.Proof.OutAgree.w_st15
#print axioms Sparkle.IP.PQC.Proof.OutAgree.same_cp
#print axioms Sparkle.IP.PQC.Proof.OutAgree.same_run
#print axioms Sparkle.IP.PQC.Proof.OutAgree.run_facts
#print axioms Sparkle.IP.PQC.Proof.OutAgree.pre_facts
#print axioms Sparkle.IP.PQC.Proof.OutAgree.top_gaps
#print axioms Sparkle.IP.PQC.Proof.OutAgree.sig_out_agree
#print axioms Sparkle.IP.PQC.Proof.OutAgree.hR_profile
#print axioms Sparkle.IP.PQC.Proof.OutAgree.profile_len
