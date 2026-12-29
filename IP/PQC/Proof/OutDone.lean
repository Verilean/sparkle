/-
  IP.PQC.Proof.OutDone — THE ACCEPTED BYTES OF A COMPLETED SIGNATURE OUTPUT (notes/pqc/shared-sponge.md, section
  15.32, item 4).

  `sig_out_done`: under the hypotheses of OutAgree's `sig_out_agree` (in particular `RunH` for the three layer runs,
  which still contains `LCmdPre`), IF the top's output handshake completes, i.e. there is a first `doneLast` at offset
  `m` after the `OUT` entry `U + 1` (no `doneLast` before), then the list of bytes the top's output port ACCEPTED over
  `U + 1 .. U + 1 + m` (`outAcc` cycles, `outData`) has exactly `N` elements (`N = 20 + 3740 + L0 + L1 + L2`, 6772 at
  the profile: OutAgree's `profile_len`), it IS the signature buffer at the `OUT` entry at addresses `0 .. N - 1`,
  i.e. the write list `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2`, which equals the closed model's buffer, and both
  sequencers are in `SWP` right after. Output completion itself is NOT claimed: `outReady` is a free external input and
  may stay low forever, in which case there is no such `m` (no liveness).
-/
import IP.PQC.Proof.OutAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutDone

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.TopOutView (tOv)
open Sparkle.IP.PQC.Proof.OutPhase (oBuf oAcc oDat top_out)
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

variable {dom : DomainConfig}

theorem bv13_succ (a N : Nat) (ha : a + 1 ≤ N) (hN : N < 8192) :
    (BitVec.ofNat 13 a + 1#13 == BitVec.ofNat 13 N) = decide (a + 1 = N) := by
  have e : (BitVec.ofNat 13 a + 1#13 = BitVec.ofNat 13 N) ↔ a + 1 = N := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · intro h; subst h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  by_cases h : a + 1 = N
  · simp [e.mpr h, h]
  · have : ¬ (BitVec.ofNat 13 a + 1#13 = BitVec.ofNat 13 N) := fun c => h (e.mp c)
    simp [this, h]

/-- THE ACCEPTED BYTES OF A COMPLETED OUTPUT: at the first `doneLast` after the `OUT` entry, the top has accepted
    exactly the `N` bytes of the signature buffer at the `OUT` entry, in address order (= the write list
    `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` = the closed model's buffer), and both sides go to `SWP`. -/
theorem sig_out_done (x : TIn dom) (busy : Nat → Bool)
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
      x.outReady.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m))
    (m : Nat)
    (hf : ∀ i, i < m → (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + i) = false)
    (hd : (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = true) :
    (acc (oAcc x) (oDat x) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (m + 1)).length =
      20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) ∧
    acc (oAcc x) (oDat x) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (m + 1) =
      (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => oBuf x (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (BitVec.ofNat 13 j)) ∧
    acc (oAcc x) (oDat x) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (m + 1) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 0 + (E1 0 - D1 0) + 1)
        (4 * tL x (D1 0) (D2 0) (E1 0)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 1 + (E1 1 - D1 1) + 1)
        (4 * tL x (D1 1) (D2 1) (E1 1)) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 2 + (E1 2 - D1 2) + 1)
        (4 * tL x (D1 2) (D2 2) (E1 2)) ∧
    acc (oAcc x) (oDat x) (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1) (m + 1) =
      (List.range (20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2))).map
        (fun j => (coR (liveSponge F) ext g r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1)).Mb (BitVec.ofNat 13 j)) ∧
    (topW x).st (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5 ∧
    (WO (liveSponge F) ext g r).st (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m + 1) = 0#5 := by
  obtain ⟨-, -, -, hN, hb1, hb2, -, -, ht2, hout⟩ :=
    Sparkle.IP.PQC.Proof.OutAgree.sig_out_agree x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn D1 D2 E1 H hord0
      hnext hr
  -- the top's last `CP_L` cycle is not `OUT`
  obtain ⟨-, -, -, h804, -, -, s2, -⟩ :=
    Sparkle.IP.PQC.Proof.OutAgree.run_facts x busy F hS hO ext g r (D1 2) (D2 2) (E1 2) (H 2 (Nat.le_refl _))
  generalize hA : D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) = A at *
  generalize hB : E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) = B at *
  generalize hNN : 20 + 3740 + tL x (D1 0) (D2 0) (E1 0) + tL x (D1 1) (D2 1) (E1 1) + tL x (D1 2) (D2 2) (E1 2) = N
    at *
  have hu : st x A ≠ 18#5 := by
    have := s2 (4 * tL x (D1 2) (D2 2) (E1 2) - 1) (by omega)
    rw [show D2 2 + (E1 2 - D1 2) + 1 + (4 * tL x (D1 2) (D2 2) (E1 2) - 1) = A by omega] at this
    rw [this]; decide
  -- the closed side has no `doneLast` before `m` either
  have hcf : ∀ i, i ≤ m → ∀ j, j < i → (WO (liveSponge F) ext g r).dl (B + 1 + j) = false := by
    intro i
    induction i with
    | zero => intro _ j hj; exact absurd hj (by omega)
    | succ i ih =>
      intro hi j hj
      by_cases c : j < i
      · exact ih (by omega) j c
      · have e : j = i := by omega
        subst e
        rw [(hout j (ih (by omega))).2.2.2.2.2.2.2.1]
        exact hf j (by omega)
  have hst : ∀ i, i ≤ m → st x (A + 1 + i) = 18#5 := fun i hi => (hout i (hcf i hi)).2.1
  obtain ⟨-, T1, T2, -, -, -, T7⟩ := top_out x A (m + 1) hu (fun i hi => hst i (by omega))
  have hlast := (hout m (hcf m (Nat.le_refl _))).2.2.2.2.2.2.2.2.2
  have hdl : (WO (liveSponge F) ext g r).dl (B + 1 + m) = true := by
    rw [(hout m (hcf m (Nat.le_refl _))).2.2.2.2.2.2.2.1]; exact hd
  obtain ⟨z1, z2⟩ := hlast hdl
  have z2' : st x (A + 1 + m + 1) = 0#5 := z2
  have hN8 : N < 8192 := by omega
  -- the accepted count stays below `N` up to `m`
  have inv : ∀ i, i ≤ m → (acc (oAcc x) (oDat x) (A + 1) i).length + 1 ≤ N := by
    intro i
    induction i with
    | zero => intro _; show 0 + 1 ≤ N; omega
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      have e7 := T7 i (by omega)
      rw [show A + 1 + i + 1 = A + 1 + (i + 1) by omega, hst (i + 1) hi, ht2, bv13_succ _ _ hi' hN8] at e7
      rw [acc_succ]
      by_cases ca : oAcc x (A + 1 + i) = true
      · rw [ca] at e7
        have hne : (acc (oAcc x) (oDat x) (A + 1) i).length + 1 ≠ N := by
          intro c; rw [c] at e7; simp at e7
        simp [ca]; omega
      · simp only [Bool.not_eq_true] at ca
        simp [ca]; omega
  -- at `m` the accepted byte is the last
  have e7 := T7 m (by omega)
  rw [z2', ht2, bv13_succ _ _ (inv m (Nat.le_refl _)) hN8] at e7
  have hcond : (oAcc x (A + 1 + m) && decide ((acc (oAcc x) (oDat x) (A + 1) m).length + 1 = N)) = true := by
    cases c : (oAcc x (A + 1 + m) && decide ((acc (oAcc x) (oDat x) (A + 1) m).length + 1 = N))
    · rw [c] at e7; exact absurd e7 (by decide)
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hlen : (acc (oAcc x) (oDat x) (A + 1) (m + 1)).length = N := by
    rw [acc_succ]; simp [hcond.1]; exact hcond.2
  have hlist := T2 (m + 1) (Nat.le_refl _)
  rw [hlen] at hlist
  refine ⟨hlen, hlist, hlist.trans hb2, hlist.trans hb1.symm, z2, z1⟩

end Sparkle.IP.PQC.Proof.OutDone

#print axioms Sparkle.IP.PQC.Proof.OutDone.bv13_succ
#print axioms Sparkle.IP.PQC.Proof.OutDone.sig_out_done
