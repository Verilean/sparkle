/-
  IP.PQC.Proof.CopyAgree — THE FORS COPY `CP_F`, TOP vs CLOSED MODEL: the same bytes, from the external offers before
  FORS's completion only (notes/pqc/shared-sponge.md, section 15.27, item 2).

  The closed model is CopyClosed's `ccR (liveSponge F) ext g` (ForsClosed's model with the copy address `aR` driving
  FORS's `rdAddr`, `lenR`, the registered read, and `CP_F`'s copy end fed back); its sequencer is
  `WC (liveSponge F) ext g`.
  * `closed_copyseq_fors`: the closed model's `CP_F` satisfies CopyLen's `CopySeq` (the statement `top_copyseq_fors`
    proves for the top): `4 L` cycles, the bytes FORS's signature memory at its completion gated by `okR` there.
  * `cpf_copy_agree`: at the `k`-th `F_W` exits `d1` (closed) / `d2` (top), with `EPre` up to the exits only (no
    later input, no `LCmdPre`) and `nTR <> 0` at the top's exit, the following `CP_F` stretches have the same length
    `4 L` (`L = fLenV nTR`; the closed `nT` equals the top's `nTR` at the exits, ForsExit `nT_exit`), both are left to
    `LD_L`, and the byte lists written over them are equal: on each side the `j`-th byte is FORS's signature memory one
    cycle before the write at address `j` gated by `okR` at the write (`cpC_use` / `cpf_use`), held from the completion
    (`cpfC_seq` / `cpf_seq`), and the memories / `okR` at the completions agree (`top_fors_exit_cgx`).
-/
import IP.PQC.Proof.CopyClosed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.CopyAgree

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf)
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0)
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopHistView (fLenV)
open Sparkle.IP.PQC.Proof.CopyLen (CopySeq copyseq_eq cpf_seq top_copyseq_fors)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsSplit (R fr_okR)
open Sparkle.IP.PQC.Proof.ForsLink (fState)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed (topG)
open Sparkle.IP.PQC.Proof.ForsExit
open Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

variable {dom : DomainConfig}

/-- The top's FORS-side `nT` is the sequencer's `nTR`. -/
theorem top_nTR (x : TIn dom) (t : Nat) : (topG x).nT t = (tSeq x).nTR.val t := by
  have h := (Sparkle.IP.PQC.Proof.TopFView.fv_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.2.2.2.2.1
  exact congrArg (fun s => s.val t) h

/-- THE CLOSED MODEL'S `CP_F` SATISFIES `CopySeq` (after an `F_W` exit at `d` with `nT <> 0`, for the `CP_F` stretch
    entered at `e + 1`): the connection obligation of CopyLen, proved by construction. -/
theorem closed_copyseq_fors {σ : Type} (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hsp : SpongeOK dom sp F) (ext : Nat → DIn) (g : Nat → MIn)
    (d : Nat) (hx : isExit (WC sp ext g) d = true) (hn : (ccR sp ext g d).c.nT ≠ 0#5)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → stc sp ext g j ≠ 14#5)
    (he : stc sp ext g (e + 1) = 13#5) (hpre : stc sp ext g e ≠ 13#5) :
    CopySeq (stc sp ext g) (wEnC sp ext g) (wDataC sp ext g) 13#5 e (fLenV (ccR sp ext g d).c.nT).toNat
      (fr_okR (R (xfG sp (extC sp ext g) g) d))
      (fun j => (R (xfG sp (extC sp ext g) g) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12)) := by
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx
  have h11 : stc sp ext g d = 11#5 := by show (ccR sp ext g d).c.q.m.st = _; rw [← stC]; exact hx.1
  obtain ⟨h1, hs, hl, hw⟩ := cpfC_seq sp ext g dom F hsp d h11 hx.2 hn e hde hmid he hpre
  exact ⟨h1, hs, by rw [hl]; decide, hw⟩

/-- THE FORS COPY, TOP vs CLOSED MODEL (see the header). -/
theorem cpf_copy_agree (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WC (liveSponge F) ext g) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WC (liveSponge F) ext g) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WC (liveSponge F) ext g) d1 = nexit (topW x) d2)
    (hnT : (tSeq x).nTR.val d2 ≠ 0#5)
    (e1 : Nat) (hde1 : d1 ≤ e1) (hmid1 : ∀ j, d1 < j → j ≤ e1 → stc (liveSponge F) ext g j ≠ 14#5)
    (he1 : stc (liveSponge F) ext g (e1 + 1) = 13#5) (hpre1 : stc (liveSponge F) ext g e1 ≠ 13#5)
    (e2 : Nat) (hde2 : d2 ≤ e2) (hmid2 : ∀ j, d2 < j → j ≤ e2 → st x j ≠ 14#5)
    (he2 : st x (e2 + 1) = 13#5) (hpre2 : st x e2 ≠ 13#5) :
    1 ≤ (fLenV ((tSeq x).nTR.val d2)).toNat ∧
    (∀ m, m < 4 * (fLenV ((tSeq x).nTR.val d2)).toNat → stc (liveSponge F) ext g (e1 + 1 + m) = 13#5) ∧
    stc (liveSponge F) ext g (e1 + 1 + 4 * (fLenV ((tSeq x).nTR.val d2)).toNat) = 14#5 ∧
    (∀ m, m < 4 * (fLenV ((tSeq x).nTR.val d2)).toNat → st x (e2 + 1 + m) = 13#5) ∧
    st x (e2 + 1 + 4 * (fLenV ((tSeq x).nTR.val d2)).toNat) = 14#5 ∧
    acc (wEnC (liveSponge F) ext g) (wDataC (liveSponge F) ext g) (e1 + 1)
        (4 * (fLenV ((tSeq x).nTR.val d2)).toNat) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e2 + 1)
        (4 * (fLenV ((tSeq x).nTR.val d2)).toNat) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e2 + 1)
        (4 * (fLenV ((tSeq x).nTR.val d2)).toNat) =
      (List.range (fLenV ((tSeq x).nTR.val d2)).toNat).map (fun j => if fr_okR (fState (fI0 x) d2) then
        (fState (fI0 x) d2).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) := by
  have H := top_fors_exit_cgx x busy F hS hO (extC (liveSponge F) ext g) g d1 d2
    (by rw [dE_extC]; exact hep) hx1 hx2 hn
  obtain ⟨-, -, -, -, hM, hOk, -, -, -, -, -, hN⟩ := H
  have hNc : (ccR (liveSponge F) ext g d1).c.nT = (tSeq x).nTR.val d2 := by
    rw [cc_c, ← top_nTR]; exact hN
  have hC := closed_copyseq_fors (liveSponge F) F (liveSponge_ok dom F) ext g d1 hx1 (by rw [hNc]; exact hnT)
    e1 hde1 hmid1 he1 hpre1
  rw [hNc, hM, hOk] at hC
  have hx2' := hx2
  simp only [isExit, topW, Bool.and_eq_true, beq_iff_eq] at hx2'
  have h11 : st x d2 = 11#5 := hx2'.1
  have hfd : (tSeq x).fors.done.val d2 = true := hx2'.2
  have hT := top_copyseq_fors x busy F hS hO d2 h11 hfd hnT e2 hde2 hmid2 he2 hpre2
  obtain ⟨-, a, b, c⟩ := cpf_seq x busy F hS hO d2 h11 hfd hnT e2 hde2 hmid2 he2 hpre2
  have h11c : stc (liveSponge F) ext g d1 = 11#5 := by
    simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1; show (ccR (liveSponge F) ext g d1).c.q.m.st = _
    rw [← stC]; exact hx1.1
  have hfdc : (WC (liveSponge F) ext g).fd d1 = true := by
    simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1; exact hx1.2
  obtain ⟨-, a1, b1, -⟩ := cpfC_seq (liveSponge F) ext g dom F (liveSponge_ok dom F) d1 h11c hfdc
    (by rw [hNc]; exact hnT) e1 hde1 hmid1 he1 hpre1
  rw [hNc] at a1 b1
  have hEq := copyseq_eq _ _ _ _ _ _ 13#5 e1 e2 _ _ _ hC hT
  exact ⟨hC.1, a1, b1, a, b, hEq, c⟩

end Sparkle.IP.PQC.Proof.CopyAgree

#print axioms Sparkle.IP.PQC.Proof.CopyAgree.top_nTR
#print axioms Sparkle.IP.PQC.Proof.CopyAgree.closed_copyseq_fors
#print axioms Sparkle.IP.PQC.Proof.CopyAgree.cpf_copy_agree
