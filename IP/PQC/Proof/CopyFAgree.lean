/-
  IP.PQC.Proof.CopyFAgree — FROM FORS's EXIT THROUGH `CP_R` AND `CP_F` TO THE FOLLOWING `LD_L`, TOP vs CLOSED MODEL,
  with the `CP_F` entry and `nTR <> 0` derived (notes/pqc/shared-sponge.md, section 15.28, item 1).

  CopyAgree's `cpf_copy_agree` takes the `CP_F` entries `e1 + 1` / `e2 + 1` after the `F_W` exits and `nTR <> 0` at the
  top's exit as hypotheses. Here both are derived:
  * the entries: on both sides `CP_R` lasts exactly 20 cycles after the exit (`CprFeed.cpr_run`, with `RFeed` for the
    closed model `ccR (liveSponge F) ext g` by construction, `ded_rfeed_G` on `extC`, and for the generated top,
    `top_rfeed`), so `e = d + 20` on each side;
  * `nTR <> 0`: with the profile's tied port `nTIn = 17`, `nTR = 17` in `F_W` (`CopyProfile.nTR_profile`), so the copy
    has `L = fLenV 17 = 3740` bytes.
  `cpf_copy_agree_p`: at the `k`-th `F_W` exits `d1` (closed) / `d2` (top), from `EPre` up to the exits and
  `nTIn = 17`: `CP_R` over `d + 1 .. d + 20`, `CP_F` over `d + 21 .. d + 21 + 4 * 3740 - 1` on both sides, the byte
  lists written over the two `CP_F` stretches are equal (FORS's signature memory at the top's exit at addresses
  `0 .. 3739`, gated by `okR` there), and THE FOLLOWING `LD_L` IS ALIGNED: entered at `d + 21 + 4 * 3740` on both sides,
  it lasts 72 cycles (SeedWin's `ll_run`, with `SFeed` on both sides) and is left to `L_S` at the same offset.
  (The layer's loads in `LD_L` are the layer's command data, `LCmdPre`, still open.)
-/
import IP.PQC.Proof.CopyAgree
import IP.PQC.Proof.TopCprFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.CopyFAgree

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0)
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopHistView (fLenV)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsSplit (fr_okR)
open Sparkle.IP.PQC.Proof.ForsLink (fState)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.ForsExit
open Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyAgree
open Sparkle.IP.PQC.Proof.CprFeed
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

variable {dom : DomainConfig}

/-- The closed model's sequencer has `RFeed`. -/
theorem wc_rfeed {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) :
    RFeed (WC sp ext g) (FDc sp (extG sp (extC sp ext g) g) g) := ded_rfeed_G sp (extC sp ext g) g

/-- THE PHASES AFTER AN `F_W` EXIT for any sequencer with `SeqOK`, `RFeed` and `SFeed`: `CP_R` over `d + 1 .. d + 20`,
    `CP_F` entered at `d + 21`; if `CP_F` then lasts `4 L` cycles and is left to `LD_L`, the `LD_L` phase lasts 72
    cycles and is left to `L_S`. -/
theorem after_exit {W : SeqW} {kx : Nat → KeygenModel.KInV} {lx : Nat → LayerLink.LInV}
    {F : Sparkle.IP.PQC.Proof.DigFeed.FdS} {E : Nat → EIn} {G : Sparkle.IP.PQC.Proof.ForsFeed.GS}
    {M : Sparkle.IP.PQC.Proof.MemWin.MS} {wp : Nat → Bool}
    (hW : SeqOK W kx lx) (hr : RFeed W F) (hs : Sparkle.IP.PQC.Proof.SeedWin.SFeed W E F G M wp)
    (d L : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) (hL : 1 ≤ L)
    (hcp : ∀ m, m < 4 * L → W.st (d + 21 + m) = 13#5) (hld : W.st (d + 21 + 4 * L) = 14#5) :
    (∀ r, r < 20 → W.st (d + 1 + r) = 12#5) ∧ W.st (d + 21) = 13#5 ∧
    (∀ r, r < 72 → W.st (d + 21 + 4 * L + r) = 14#5) ∧ W.st (d + 21 + 4 * L + 72) = 15#5 := by
  obtain ⟨a, b⟩ := cpr_run hW hr d h11 hfd
  have h13 := hcp (4 * L - 1) (by omega)
  rw [show d + 21 + (4 * L - 1) = d + 21 + 4 * L - 1 by omega] at h13
  obtain ⟨r1, r2⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW hs (d + 21 + 4 * L - 1) (by rw [h13]; decide)
    (by rw [show d + 21 + 4 * L - 1 + 1 = d + 21 + 4 * L by omega]; exact hld)
  rw [show d + 21 + 4 * L - 1 + 1 = d + 21 + 4 * L by omega] at r1 r2
  exact ⟨a, b, fun r hr' => (r1 r (by omega)).st, r2⟩

/-- FROM FORS's EXIT TO THE FOLLOWING `LD_L`, TOP vs CLOSED MODEL (see the header): `EPre` up to the exits, the exit
    rank and the profile's `nTIn = 17` only. -/
theorem cpf_copy_agree_p (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WC (liveSponge F) ext g) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WC (liveSponge F) ext g) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WC (liveSponge F) ext g) d1 = nexit (topW x) d2) :
    (∀ r, r < 20 → stc (liveSponge F) ext g (d1 + 1 + r) = 12#5) ∧ stc (liveSponge F) ext g (d1 + 21) = 13#5 ∧
    (∀ r, r < 20 → st x (d2 + 1 + r) = 12#5) ∧ st x (d2 + 21) = 13#5 ∧
    (tSeq x).nTR.val d2 = 17#5 ∧
    (∀ m, m < 4 * 3740 → stc (liveSponge F) ext g (d1 + 21 + m) = 13#5) ∧
    (∀ m, m < 4 * 3740 → st x (d2 + 21 + m) = 13#5) ∧
    acc (wEnC (liveSponge F) ext g) (wDataC (liveSponge F) ext g) (d1 + 21) (4 * 3740) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + 21) (4 * 3740) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + 21) (4 * 3740) =
      (List.range 3740).map (fun j => if fr_okR (fState (fI0 x) d2) then
        (fState (fI0 x) d2).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) ∧
    (∀ r, r < 72 → stc (liveSponge F) ext g (d1 + 21 + 4 * 3740 + r) = 14#5) ∧
    stc (liveSponge F) ext g (d1 + 21 + 4 * 3740 + 72) = 15#5 ∧
    (∀ r, r < 72 → st x (d2 + 21 + 4 * 3740 + r) = 14#5) ∧ st x (d2 + 21 + 4 * 3740 + 72) = 15#5 := by
  have hW1 := ded_seqOK (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) (extC (liveSponge F) ext g) g) g)
  have hW2 := top_seqOK x
  have hst1 : ∀ t, (WC (liveSponge F) ext g).st t = stc (liveSponge F) ext g t := stC (liveSponge F) ext g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, topW, Bool.and_eq_true, beq_iff_eq] at hx2'
  have h11t : st x d2 = 11#5 := hx2'.1
  have h17 := Sparkle.IP.PQC.Proof.CopyProfile.nTR_profile x hn17 d2 h11t
  obtain ⟨a1, b1, c1, e1'⟩ := cpr_entry hW1 (wc_rfeed (liveSponge F) ext g) d1 hx1'.1 hx1'.2
  obtain ⟨a2, b2, c2, e2'⟩ := cpr_entry hW2 (Sparkle.IP.PQC.Proof.TopCprFeed.top_rfeed x) d2 hx2'.1 hx2'.2
  rw [hst1] at c1 e1'
  have b1' : ∀ j, d1 < j → j ≤ d1 + 20 → stc (liveSponge F) ext g j ≠ 14#5 := fun j h h' => by
    rw [← hst1]; exact b1 j h h'
  have H := cpf_copy_agree x busy F hS hO ext g d1 d2 hep hx1 hx2 hn (by rw [h17]; decide) (d1 + 20) a1 b1' c1 e1'
    (d2 + 20) a2 b2 c2 e2'
  rw [h17, Sparkle.IP.PQC.Proof.CopyProfile.fLenV_17] at H
  simp only [show d1 + 20 + 1 = d1 + 21 by omega, show d2 + 20 + 1 = d2 + 21 by omega] at H
  obtain ⟨-, s1, l1, s2, l2, hEq, hT⟩ := H
  have hs1 := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (extC (liveSponge F) ext g) g
  have hs2 := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  obtain ⟨p1, q1, r1, t1⟩ := after_exit hW1 (wc_rfeed (liveSponge F) ext g) hs1 d1 3740 hx1'.1 hx1'.2 (by omega)
    (fun m hm => by rw [hst1]; exact s1 m hm) (by rw [hst1]; exact l1)
  obtain ⟨p2, q2, r2, t2⟩ := after_exit hW2 (Sparkle.IP.PQC.Proof.TopCprFeed.top_rfeed x) hs2 d2 3740 hx2'.1
    hx2'.2 (by omega) s2 l2
  exact ⟨fun r h => by rw [← hst1]; exact p1 r h, by rw [← hst1]; exact q1, p2, q2, h17, s1, s2, hEq, hT,
    fun r h => by rw [← hst1]; exact r1 r h, by rw [← hst1]; exact t1, r2, t2⟩

end Sparkle.IP.PQC.Proof.CopyFAgree

#print axioms Sparkle.IP.PQC.Proof.CopyFAgree.wc_rfeed
#print axioms Sparkle.IP.PQC.Proof.CopyFAgree.after_exit
#print axioms Sparkle.IP.PQC.Proof.CopyFAgree.cpf_copy_agree_p
