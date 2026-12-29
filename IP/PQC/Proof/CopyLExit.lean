/-
  IP.PQC.Proof.CopyLExit — THE `CP_L` COPY WITH ITS EXIT AND THE LAYER COUNTER, TOP vs CLOSED MODEL
  (notes/pqc/shared-sponge.md, section 15.29).

  CopyLAgree's `cpl_copy_agree` states the equal length, the two `4 L`-cycle `CP_L` stretches and the equal byte lists,
  but drops where the stretches are left (`LD_L` or `OUT`) and the equal layer counter. The length `lLenV lyR h`
  alone cannot tell `lyR = 0` from `lyR = 1`, so the counter is needed to connect to the next layer. Here:
  1. GENERIC (`cpl_keep`, `cpl_exit`; any sequencer with `SeqOK` and `LyOK`): after an `L_W` exit at `c` (state 16 at
     `c`) followed by `n >= 1` cycles of `CP_L` and a state other than `CP_L` at `c + 1 + n`, the count `lyc` is the
     same at `c` and at the last `CP_L` cycle `c + n` (no sign command outside `IDLE`; no copy end before the last
     `CP_L` cycle, `cp17_iff`; the last copy end takes effect at `c + n + 1`), and the state at `c + 1 + n` is `OUT`
     (18) if `lyc c % 4 = 2`, else `LD_L` (14) (`cp17` with the flag `LyOK` at the last cycle). Nothing after
     `c + 1 + n` is used: no later `LCmdPre`, no `BPre17`.
  2. `cpl_lyc_x`: at matched layer completions (hypotheses of `cpl_copy_agree`), equal `lyc` at the result cycles
     (`lyc_hist` and the equal histories in `L_W`, `shist_eq16`), with the states and the layer's `done` there.
  3. `cpl_copy_agree'`: `cpl_copy_agree`'s conclusion, plus the equal counter (`lyR` of the closed model = the top's
     `lyR`, and equal `lyc`), the count unchanged up to the last `CP_L` cycle on both sides, and BOTH sides leave
     `CP_L` to `OUT` (with `lyc % 4 = 2`) or BOTH to `LD_L` (with `lyc % 4 <> 2`) at the same offset.
-/
import IP.PQC.Proof.CopyLAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CopyLExit

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LyCount (lyc LyOK sgn cpl cp17 cp17_iff lyc_hist lyR_top top_lyOK)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq lI0)
open Sparkle.IP.PQC.Proof.DigFeed (sgn_off)
open Sparkle.IP.PQC.Proof.CopyLAgree

/-! ## 1. Generic: the count and the exit of a `CP_L` stretch -/

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- THE COUNT IS UNCHANGED from an `L_W` exit at `c` up to the last `CP_L` cycle `c + n`. -/
theorem cpl_keep (hW : SeqOK W kx lx) (c n : Nat) (h16 : W.st c = 16#5)
    (hs : ∀ m, m < n → W.st (c + 1 + m) = 17#5) : ∀ k, k ≤ n → lyc W (c + k) = lyc W c
  | 0 => fun _ => rfl
  | k + 1 => fun hk => by
    have ih := cpl_keep hW c n h16 hs k (by omega)
    have hn1 : W.st (c + k) ≠ 1#5 := by
      cases k with
      | zero => rw [Nat.add_zero, h16]; decide
      | succ k => rw [show c + (k + 1) = c + 1 + k by omega, hs k (by omega)]; decide
    have hsg : sgn W (c + k) = false := sgn_off hW _ hn1
    have hcl : cpl W (c + k) = false := by
      unfold cpl
      cases k with
      | zero => rw [Nat.add_zero, h16]; rfl
      | succ k =>
        have a : W.st (c + (k + 1)) = 17#5 := by rw [show c + (k + 1) = c + 1 + k by omega]; exact hs k (by omega)
        have b : W.st (c + (k + 1) + 1) = 17#5 := by
          rw [show c + (k + 1) + 1 = c + 1 + (k + 1) by omega]; exact hs (k + 1) (by omega)
        have e := cp17_iff hW _ a
        rw [a, b] at e
        rw [a, ← e]; rfl
    rw [← Nat.add_assoc]
    show (if sgn W (c + k) then 0 else if cpl W (c + k) then lyc W (c + k) + 1 else lyc W (c + k)) = _
    rw [hsg, hcl]; exact ih

/-- THE EXIT OF A `CP_L` STRETCH: entered after an `L_W` exit at `c`, `n >= 1` cycles of `CP_L`, left at `c + 1 + n`:
    the count at the last `CP_L` cycle is the count at `c`, and the state at `c + 1 + n` is `OUT` (18) iff
    `lyc c % 4 = 2`, else `LD_L` (14). -/
theorem cpl_exit (hW : SeqOK W kx lx) (hly : LyOK W) (c n : Nat) (h16 : W.st c = 16#5) (hn : 1 ≤ n)
    (hs : ∀ m, m < n → W.st (c + 1 + m) = 17#5) (hout : W.st (c + 1 + n) ≠ 17#5) :
    lyc W (c + n) = lyc W c ∧ W.st (c + 1 + n) = (if lyc W c % 4 = 2 then 18#5 else 14#5) := by
  have hk := cpl_keep hW c n h16 hs n (Nat.le_refl _)
  refine ⟨hk, ?_⟩
  have a : W.st (c + n) = 17#5 := by rw [show c + n = c + 1 + (n - 1) by omega]; exact hs (n - 1) (by omega)
  have e := cp17_iff hW _ a
  have hst : W.st (c + n + 1) = W.st (c + 1 + n) := by rw [show c + n + 1 = c + 1 + n by omega]
  have hcp : W.cp (c + n) = true := by
    rw [← e, hst, a]; simpa using hout
  have hf := hly (c + n) a hcp
  have hx := cp17 hW _ a
  rw [hst, hcp, hf, hk] at hx
  rw [hx]
  by_cases h2 : lyc W c % 4 = 2 <;> simp [h2]

end G

/-! ## 2. Equal counts at matched layer completions -/

open Sparkle.IP.PQC.Proof.TopHistView (hV tHv lLenV)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopSeqInv (st top_kq lay_df)
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.TopLayerChain (l_ded_runOK)

variable {dom : DomainConfig}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- THE SAME COUNT AT THE RESULT CYCLES (hypotheses of `cpl_copy_agree`): both sequencers in `L_W` at `e1` /
    `e2 = d2 + (e1 - d1)`, both layers `done` there, and `lyc` equal (equal histories in `L_W`, `lyc_hist`). -/
theorem cpl_lyc_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat)
    (hext : LCmdPre (lxX (liveSponge F) ext g) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxX (liveSponge F) ext g d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R (lxX (liveSponge F) ext g) e1) = 0#5)
    (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxX (liveSponge F) ext g) u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (lxX (liveSponge F) ext g u) = false)
    (hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1)))
    (hdone : lr_doneR (R (lxX (liveSponge F) ext g) e1) = true) :
    stx (liveSponge F) ext g e1 = 16#5 ∧ lr_doneR (cxR (liveSponge F) ext g e1).c.q.m.l = true ∧
    st x (d2 + (e1 - d1)) = 16#5 ∧ (tSeq x).lay.done.val (d2 + (e1 - d1)) = true ∧
    lyc (WX (liveSponge F) ext g) e1 = lyc (topW x) (d2 + (e1 - d1)) := by
  obtain ⟨-, ⟨hst1, hst2, hdn, -, -⟩, hcm, hsh⟩ :=
    Sparkle.IP.PQC.Proof.LayResX.layer_result_x x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast
      hep
  have hlr : ∀ t, R (lxX (liveSponge F) ext g) t = (cxR (liveSponge F) ext g t).c.q.m.l :=
    lX_run (liveSponge F) ext g
  have h16W : (WX (liveSponge F) ext g).st e1 = 16#5 := hst1 e1 hde (Nat.le_refl _)
  have h16c : stx (liveSponge F) ext g e1 = 16#5 := by rw [← stX]; exact h16W
  have hldc : lr_doneR (cxR (liveSponge F) ext g e1).c.q.m.l = true := by rw [← hlr]; exact hdone
  have h16t : st x (d2 + (e1 - d1)) = 16#5 := hst2 _ (by omega) (Nat.le_refl _)
  have hldt : (tSeq x).lay.done.val (d2 + (e1 - d1)) = true := by
    rw [(lay_df x _).1, ← hdn]; exact hdone
  have hq := top_kq x busy F hS hO
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eX (liveSponge F) ext g)
  obtain ⟨hWl, hWk, hW, -, -⟩ := ded_hyps_live dom F (eX (liveSponge F) ext g)
  have hX : SeqE (WX (liveSponge F) ext g) (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g)
      (fun t => (dR (liveSponge F) (eX (liveSponge F) ext g) t).sc) :=
    ded_seqE (liveSponge F) (eX (liveSponge F) ext g) g
  have hok := l_ded_runOK (lxX (liveSponge F) ext g) _ _ _ _ hE hG hP hN oE oG oP oN hWl
    (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lxX (liveSponge F) ext g) t) :=
    fun t => (run_inv (lxX (liveSponge F) ext g) _ hok t).2
  have hko := Sparkle.IP.PQC.Proof.KeygenSplit.k_ded_runOK _ _ hK oK hWk
  have hqk : ∀ t, kReq (KR (kxD (liveSponge F) (eX (liveSponge F) ext g)) t) = false →
      (kxD (liveSponge F) (eX (liveSponge F) ext g) t).dn = false := fun t h => (hko.quiet t h).2
  have hW2 := top_seqOK x
  have hbout : (boutS 16#5 (WX (liveSponge F) ext g) e1).length =
      (boutS 16#5 (topW x) (d2 + (e1 - d1))).length := by
    have a1 := nrun_bout hW (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g) e1
    have a2 := nrun_bout hW2 (topD x) (topE x) (d2 + (e1 - d1))
    have c1 := nrun_const (W := WX (liveSponge F) ext g) (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g)
      (d1 + 1) (e1 - (d1 + 1)) (fun u h1 h2 => hst1 u (by omega) (by omega))
    have c2 := nrun_const (W := topW x) (topD x) (topE x) (d2 + 1) (e1 - (d1 + 1))
      (fun u h1 h2 => hst2 u (by omega) (by omega))
    rw [show d1 + 1 + (e1 - (d1 + 1)) = e1 by omega] at c1
    rw [show d2 + 1 + (e1 - (d1 + 1)) = d2 + (e1 - d1) by omega] at c2
    have n1 := nrun_lnst (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g) hW hqk hl1 (d1 + 1)
    have n2 := nrun_lnst (topD x) (topE x) hW2 hq (top_linv2 x) (d2 + 1)
    have hl : lnst (lxX (liveSponge F) ext g) (d1 + 1) = lnst (lInAt (lI0 x)) (d2 + 1) := by
      unfold lnst; rw [hcm]
    rw [h16W] at a1
    rw [show (topW x).st (d2 + (e1 - d1)) = 16#5 from h16t] at a2
    simp only [ite_true] at a1 a2
    dsimp only [WX, WC, lxX, eX] at a1 a2 c1 c2 n1 n2 hl ⊢
    omega
  have hshEq : shist (WX (liveSponge F) ext g) (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g) e1 =
      shist (topW x) (topD x) (topE x) (d2 + (e1 - d1)) :=
    shist_eq16 hW hX hW2 (top_seqE x) h16W h16t (hsh e1 _ (Nat.le_refl _) (Nat.le_refl _)) hbout
  refine ⟨h16c, hldc, h16t, hldt, ?_⟩
  rw [lyc_hist hW hX, lyc_hist hW2 (top_seqE x), hshEq]

/-! ## 3. The layer copy with its exit and the counter -/

set_option maxHeartbeats 4000000 in
/-- THE LAYER COPY `CP_L`, TOP vs CLOSED MODEL, WITH ITS EXIT AND THE COUNTER: `cpl_copy_agree`'s conclusion (same
    length, both stretches `4 L` cycles, equal byte lists) and, for connecting to the next layer: the closed model's
    `lyR` equals the top's at the result cycles and the counts `lyc` are equal there; the counts are unchanged up to
    the last `CP_L` cycles `e1 + 4 L` / `e2 + 4 L`; and BOTH sides leave `CP_L` to `OUT` (18, with `lyc % 4 = 2`) or
    BOTH to `LD_L` (14, with `lyc % 4 <> 2`), at `e1 + 1 + 4 L` / `e2 + 1 + 4 L`. Same hypotheses as
    `cpl_copy_agree` (no later `LCmdPre`, no `BPre17`). -/
theorem cpl_copy_agree' (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat)
    (hext : LCmdPre (lxX (liveSponge F) ext g) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxX (liveSponge F) ext g d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R (lxX (liveSponge F) ext g) e1) = 0#5)
    (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxX (liveSponge F) ext g) u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (lxX (liveSponge F) ext g u) = false)
    (hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1)))
    (hdone : lr_doneR (R (lxX (liveSponge F) ext g) e1) = true) :
    lLenV (cxR (liveSponge F) ext g e1).c.q.c (cxR (liveSponge F) ext g e1).c.h =
      lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1))) ∧
    804 ≤ (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat ∧
    (∀ m, m < 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat →
      stx (liveSponge F) ext g (e1 + 1 + m) = 17#5) ∧
    (∀ m, m < 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat →
      st x (d2 + (e1 - d1) + 1 + m) = 17#5) ∧
    acc (wEnX (liveSponge F) ext g) (wDataX (liveSponge F) ext g) (e1 + 1)
        (4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + (e1 - d1) + 1)
        (4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + (e1 - d1) + 1)
        (4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) =
      (List.range (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat).map
        (fun j => if lr_okR (lState (lI0 x) (d2 + (e1 - d1))) then
          (lState (lI0 x) (d2 + (e1 - d1))).Msig ((BitVec.ofNat 12 j).extractLsb' 0 11) else 0#8) ∧
    (cxR (liveSponge F) ext g e1).c.q.c = (tSeq x).lyR.val (d2 + (e1 - d1)) ∧
    lyc (WX (liveSponge F) ext g) e1 = lyc (topW x) (d2 + (e1 - d1)) ∧
    lyc (WX (liveSponge F) ext g)
        (e1 + 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) =
      lyc (WX (liveSponge F) ext g) e1 ∧
    lyc (topW x)
        (d2 + (e1 - d1) + 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) =
      lyc (topW x) (d2 + (e1 - d1)) ∧
    ((stx (liveSponge F) ext g
        (e1 + 1 + 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) = 18#5 ∧
      st x (d2 + (e1 - d1) + 1 +
        4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) = 18#5 ∧
      lyc (topW x) (d2 + (e1 - d1)) % 4 = 2) ∨
     (stx (liveSponge F) ext g
        (e1 + 1 + 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) = 14#5 ∧
      st x (d2 + (e1 - d1) + 1 +
        4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat) = 14#5 ∧
      lyc (topW x) (d2 + (e1 - d1)) % 4 ≠ 2)) := by
  obtain ⟨hLen, g1, s1, s2, hacc, w2⟩ :=
    cpl_copy_agree x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hdone
  obtain ⟨h16c, hldc, h16t, hldt, hlyc⟩ :=
    cpl_lyc_x x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hdone
  -- the exits as given by the stretch theorems (`LD_L` or `OUT`)
  obtain ⟨-, -, x2, -⟩ := Sparkle.IP.PQC.Proof.CopyLen.cpl_seq x (top_kq x busy F hS hO) _ h16t hldt
  obtain ⟨-, -, x1, -⟩ := cplX_seq dom F ext g e1 h16c hldc
  rw [hLen] at x1
  -- the generic exit on both sides
  have hW := ded_seqOK (liveSponge F) (eX (liveSponge F) ext g)
  have hlyW : LyOK (WX (liveSponge F) ext g) :=
    ded_lyOK_F (liveSponge F) (extG (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g) g
  have hL1 : 1 ≤ 4 * (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat := by
    omega
  obtain ⟨k1, o1⟩ := cpl_exit hW hlyW e1 _ (by rw [stX]; exact h16c) hL1 (fun m h => by rw [stX]; exact s1 m h)
    (by rw [stX]; rcases x1 with h | h <;> rw [h] <;> decide)
  obtain ⟨k2, o2⟩ := cpl_exit (top_seqOK x) (top_lyOK x) (d2 + (e1 - d1)) _ h16t hL1 s2
    (by rcases x2 with h | h <;> (show st x _ ≠ _; rw [h]; decide))
  rw [stX, hlyc] at o1
  have hly : (cxR (liveSponge F) ext g e1).c.q.c = (tSeq x).lyR.val (d2 + (e1 - d1)) := by
    rw [lyX, lyR_top, hlyc]
  refine ⟨hLen, g1, s1, s2, hacc, w2, hly, hlyc, k1, k2, ?_⟩
  by_cases h2 : lyc (topW x) (d2 + (e1 - d1)) % 4 = 2
  · simp only [h2, ↓reduceIte] at o1 o2
    exact Or.inl ⟨o1, o2, h2⟩
  · simp only [h2, ↓reduceIte] at o1 o2
    exact Or.inr ⟨o1, o2, h2⟩

end

end Sparkle.IP.PQC.Proof.CopyLExit

#print axioms Sparkle.IP.PQC.Proof.CopyLExit.cpl_keep
#print axioms Sparkle.IP.PQC.Proof.CopyLExit.cpl_exit
#print axioms Sparkle.IP.PQC.Proof.CopyLExit.cpl_lyc_x
#print axioms Sparkle.IP.PQC.Proof.CopyLExit.cpl_copy_agree'
