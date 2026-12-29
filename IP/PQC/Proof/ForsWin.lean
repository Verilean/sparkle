/-
  IP.PQC.Proof.ForsWin — the key part of FORS's `LD_F` windows DERIVED from the digest's load windows (`WinPre`), so
  that FORS's idle commands need only the SEED part of the windows (notes/pqc/shared-sponge.md, section 15.25).

  1. `lf_att`: an `LD_D -> LD_F` step `t` lies 112 cycles after the `RD -> LD_D` step `v` of its attempt (`ld_run`;
     the sequencer cannot return to `LD_D` from 6 / 7 / 8).
  2. `fwin_key`: the first 20 bytes of the `LD_F` window (`bM` from `pP + 32`) are the bytes 32 .. 51 of the `LD_D`
     window of the same attempt (`winAt`): `LD_D` writes `bM` only below 32 (segment 0 clears at `fP`), `LD_F` does not
     write it, and `pP` is back at its `LD_D`-entry value after 20 increments (`ptr_lt`).
  3. `SWinPreK`: the 32 seed-buffer bytes `sM` from `sP` at the `k`-th phase entries (both `LD_F`) agree.
     `fwinpre_of`: `WinPre` + `SWinPreK` (+ `DCmdPre` for the phase kinds and attempt index) give `FWinPreK`.
  4. `fcmdpre_cgs`, `top_fors_chain_cgs`: the live forms with only `EPre` and `SWinPreK` (`WinPre` from `EPre`,
     `FeedLive.winpre_c`).
  NOT derived: `SWinPreK` (the seed buffer `sM` / `sP` at the `LD_F` entries as a function of the external seed loads
  since the last clear; it needs the `LD_L` phase in closed form for `sP`'s return and the clear-sweep of `sM`).
-/
import IP.PQC.Proof.ForsBlk
import IP.PQC.Proof.ForsLiveW

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsWin

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestModel (DInV RunOK)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK bpre8_of)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed ent isEnt itn inc20 winAt winL segOf pPOf byteOf RunInv ld_run app32_ne
  WinPre w_into5 idx_of_pre acc_le)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed ptr_lt itn20_20 acc_mem)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsBlk

/-- The 32 seed-buffer bytes from `sP` at `u`. -/
def swinL (G : GS) (u : Nat) : List (BitVec 8) := (List.range 32).map (fun j => G.sM u (0#2 ++ (G.sP u + BitVec.ofNat 5 j)))

/-- THE SEED WINDOWS AGREE at the phase entries with the same index (both `LD_F`). -/
def SWinPreK (W1 : SeqW) (G1 : GS) (W2 : SeqW) (G2 : GS) (B1 B2 : Nat) : Prop :=
  ∀ (k t1 t2 : Nat), (pent W1 B1)[k]? = some t1 → (pent W2 B2)[k]? = some t2 → W1.st t1 = 5#5 → W2.st t2 = 5#5 →
    swinL G1 (t1 + 1) = swinL G2 (t2 + 1)

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {x : Nat → DInV} {F : FdS} {M : MS}
  {xf : Nat → FInV} {G : GS}

/-- An `LD_D -> LD_F` step lies 112 cycles after its attempt's `RD -> LD_D` step. -/
theorem lf_att (hW : SeqOK W kx lx) (hf : DFeed W E x F) {v t : Nat} (hv : v < t) (he : isEnt W v = true)
    (hr : ∀ w, v < w → w ≤ t → inA (W.st w) = true) (h5 : W.st t = 5#5) (h6 : W.st (t + 1) = 6#5) : t = v + 112 := by
  simp only [isEnt, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨H, h6'⟩ := ld_run hW hf v he.1 he.2
  rcases Nat.lt_trichotomy t (v + 112) with c | c | c
  · exfalso
    have := (H (t - v) (by omega)).st
    rw [show v + 1 + (t - v) = t + 1 by omega, h6] at this
    exact absurd this (by decide)
  · exact c
  · exfalso
    have key : ∀ s : BitVec 5, inA s = true → s ≠ 5#5 → s = 6#5 ∨ s = 7#5 ∨ s = 8#5 := by decide +kernel
    have hind : ∀ n, v + 113 + n ≤ t → W.st (v + 113 + n) ≠ 5#5 := by
      intro n
      induction n with
      | zero => intro _; rw [show v + 113 + 0 = v + 1 + 112 by omega, h6']; decide
      | succ n ih =>
        intro hn e
        have hp := ih (by omega)
        rcases w_into5 hW (v + 113 + n) (by rw [show v + 113 + n + 1 = v + 113 + (n + 1) by omega]; exact e) with a | a
        · rcases key _ (hr _ (by omega) (by omega)) hp with b | b | b <;> rw [a] at b <;> exact absurd b (by decide)
        · exact hp a
    exact hind (t - (v + 113)) (by omega) (by rw [show v + 113 + (t - (v + 113)) = t by omega]; exact h5)

theorem segOf_32 (r : Nat) (hr : r < 20) : segOf (32 + r) = 1#3 := by
  unfold segOf; simp [show ¬ (32 + r < 32) by omega, show 32 + r < 52 by omega]

/-- THE KEY PART OF THE `LD_F` WINDOW is the `LD_D` window's bytes 32 .. 51 of the same attempt. -/
theorem fwin_key (hW : SeqOK W kx lx) (hf : DFeed W E x F) (hm : MFeed W E kx F M) (hg : FFeed W E xf F G xd)
    (v : Nat) (h4 : W.st v = 4#5) (h5 : W.st (v + 1) = 5#5) (h6 : W.st (v + 113) = 6#5) (r : Nat) (hr : r < 20) :
    fwinAt F G (v + 113) r = winAt F (v + 1) (32 + r) := by
  obtain ⟨H, -⟩ := ld_run hW hf v h4 h5
  have H1 := H 111 (by omega)
  have hst : W.st (v + 112) = 5#5 := by have := H1.st; rwa [show v + 1 + 111 = v + 112 by omega] at this
  obtain ⟨-, -, ep, -, eb, -⟩ := hg.ent6 (v + 112) hst h6
  have hp0 : F.pP (v + 113) = F.pP (v + 1) := by
    rw [ep]; have := H1.p; rw [show v + 1 + 111 = v + 112 by omega] at this; rw [this]
    unfold pPOf; rw [show min (111 - 32) 20 = 20 by omega]
    exact itn20_20 _ (ptr_lt hW hm (v + 1)).1
  have hb : ∀ p : BitVec 5, F.bM (v + 113) ((0#2 ++ p) + 32#7) = F.bM (v + 1) ((0#2 ++ p) + 32#7) := by
    intro p
    rw [eb]; have := H1.bm ((0#2 ++ p) + 32#7) (fun j _ _ e => app32_ne _ _ e)
    rwa [show v + 1 + 111 = v + 112 by omega] at this
  unfold fwinAt winAt
  have s0 : segF r = 0#3 := by unfold segF; simp [hr]
  rw [s0, segOf_32 r hr]
  unfold fbyteOf byteOf pPF pPOf
  simp only [beq_self_eq_true, ite_true, show (1#3 == 0#3) = false by decide, Bool.false_eq_true, ite_false]
  rw [hp0, hb, show 32 + r - 32 = r by omega]

end G

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {E1 E2 : Nat → EIn}
  {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS} {xD1 xD2 : Nat → DInV} {M1 M2 : MS}
  {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- `FWinPreK` FROM THE DIGEST'S LOAD WINDOWS AND THE SEED WINDOWS. -/
theorem fwinpre_of (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (df1 : DFeed W1 E1 xD1 F1)
    (df2 : DFeed W2 E2 xD2 F2) (m1 : MFeed W1 E1 kx1 F1 M1) (m2 : MFeed W2 E2 kx2 F2 M2)
    (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 F) (ok2 : RunOK xD2 F) (B1 B2 : Nat) (hc : DCmdPre xD1 xD2 B1 B2)
    (hw : WinPre W1 F1 W2 F2 B1 B2) (hs : SWinPreK W1 G1 W2 G2 B1 B2) : FWinPreK W1 F1 G1 W2 F2 G2 B1 B2 := by
  intro k t1 t2 ht1 ht2 a5 b5
  obtain ⟨p1, tB1, tk1, -⟩ := pent_take ht1
  obtain ⟨p2, tB2, tk2, -⟩ := pent_take ht2
  have a6 : W1.st (t1 + 1) = 6#5 := by
    simp only [isPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p1
    rcases p1 with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · rw [a5] at c; exact absurd c (by decide)
  have b6 : W2.st (t2 + 1) = 6#5 := by
    simp only [isPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p2
    rcases p2 with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · rw [b5] at c; exact absurd c (by decide)
  -- the attempt index (as in `fblkpre_of`)
  have hb8 := bpre8_of h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc
  have hK : Compat (pk W1 B1) (pk W2 B2) := by
    rw [(pk_form h1 B1).1, (pk_form h2 B2).1]
    exact pk_compat_of _ _ _ _ (hb8 B1 B2 (Nat.le_refl _) (Nat.le_refl _))
  have hpre : pk W1 t1 = pk W2 t2 := by
    have g1k : (pk W1 B1)[k]? = some (W1.st t1) := by simp [pk, List.getElem?_map, ht1]
    have g2k : (pk W2 B2)[k]? = some (W2.st t2) := by simp [pk, List.getElem?_map, ht2]
    have a1 : pk W1 t1 = (pk W1 B1).take k := by simp [pk, tk1, List.map_take]
    have a2 : pk W2 t2 = (pk W2 B2).take k := by simp [pk, tk2, List.map_take]
    rw [a1, a2]
    have l1 : k < (pk W1 B1).length := by
      rcases Nat.lt_or_ge k (pk W1 B1).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g1k; exact absurd g1k (by simp)
    have l2 : k < (pk W2 B2).length := by
      rcases Nat.lt_or_ge k (pk W2 B2).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g2k; exact absurd g2k (by simp)
    rcases hK with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr, List.take_append_of_le_length (by omega)]
    · rw [← hr, List.take_append_of_le_length (by omega)]
  have f1 := pk_form h1 t1
  have f2 := pk_form h2 t2
  have pe1 : pend (W1.st t1) = false := by rw [a5]; decide
  have pe2 : pend (W2.st t2) = false := by rw [b5]; decide
  have ia1 : inA (W1.st t1) = true := by rw [a5]; decide
  have ia2 : inA (W2.st t2) = true := by rw [b5]; decide
  rw [pe1] at f1; rw [pe2] at f2; rw [ia1] at f1; rw [ia2] at f2
  simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil] at f1 f2
  have hlen : (boutS 8#5 W1 t1).length = (boutS 8#5 W2 t2).length := by
    rw [← cnt5_Fl, ← cnt5_Fl, ← f1.1, ← f2.1, hpre]
  obtain ⟨v1, hvB1, hvl1, hvr1⟩ := inA_back h1 t1 ia1
  obtain ⟨v2, hvB2, hvl2, hvr2⟩ := inA_back h2 t2 ia2
  have e1 := lf_att h1 df1 hvB1 hvl1 hvr1 a5 a6
  have e2 := lf_att h2 df2 hvB2 hvl2 hvr2 b5 b6
  obtain ⟨w1, hw1, -, -⟩ := ent_last (E := E1) h1 t1 ia1
  obtain ⟨w2, hw2, -, -⟩ := ent_last (E := E2) h2 t2 ia2
  -- `ent_last`'s element is the attempt's entry step
  have hent : ∀ {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (hW : SeqOK W kx lx) (t v w : Nat), v < t →
      isEnt W v = true → (∀ u, v < u → u ≤ t → inA (W.st u) = true) →
      (ent W t)[(ent W t).length - 1]? = some w → w = v := by
    intro W kx lx hW t v w hv hie hr hwl
    obtain ⟨hpw, hwt, hlw⟩ := acc_mem (isEnt W) t _ w hwl
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with c | c
    · -- `v` would be a later entry step
      have hlv : (ent W (v + 1)).length ≤ (ent W t).length := by
        have := acc_le (isEnt W) id (show v + 1 ≤ t by omega)
        exact this.length_le
      have hlv2 : (ent W (v + 1)).length ≥ (ent W (w + 1)).length + 1 := by
        have a : ent W (v + 1) = ent W v ++ [v] := by rw [Sparkle.IP.PQC.Proof.DigFeed.ent_step, hie]; rfl
        have b := (acc_le (isEnt W) id (show w + 1 ≤ v by omega)).length_le
        have : (ent W (v + 1)).length = (ent W v).length + 1 := by rw [a]; simp
        unfold ent at b this ⊢; omega
      have : (ent W (w + 1)).length = (ent W t).length - 1 + 1 := hlw
      have hpos : 1 ≤ (ent W t).length := by
        rcases Nat.lt_or_ge 0 (ent W t).length with h | h
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hwl; exact absurd hwl (by simp)
      omega
    · -- `w` lies strictly inside the attempt, where no entry step is
      have := hr w (by omega) (by omega)
      simp only [isEnt, Bool.and_eq_true, beq_iff_eq] at hpw
      rw [hpw.1] at this; exact absurd this (by decide)
  have hv1 := hent h1 t1 v1 w1 hvB1 hvl1 hvr1 hw1
  have hv2 := hent h2 t2 v2 w2 hvB2 hvl2 hvr2 hw2
  subst hv1 hv2
  have hj : (ent W1 t1).length - 1 = (ent W2 t2).length - 1 := by rw [f1.2, f2.2, hlen]
  have hu1 : (ent W1 B1)[(ent W1 t1).length - 1]? = some w1 := idx_of_pre (acc_le (isEnt W1) id (by omega)) hw1
  have hu2 : (ent W2 B2)[(ent W1 t1).length - 1]? = some w2 := by
    rw [hj]; exact idx_of_pre (acc_le (isEnt W2) id (by omega)) hw2
  have hW := hw _ w1 w2 hu1 hu2
  have hS := hs k t1 t2 ht1 ht2 a5 b5
  have k1 := hvl1; have k2 := hvl2
  simp only [isEnt, Bool.and_eq_true, beq_iff_eq] at k1 k2
  rw [e1] at a6 ⊢; rw [e2] at b6 ⊢
  -- byte by byte
  unfold fwinL
  apply List.map_congr_left
  intro r hr
  simp only [List.mem_range] at hr
  by_cases hr20 : r < 20
  · rw [fwin_key h1 df1 m1 g1 w1 k1.1 k1.2 a6 r hr20, fwin_key h2 df2 m2 g2 w2 k2.1 k2.2 b6 r hr20]
    have := congrArg (fun L => L[32 + r]?) hW
    simp only [winL, List.getElem?_map, List.getElem?_range (show 32 + r < 112 by omega), Option.map_some,
      Option.some.injEq] at this
    exact this
  · have := congrArg (fun L => L[r - 20]?) hS
    simp only [swinL, List.getElem?_map, List.getElem?_range (show r - 20 < 32 by omega), Option.map_some,
      Option.some.injEq] at this
    unfold fwinAt fbyteOf sPF
    have s1 : segF r = 1#3 := by unfold segF; simp [hr20]
    rw [s1]
    simp only [show (1#3 == 0#3) = false by decide, Bool.false_eq_true, ite_false]
    rw [e1, e2] at this
    exact this

end Two

/-! ## The live forms -/

open Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsSplit (R FSim fReq freqs fPort fndone)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre f_chain_loc)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- FORS'S IDLE COMMANDS for the top vs the closed model with its own FORS, from `EPre` and the SEED windows. -/
theorem fcmdpre_cgs (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) B1 B2)
    (hs : SWinPreK (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (GDc (liveSponge F) ext g) (topW x) (topG x) B1 B2) :
    FCmdPre (xfG (liveSponge F) ext g) (fInAt (fI0 x)) B1 B2 := by
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (extG (liveSponge F) ext g) g)
  have okd1 : RunOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g) F :=
    Sparkle.IP.PQC.Proof.DigestModel.ded_runOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g)
      (svcF dom (liveSponge F) F (extG (liveSponge F) ext g) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (extG (liveSponge F) ext g) g dom F)
  have okd2 := Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO (extG (liveSponge F) ext g) g B1 B2 hep
  have hw := Sparkle.IP.PQC.Proof.FeedLive.winpre_c x busy F hS hO (extG (liveSponge F) ext g) g B1 B2 hep
  refine Sparkle.IP.PQC.Proof.ForsLiveW.fcmdpre_cgw x busy F hS hO ext g B1 B2 hep ?_
  exact fwinpre_of (ded_seqOK _ _) (top_seqOK x) (dfeed_F (liveSponge F) (extG (liveSponge F) ext g) g)
    (top_dfeed x) (mfeed_F (liveSponge F) (extG (liveSponge F) ext g) g)
    (Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed x) (ded_ffeed_G (liveSponge F) ext g) (top_ffeed x)
    (ded_digOK_F (liveSponge F) (extG (liveSponge F) ext g) g) (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) okd1 okd2
    B1 B2 hc hw hs

/-- FORS IN THE TOP vs THE CLOSED MODEL'S FORS at port completions of the same rank, from `EPre` and the seed
    windows up to `d1 + 1` / `d2 + 1`. -/
theorem top_fors_chain_cgs (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) (d1 + 1) (d2 + 1))
    (hs : SWinPreK (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (GDc (liveSponge F) ext g) (topW x) (topG x) (d1 + 1) (d2 + 1))
    (hd1 : (xfG (liveSponge F) ext g d1).dn = true) (hd2 : (fInAt (fI0 x) d2).dn = true)
    (hn : fndone (xfG (liveSponge F) ext g) d1 = fndone (fInAt (fI0 x)) d2) :
    FSim (R (xfG (liveSponge F) ext g) (d1 + 1)) (R (fInAt (fI0 x)) (d2 + 1)) ∧
    fReq (R (xfG (liveSponge F) ext g) (d1 + 1)) = false ∧
    freqs (xfG (liveSponge F) ext g) (d1 + 1) = freqs (fInAt (fI0 x)) (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).ins 0 (d1 + 1) = (fPort (fInAt (fI0 x))).ins 0 (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).outs 0 (d1 + 1) = (fPort (fInAt (fI0 x))).outs 0 (d2 + 1) :=
  f_chain_loc _ _ F (ded_fRunOK_G (liveSponge F) ext g dom F (liveSponge_ok dom F))
    (Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0 x busy F hS hO) (d1 + 1) (d2 + 1)
    (fcmdpre_cgs x busy F hS hO ext g (d1 + 1) (d2 + 1) hep hs) d1 d2 (by omega) (by omega) hd1 hd2 hn

end Sparkle.IP.PQC.Proof.ForsWin

#print axioms Sparkle.IP.PQC.Proof.ForsWin.lf_att
#print axioms Sparkle.IP.PQC.Proof.ForsWin.fwin_key
#print axioms Sparkle.IP.PQC.Proof.ForsWin.fwinpre_of
#print axioms Sparkle.IP.PQC.Proof.ForsWin.fcmdpre_cgs
#print axioms Sparkle.IP.PQC.Proof.ForsWin.top_fors_chain_cgs
