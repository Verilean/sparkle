/-
  IP.PQC.Proof.CopyLNext — FROM THE `CP_L` EXIT TO THE NEXT LAYER RUN, TOP vs CLOSED MODEL, and the chain over the
  three layer runs of one sign (notes/pqc/shared-sponge.md, section 15.30, item 1).

  CopyLExit's `cpl_copy_agree'` ends at the `CP_L` exit: both sides in `OUT` (18) or both in `LD_L` (14) at
  `e + 1 + 4 L`. Here:
  1. GENERIC (any sequencer with `SeqOK`; `LyOK`, `SFeed` where named):
     * `lyc_hold`: the count `lyc` is unchanged over cycles in neither `IDLE` (1) nor `CP_L` (17);
     * `cpl_succ`: after an `L_W` exit at `c`, `n >= 1` cycles of `CP_L` and a state other than `CP_L` at
       `c + 1 + n`, the count at `c + 1 + n` is `lyc c + 1` (the last cycle of the stretch is a copy end at `CP_L`,
       no sign command there);
     * `cpl_next`: if moreover `lyc c % 4 <> 2`, the following `LD_L` phase covers `c + 1 + n .. c + n + 72`
       (SeedWin's `ll_run`), `L_S` (15) is at `c + 1 + n + 72`, and the count over the whole `LD_L` phase and at
       `L_S` is `lyc c + 1`.
  2. `cpl_next_x` (hypotheses of `cpl_copy_agree`, bundled as `RunH`): the count after the copy end is the entry
     count + 1 on both sides (the same value), both `lyR` registers at `e + 1 + 4 L` are `ofNat 2 (lyc + 1)`
     (the next layer's settings read them), and either both sides are in `OUT` with `lyc % 4 = 2`, or both run the
     72-cycle `LD_L` phase and are in `L_S` at `e + 1 + 4 L + 72`, with the count `lyc + 1` there.
  3. `cpl_chain`: the layer runs `j = 0 .. K` (`K <= 2`) of one sign, each given by its own matched completions
     `d1 j` / `d2 j` and closed result cycle `e1 j` with the hypotheses of `cpl_copy_agree` up to ITS OWN bounds only
     (`RunH`); the first run has count 0 (`lyc` at `e1 0`), and run `j + 1` is the closed model's next run (it waits in
     `L_W` from just after the `L_S` cycle `sX j = e1 j + 1 + 4 L_j + 72` up to `e1 (j + 1)`; a closed-model fact
     before run `j + 1`'s bound). Then for every `j <= K`: count `j` on both sides at the result cycles, both `lyR`
     registers `ofNat 2 j`, the same `CP_L` length and EQUAL `CP_L` byte lists, and for `j < 2` both sides run `LD_L`
     and reach `L_S` at the same offset, for `j = 2` both are in `OUT`. Nothing after run `j`'s bounds is used for
     run `j`'s conclusion.
  Still open: `LCmdPre` (what the layer loads in `LD_L`), the `CP_R` byte comparison, a concrete layer request,
  liveness, `F`.
-/
import IP.PQC.Proof.CopyLExit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CopyLNext

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LyCount (lyc LyOK sgn cpl cp17 cp17_iff lyR_top top_lyOK)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq lI0)
open Sparkle.IP.PQC.Proof.DigFeed (sgn_off FdS)
open Sparkle.IP.PQC.Proof.SeedWin (SFeed ll_run)
open Sparkle.IP.PQC.Proof.CopyLExit

/-! ## 1. Generic -/

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- THE COUNT IS UNCHANGED over cycles in neither `IDLE` nor `CP_L`. -/
theorem lyc_hold (hW : SeqOK W kx lx) (a : Nat) :
    ∀ n, (∀ m, m < n → W.st (a + m) ≠ 1#5 ∧ W.st (a + m) ≠ 17#5) → lyc W (a + n) = lyc W a
  | 0, _ => rfl
  | n + 1, h => by
    have ih := lyc_hold hW a n (fun m hm => h m (by omega))
    obtain ⟨h1, h17⟩ := h n (by omega)
    have hsg : sgn W (a + n) = false := sgn_off hW _ h1
    have hcl : cpl W (a + n) = false := by simp [cpl, h17]
    rw [← Nat.add_assoc]
    show (if sgn W (a + n) then 0 else if cpl W (a + n) then lyc W (a + n) + 1 else lyc W (a + n)) = _
    rw [hsg, hcl]; exact ih

/-- THE COUNT AFTER THE COPY END: entered after an `L_W` exit at `c`, `n >= 1` cycles of `CP_L`, left at `c + 1 + n`:
    the count at `c + 1 + n` is `lyc c + 1`. -/
theorem cpl_succ (hW : SeqOK W kx lx) (c n : Nat) (h16 : W.st c = 16#5) (hn : 1 ≤ n)
    (hs : ∀ m, m < n → W.st (c + 1 + m) = 17#5) (hout : W.st (c + 1 + n) ≠ 17#5) :
    lyc W (c + 1 + n) = lyc W c + 1 := by
  have hk := cpl_keep hW c n h16 hs n (Nat.le_refl _)
  have a : W.st (c + n) = 17#5 := by rw [show c + n = c + 1 + (n - 1) by omega]; exact hs (n - 1) (by omega)
  have e := cp17_iff hW _ a
  have hst : W.st (c + n + 1) = W.st (c + 1 + n) := by rw [show c + n + 1 = c + 1 + n by omega]
  have hcp : W.cp (c + n) = true := by rw [← e, hst, a]; simpa using hout
  have hsg : sgn W (c + n) = false := sgn_off hW _ (by rw [a]; decide)
  have hcl : cpl W (c + n) = true := by simp [cpl, a, hcp]
  rw [show c + 1 + n = c + n + 1 by omega]
  show (if sgn W (c + n) then 0 else if cpl W (c + n) then lyc W (c + n) + 1 else lyc W (c + n)) = _
  rw [hsg, hcl, hk]; rfl

/-- FROM THE `CP_L` EXIT TO THE NEXT LAYER RUN: if `lyc c % 4 <> 2`, the `LD_L` phase covers
    `c + 1 + n .. c + n + 72`, `L_S` is at `c + 1 + n + 72`, and the count is `lyc c + 1` over the phase and at
    `L_S`. -/
theorem cpl_next {E : Nat → EIn} {F : FdS} {G : Sparkle.IP.PQC.Proof.ForsFeed.GS} {M : Sparkle.IP.PQC.Proof.MemWin.MS}
    {wp : Nat → Bool} (hW : SeqOK W kx lx) (hly : LyOK W) (hsf : SFeed W E F G M wp) (c n : Nat)
    (h16 : W.st c = 16#5) (hn : 1 ≤ n) (hs : ∀ m, m < n → W.st (c + 1 + m) = 17#5)
    (hout : W.st (c + 1 + n) ≠ 17#5) (h2 : lyc W c % 4 ≠ 2) :
    (∀ r, r < 72 → W.st (c + 1 + n + r) = 14#5) ∧ W.st (c + 1 + n + 72) = 15#5 ∧
    ∀ r, r ≤ 72 → lyc W (c + 1 + n + r) = lyc W c + 1 := by
  obtain ⟨-, hx⟩ := cpl_exit hW hly c n h16 hn hs hout
  simp only [h2, ↓reduceIte] at hx
  have a : W.st (c + n) = 17#5 := by rw [show c + n = c + 1 + (n - 1) by omega]; exact hs (n - 1) (by omega)
  obtain ⟨r1, r2⟩ := ll_run hW hsf (c + n) (by rw [a]; decide)
    (by rw [show c + n + 1 = c + 1 + n by omega]; exact hx)
  rw [show c + n + 1 = c + 1 + n by omega] at r1 r2
  have hl : ∀ r, r < 72 → W.st (c + 1 + n + r) = 14#5 := fun r hr => (r1 r (by omega)).st
  refine ⟨hl, r2, fun r hr => ?_⟩
  rw [lyc_hold hW (c + 1 + n) r (fun m hm => by rw [hl m (by omega)]; decide)]
  exact cpl_succ hW c n h16 hn hs hout

end G

/-! ## 2. Top vs closed model at one layer run -/

open Sparkle.IP.PQC.Proof.TopHistView (hV tHv lLenV)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopSeqInv (st top_kq)
open Sparkle.IP.PQC.Proof.SpArbiter (acc)

variable {dom : DomainConfig}

noncomputable section

/-- THE HYPOTHESES OF ONE MATCHED LAYER RUN (those of `cpl_copy_agree`): `LCmdPre` up to the completions, the matched
    completions `d1` / `d2` (same `lnd`), the closed run's end `e1` (first idle cycle after `d1`, layer `done`), and
    `EPre` up to the result cycles `e1` / `d2 + (e1 - d1)`. Nothing after these bounds. -/
structure RunH (x : TIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat) : Prop where
  hext : LCmdPre (lxX (liveSponge F) ext g) (lInAt (lI0 x)) (d1 + 1) (d2 + 1)
  hd1 : lDn (lxX (liveSponge F) ext g d1) = true
  hd2 : lDn (lInAt (lI0 x) d2) = true
  hn : lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2
  hde : d1 < e1
  hidle : lr_stR (R (lxX (liveSponge F) ext g) e1) = 0#5
  hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxX (liveSponge F) ext g) u) ≠ 0#5
  hlast : ∀ u, d1 < u → u < e1 → lDn (lxX (liveSponge F) ext g u) = false
  hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1))
  hdone : lr_doneR (R (lxX (liveSponge F) ext g) e1) = true

/-- The top's `CP_L` length at the result cycle `d2 + (e1 - d1)`. -/
abbrev tL (x : TIn dom) (d1 d2 e1 : Nat) : Nat :=
  (lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1)))).toNat

/-- The closed model's `CP_L` length at its result cycle `e1`. -/
abbrev cL (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ext : Nat → DIn) (g : Nat → MIn)
    (e1 : Nat) : Nat :=
  (lLenV (cxR (liveSponge F) ext g e1).c.q.c (cxR (liveSponge F) ext g e1).c.h).toNat

set_option maxHeartbeats 4000000 in
/-- ONE LAYER RUN TO THE NEXT, TOP vs CLOSED MODEL: `cpl_copy_agree'` and, after the copy end at
    `e + 1 + 4 L` (`e2 = d2 + (e1 - d1)`): the count is the entry count + 1 on both sides (the same value), both
    `lyR` registers are `ofNat 2 (lyc + 1)`, and either both sides are in `OUT` with `lyc % 4 = 2`, or both run the
    72-cycle `LD_L` phase and are in `L_S` at `e + 1 + 4 L + 72`, with the count `lyc + 1` over the phase and at
    `L_S`. -/
theorem cpl_next_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat) (H : RunH x F ext g d1 d2 e1) :
    cL F ext g e1 = tL x d1 d2 e1 ∧ 804 ≤ tL x d1 d2 e1 ∧
    (∀ m, m < 4 * tL x d1 d2 e1 → stx (liveSponge F) ext g (e1 + 1 + m) = 17#5) ∧
    (∀ m, m < 4 * tL x d1 d2 e1 → st x (d2 + (e1 - d1) + 1 + m) = 17#5) ∧
    acc (wEnX (liveSponge F) ext g) (wDataX (liveSponge F) ext g) (e1 + 1) (4 * tL x d1 d2 e1) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + (e1 - d1) + 1) (4 * tL x d1 d2 e1) ∧
    lyc (WX (liveSponge F) ext g) e1 = lyc (topW x) (d2 + (e1 - d1)) ∧
    lyc (WX (liveSponge F) ext g) (e1 + 1 + 4 * tL x d1 d2 e1) = lyc (WX (liveSponge F) ext g) e1 + 1 ∧
    lyc (topW x) (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1) = lyc (topW x) (d2 + (e1 - d1)) + 1 ∧
    (cxR (liveSponge F) ext g (e1 + 1 + 4 * tL x d1 d2 e1)).c.q.c =
      BitVec.ofNat 2 (lyc (topW x) (d2 + (e1 - d1)) + 1) ∧
    (tSeq x).lyR.val (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1) =
      BitVec.ofNat 2 (lyc (topW x) (d2 + (e1 - d1)) + 1) ∧
    ((stx (liveSponge F) ext g (e1 + 1 + 4 * tL x d1 d2 e1) = 18#5 ∧
      st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1) = 18#5 ∧ lyc (topW x) (d2 + (e1 - d1)) % 4 = 2) ∨
     ((∀ r, r < 72 → stx (liveSponge F) ext g (e1 + 1 + 4 * tL x d1 d2 e1 + r) = 14#5) ∧
      (∀ r, r < 72 → st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1 + r) = 14#5) ∧
      stx (liveSponge F) ext g (e1 + 1 + 4 * tL x d1 d2 e1 + 72) = 15#5 ∧
      st x (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1 + 72) = 15#5 ∧
      lyc (WX (liveSponge F) ext g) (e1 + 1 + 4 * tL x d1 d2 e1 + 72) = lyc (topW x) (d2 + (e1 - d1)) + 1 ∧
      lyc (topW x) (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1 + 72) = lyc (topW x) (d2 + (e1 - d1)) + 1 ∧
      lyc (topW x) (d2 + (e1 - d1)) % 4 ≠ 2)) := by
  obtain ⟨hext, hd1, hd2, hn, hde, hidle, hfirst, hlast, hep, hdone⟩ := H
  obtain ⟨hLen, g1, s1, s2, hacc, -, hly, hlyc, -, -, hx⟩ :=
    cpl_copy_agree' x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hdone
  obtain ⟨h16c, -, h16t, -, -⟩ :=
    cpl_lyc_x x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hdone
  have hW := ded_seqOK (liveSponge F) (eX (liveSponge F) ext g)
  have hlyW : LyOK (WX (liveSponge F) ext g) :=
    ded_lyOK_F (liveSponge F) (extG (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g) g
  have hsW := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g
  have hsT := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  have g1' : 804 ≤ tL x d1 d2 e1 := g1
  have hL1 : 1 ≤ 4 * tL x d1 d2 e1 := by omega
  have h16W : (WX (liveSponge F) ext g).st e1 = 16#5 := by rw [stX]; exact h16c
  have s1W : ∀ m, m < 4 * tL x d1 d2 e1 → (WX (liveSponge F) ext g).st (e1 + 1 + m) = 17#5 := fun m h => by
    rw [stX]; exact s1 m h
  have ho1 : (WX (liveSponge F) ext g).st (e1 + 1 + 4 * tL x d1 d2 e1) ≠ 17#5 := by
    rw [stX]; rcases hx with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rw [h] <;> decide
  have ho2 : (topW x).st (d2 + (e1 - d1) + 1 + 4 * tL x d1 d2 e1) ≠ 17#5 := by
    show st x _ ≠ _
    rcases hx with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide
  have c1 := cpl_succ hW e1 _ h16W hL1 s1W ho1
  have c2 := cpl_succ (top_seqOK x) (d2 + (e1 - d1)) _ h16t hL1 s2 ho2
  have hcl : cL F ext g e1 = tL x d1 d2 e1 := congrArg BitVec.toNat hLen
  refine ⟨hcl, g1, s1, s2, hacc, hlyc, c1, c2, by rw [lyX, c1, hlyc], by rw [lyR_top, c2], ?_⟩
  rcases hx with h | ⟨-, -, h2⟩
  · exact Or.inl h
  · right
    have h2W : lyc (WX (liveSponge F) ext g) e1 % 4 ≠ 2 := by rw [hlyc]; exact h2
    obtain ⟨a1, b1, l1⟩ := cpl_next hW hlyW hsW e1 _ h16W hL1 s1W ho1 h2W
    obtain ⟨a2, b2, l2⟩ := cpl_next (top_seqOK x) (top_lyOK x) hsT (d2 + (e1 - d1)) _ h16t hL1 s2 ho2 h2
    refine ⟨fun r h => by rw [← stX]; exact a1 r h, a2, by rw [← stX]; exact b1, b2, ?_, l2 72 (Nat.le_refl _), h2⟩
    rw [l1 72 (Nat.le_refl _), hlyc]

/-! ## 3. The chain over the layer runs of one sign -/

set_option maxHeartbeats 4000000 in
/-- THE THREE LAYER RUNS OF ONE SIGN, TOP vs CLOSED MODEL (see the header, item 3). Runs `j = 0 .. K`, `K <= 2`, each
    with its own `RunH` (only up to its own bounds); count 0 at the first closed result cycle; run `j + 1` is the
    closed model's next run after the `L_S` cycle `sX j = e1 j + 1 + 4 L_j + 72` (`L_W` over `sX j + 1 .. e1 (j + 1)`).
    For every `j <= K` (`e2 j = d2 j + (e1 j - d1 j)`): count `j` on both sides, both `lyR` registers `ofNat 2 j`, the
    same `CP_L` length, equal `CP_L` byte lists, and for `j < 2` both run `LD_L` and reach `L_S` at
    `e + 1 + 4 L + 72`, for `j = 2` both are in `OUT` at `e + 1 + 4 L`. -/
theorem cpl_chain (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat → Nat) (K : Nat) (hK : K ≤ 2)
    (H : ∀ j, j ≤ K → RunH x F ext g (d1 j) (d2 j) (e1 j))
    (h0 : lyc (WX (liveSponge F) ext g) (e1 0) = 0)
    (hnext : ∀ j, j < K → e1 j + 1 + 4 * cL F ext g (e1 j) + 72 < e1 (j + 1) ∧
      ∀ v, e1 j + 1 + 4 * cL F ext g (e1 j) + 72 < v → v ≤ e1 (j + 1) → stx (liveSponge F) ext g v = 16#5) :
    ∀ j, j ≤ K →
      lyc (WX (liveSponge F) ext g) (e1 j) = j ∧ lyc (topW x) (d2 j + (e1 j - d1 j)) = j ∧
      (cxR (liveSponge F) ext g (e1 j)).c.q.c = BitVec.ofNat 2 j ∧
      (tSeq x).lyR.val (d2 j + (e1 j - d1 j)) = BitVec.ofNat 2 j ∧
      cL F ext g (e1 j) = tL x (d1 j) (d2 j) (e1 j) ∧
      acc (wEnX (liveSponge F) ext g) (wDataX (liveSponge F) ext g) (e1 j + 1) (4 * tL x (d1 j) (d2 j) (e1 j)) =
        acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 j + (e1 j - d1 j) + 1)
          (4 * tL x (d1 j) (d2 j) (e1 j)) ∧
      (j < 2 → stx (liveSponge F) ext g (e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72) = 15#5 ∧
        st x (d2 j + (e1 j - d1 j) + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72) = 15#5) ∧
      (j = 2 → stx (liveSponge F) ext g (e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j)) = 18#5 ∧
        st x (d2 j + (e1 j - d1 j) + 1 + 4 * tL x (d1 j) (d2 j) (e1 j)) = 18#5) := by
  have hW := ded_seqOK (liveSponge F) (eX (liveSponge F) ext g)
  -- the closed count at the result cycles, by induction over the runs
  have hc : ∀ j, j ≤ K → lyc (WX (liveSponge F) ext g) (e1 j) = j := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      obtain ⟨hcl, -, -, -, -, hlyc, -, -, -, -, hx⟩ := cpl_next_x x busy F hS hO ext g _ _ _ (H j (by omega))
      obtain ⟨hlt, h16⟩ := hnext j (by omega)
      rw [hcl] at hlt h16
      rcases hx with ⟨-, -, h2⟩ | ⟨-, -, b1, -, l1, -, -⟩
      · rw [← hlyc, ihj] at h2; omega
      · have hh := lyc_hold hW (e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72)
          (e1 (j + 1) - (e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72)) (fun m hm => by
            rw [stX]
            rcases Nat.eq_zero_or_pos m with h | h
            · subst h; rw [Nat.add_zero, b1]; decide
            · rw [h16 _ (by omega) (by omega)]; decide)
        rw [show e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72 +
            (e1 (j + 1) - (e1 j + 1 + 4 * tL x (d1 j) (d2 j) (e1 j) + 72)) = e1 (j + 1) by omega] at hh
        rw [hh, l1, ← hlyc, ihj]
  intro j hj
  have hcj := hc j hj
  obtain ⟨hcl, -, -, -, hacc, hlyc, -, -, -, -, hx⟩ := cpl_next_x x busy F hS hO ext g _ _ _ (H j hj)
  have htj : lyc (topW x) (d2 j + (e1 j - d1 j)) = j := by rw [← hlyc, hcj]
  refine ⟨hcj, htj, by rw [lyX, hcj], by rw [lyR_top, htj], hcl, hacc, fun hj2 => ?_, fun hj2 => ?_⟩
  · rcases hx with ⟨-, -, h2⟩ | ⟨-, -, b1, b2, -⟩
    · rw [htj] at h2; omega
    · exact ⟨b1, b2⟩
  · rcases hx with ⟨a1, a2, -⟩ | ⟨-, -, -, -, -, -, h2⟩
    · exact ⟨a1, a2⟩
    · rw [htj] at h2; omega

end

end Sparkle.IP.PQC.Proof.CopyLNext

#print axioms Sparkle.IP.PQC.Proof.CopyLNext.lyc_hold
#print axioms Sparkle.IP.PQC.Proof.CopyLNext.cpl_succ
#print axioms Sparkle.IP.PQC.Proof.CopyLNext.cpl_next
#print axioms Sparkle.IP.PQC.Proof.CopyLNext.cpl_next_x
#print axioms Sparkle.IP.PQC.Proof.CopyLNext.cpl_chain
