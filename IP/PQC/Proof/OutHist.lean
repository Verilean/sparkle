/-
  IP.PQC.Proof.OutHist — THE SHARED SIDE BETWEEN TWO LAYER RUNS, from the sequencer histories
  (notes/pqc/shared-sponge.md, section 15.31, item 3; the reviewer's point on `cpl_chain`'s `hnext`, which constrains
  only the closed side).

  1. GENERIC (any sequencer; `hl` = the length of the sequencer history `shist`): `hl` grows by one at every state
     change (`hl_chg`) and never decreases (`hl_mono`); a stretch with equal `hl` at its ends has no state change
     (`no_change`); a constant stretch outside `IDLE` keeps `hl` (`hl_const`); two sequencers with the same states over
     stretches of the same length outside `IDLE` add the same to `hl` (`hl_same`).
  2. `gap_gen`: two sequencers with EQUAL histories at `a1` / `a2`, the same states over `a + 0 .. a + n` (no `IDLE`),
     the second changing state at its last step, and EQUAL histories again at `b1` / `b2`, where the first stays in
     `L_W` over `a1 + n .. b1`: then `a2 + n <= b2` and the second stays in `L_W` over `a2 + n .. b2` (so it has no
     other state, in particular no buffer write, in between).
  3. `eq_of_preS`, `nexit_bout`, `hist_exit`: equal histories at the `k`-th `F_W` exits, from equal histories at a
     later bound of the first side (one more `F_W` exit there) and equal exit counts.
  4. `hist_eq_x`: the histories of the closed model `cxR` and the top are EQUAL at matched layer result cycles
     (`RunH`; the derivation inside CopyLExit's `cpl_lyc_x`, stated).
-/
import IP.PQC.Proof.CprAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutHist

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LyCount (vrun_split vrun_det)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq lI0)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.ForsFin (cnt cnt_succ)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.ForsFeed (w_st11)

/-! ## 1. Generic: the history length -/

abbrev hl (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) : Nat := (shist W D E T).length

section G
variable {W : SeqW} {D : SeqD} {E : Nat → EIn}

theorem hl_succ (T : Nat) : hl W D E (T + 1) = hl W D E T + (if sact W E T then 1 else 0) := by
  unfold hl; rw [shist_succ]; cases sact W E T <;> simp

theorem hl_mono (a : Nat) : ∀ n, hl W D E a ≤ hl W D E (a + n)
  | 0 => Nat.le_refl _
  | n + 1 => by rw [← Nat.add_assoc, hl_succ]; have := hl_mono a n; omega

theorem hl_chg (t : Nat) (h : W.st (t + 1) ≠ W.st t) : hl W D E (t + 1) = hl W D E t + 1 := by
  rw [hl_succ]
  have : sact W E t = true := by unfold sact; simp [h]
  rw [this]; rfl

/-- NO STATE CHANGE over a stretch with equal history lengths at its ends. -/
theorem no_change (a n : Nat) (h : hl W D E (a + n) = hl W D E a) : ∀ m, m ≤ n → W.st (a + m) = W.st a := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [← ih (by omega)]
    apply Classical.byContradiction
    intro c
    have h1 := hl_chg (W := W) (D := D) (E := E) (a + m) (by rw [← Nat.add_assoc] at c; exact c)
    have h2 := hl_mono (W := W) (D := D) (E := E) a m
    have h3 := hl_mono (W := W) (D := D) (E := E) (a + m + 1) (n - m - 1)
    rw [show a + m + 1 + (n - m - 1) = a + n by omega] at h3
    omega

/-- A CONSTANT STRETCH OUTSIDE `IDLE` keeps the history. -/
theorem hl_const (a n : Nat) (hs : ∀ m, m ≤ n → W.st (a + m) = W.st a) (h1 : W.st a ≠ 1#5) :
    hl W D E (a + n) = hl W D E a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, hl_succ, ih (fun m hm => hs m (by omega))]
    have e0 := hs n (by omega)
    have e1 := hs (n + 1) (Nat.le_refl _)
    have : sact W E (a + n) = false := by
      unfold sact aIdle
      rw [show a + n + 1 = a + (n + 1) by omega, e1, e0]
      have : (W.st a == 1#5) = false := by simpa using h1
      simp [this]
    rw [this]; rfl

end G

/-- TWO SEQUENCERS WITH THE SAME STATES over stretches of the same length outside `IDLE` add the same to `hl`. -/
theorem hl_same {W1 W2 : SeqW} {D1 D2 : SeqD} {E1 E2 : Nat → EIn} (a1 a2 : Nat) (n : Nat)
    (hs : ∀ m, m ≤ n → W1.st (a1 + m) = W2.st (a2 + m)) (h1 : ∀ m, m < n → W1.st (a1 + m) ≠ 1#5) :
    hl W1 D1 E1 (a1 + n) + hl W2 D2 E2 a2 = hl W2 D2 E2 (a2 + n) + hl W1 D1 E1 a1 := by
  induction n with
  | zero => simp only [Nat.add_zero]; omega
  | succ n ih =>
    have ih' := ih (fun m hm => hs m (by omega)) (fun m hm => h1 m (by omega))
    rw [← Nat.add_assoc, ← Nat.add_assoc, hl_succ, hl_succ]
    have e : sact W1 E1 (a1 + n) = sact W2 E2 (a2 + n) := by
      unfold sact aIdle
      have a := hs n (by omega)
      have b := hs (n + 1) (Nat.le_refl _)
      rw [show a1 + n + 1 = a1 + (n + 1) by omega, show a2 + n + 1 = a2 + (n + 1) by omega, b, a]
      have : (W2.st (a2 + n) == 1#5) = false := by rw [← a]; simpa using h1 n (by omega)
      simp [this]
    rw [e]; omega

/-! ## 2. The second side stays in `L_W` -/

/-- THE SECOND SIDE STAYS IN `L_W` between two points of equal histories (see the header, item 2). -/
theorem gap_gen {W1 W2 : SeqW} {D1 D2 : SeqD} {E1 E2 : Nat → EIn} (a1 a2 n b1 b2 : Nat) (hn : 1 ≤ n)
    (sA : shist W1 D1 E1 a1 = shist W2 D2 E2 a2)
    (hs : ∀ m, m ≤ n → W1.st (a1 + m) = W2.st (a2 + m)) (h1 : ∀ m, m < n → W1.st (a1 + m) ≠ 1#5)
    (hch : W2.st (a2 + n) ≠ W2.st (a2 + n - 1))
    (hb : a1 + n ≤ b1) (sB : shist W1 D1 E1 b1 = shist W2 D2 E2 b2)
    (h16 : ∀ v, a1 + n ≤ v → v ≤ b1 → W1.st v = 16#5) :
    a2 + n ≤ b2 ∧ ∀ v, a2 + n ≤ v → v ≤ b2 → W2.st v = 16#5 := by
  have e1 : hl W1 D1 E1 b1 = hl W1 D1 E1 (a1 + n) := by
    have := hl_const (W := W1) (D := D1) (E := E1) (a1 + n) (b1 - (a1 + n))
      (fun m hm => by rw [h16 _ (by omega) (by omega), h16 _ (by omega) (by omega)])
      (by rw [h16 _ (by omega) (by omega)]; decide)
    rwa [show a1 + n + (b1 - (a1 + n)) = b1 by omega] at this
  have e2 := hl_same (D1 := D1) (D2 := D2) (E1 := E1) (E2 := E2) a1 a2 n hs h1
  have hA : hl W1 D1 E1 a1 = hl W2 D2 E2 a2 := by unfold hl; rw [sA]
  have hB : hl W1 D1 E1 b1 = hl W2 D2 E2 b2 := by unfold hl; rw [sB]
  have key : hl W2 D2 E2 b2 = hl W2 D2 E2 (a2 + n) := by omega
  have hle : a2 + n ≤ b2 := by
    apply Classical.byContradiction; intro c
    have c1 := hl_chg (W := W2) (D := D2) (E := E2) (a2 + n - 1)
      (by rw [show a2 + n - 1 + 1 = a2 + n by omega]; exact hch)
    rw [show a2 + n - 1 + 1 = a2 + n by omega] at c1
    have c2 := hl_mono (W := W2) (D := D2) (E := E2) b2 (a2 + n - 1 - b2)
    rw [show b2 + (a2 + n - 1 - b2) = a2 + n - 1 by omega] at c2
    omega
  refine ⟨hle, fun v hv1 hv2 => ?_⟩
  have := no_change (W := W2) (D := D2) (E := E2) (a2 + n) (b2 - (a2 + n))
    (by rw [show a2 + n + (b2 - (a2 + n)) = b2 by omega]; exact key) (v - (a2 + n)) (by omega)
  rw [show a2 + n + (v - (a2 + n)) = v by omega, ← hs n (Nat.le_refl _), h16 _ (by omega) hb] at this
  exact this

/-! ## 3. Equal histories at matched `F_W` exits -/

theorem stepS {a b : AS} {ev : SEv} (s : VStep a ev b) {q : BitVec 5} (hq : q ≠ 1#5) (h : a.st = q) :
    (outOfS q ev).isSome = true := by
  rcases s with ⟨h1, -⟩ | ⟨-, t, -, -, rfl, -⟩
  · rw [h] at h1; exact absurd h1 hq
  · simp [outOfS, trEv, h]

theorem eq_of_preS {L1 L2 : List SEv} {b1 b2 : AS} {q : BitVec 5} (hq : q ≠ 1#5) (r1 : VRun as0 L1 b1)
    (r2 : VRun as0 L2 b2) (hb : b1.st = q) (hp : L1 <+: L2)
    (hn : (L1.filterMap (outOfS q)).length = (L2.filterMap (outOfS q)).length) : L1 = L2 := by
  obtain ⟨M, rfl⟩ := hp
  cases M with
  | nil => simp
  | cons ev M =>
    exfalso
    obtain ⟨b, h1, h2⟩ := vrun_split r2
    cases vrun_det r1 h1
    cases h2 with
    | cons s _ =>
      have := stepS s hq hb
      cases e : outOfS q ev with
      | none => rw [e] at this; exact absurd this (by decide)
      | some p =>
        rw [List.filterMap_append, List.length_append, List.filterMap_cons_some e, List.length_cons] at hn
        omega

section G2
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- The transitions out of `F_W` are the `F_W` exits. -/
theorem nexit_bout (hW : SeqOK W kx lx) : ∀ T, (boutS 11#5 W T).length = nexit W T
  | 0 => rfl
  | T + 1 => by
    rw [boutS_len_succ, nexit_bout hW T]
    unfold nexit; rw [cnt_succ]
    congr 1
    unfold isOutS isExit
    by_cases h : W.st T = 11#5
    · rw [w_st11 hW T h, h]; cases W.fd T <;> rfl
    · have : (W.st T == 11#5) = false := by simpa using h
      rw [this]; rfl

theorem shist_pre (W : SeqW) (D : SeqD) (E : Nat → EIn) (a b : Nat) (h : a ≤ b) : shist W D E a <+: shist W D E b := by
  unfold shist
  have := Sparkle.IP.PQC.Proof.OutGen.acc_add (sact W E) (sev W D E) 0 a (b - a)
  rw [show a + (b - a) = b by omega] at this
  rw [this]; exact List.prefix_append _ _

end G2

/-- EQUAL HISTORIES AT MATCHED `F_W` EXITS: both in `F_W` at `d1` / `d2` with equal exit counts, equal histories at a
    later `e1 >= d1` (with more exits than at `d1`) and some `e2` of the second side. -/
theorem hist_exit {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
    {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2)
    (he2 : SeqE W2 D2 E2 sc2) {d1 d2 e1 e2 : Nat} (s1 : W1.st d1 = 11#5) (s2 : W2.st d2 = 11#5) (hde : d1 ≤ e1)
    (hH : shist W1 D1 E1 e1 = shist W2 D2 E2 e2) (hn : nexit W1 d1 = nexit W2 d2) (hlt : nexit W1 d1 < nexit W1 e1) :
    shist W1 D1 E1 d1 = shist W2 D2 E2 d2 := by
  have c1 : ∀ T, ((shist W1 D1 E1 T).filterMap (outOfS 11#5)).length = nexit W1 T := fun T => by
    rw [boutS_of_shist, nexit_bout h1]
  have c2 : ∀ T, ((shist W2 D2 E2 T).filterMap (outOfS 11#5)).length = nexit W2 T := fun T => by
    rw [boutS_of_shist, nexit_bout h2]
  have p1 := shist_pre W1 D1 E1 d1 e1 hde
  have p2 : shist W2 D2 E2 d2 <+: shist W2 D2 E2 e2 := by
    by_cases hd : d2 ≤ e2
    · exact shist_pre W2 D2 E2 d2 e2 hd
    · exfalso
      have p := shist_pre W2 D2 E2 e2 d2 (by omega)
      have := (p.sublist.filterMap (outOfS 11#5)).length_le
      rw [← hH, c1, c2] at this
      omega
  rw [hH] at p1
  have hst1 : (aOf W1 sc1 d1).st = 11#5 := s1
  have hst2 : (aOf W2 sc2 d2).st = 11#5 := s2
  have hl : (shist W1 D1 E1 d1).length ≤ (shist W2 D2 E2 d2).length := by
    apply Classical.byContradiction; intro hl
    have q := List.prefix_of_prefix_length_le p2 p1 (by omega)
    have := eq_of_preS (q := 11#5) (by decide) (shist_vrun h2 he2 d2) (shist_vrun h1 he1 d1) hst2 q
      (by rw [c1, c2, hn])
    rw [this] at hl; exact hl (Nat.le_refl _)
  exact eq_of_preS (q := 11#5) (by decide) (shist_vrun h1 he1 d1) (shist_vrun h2 he2 d2) hst1
    (List.prefix_of_prefix_length_le p1 p2 hl) (by rw [c1, c2, hn])

/-! ## 4. Equal histories at matched layer result cycles -/

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.TopSeqInv (st top_kq lay_df)
open Sparkle.IP.PQC.Proof.CopyLAgree (nrun_bout nrun_const shist_eq16)
open Sparkle.IP.PQC.Proof.TopLayerChain (l_ded_runOK)

variable {dom : DomainConfig}

set_option maxHeartbeats 4000000 in
/-- EQUAL HISTORIES AT MATCHED LAYER RESULT CYCLES (`RunH`): the closed model `cxR` at `e1` and the top at
    `e2 = d2 + (e1 - d1)` have equal sequencer histories (CopyLExit's `cpl_lyc_x`, the step before the count). -/
theorem hist_eq_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat) (H : CopyLNext.RunH x F ext g d1 d2 e1) :
    shist (WX (liveSponge F) ext g) (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g) e1 =
      shist (topW x) (topD x) (topE x) (d2 + (e1 - d1)) := by
  obtain ⟨hext, hd1, hd2, hn, hde, hidle, hfirst, hlast, hep, hdone⟩ := H
  obtain ⟨-, ⟨hst1, hst2, hdn, -, -⟩, hcm, hsh⟩ :=
    Sparkle.IP.PQC.Proof.LayResX.layer_result_x x busy F hS hO ext g d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast
      hep
  have h16W : (WX (liveSponge F) ext g).st e1 = 16#5 := hst1 e1 hde (Nat.le_refl _)
  have h16t : st x (d2 + (e1 - d1)) = 16#5 := hst2 _ (by omega) (Nat.le_refl _)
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
  exact shist_eq16 hW hX hW2 (top_seqE x) h16W h16t (hsh e1 _ (Nat.le_refl _) (Nat.le_refl _)) hbout

end Sparkle.IP.PQC.Proof.OutHist

#print axioms Sparkle.IP.PQC.Proof.OutHist.hl_mono
#print axioms Sparkle.IP.PQC.Proof.OutHist.no_change
#print axioms Sparkle.IP.PQC.Proof.OutHist.hl_const
#print axioms Sparkle.IP.PQC.Proof.OutHist.hl_same
#print axioms Sparkle.IP.PQC.Proof.OutHist.gap_gen
#print axioms Sparkle.IP.PQC.Proof.OutHist.eq_of_preS
#print axioms Sparkle.IP.PQC.Proof.OutHist.nexit_bout
#print axioms Sparkle.IP.PQC.Proof.OutHist.hist_exit
#print axioms Sparkle.IP.PQC.Proof.OutHist.hist_eq_x
