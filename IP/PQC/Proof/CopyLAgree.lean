/-
  IP.PQC.Proof.CopyLAgree — THE LAYER COPY `CP_L`, TOP vs CLOSED MODEL, at matched layer completions
  (notes/pqc/shared-sponge.md, section 15.28, item 2).

  Matched layer completions as in the existing outcome / result forms: `d1` / `d2` port completions with the same
  completion count (`lnd`), `e1` the closed layer's result cycle (first idle cycle after `d1`, no completion in between),
  the top's `e2 = d2 + (e1 - d1)` derived; here in addition the closed layer shows `done` at `e1` (not `fail`). Hypotheses
  only: `EPre` up to the result cycles, `LCmdPre` up to the completions `d1 + 1` / `d2 + 1`, and those. Nothing after the
  result cycles is assumed.
  1. THE STATES AT THE RESULT CYCLES (LayResX `layer_result_x`): `LSim` (so the same signature memory), the same
     register outputs (so the same `okR`, `done`), both sequencers in `L_W` there (the outcome), equal accepted layer
     command lists at `d1 + 1` / `d2 + 1`, and compatible sequencer histories up to `e1` / `e2`.
  2. THE SAME RUN INDEX AT THE RESULT CYCLES: `nrun_bout` (any sequencer with `SeqOK`): the `L_S -> L_W` count is the
     number of exits of `L_W` plus one while in `L_W`; the `L_S -> L_W` count is the layer's `start` count
     (`RunAlign.nrun_lnst`), a function of the accepted command list, equal at `d1 + 1` / `d2 + 1` and unchanged up to
     `e1` / `e2` (both in `L_W`). So the exits of `L_W` before `e1` / `e2` are equally many, and compatible histories in
     `L_W` with equally many exits are EQUAL (`shist_eq16`, as LyCount's `shist_eq17`).
  3. THE SAME LENGTH: the closed `lyR` and the top's `lyR` are the copy-end count since the sign command mod 4
     (`CopyLay.lyX`, `LyCount.lyR_top`), a function of the history (`lyc_hist`); the latched `h` on both sides is a fold
     over the external offer history (`h_eoff`, as ForsBlk's `nT_eoff`; the offer history is a function of the history,
     `eoff_of_shist`; both reset values 0, the top's by kernel `rfl`, `fv_h0`), and the top's `lenR` reads the same `hR`
     (`hv_hR`, kernel `rfl`). So `lLenV lyR h` agrees.
  4. `cpl_copy_agree`: both `CP_L` stretches last `4 L` cycles (CopyLay `cplX_seq`, CopyLen `cpl_seq`) and the byte lists
     written over them are EQUAL: the layer's signature memory at its result cycle at addresses `0 .. L - 1`, gated by
     `okR` there, the same on both sides by item 1.
-/
import IP.PQC.Proof.LayResX

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CopyLAgree

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LyCount (lyc lyH lyc_hist lyR_top vrun_split vrun_det)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf)
open Sparkle.IP.PQC.Proof.TopSeqView (stNext tSeq lI0 loop_fixS)
open Sparkle.IP.PQC.Proof.DigFeed (sgn_off eoff_step)
open Sparkle.IP.PQC.Proof.ForsFeed (FFeed GS)
open Sparkle.IP.PQC.Proof.Bpre8 (ite_split)

/-! ## 1. Generic: the run index and equal histories in `L_W` -/

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

theorem into16 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 16#5) : s = 15#5 ∨ s = 16#5 := by into_tac

/-- THE RUN INDEX: the `L_S -> L_W` count is the number of exits of `L_W` plus one while in `L_W`. -/
theorem nrun_bout (hW : SeqOK W kx lx) (D : SeqD) (E : Nat → EIn) :
    ∀ T, nrun W D E T = (boutS 16#5 W T).length + (if W.st T = 16#5 then 1 else 0)
  | 0 => by
    rw [hW.st0]; simp [nrun, shist, boutS, Sparkle.IP.PQC.Proof.SpArbiter.acc]
  | T + 1 => by
    rw [nrun_succ, boutS_len_succ, nrun_bout hW D E T]
    unfold isOutS
    by_cases a : W.st T = 16#5 <;> by_cases b : W.st (T + 1) = 16#5
    · simp [a, b]
    · have : (W.st (T + 1) != 16#5) = true := by simpa using b
      simp [a, b]
    · have h := hW.step T
      rw [b] at h
      rcases into16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.symm with e | e
      · simp [a, b, e]
      · exact absurd e a
    · have : ¬ (W.st T = 15#5 ∧ W.st (T + 1) = 16#5) := fun ⟨_, h⟩ => b h
      simp [a, b]

theorem step16 {a b : AS} {ev : SEv} (s : VStep a ev b) (h : a.st = 16#5) : (outOfS 16#5 ev).isSome = true := by
  rcases s with ⟨h1, -⟩ | ⟨-, t, -, -, rfl, -⟩
  · rw [h] at h1; exact absurd h1 (by decide)
  · simp [outOfS, trEv, h]

theorem eq_of_pre16 {L1 L2 : List SEv} {b1 b2 : AS} (r1 : VRun as0 L1 b1) (r2 : VRun as0 L2 b2) (hb : b1.st = 16#5)
    (hp : L1 <+: L2) (hn : (L1.filterMap (outOfS 16#5)).length = (L2.filterMap (outOfS 16#5)).length) : L1 = L2 := by
  obtain ⟨M, rfl⟩ := hp
  cases M with
  | nil => simp
  | cons ev M =>
    exfalso
    obtain ⟨b, h1, h2⟩ := vrun_split r2
    cases vrun_det r1 h1
    cases h2 with
    | cons s _ =>
      have := step16 s hb
      cases e : outOfS 16#5 ev with
      | none => rw [e] at this; exact absurd this (by decide)
      | some p =>
        rw [List.filterMap_append, List.length_append, List.filterMap_cons_some e, List.length_cons] at hn
        omega

/-- EQUAL HISTORIES IN `L_W`: compatible histories with equally many exits of `L_W` before. -/
theorem shist_eq16 {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
    {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2)
    (he2 : SeqE W2 D2 E2 sc2) {c1 c2 : Nat} (s1 : W1.st c1 = 16#5) (s2 : W2.st c2 = 16#5)
    (hc : Compat (shist W1 D1 E1 c1) (shist W2 D2 E2 c2))
    (hn : (boutS 16#5 W1 c1).length = (boutS 16#5 W2 c2).length) :
    shist W1 D1 E1 c1 = shist W2 D2 E2 c2 := by
  rw [← boutS_of_shist 16#5 W1 D1 E1, ← boutS_of_shist 16#5 W2 D2 E2] at hn
  rcases hc with p | p
  · exact eq_of_pre16 (shist_vrun h1 he1 c1) (shist_vrun h2 he2 c2) s1 p hn
  · exact (eq_of_pre16 (shist_vrun h2 he2 c2) (shist_vrun h1 he1 c1) s2 p hn.symm).symm

/-- The latched `h` as a fold over the offers (taken at every accepted sign command). -/
def hL (n : BitVec 5) (L : List EIn) : BitVec 5 := L.foldl (fun n e => if aSign 1#5 e then e.h else n) n

/-- THE LATCHED `h` IS A FOLD OVER THE OFFER HISTORY (`FFeed`'s `h` line; as ForsBlk's `nT_eoff`). -/
theorem h_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) {xf : Nat → ForsModel.FInV}
    {F : Sparkle.IP.PQC.Proof.DigFeed.FdS} {G : GS} {xD : Nat → DigestModel.DInV}
    (hg : FFeed W E xf F G xD) : ∀ T, G.h T = hL (G.h 0) (eoff W E T)
  | 0 => rfl
  | T + 1 => by
    rw [hg.hs, eoff_step]
    by_cases h1 : W.st T = 1#5
    · have hs : (W.cSOk T || W.cSNo T) = aSign 1#5 (E T) := by
        rw [he.sok, he.sno, h1]; unfold aSNo aSOk
        cases aSign 1#5 (E T) <;> cases W.kv T <;> cases (E T).ld <;> rfl
      rw [hs, h_eoff hW he hg T]
      simp only [aIdle, h1, beq_self_eq_true, Bool.true_and]
      cases hp : presented (E T)
      · obtain ⟨a, b, c, -, -⟩ := not_presented hp
        have : aSign 1#5 (E T) = false := by simp [aSign, c]
        simp [this]
      · simp only [ite_true, hL, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hm : aSign 1#5 (mask (E T)) = aSign 1#5 (E T) := rfl
        rw [hm]
        cases ha : aSign 1#5 (E T)
        · rfl
        · have hsg : (E T).sign = true := by simp only [aSign, Bool.and_eq_true] at ha; exact ha.2
          simp [mask, hsg]
    · rw [sgn_off hW T h1, h_eoff hW he hg T]; simp [aIdle, h1]

/-- The `L_S -> L_W` count is unchanged over a stretch in `L_W`. -/
theorem nrun_const (D : SeqD) (E : Nat → EIn) (a : Nat) :
    ∀ k, (∀ u, a ≤ u → u < a + k → W.st u = 16#5) → nrun W D E (a + k) = nrun W D E a
  | 0 => fun _ => rfl
  | k + 1 => fun h => by
    rw [← Nat.add_assoc, nrun_succ, nrun_const D E a k (fun u h1 h2 => h u h1 (by omega)), h (a + k) (by omega)
      (by omega)]
    simp

end G

/-! ## 2. The top's `hR` -/

open Sparkle.IP.PQC.Proof.TopHistView (hV tHv lLenV)
open Sparkle.IP.PQC.Proof.TopFView (vV tFv slH fv_regs)

variable {dom : DomainConfig}

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The history view's `hR` is the FORS view's (kernel `rfl`). -/
theorem hv_hR (x : TIn dom) (live : Signal dom (HList TS)) : (hV x live).hR = (vV x live).hR := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The reset value of `hR` (kernel `rfl`). -/
theorem fv_h0 (x : TIn dom) (live : Signal dom (HList TS)) : slH ((tN x live).val 0) = 0#5 := by
  kernel_rfl

noncomputable section

theorem top_hR (x : TIn dom) (t : Nat) : (tHv x).hR.val t = (Sparkle.IP.PQC.Proof.TopForsFeed.topG x).h t := by
  show (hV x (Signal.loop (nextOf (tI x) (tB x)))).hR.val t = (vV x (Signal.loop (nextOf (tI x) (tB x)))).hR.val t
  rw [hv_hR]

theorem top_h0 (x : TIn dom) : (Sparkle.IP.PQC.Proof.TopForsFeed.topG x).h 0 = 0#5 := by
  show (tFv x).hR.val 0 = 0#5
  rw [(fv_regs x (Signal.loop (nextOf (tI x) (tB x))) 0).2.1, loop_fixS x 0, fv_h0]

end

/-! ## 3. The layer copy, top vs closed model -/

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopSeqInv (st top_kq lay_df)
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.TopLayerChain (l_ded_runOK)

set_option maxHeartbeats 4000000 in
/-- THE LAYER COPY `CP_L`, TOP vs CLOSED MODEL (see the header): at matched layer completions with the closed layer's
    `done` at its result cycle `e1` (the top's `e2 = d2 + (e1 - d1)`), from `EPre` up to the result cycles and
    `LCmdPre` up to the completions only: the same length `L = lLenV lyR h` on both sides, both `CP_L` stretches last
    `4 L` cycles, and the byte lists written over them are equal, the top's being its layer's signature memory at `e2`
    at addresses `0 .. L - 1` gated by `okR` there. -/
theorem cpl_copy_agree (x : TIn dom) (busy : Nat → Bool)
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
          (lState (lI0 x) (d2 + (e1 - d1))).Msig ((BitVec.ofNat 12 j).extractLsb' 0 11) else 0#8) := by
  obtain ⟨⟨-, hLS, hOut, -, -⟩, ⟨hst1, hst2, hdn, -, -⟩, hcm, hsh⟩ :=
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
  obtain ⟨-, s2, -, w2⟩ := Sparkle.IP.PQC.Proof.CopyLen.cpl_seq x hq _ h16t hldt
  obtain ⟨g1, s1, -, w1⟩ := cplX_seq dom F ext g e1 h16c hldc
  -- the dedicated side's wiring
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
  -- the same run index at the result cycles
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
  -- the same length
  have hLen : lLenV (cxR (liveSponge F) ext g e1).c.q.c (cxR (liveSponge F) ext g e1).c.h =
      lLenV ((tSeq x).lyR.val (d2 + (e1 - d1))) ((tHv x).hR.val (d2 + (e1 - d1))) := by
    have hff1 := ded_ffeed_G (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g
    have hly : (cxR (liveSponge F) ext g e1).c.q.c = (tSeq x).lyR.val (d2 + (e1 - d1)) := by
      rw [lyX, lyR_top, lyc_hist hW hX, lyc_hist hW2 (top_seqE x), hshEq]
    have hh : (cxR (liveSponge F) ext g e1).c.h = (tHv x).hR.val (d2 + (e1 - d1)) := by
      rw [Sparkle.IP.PQC.Proof.CopyLay.hX (liveSponge F) ext g e1, top_hR, h_eoff hW hX hff1, h_eoff hW2 (top_seqE x)
        (Sparkle.IP.PQC.Proof.TopForsFeed.top_ffeed x), top_h0, ← eoff_of_shist, ← eoff_of_shist, hshEq]
      rfl
    rw [hly, hh]
  have hM : (cxR (liveSponge F) ext g e1).c.q.m.l.Msig = (lState (lI0 x) (d2 + (e1 - d1))).Msig := by
    rw [← hlr]; exact hLS.M
  have hOk : lr_okR (cxR (liveSponge F) ext g e1).c.q.m.l = lr_okR (lState (lI0 x) (d2 + (e1 - d1))) := by
    rw [← hlr]; exact congrArg (fun p => p.2.2.2.1) hOut
  rw [hLen, hM, hOk] at w1
  rw [hLen] at s1 g1
  refine ⟨hLen, g1, s1, s2, by rw [w1, w2], w2⟩

open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.ForsSplit (fr_okR)
open Sparkle.IP.PQC.Proof.ForsLink (fState)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)

set_option maxHeartbeats 4000000 in
/-- THE FORS COPY FOR THE SAME CLOSED MODEL `cxR` (CopyFAgree's `cpf_copy_agree_p` on `extX`, written with the model's
    states and copy writes `wEnX` / `wDataX`): from FORS's exit through `CP_R` and `CP_F` to the following `LD_L`, the
    same byte list as the top, from `EPre` up to the exits, the exit rank and `nTIn = 17`. -/
theorem cpf_copy_agree_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WX (liveSponge F) ext g) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WX (liveSponge F) ext g) d1 = nexit (topW x) d2) :
    (∀ r, r < 20 → stx (liveSponge F) ext g (d1 + 1 + r) = 12#5) ∧ stx (liveSponge F) ext g (d1 + 21) = 13#5 ∧
    (∀ r, r < 20 → st x (d2 + 1 + r) = 12#5) ∧ st x (d2 + 21) = 13#5 ∧
    (∀ m, m < 4 * 3740 → stx (liveSponge F) ext g (d1 + 21 + m) = 13#5) ∧
    (∀ m, m < 4 * 3740 → st x (d2 + 21 + m) = 13#5) ∧
    acc (wEnX (liveSponge F) ext g) (wDataX (liveSponge F) ext g) (d1 + 21) (4 * 3740) =
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + 21) (4 * 3740) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d2 + 21) (4 * 3740) =
      (List.range 3740).map (fun j => if fr_okR (fState (fI0 x) d2) then
        (fState (fI0 x) d2).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) ∧
    (∀ r, r < 72 → stx (liveSponge F) ext g (d1 + 21 + 4 * 3740 + r) = 14#5) ∧
    stx (liveSponge F) ext g (d1 + 21 + 4 * 3740 + 72) = 15#5 ∧
    (∀ r, r < 72 → st x (d2 + 21 + 4 * 3740 + r) = 14#5) ∧ st x (d2 + 21 + 4 * 3740 + 72) = 15#5 := by
  obtain ⟨a1, b1, a2, b2, -, c1, c2, hEq, hT, l1, m1, l2, m2⟩ :=
    Sparkle.IP.PQC.Proof.CopyFAgree.cpf_copy_agree_p x busy F hS hO hn17 (extX (liveSponge F) ext g) g d1 d2 hep hx1
      hx2 hn
  have hs := stc_X (liveSponge F) ext g
  have hacc : acc (wEnX (liveSponge F) ext g) (wDataX (liveSponge F) ext g) (d1 + 21) (4 * 3740) =
      acc (wEnC (liveSponge F) (extX (liveSponge F) ext g) g) (wDataC (liveSponge F) (extX (liveSponge F) ext g) g)
        (d1 + 21) (4 * 3740) := by
    apply Sparkle.IP.PQC.Proof.SpArbiter.acc_congr
    intro k hk
    have h13 : stx (liveSponge F) ext g (d1 + 21 + k) = 13#5 := by rw [← hs]; exact c1 k hk
    obtain ⟨e1, e2⟩ := wX_cpf (liveSponge F) ext g _ h13
    exact ⟨e1, fun _ => e2⟩
  refine ⟨fun r h => by rw [← hs]; exact a1 r h, by rw [← hs]; exact b1, a2, b2,
    fun m h => by rw [← hs]; exact c1 m h, c2, by rw [hacc]; exact hEq, hT,
    fun r h => by rw [← hs]; exact l1 r h, by rw [← hs]; exact m1, l2, m2⟩

end Sparkle.IP.PQC.Proof.CopyLAgree

#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.into16
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.nrun_bout
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.eq_of_pre16
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.shist_eq16
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.h_eoff
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.nrun_const
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.hv_hR
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.fv_h0
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.top_hR
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.top_h0
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.cpl_copy_agree
#print axioms Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x
