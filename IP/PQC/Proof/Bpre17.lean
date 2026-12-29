/-
  IP.PQC.Proof.Bpre17 — the last-layer flag part of `BPre` (`BPre17`, the transitions out of `CP_L`) DISCHARGED, given
  that the dedicated sequencer's flag is the count of layer copy ends since the sign command (`LyCount.LyOK`)
  (notes/pqc/shared-sponge.md, section 15.19, item 2).

  `exits17` (strong induction on the index `k` of the transitions out of `CP_L`, dedicated configuration vs top), at
  the `k`-th transitions out of 17 at `c1 < B1` / `c2 < B2`, using only the EARLIER transitions out of 17:
  1. the outcome lists `boutS 17` before them are equal (induction hypothesis), so `BPre17` up to `c1` / `c2`
     (`bpreS_of_exits`); with `BPre8` that gives `BPre16` up to `c1` / `c2` (`RunHist.bpre16_ext` AT `c1` / `c2`,
     not at the current exit's successor), so the histories are compatible up to `c1` / `c2` (`shist_pre3`);
  2. both sequencers are in `CP_L` at `c1` / `c2` with the same number `k` of earlier transitions out of 17, so the
     histories just before the exits are EQUAL (`LyCount.shist_eq17`);
  3. the count of copy ends at `CP_L` since the sign command is a function of the history (`lyc_hist`), so it is
     the same at `c1` / `c2`; the top's flag is `lyR == 2` = `lyc % 4 = 2` (`top_lyOK`, from the kernel-`rfl` view of
     the `lyR` line), the dedicated one is the same function of the count (`LyOK`); so the flags agree;
  4. both are copy ends (`cp`), so the transition out of 17 is the same (`cp17`); appended: equal outcome lists.
  `bpre17_ext`: `BPre17` up to the bounds; `bpre_ext8`: `BPre` from `BPre8` (+ `LyOK`, `LCmdPre`, `EPre`).
  The chain / outcome / live-model forms with `BPre8` only: `top_layer_chain_b8`, `layer_outcome_b8` (`LCmdPre` up to
  the completions `d1 + 1` / `d2 + 1`), `top_layer_chain_elive_b8` (any model input with `LyOK`) and
  `top_layer_chain_eclosed` (the closed model `extC`, where `LyOK` is proved).
-/
import IP.PQC.Proof.LyCount
import IP.PQC.Proof.LayerOutB

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.Bpre17

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.LayerRun Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LCmdExt Sparkle.IP.PQC.Proof.RunHist Sparkle.IP.PQC.Proof.LyCount
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

variable {dom : DomainConfig}

theorem isOut17 {W : SeqW} {c : Nat} (hc : isOutS 17#5 W c = true) : W.st c = 17#5 ∧ W.st (c + 1) ≠ 17#5 := by
  simp only [isOutS, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  exact ⟨hc.1, fun e => hc.2 (e.trans hc.1.symm)⟩

/-- At a transition out of `CP_L` the copy ends (`cp`). -/
theorem out17_cp {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (h : SeqOK W kx lx) {c : Nat}
    (hc : isOutS 17#5 W c = true) : W.cp c = true := by
  obtain ⟨a, b⟩ := isOut17 hc
  have := cp17_iff h c a
  rw [a] at this
  rw [← this]; simpa using b

set_option maxHeartbeats 1000000 in
/-- THE INDUCTION OVER THE TRANSITIONS OUT OF `CP_L`: at the `k`-th transitions out of 17 (below the bounds), the
    outcome lists up to and including them are EQUAL. Assumed: the contracts / wiring, `LCmdPre`, `EPre`, `BPre8` up
    to the bounds, and `LyOK W` (the dedicated flag is the count since the sign command). -/
theorem exits17 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) :
    ∀ k c1 c2, c1 < B1 → c2 < B2 → isOutS 17#5 W c1 = true → isOutS 17#5 (topW x) c2 = true →
      (boutS 17#5 W c1).length = k → (boutS 17#5 (topW x) c2).length = k →
      boutS 17#5 W (c1 + 1) = boutS 17#5 (topW x) (c2 + 1) := by
  have hW2 := top_seqOK x
  have hX2 := top_seqE x
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro c1 c2 hb1 hb2 o1 o2 n1 n2
  -- the earlier transitions out of 17 agree (induction hypothesis), so `BPre17` up to the pair
  have b17 : BPre17 W (topW x) c1 c2 := bpreS_of_exits 17#5 W (topW x) c1 c2 (fun j y1 y2 p1 p2 q1 q2 r1 r2 => by
    have hj : j < k := by
      have := boutS_len_le 17#5 W (show y1 + 1 ≤ c1 by omega)
      rw [boutS_len_succ, q1] at this; simp at this; omega
    exact ih j hj y1 y2 (by omega) (by omega) q1 q2 r1 r2)
  -- with `BPre8`: `BPre16` up to the pair, so compatible histories up to the pair
  have b16 : BPre16 W (topW x) c1 c2 :=
    bpre16_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX c1 c2 (lcmdpre_mono hext (by omega) (by omega)) (epre_mono hep (by omega) (by omega))
      (bpreS_mono h8 (by omega) (by omega)) b17
  have hsp := shist_pre3 hW hX hW2 hX2 (epre_mono hep (by omega) (by omega)) (bpreS_mono h8 (by omega) (by omega))
    b16 b17
  -- both in `CP_L` with `k` earlier exits: equal histories just before the exits
  have s1 := (isOut17 o1).1
  have s2 := (isOut17 o2).1
  have heq := shist_eq17 hW hX hW2 hX2 s1 s2 (hsp c1 c2 (Nat.le_refl _) (Nat.le_refl _)) (n1.trans n2.symm)
  -- the counts since the sign command agree, so the flags agree
  have hc : lyc W c1 = lyc (topW x) c2 := by rw [lyc_hist hW hX, lyc_hist hW2 hX2, heq]
  have cp1 := out17_cp hW o1
  have cp2 := out17_cp hW2 o2
  have hfl : W.ly2 c1 = (topW x).ly2 c2 := by rw [hly c1 s1 cp1, top_lyOK x c2 s2 cp2, hc]
  have hnx : W.st (c1 + 1) = (topW x).st (c2 + 1) := by rw [cp17 hW c1 s1, cp17 hW2 c2 s2, cp1, cp2, hfl]
  have hpre : boutS 17#5 W c1 = boutS 17#5 (topW x) c2 := by
    cases k with
    | zero => rw [List.length_eq_zero_iff.mp n1, List.length_eq_zero_iff.mp n2]
    | succ j =>
      obtain ⟨y1, p1, q1, r1', e1⟩ := boutS_last 17#5 W c1 j n1
      obtain ⟨y2, p2, q2, r2', e2⟩ := boutS_last 17#5 (topW x) c2 j n2
      rw [e1, e2]; exact ih j (by omega) y1 y2 (by omega) (by omega) q1 q2 r1' r2'
  rw [boutS_succ, boutS_succ, o1, o2, hpre, s1, s2, hnx]

/-- `BPre17` (THE LAST-LAYER FLAG) DISCHARGED up to the bounds, from `LCmdPre` + `EPre` + `BPre8` and `LyOK W`. -/
theorem bpre17_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) : BPre17 W (topW x) B1 B2 :=
  bpreS_of_exits 17#5 W (topW x) B1 B2 (fun j c1 c2 a b p q r s =>
    exits17 x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX hly B1 B2 hext hep h8 j c1 c2 a b p q r s)

/-- `BPre` REDUCED TO `BPre8` (the digest's found / fail), given `LyOK W`. -/
theorem bpre_ext8 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) : BPre W (topW x) B1 B2 :=
  bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW hD
    hX B1 B2 hext hep h8
    (bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX hly B1 B2 hext hep h8)

/-! ## The chain / outcome / live-model forms with `BPre8` only -/

/-- `top_layer_chain_b` with `BPre17` replaced by `LyOK W`. -/
theorem top_layer_chain_b8 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W) (d1 d2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre W E (topW x) (topE x) d1 d2) (h8 : BPre8 W (topW x) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_b x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 hext hd1 hd2 hn hep h8
    (bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX hly d1 d2 (lcmdpre_mono hext (by omega) (by omega)) hep h8)

/-- THE STAGE OF A LAYER RUN with `BPre8` only (+ `LyOK W`) and `LCmdPre` only up to the completions `d1 + 1` /
    `d2 + 1`: both sequencers stay in `L_W` up to the result cycles, the same layer `done` / `fail`, the SAME
    TRANSITION out of `L_W`. (`BPre17` at the completions from `bpre17_ext` there; `bpre_ext` and the chain give equal
    command lists at the completions; `lcmdpre_extend` gives `LCmdPre` up to the result cycles; `bpre17_ext` there;
    `layer_outcome_b`.) -/
theorem layer_outcome_b8 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (h8 : BPre8 W (topW x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) := by
  -- `BPre17`, then `BPre`, up to the completions
  have hep' : EPre W E (topW x) (topE x) (d1 + 1) (d2 + 1) := epre_mono hep (by omega) (by omega)
  have h8' : BPre8 W (topW x) (d1 + 1) (d2 + 1) := bpreS_mono h8 (by omega) (by omega)
  have h17' := bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF
    W D E sc hW hD hX hly (d1 + 1) (d2 + 1) hext hep' h8'
  have hb : BPre W (topW x) (d1 + 1) (d2 + 1) :=
    bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
      hD hX (d1 + 1) (d2 + 1) hext hep' h8' h17'
  -- the chain: equal command lists at the completions; extension to the result cycles
  have hc := top_layer_chain_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX d1 d2 hext hd1 hd2 hn (epre_mono hep (by omega) (by omega))
    (bpre_mono hb (by omega) (by omega))
  have hext' : LCmdPre x1 (lInAt (lI0 x)) e1 (d2 + (e1 - d1)) :=
    lcmdpre_extend (congrArg LObs.cm hc.2.2.1) (fun u u1 u2 => hfirst u (by omega) u2)
  -- `BPre17` up to the result cycles, then the outcome
  exact layer_outcome_b x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W
    D E sc hW hD hX d1 d2 e1 hext' hd1 hd2 hn hde hidle hfirst hlast hep h8
    (bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX hly e1 (d2 + (e1 - d1)) hext' hep h8)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive in
/-- `top_layer_chain_elive_b` (the concrete model on the live sponge, driven by its external inputs) with `BPre17`
    replaced by `LyOK` of the model's sequencer: `BPre8` (the model's free digest outcome) remains. -/
theorem top_layer_chain_elive_b8 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (hly : LyOK (WD (liveSponge F) ext)) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (h8 : BPre8 (WD (liveSponge F) ext) (topW x) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_elive_b x busy F hS hO ext g d1 d2 hext hd1 hd2 hn hep h8
    (bpre17_ext x busy F hS hO (lxD (liveSponge F) ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
      (kInD dom (liveSponge F) ext) _ hK oK hWk fK (WD (liveSponge F) ext) (DD (liveSponge F) ext) (dE ext g)
      (fun t => (dR (liveSponge F) ext t).sc) hW hD (ded_seqE (liveSponge F) ext g) hly d1 d2
      (lcmdpre_mono hext (by omega) (by omega)) hep h8)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive in
/-- THE CLOSED MODEL (its flag `ly2` from its own count of copy ends since the sign command, `extC`) on the live
    sponge vs the top's HT layer: `LyOK` is proved (`ded_lyOK`), so only `BPre8` remains of the branch outcomes. -/
theorem top_layer_chain_eclosed (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extC (liveSponge F) ext)) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extC (liveSponge F) ext) d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extC (liveSponge F) ext)) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) (extC (liveSponge F) ext)) (dE (extC (liveSponge F) ext) g) (topW x) (topE x) d1 d2)
    (h8 : BPre8 (WD (liveSponge F) (extC (liveSponge F) ext)) (topW x) d1 d2) :
    LSim (R (lxD (liveSponge F) (extC (liveSponge F) ext)) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) (extC (liveSponge F) ext) d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) (extC (liveSponge F) ext)) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) (extC (liveSponge F) ext)) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_elive_b8 x busy F hS hO (extC (liveSponge F) ext) g (ded_lyOK (liveSponge F) ext) d1 d2 hext hd1
    hd2 hn hep h8

end Sparkle.IP.PQC.Proof.Bpre17

#print axioms Sparkle.IP.PQC.Proof.Bpre17.out17_cp
#print axioms Sparkle.IP.PQC.Proof.Bpre17.exits17
#print axioms Sparkle.IP.PQC.Proof.Bpre17.bpre17_ext
#print axioms Sparkle.IP.PQC.Proof.Bpre17.bpre_ext8
#print axioms Sparkle.IP.PQC.Proof.Bpre17.top_layer_chain_b8
#print axioms Sparkle.IP.PQC.Proof.Bpre17.layer_outcome_b8
#print axioms Sparkle.IP.PQC.Proof.Bpre17.top_layer_chain_elive_b8
#print axioms Sparkle.IP.PQC.Proof.Bpre17.top_layer_chain_eclosed
