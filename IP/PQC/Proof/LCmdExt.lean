/-
  IP.PQC.Proof.LCmdExt — the layer's command prefix needed only up to the completions: `LCmdPre` up to `d1 + 1` /
  `d2 + 1` EXTENDS to the result cycles `e1` / `e2 = d2 + (e1 - d1)` (notes/pqc/shared-sponge.md, section 15.17).

  `RunAlign.top_layer_result_ra` / `layer_outcome_ra` take `LCmdPre` up to `e1` / `e2`. Here it is derived from the
  weaker `LCmdPre` up to `d1 + 1` / `d2 + 1` (the bound of the chain theorem):
  1. `top_layer_chain_ra` (with `EPre` / `BPre` shrunk to `d1` / `d2`) gives `lobs x1 (d1 + 1) = lobs x2 (d2 + 1)`,
     so (field `cm`) the two accepted command lists are EQUAL there: `lcmds x1 (d1 + 1) = lcmds x2 (d2 + 1)`.
  2. Dedicated side: `hfirst` says the layer is not `IDLE` over `[d1 + 1, e1)`, so no command is accepted there
     (`lcmd_nidle`) and `lcmds x1 T = lcmds x1 (d1 + 1)` for `d1 + 1 <= T <= e1` (`lcmds_const`).
  3. Shared side: a later prefix extends an earlier one (`lcmds_mono`), whatever the shared layer does after `d2 + 1`
     (its non-`IDLE` stretch is NOT used). So every prefix of either side up to the bounds is comparable with the
     common list, and the prefixes are pairwise comparable (`lcmdpre_extend`).
  4. `top_layer_result_ra'` / `layer_outcome_ra'`: the result / outcome forms with `LCmdPre` only up to `d1 + 1` /
     `d2 + 1`. (`top_layer_chain_elive_ra` already takes `LCmdPre` up to `d1 + 1` / `d2 + 1`; nothing to do there.)
  Still open (unchanged): `BPre` (including its layer done / fail branch) and the equality of the sequencer histories
  `shist` at the layer-run boundaries; `LCmdPre` itself (the layer's command data).
-/
import IP.PQC.Proof.RunAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LCmdExt

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.RunAlign

theorem lcmds_succ (x : Nat → LInV) (t : Nat) :
    lcmds x (t + 1) = lcmds x t ++ (if lIsCmd (R x t) (x t) then [lxn (R x t) (x t)] else []) := by
  unfold lcmds; rw [Sparkle.IP.PQC.Proof.SpArbiter.acc_succ, Nat.zero_add]

/-- A later prefix of the accepted command list extends an earlier one. -/
theorem lcmds_mono (x : Nat → LInV) (a : Nat) : ∀ k, lcmds x a <+: lcmds x (a + k)
  | 0 => List.prefix_refl _
  | k + 1 => by
    rw [← Nat.add_assoc, lcmds_succ]
    exact (lcmds_mono x a k).trans (List.prefix_append _ _)

theorem lcmds_le (x : Nat → LInV) {a b : Nat} (h : a ≤ b) : lcmds x a <+: lcmds x b := by
  have := lcmds_mono x a (b - a); rwa [Nat.add_sub_cancel' h] at this

/-- No command is accepted while the layer is not `IDLE`. -/
theorem lcmds_const (x : Nat → LInV) (a : Nat) (hb : ∀ u, a ≤ u → u < a + k → lr_stR (R x u) ≠ 0#5) :
    lcmds x (a + k) = lcmds x a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, lcmds_succ, ih (fun u h1 h2 => hb u h1 (by omega))]
    have hn : ll_isIDLE (R x (a + k)) = false := by
      have := hb (a + k) (by omega) (by omega); simp [ll_isIDLE, this]
    rw [lcmd_nidle _ _ hn]; simp

/-- THE EXTENSION: equal command lists at `a1` / `a2` and no `IDLE` cycle of the first run over `[a1, b1)` give
    `LCmdPre` up to `b1` and ANY bound `b2` of the second run (every prefix of either side is comparable with the
    common list; the prefix compatibility below `a1` / `a2` itself follows from the equality). -/
theorem lcmdpre_extend {x1 x2 : Nat → LInV} {a1 a2 b1 b2 : Nat}
    (heq : lcmds x1 a1 = lcmds x2 a2) (hb : ∀ u, a1 ≤ u → u < b1 → lr_stR (R x1 u) ≠ 0#5) :
    LCmdPre x1 x2 b1 b2 := by
  intro T1 T2 h1 h2
  -- the first side's prefix is a prefix of the common list
  have p1 : lcmds x1 T1 <+: lcmds x1 a1 := by
    by_cases c : T1 ≤ a1
    · exact lcmds_le x1 c
    · have := lcmds_const (k := T1 - a1) x1 a1 (fun u u1 u2 => hb u u1 (by omega))
      rw [Nat.add_sub_cancel' (by omega)] at this; rw [this]; exact List.prefix_refl _
  by_cases c2 : T2 ≤ a2
  · exact List.prefix_or_prefix_of_prefix p1 (heq ▸ lcmds_le x2 c2)
  · exact Or.inl (p1.trans (heq ▸ lcmds_le x2 (by omega)))

section Top
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

variable {dom : DomainConfig}

/-- `LCmdPre` up to the completions `d1 + 1` / `d2 + 1` EXTENDS to the result cycles `e1` / `d2 + (e1 - d1)`: the
    chain gives equal command lists at `d1 + 1` / `d2 + 1`; the dedicated layer accepts no command over
    `[d1 + 1, e1)` (`hfirst`); the shared side's later prefixes extend its earlier ones. -/
theorem lcmdpre_result (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1))) :
    LCmdPre x1 (lInAt (lI0 x)) e1 (d2 + (e1 - d1)) := by
  have hc := top_layer_chain_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX d1 d2 hext hd1 hd2 hn (epre_mono hep (by omega) (by omega))
    (bpre_mono hbp (by omega) (by omega))
  exact lcmdpre_extend (congrArg LObs.cm hc.2.2.1) (fun u u1 u2 => hfirst u (by omega) u2)

open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerResult in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION FROM EXTERNAL INPUTS (`top_layer_result_ra`) with
    `LCmdPre` only up to `d1 + 1` / `d2 + 1`. -/
theorem top_layer_result_ra' (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) :=
  top_layer_result_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1
    (lcmdpre_result x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
      sc hW hD hX d1 d2 e1 hext hd1 hd2 hn hde hfirst hep hbp)
    hd1 hd2 hn hde hidle hfirst hlast hep hbp

open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerResult in
/-- THE STAGE OF A LAYER RUN (`layer_outcome_ra`) with `LCmdPre` only up to `d1 + 1` / `d2 + 1`: both sequencers
    stay in `L_W` up to the result cycles, the same layer `done` / `fail`, the SAME TRANSITION out of `L_W`. -/
theorem layer_outcome_ra' (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1
    (lcmdpre_result x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
      sc hW hD hX d1 d2 e1 hext hd1 hd2 hn hde hfirst hep hbp)
    hd1 hd2 hn hde hidle hfirst hlast hep hbp

end Top

end Sparkle.IP.PQC.Proof.LCmdExt

#print axioms Sparkle.IP.PQC.Proof.LCmdExt.lcmds_mono
#print axioms Sparkle.IP.PQC.Proof.LCmdExt.lcmds_const
#print axioms Sparkle.IP.PQC.Proof.LCmdExt.lcmdpre_extend
#print axioms Sparkle.IP.PQC.Proof.LCmdExt.lcmdpre_result
#print axioms Sparkle.IP.PQC.Proof.LCmdExt.top_layer_result_ra'
#print axioms Sparkle.IP.PQC.Proof.LCmdExt.layer_outcome_ra'
