/-
  IP.PQC.Proof.LayerOutB — the layer-run outcome with `BPre8` + `BPre17` and `LCmdPre` only up to the completions
  `d1 + 1` / `d2 + 1` (notes/pqc/shared-sponge.md, section 15.19, item 1).

  `RunHist.layer_outcome_b` takes `LCmdPre` up to the result cycles `e1` / `e2 = d2 + (e1 - d1)`, because it applies
  `bpre_ext` there. Here the bound is shortened, along this route (no use of `LCmdExt.lcmdpre_result`, which needs the
  long `BPre`):
  1. `bpre_ext` at `d1 + 1` / `d2 + 1` (`LCmdPre` there; `EPre`, `BPre8`, `BPre17` shrunk from `e1` / `e2`) gives
     `BPre` up to `d1 + 1` / `d2 + 1`;
  2. `top_layer_chain_ra` (with `EPre` / `BPre` shrunk to `d1` / `d2`) gives equal observations at `d1 + 1` /
     `d2 + 1`, so (field `cm`) equal accepted command lists there;
  3. `LCmdExt.lcmdpre_extend` with `hfirst` (the dedicated layer is not `IDLE` over `[d1 + 1, e1)`) gives `LCmdPre`
     up to `e1` / `e2`;
  4. `RunHist.layer_outcome_b` at `e1` / `e2`.
-/
import IP.PQC.Proof.RunHist

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.LayerOutB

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
open Sparkle.IP.PQC.Proof.LCmdExt Sparkle.IP.PQC.Proof.RunHist
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

variable {dom : DomainConfig}

/-- `LCmdPre` up to `d1 + 1` / `d2 + 1` EXTENDS to the result cycles, with `BPre8` + `BPre17` (instead of `BPre`):
    `bpre_ext` at `d1 + 1` / `d2 + 1`, `top_layer_chain_ra` (equal command lists there), `lcmdpre_extend`. -/
theorem lcmdpre_result_b (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (h8 : BPre8 W (topW x) e1 (d2 + (e1 - d1)))
    (h17 : BPre17 W (topW x) e1 (d2 + (e1 - d1))) :
    LCmdPre x1 (lInAt (lI0 x)) e1 (d2 + (e1 - d1)) := by
  -- `BPre` up to the completions from `bpre_ext` there
  have hb : BPre W (topW x) (d1 + 1) (d2 + 1) :=
    bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
      hD hX (d1 + 1) (d2 + 1) hext (epre_mono hep (by omega) (by omega)) (bpreS_mono h8 (by omega) (by omega))
      (bpreS_mono h17 (by omega) (by omega))
  -- the chain: equal observations, so equal command lists, at `d1 + 1` / `d2 + 1`
  have hc := top_layer_chain_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX d1 d2 hext hd1 hd2 hn (epre_mono hep (by omega) (by omega))
    (bpre_mono hb (by omega) (by omega))
  exact lcmdpre_extend (congrArg LObs.cm hc.2.2.1) (fun u u1 u2 => hfirst u (by omega) u2)

/-- THE STAGE OF A LAYER RUN with `BPre8` + `BPre17` and `LCmdPre` ONLY UP TO `d1 + 1` / `d2 + 1`: both sequencers
    stay in `L_W` up to the result cycles, the same layer `done` / `fail`, the SAME TRANSITION out of `L_W`. -/
theorem layer_outcome_b' (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (h8 : BPre8 W (topW x) e1 (d2 + (e1 - d1)))
    (h17 : BPre17 W (topW x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_b x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1
    (lcmdpre_result_b x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
      E sc hW hD hX d1 d2 e1 hext hd1 hd2 hn hde hfirst hep h8 h17)
    hd1 hd2 hn hde hidle hfirst hlast hep h8 h17

end Sparkle.IP.PQC.Proof.LayerOutB

#print axioms Sparkle.IP.PQC.Proof.LayerOutB.lcmdpre_result_b
#print axioms Sparkle.IP.PQC.Proof.LayerOutB.layer_outcome_b'
