/-
  IP.PQC.Proof.LayResX — THE LAYER RESULT FORM (states `LSim` at the result cycles) for the closed model, with the
  hypotheses the outcome forms have (`EPre` up to the result cycles, `LCmdPre` up to the completions, the matched
  completions and the dedicated run's end), plus the facts the copy comparison needs (notes/pqc/shared-sponge.md,
  section 15.28, item 2).

  The existing route reaches the closed model only for the OUTCOME form (`layer_outcome_m` .. `layer_outcome_cg`);
  the RESULT form with `LSim` at the result cycles (`RunAlign.top_layer_result_ra`) still takes `BPre` and `LCmdPre` up
  to the result cycles. `layer_result_m` derives both exactly as the outcome chain does (no new argument): `KeyPairD`
  (`keypaird_ext`), `WinPre` (`winpre_ded`), `DCmdPre` (`dcmdpre_top`), `BPre8` (`bpre8_ext`) at the result cycles;
  `BPre17` / `BPre` at the completions, the chain's equal command lists there, `LCmdPre` extended to the result cycles
  (`lcmdpre_extend`), then `BPre17` / `BPre` at the result cycles (`bpre17_ext`, `bpre_ext`). It returns
  `top_layer_result_ra`'s result (`LSim`, the register outputs `lOutR`, the top's phase structure), the outcome
  (`layer_outcome_m`), the equal command lists at `d1 + 1` / `d2 + 1`, and compatible sequencer histories up to the
  result cycles (`shist_pre3`). `layer_result_x`: the same for the closed model `cxR (liveSponge F) ext g` (CopyLay),
  every wiring / feeder / model condition discharged.
-/
import IP.PQC.Proof.CopyLay

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.LayResX

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerRun Sparkle.IP.PQC.Proof.RunHist
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LCmdExt Sparkle.IP.PQC.Proof.LyCount
open Sparkle.IP.PQC.Proof.Bpre8 Sparkle.IP.PQC.Proof.BpreD Sparkle.IP.PQC.Proof.Bpre17
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 kI0)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt kState)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed WinPre)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed)
open Sparkle.IP.PQC.Proof.DcmdFeed (dcmdpre_top)
open Sparkle.IP.PQC.Proof.WinFeed (KeyPairD winpre_ded layer_outcome_m)
open Sparkle.IP.PQC.Proof.KeyHist (keypaird_ext)

variable {dom : DomainConfig}

/-- THE LAYER RESULT WITH THE OUTCOME CHAIN'S HYPOTHESES (see the header). -/
theorem layer_result_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) :
    (d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
      (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false)) ∧
    ((∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
      lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1)) ∧
    lcmds x1 (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) ∧
    SHistPre W D E (topW x) (topD x) (topE x) e1 (d2 + (e1 - d1)) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have hkp := keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf e1
    (d2 + (e1 - d1)) hep
  have hw := winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm e1 (d2 + (e1 - d1)) hep
    hkp
  have hdc := dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hdg.2.2.2.2 FD hf e1 (d2 + (e1 - d1)) hep hw
  have h8 := bpre8_ext x busy F hS hO W (kInAt i1) x1 hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 e1
    (d2 + (e1 - d1)) hdc
  have hep' : EPre W E (topW x) (topE x) (d1 + 1) (d2 + 1) := epre_mono hep (by omega) (by omega)
  have h8' : BPre8 W (topW x) (d1 + 1) (d2 + 1) := bpreS_mono h8 (by omega) (by omega)
  have h17' := bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF
    W D E sc hW hD hX hly (d1 + 1) (d2 + 1) hext hep' h8'
  have hb : BPre W (topW x) (d1 + 1) (d2 + 1) :=
    bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
      hD hX (d1 + 1) (d2 + 1) hext hep' h8' h17'
  have hc := top_layer_chain_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX d1 d2 hext hd1 hd2 hn (epre_mono hep (by omega) (by omega))
    (bpre_mono hb (by omega) (by omega))
  have hcm : lcmds x1 (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) := congrArg LObs.cm hc.2.2.1
  have hext' : LCmdPre x1 (lInAt (lI0 x)) e1 (d2 + (e1 - d1)) :=
    lcmdpre_extend hcm (fun u u1 u2 => hfirst u (by omega) u2)
  have h17 := bpre17_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF
    W D E sc hW hD hX hly e1 (d2 + (e1 - d1)) hext' hep h8
  have hbp := bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W
    D E sc hW hD hX e1 (d2 + (e1 - d1)) hext' hep h8 h17
  have hR := top_layer_result_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX d1 d2 e1 hext' hd1 hd2 hn hde hidle hfirst hlast hep hbp
  have hO2 := layer_outcome_m x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D E sc hW hD hX hly xD SD hdg FD hf MD hm d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hkp
  have hsh := shist_pre3 hW hX (top_seqOK x) (top_seqE x) hep h8
    (bpre16_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX e1 (d2 + (e1 - d1)) hext' hep h8 h17) h17
  exact ⟨hR, hO2, hcm, hsh⟩

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay

set_option maxHeartbeats 4000000 in
/-- THE LAYER RESULT FOR THE CLOSED MODEL `cxR (liveSponge F) ext g` (every condition of the dedicated side
    discharged): the remaining hypotheses are `EPre` up to the result cycles, `LCmdPre` up to the completions, the
    matched completions and the dedicated run's end. -/
theorem layer_result_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat)
    (hext : LCmdPre (lxX (liveSponge F) ext g) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxX (liveSponge F) ext g d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxX (liveSponge F) ext g) d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R (lxX (liveSponge F) ext g) e1) = 0#5)
    (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxX (liveSponge F) ext g) u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (lxX (liveSponge F) ext g u) = false)
    (hep : EPre (WX (liveSponge F) ext g) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1))) :
    (d1 + 1 < e1 ∧ LSim (R (lxX (liveSponge F) ext g) e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lOutR (R (lxX (liveSponge F) ext g) e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
      (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false)) ∧
    ((∀ u, d1 < u → u ≤ e1 → (WX (liveSponge F) ext g).st u = 16#5) ∧
      (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
      lr_doneR (R (lxX (liveSponge F) ext g) e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      lr_failR (R (lxX (liveSponge F) ext g) e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
      (WX (liveSponge F) ext g).st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1)) ∧
    lcmds (lxX (liveSponge F) ext g) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) ∧
    SHistPre (WX (liveSponge F) ext g) (DD (liveSponge F) (eX (liveSponge F) ext g)) (dE ext g) (topW x) (topD x)
      (topE x) e1 (d2 + (e1 - d1)) := by
  let e' := extG (liveSponge F) (extC (liveSponge F) (extX (liveSponge F) ext g) g) g
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (extF (liveSponge F) e' g)
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F (extF (liveSponge F) e' g)
  exact layer_result_m x busy F hS hO _ _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom (liveSponge F) (extF (liveSponge F) e' g)) _ hK oK hWk fK _
    (DD (liveSponge F) (extF (liveSponge F) e' g)) (dE (extF (liveSponge F) e' g) g) _ hW hD
    (ded_seqE (liveSponge F) (extF (liveSponge F) e' g) g) (ded_lyOK_F (liveSponge F) e' g)
    (xDf (liveSponge F) e' g) (svcF dom (liveSponge F) F e' g)
    (ded_digCfg_F (liveSponge F) e' g dom F (liveSponge_ok dom F)) (FDc (liveSponge F) e' g)
    (dfeed_F (liveSponge F) e' g) (MDc (liveSponge F) e' g) (mfeed_F (liveSponge F) e' g) d1 d2 e1 hext hd1 hd2
    hn hde hidle hfirst hlast hep

end Sparkle.IP.PQC.Proof.LayResX

#print axioms Sparkle.IP.PQC.Proof.LayResX.layer_result_m
#print axioms Sparkle.IP.PQC.Proof.LayResX.layer_result_x
