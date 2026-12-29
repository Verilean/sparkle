/-
  IP.PQC.Proof.DcmdFeed — `DCmdPre` derived for the top against a dedicated configuration whose digest is fed by a
  feeder of the same shape, and the 15.20 forms with `DCmdPre` replaced (notes/pqc/shared-sponge.md, section 15.21).

  * `dcmdpre_top`: `DCmdPre xD (inAt (iD x)) B1 B2` from `EPre` (external offers, which give the sign settings) and
    `WinPre` (the memory contents at the load phases) up to the bounds, for a dedicated sequencer `W` with `SeqOK`,
    `SeqE`, `DigOK W xD` and `DFeed W E xD FD` (the top: `TopDigFeed.top_dfeed`).
  * `bpre8_feed`, `bpre_ext_f`, `top_layer_chain_f`, `layer_outcome_f`, `top_layer_chain_elive_f`: `bpre8_ext` and the
    BpreD forms with `DCmdPre` replaced by `DFeed W E xD FD` and `WinPre` at the same bounds as `EPre`. No bound
    depends on the current digest result or on a later layer command: the bounds are those of the forms (`d1` /
    `d2`, or the result cycles `e1` / `d2 + (e1 - d1)`), and `DCmdPre` there is derived from `EPre` / `WinPre` at the
    same bounds only.
  OPEN: `WinPre` itself (the bytes in `bMem` / `mMem` at the load phases: keygen's key bytes written during `RD`, the
  message bytes loaded at `IDLE`), and a dedicated configuration with a feeder (the closed model `extD` takes its
  digest's data from the free stream `gD`).
-/
import IP.PQC.Proof.TopDigFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DcmdFeed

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
open Sparkle.IP.PQC.Proof.Bpre8 Sparkle.IP.PQC.Proof.BpreD
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed WinPre dcmdpre_feed)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)

variable {dom : DomainConfig}

/-- `DCMDPRE` FOR THE TOP vs A DEDICATED CONFIGURATION WITH A FEEDER OF THE SAME SHAPE: from `EPre` and `WinPre`. -/
theorem dcmdpre_top (x : TIn dom) (W : SeqW) (kx : Nat → KInV) (lx : Nat → LInV) (D : SeqD) (E : Nat → EIn)
    (sc : Nat → BitVec 6) (hW : SeqOK W kx lx) (hX : SeqE W D E sc)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (hd : DigOK W xD) (FD : FdS) (hf : DFeed W E xD FD)
    (B1 B2 : Nat) (hep : EPre W E (topW x) (topE x) B1 B2) (hw : WinPre W FD (topW x) (topF x) B1 B2) :
    DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2 :=
  dcmdpre_feed hW (top_seqOK x) hX (top_seqE x) hd (top_digOK x) hf (top_dfeed x) B1 B2 hep hw

/-- `BPre8` from the feeder condition and the windows (`bpre8_ext` with `DCmdPre` derived). -/
theorem bpre8_feed (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (W : SeqW) (kx : Nat → KInV) (lx : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6)
    (hW : SeqOK W kx lx) (hX : SeqE W D E sc)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (B1 B2 : Nat)
    (hep : EPre W E (topW x) (topE x) B1 B2) (hw : WinPre W FD (topW x) (topF x) B1 B2) :
    BPre8 W (topW x) B1 B2 :=
  bpre8_ext x busy F hS hO W kx lx hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 B1 B2
    (dcmdpre_top x W kx lx D E sc hW hX xD hdg.2.2.2.2 FD hf B1 B2 hep hw)

/-- `BPre` up to the bounds from `LCmdPre`, `EPre`, `WinPre`, `LyOK W`, `DigCfg` and the feeder condition. -/
theorem bpre_ext_f (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (hw : WinPre W FD (topW x) (topF x) B1 B2) : BPre W (topW x) B1 B2 :=
  bpre_ext_d x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
    hD hX hly xD SD hdg B1 B2 hext hep
    (dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hdg.2.2.2.2 FD hf B1 B2 hep hw)

/-- THE CHAIN with `DCmdPre` derived (`top_layer_chain_d`). -/
theorem top_layer_chain_f (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (d1 d2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre W E (topW x) (topE x) d1 d2) (hw : WinPre W FD (topW x) (topF x) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_d x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX hly xD SD hdg d1 d2 hext hd1 hd2 hn hep
    (dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hdg.2.2.2.2 FD hf d1 d2 hep hw)

/-- THE STAGE OF A LAYER RUN with `DCmdPre` derived (`layer_outcome_d`). -/
theorem layer_outcome_f (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1)))
    (hw : WinPre W FD (topW x) (topF x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_d x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
    sc hW hD hX hly xD SD hdg d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep
    (dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hdg.2.2.2.2 FD hf e1 (d2 + (e1 - d1)) hep hw)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive in
/-- THE CONCRETE MODEL ON THE LIVE SPONGE with `DCmdPre` derived (`top_layer_chain_elive_d`): any model input stream
    whose sequencer satisfies `LyOK`, reads a dedicated digest `xD` on its own sponge (`DigCfg`) and feeds it by a
    feeder of the top's shape (`DFeed`). -/
theorem top_layer_chain_elive_f (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (hly : LyOK (WD (liveSponge F) ext))
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F (WD (liveSponge F) ext) xD SD)
    (FD : FdS) (hf : DFeed (WD (liveSponge F) ext) (dE ext g) xD FD)
    (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (hw : WinPre (WD (liveSponge F) ext) FD (topW x) (topF x) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨-, -, hW, -, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_elive_d x busy F hS hO ext g hly xD SD hdg d1 d2 hext hd1 hd2 hn hep
    (dcmdpre_top x (WD (liveSponge F) ext) _ _ (DD (liveSponge F) ext) (dE ext g) (fun t => (dR (liveSponge F) ext t).sc)
      hW (ded_seqE (liveSponge F) ext g) xD hdg.2.2.2.2 FD hf d1 d2 hep hw)

end Sparkle.IP.PQC.Proof.DcmdFeed

#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.dcmdpre_top
#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.bpre8_feed
#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.bpre_ext_f
#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.top_layer_chain_f
#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.layer_outcome_f
#print axioms Sparkle.IP.PQC.Proof.DcmdFeed.top_layer_chain_elive_f
