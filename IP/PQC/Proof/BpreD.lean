/-
  IP.PQC.Proof.BpreD — the chain / outcome / live-model forms with `BPre` FULLY REMOVED (notes/pqc/shared-sponge.md,
  section 15.20, item 4).

  `BPre8` from `Bpre8.bpre8_ext` (the dedicated digest `xD` with `DigOK W xD`, on its own sponge, and `DCmdPre` up to
  the bound), `BPre17` from `Bpre17.bpre17_ext` (`LyOK W`), `BPre16` from `RunHist.bpre16_ext`. What remains in each
  form: the contracts / wiring, `EPre` (external offers), `LCmdPre` (the layer's command data, up to the completions
  `d1 + 1` / `d2 + 1`), `DCmdPre` (the digest's idle commands, up to the forms' bounds) and the explicit model
  conditions `LyOK W`, `DigOK W xD`.
  * `bpre_ext_d`: `BPre` up to the bounds.
  * `top_layer_chain_d`: the chain (`top_layer_chain_b8` with `BPre8` discharged).
  * `layer_outcome_d`: the stage of a layer run (`LCmdPre` up to `d1 + 1` / `d2 + 1`; `DCmdPre` up to the result
    cycles `e1` / `d2 + (e1 - d1)`, which bounds only the digest's own commands: the digest result used is that of
    the digest runs before the layer run).
  * `top_layer_chain_elive_d`: the concrete model on the live sponge, for any model input stream with `LyOK` and
    `DigOK` of the model's sequencer w.r.t. a dedicated digest on its own sponge.
-/
import IP.PQC.Proof.Bpre8

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.BpreD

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
open Sparkle.IP.PQC.Proof.Bpre17 Sparkle.IP.PQC.Proof.Bpre8
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre dcmdpre_mono)

variable {dom : DomainConfig}

/-- The dedicated digest stream `xD`, its sponge `SD` and the condition `DigOK W xD`. -/
abbrev DigCfg (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (W : SeqW)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) : Prop :=
  SD.OK ∧ SvcOrdered SD ∧ Sparkle.IP.PQC.Proof.DigestModel.DedWired xD SD ∧ SD.F = F ∧ DigOK W xD

/-- `BPre` UP TO THE BOUNDS with no outcome hypothesis: from `LCmdPre`, `EPre`, `DCmdPre`, `LyOK W` and `DigOK`. -/
theorem bpre_ext_d (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (hdc : DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2) : BPre W (topW x) B1 B2 :=
  bpre_ext8 x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
    hD hX hly B1 B2 hext hep
    (bpre8_ext x busy F hS hO W (kInAt i1) x1 hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 B1 B2 hdc)

/-- THE CHAIN with no outcome hypothesis (`top_layer_chain_b8` with `BPre8` from `DigOK` + `DCmdPre`). -/
theorem top_layer_chain_d (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD) (d1 d2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre W E (topW x) (topE x) d1 d2)
    (hdc : DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_b8 x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX hly d1 d2 hext hd1 hd2 hn hep
    (bpre8_ext x busy F hS hO W (kInAt i1) x1 hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 d1 d2 hdc)

/-- THE STAGE OF A LAYER RUN with no outcome hypothesis: both sequencers in `L_W` up to the result cycles, the same
    layer `done` / `fail`, the SAME TRANSITION out of `L_W`. `LCmdPre` up to the completions only. -/
theorem layer_outcome_d (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1)))
    (hdc : DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_b8 x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
    sc hW hD hX hly d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep
    (bpre8_ext x busy F hS hO W (kInAt i1) x1 hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1 hdg.2.2.2.2 e1
      (d2 + (e1 - d1)) hdc)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive in
/-- THE CONCRETE MODEL ON THE LIVE SPONGE vs the top's HT layer with no outcome hypothesis: any model input stream
    whose sequencer satisfies `LyOK` and reads a dedicated digest `xD` on its own sponge (`DigCfg`). -/
theorem top_layer_chain_elive_d (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (hly : LyOK (WD (liveSponge F) ext))
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F (WD (liveSponge F) ext) xD SD)
    (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (hdc : DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨-, -, hW, -, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_elive_b8 x busy F hS hO ext g hly d1 d2 hext hd1 hd2 hn hep
    (bpre8_ext x busy F hS hO (WD (liveSponge F) ext) _ _ hW xD SD hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2.1
      hdg.2.2.2.2 d1 d2 hdc)

end Sparkle.IP.PQC.Proof.BpreD

#print axioms Sparkle.IP.PQC.Proof.BpreD.bpre_ext_d
#print axioms Sparkle.IP.PQC.Proof.BpreD.top_layer_chain_d
#print axioms Sparkle.IP.PQC.Proof.BpreD.layer_outcome_d
#print axioms Sparkle.IP.PQC.Proof.BpreD.top_layer_chain_elive_d
