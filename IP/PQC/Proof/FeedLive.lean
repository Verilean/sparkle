/-
  IP.PQC.Proof.FeedLive — THE TOP'S HT LAYER vs THE CLOSED DEDICATED MODEL WITH ITS OWN FEEDER on the live sponge
  (notes/pqc/shared-sponge.md, section 15.24, item 2).

  The dedicated side is `extF (liveSponge F) ext g` (FeedClosed): the model, its `lyR` line, its own digest unit on its
  own sponge and its own feeder (message memory, key buffer, pointers, counters, `RD` phase, sweep), every dedicated
  wiring / model / feeder condition discharged by construction (`ded_hyps_live`, `ded_svcOK` with `liveSponge_ok`,
  `ded_lyOK_F`, `ded_digCfg_F`, `dfeed_F`, `mfeed_F`), and `KeyPairD` / `WinPre` / `DCmdPre` / `BPre` derived from
  `EPre` (KeyHist). Driven only by the external inputs `ext` (the fields `mixF` does not override) and `g` (message
  bytes, sign settings), and the external offers are those of `dE ext g` (`dE_extF`).
  * `winpre_c`, `dcmdpre_c`: `WinPre` / `DCmdPre` for the top vs the closed model from `EPre` alone;
  * `top_layer_chain_elive_c`: the chain form; remaining hypotheses `EPre`, `LCmdPre` up to the completions, the
    matched completions (`hd1`, `hd2`, `hn`);
  * `layer_outcome_c`: the outcome form; remaining `EPre` up to the result cycles, `LCmdPre` up to the completions,
    the matched completions and the dedicated run's end (`hde`, `hidle`, `hfirst`, `hlast`).
-/
import IP.PQC.Proof.FeedClosed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.FeedLive

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.TopLayerChain Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.RunAlign Sparkle.IP.PQC.Proof.LCmdExt
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.DigFeed (WinPre)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed

variable {dom : DomainConfig}

/-- `WINPRE` for the top vs the closed model with its feeder, from `EPre` alone. -/
theorem winpre_c (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) ext g)) (dE ext g) (topW x) (topE x) B1 B2) :
    WinPre (WD (liveSponge F) (extF (liveSponge F) ext g)) (FDc (liveSponge F) ext g) (topW x) (topF x) B1 B2 := by
  obtain ⟨⟨hK, oK⟩, -, -, -, -, fK, -⟩ := ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F)
    (extF (liveSponge F) ext g)
  obtain ⟨-, hWk, hW, hD, hl⟩ := ded_hyps_live dom F (extF (liveSponge F) ext g)
  exact Sparkle.IP.PQC.Proof.KeyHist.winpre_k x busy F hS hO (kInD dom (liveSponge F) (extF (liveSponge F) ext g))
    _ hK oK hWk fK _ _ (DD (liveSponge F) (extF (liveSponge F) ext g)) (dE (extF (liveSponge F) ext g) g) _ hW hD hl
    (ded_seqE (liveSponge F) (extF (liveSponge F) ext g) g) (xDf (liveSponge F) ext g) (FDc (liveSponge F) ext g)
    (dfeed_F (liveSponge F) ext g) (MDc (liveSponge F) ext g) (mfeed_F (liveSponge F) ext g) B1 B2 hep

/-- `DCMDPRE` for the top vs the closed model with its feeder, from `EPre` alone. -/
theorem dcmdpre_c (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) ext g)) (dE ext g) (topW x) (topE x) B1 B2) :
    DCmdPre (xDf (liveSponge F) ext g) (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2 := by
  obtain ⟨⟨hK, oK⟩, -, -, -, -, fK, -⟩ := ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F)
    (extF (liveSponge F) ext g)
  obtain ⟨-, hWk, hW, hD, hl⟩ := ded_hyps_live dom F (extF (liveSponge F) ext g)
  exact Sparkle.IP.PQC.Proof.KeyHist.dcmdpre_k x busy F hS hO (kInD dom (liveSponge F) (extF (liveSponge F) ext g))
    _ hK oK hWk fK _ _ (DD (liveSponge F) (extF (liveSponge F) ext g)) (dE (extF (liveSponge F) ext g) g) _ hW hD hl
    (ded_seqE (liveSponge F) (extF (liveSponge F) ext g) g) (xDf (liveSponge F) ext g)
    (ded_digOK_F (liveSponge F) ext g) (FDc (liveSponge F) ext g) (dfeed_F (liveSponge F) ext g)
    (MDc (liveSponge F) ext g) (mfeed_F (liveSponge F) ext g) B1 B2 hep

/-- THE CLOSED MODEL WITH ITS FEEDER ON THE LIVE SPONGE vs the top's HT layer: no `KeyPairD`, `WinPre`, `DCmdPre`,
    `BPre`, model condition or feeder hypothesis; what remains is `EPre` (external offers, `dE ext g`), `LCmdPre` up to
    the completions and the matched completions. -/
theorem top_layer_chain_elive_c (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extF (liveSponge F) ext g)) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extF (liveSponge F) ext g) d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extF (liveSponge F) ext g)) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) ext g)) (dE ext g) (topW x) (topE x) d1 d2) :
    LSim (R (lxD (liveSponge F) (extF (liveSponge F) ext g)) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) (extF (liveSponge F) ext g) d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) (extF (liveSponge F) ext g)) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) (extF (liveSponge F) ext g)) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (extF (liveSponge F) ext g)
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F (extF (liveSponge F) ext g)
  exact Sparkle.IP.PQC.Proof.KeyHist.top_layer_chain_k x busy F hS hO _ _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG
    fP fN (kInD dom (liveSponge F) (extF (liveSponge F) ext g)) _ hK oK hWk fK _
    (DD (liveSponge F) (extF (liveSponge F) ext g)) (dE (extF (liveSponge F) ext g) g) _ hW hD
    (ded_seqE (liveSponge F) (extF (liveSponge F) ext g) g) (ded_lyOK_F (liveSponge F) ext g)
    (xDf (liveSponge F) ext g) (svcF dom (liveSponge F) F ext g)
    (ded_digCfg_F (liveSponge F) ext g dom F (liveSponge_ok dom F)) (FDc (liveSponge F) ext g)
    (dfeed_F (liveSponge F) ext g) (MDc (liveSponge F) ext g) (mfeed_F (liveSponge F) ext g) d1 d2 hext hd1 hd2 hn
    hep

/-- THE STAGE OF A LAYER RUN for the closed model with its feeder on the live sponge (`layer_outcome_k`): no
    `KeyPairD`, `WinPre`, `DCmdPre`, `BPre`, model condition or feeder hypothesis. -/
theorem layer_outcome_c (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extF (liveSponge F) ext g)) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extF (liveSponge F) ext g) d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extF (liveSponge F) ext g)) d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R (lxD (liveSponge F) (extF (liveSponge F) ext g)) e1) = 0#5)
    (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R (lxD (liveSponge F) (extF (liveSponge F) ext g)) u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (lxD (liveSponge F) (extF (liveSponge F) ext g) u) = false)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) ext g)) (dE ext g) (topW x) (topE x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → (WD (liveSponge F) (extF (liveSponge F) ext g)).st u = 16#5) ∧
    (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R (lxD (liveSponge F) (extF (liveSponge F) ext g)) e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R (lxD (liveSponge F) (extF (liveSponge F) ext g)) e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    (WD (liveSponge F) (extF (liveSponge F) ext g)).st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (extF (liveSponge F) ext g)
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F (extF (liveSponge F) ext g)
  exact Sparkle.IP.PQC.Proof.KeyHist.layer_outcome_k x busy F hS hO _ _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG
    fP fN (kInD dom (liveSponge F) (extF (liveSponge F) ext g)) _ hK oK hWk fK _
    (DD (liveSponge F) (extF (liveSponge F) ext g)) (dE (extF (liveSponge F) ext g) g) _ hW hD
    (ded_seqE (liveSponge F) (extF (liveSponge F) ext g) g) (ded_lyOK_F (liveSponge F) ext g)
    (xDf (liveSponge F) ext g) (svcF dom (liveSponge F) F ext g)
    (ded_digCfg_F (liveSponge F) ext g dom F (liveSponge_ok dom F)) (FDc (liveSponge F) ext g)
    (dfeed_F (liveSponge F) ext g) (MDc (liveSponge F) ext g) (mfeed_F (liveSponge F) ext g) d1 d2 e1 hext hd1 hd2
    hn hde hidle hfirst hlast hep

end Sparkle.IP.PQC.Proof.FeedLive

#print axioms Sparkle.IP.PQC.Proof.FeedLive.winpre_c
#print axioms Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c
#print axioms Sparkle.IP.PQC.Proof.FeedLive.top_layer_chain_elive_c
#print axioms Sparkle.IP.PQC.Proof.FeedLive.layer_outcome_c
