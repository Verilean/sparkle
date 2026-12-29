/-
  IP.PQC.Proof.ForsLive — THE TOP vs THE CLOSED MODEL WITH ITS OWN FORS on the live sponge: FORS's idle commands, FORS
  hash request after hash request, and the layer forms with the sequencer's `fd` connected to a real FORS unit on both
  sides (notes/pqc/shared-sponge.md, section 15.25).

  The dedicated side is `cgR (liveSponge F) ext g` (ForsClosed); its sequencer is `WD (liveSponge F) (extF ..
  (extG (liveSponge F) ext g) g)`, whose `fd` is its own FORS's `doneR`.
  * `fcmdpre_cg`: `FCmdPre (xfG ..) (fInAt (fI0 x)) B1 B2` from the block agreement `FBlkPre` up to the bounds
    (`fcmdpre_feed` with every read / feeder / run-contract condition discharged on both sides: `ded_fOK_G`,
    `ded_ffeed_G`, `ded_fRunOK_G`, `ded_digOK_F`, `dfeed_F`, `top_fOK`, `top_ffeed`, `top_fors_runOK_fI0`,
    `top_digOK`, `top_dfeed`).
  * `top_fors_chain_cg`: FORS in the top vs the closed model's FORS, after port completions of the same rank `d1` /
    `d2`: `FSim`, no request running, same requests, same accepted pairs, same received bytes (`f_chain_loc`), with the
    block agreement up to `d1 + 1` / `d2 + 1` only.
  * `top_layer_chain_cg`, `layer_outcome_cg`: FeedLive's live chain / outcome forms for the closed model whose `fd` is
    its own FORS's `done` (FeedLive applied to `extG`; the offers are those of `dE ext g`, `dE_extG`).
-/
import IP.PQC.Proof.ForsClosed
import IP.PQC.Proof.TopForsFeed
import IP.PQC.Proof.FeedLive

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ForsLive

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.TopLayerChain Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.ForsSplit (R FSim fReq freqs fPort fndone FRunOK)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fState)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre f_chain_loc)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed

variable {dom : DomainConfig}

/-- FORS'S IDLE COMMANDS for the top vs the closed model with its own FORS on the live sponge, from the block
    agreement up to the bounds; every read / feeder / run-contract condition is discharged. -/
theorem fcmdpre_cg (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hb : FBlkPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (FDc (liveSponge F) (extG (liveSponge F) ext g) g) (GDc (liveSponge F) ext g)
      (xDf (liveSponge F) (extG (liveSponge F) ext g) g) (topW x) (topF x) (topG x)
      (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2) :
    FCmdPre (xfG (liveSponge F) ext g) (fInAt (fI0 x)) B1 B2 := by
  have okf1 := ded_fRunOK_G (liveSponge F) ext g dom F (liveSponge_ok dom F)
  have okf2 := Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0 x busy F hS hO
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (extG (liveSponge F) ext g) g)
  have okd1 := Sparkle.IP.PQC.Proof.DigestModel.ded_runOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g)
    (svcF dom (liveSponge F) F (extG (liveSponge F) ext g) g) hsp.1 hsp.2
    (ded_dwired_F (liveSponge F) (extG (liveSponge F) ext g) g dom F)
  have okd2 := Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO
  exact fcmdpre_feed (ded_seqOK _ _) (top_seqOK x) (ded_fOK_G (liveSponge F) ext g) (top_fOK x)
    (fun t h => (okf1.quiet t h).2) (fun t h => (okf2.quiet t h).2) (ded_ffeed_G (liveSponge F) ext g)
    (top_ffeed x) (ded_digOK_F (liveSponge F) (extG (liveSponge F) ext g) g)
    (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) (dfeed_F (liveSponge F) (extG (liveSponge F) ext g) g).ld
    (top_dfeed x).ld okd1 okd2 B1 B2 hb

/-- FORS IN THE TOP vs THE CLOSED MODEL'S FORS, hash request after hash request: after port completions of the same
    rank, the two FORS states are `FSim`, no request runs, and they made the same requests, had the same pairs accepted
    and received the same bytes; the block agreement is needed only up to `d1 + 1` / `d2 + 1`. -/
theorem top_fors_chain_cg (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hb : FBlkPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (FDc (liveSponge F) (extG (liveSponge F) ext g) g) (GDc (liveSponge F) ext g)
      (xDf (liveSponge F) (extG (liveSponge F) ext g) g) (topW x) (topF x) (topG x)
      (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) (d1 + 1) (d2 + 1))
    (hd1 : (xfG (liveSponge F) ext g d1).dn = true) (hd2 : (fInAt (fI0 x) d2).dn = true)
    (hn : fndone (xfG (liveSponge F) ext g) d1 = fndone (fInAt (fI0 x)) d2) :
    FSim (R (xfG (liveSponge F) ext g) (d1 + 1)) (R (fInAt (fI0 x)) (d2 + 1)) ∧
    fReq (R (xfG (liveSponge F) ext g) (d1 + 1)) = false ∧
    freqs (xfG (liveSponge F) ext g) (d1 + 1) = freqs (fInAt (fI0 x)) (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).ins 0 (d1 + 1) = (fPort (fInAt (fI0 x))).ins 0 (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).outs 0 (d1 + 1) = (fPort (fInAt (fI0 x))).outs 0 (d2 + 1) :=
  f_chain_loc _ _ F (ded_fRunOK_G (liveSponge F) ext g dom F (liveSponge_ok dom F))
    (Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0 x busy F hS hO) (d1 + 1) (d2 + 1)
    (fcmdpre_cg x busy F hS hO ext g (d1 + 1) (d2 + 1) hb) d1 d2 (by omega) (by omega) hd1 hd2 hn

/-- THE LAYER CHAIN for the closed model whose `fd` is its own FORS's `done` (FeedLive's form on `extG`). -/
theorem top_layer_chain_cg (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (lInAt (lI0 x))
      (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) d1) = true)
    (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) d1 d2) :
    LSim (R (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (d1 + 1))
      (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (d1 + 1) =
      lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (d1 + 1) =
      lncap (lInAt (lI0 x)) (d2 + 1) :=
  Sparkle.IP.PQC.Proof.FeedLive.top_layer_chain_elive_c x busy F hS hO (extG (liveSponge F) ext g) g d1 d2 hext hd1
    hd2 hn hep

/-- THE STAGE OF A LAYER RUN for the closed model whose `fd` is its own FORS's `done` (FeedLive's form on `extG`). -/
theorem layer_outcome_cg (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (lInAt (lI0 x))
      (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) d1) = true)
    (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1)
    (hidle : lr_stR (R (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) e1) = 0#5)
    (hfirst : ∀ u, d1 < u → u < e1 →
      lr_stR (R (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 →
      lDn (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) u) = false)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)).st u = 16#5) ∧
    (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) e1) =
      lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R (lxD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) e1) =
      lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)).st (e1 + 1) =
      (topW x).st (d2 + (e1 - d1) + 1) :=
  Sparkle.IP.PQC.Proof.FeedLive.layer_outcome_c x busy F hS hO (extG (liveSponge F) ext g) g d1 d2 e1 hext hd1 hd2
    hn hde hidle hfirst hlast hep

end Sparkle.IP.PQC.Proof.ForsLive

#print axioms Sparkle.IP.PQC.Proof.ForsLive.fcmdpre_cg
#print axioms Sparkle.IP.PQC.Proof.ForsLive.top_fors_chain_cg
#print axioms Sparkle.IP.PQC.Proof.ForsLive.top_layer_chain_cg
#print axioms Sparkle.IP.PQC.Proof.ForsLive.layer_outcome_cg
