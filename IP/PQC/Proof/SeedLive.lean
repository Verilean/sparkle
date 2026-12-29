/-
  IP.PQC.Proof.SeedLive — THE TOP vs THE CLOSED MODEL WITH ITS OWN FORS on the live sponge, with the seed windows
  derived: FORS's idle commands and FORS's chain from `EPre` alone (notes/pqc/shared-sponge.md, section 15.26).

  * `swinpre_cg`: `SWinPreK` for the top vs the closed model `cgR (liveSponge F) ext g` from `EPre` (SeedWin's
    `swinpre_of` with every condition discharged on both sides: `ded_seqOK` / `top_seqOK`, `ded_seqE` / `top_seqE`,
    `dfeed_F` / `top_dfeed`, `mfeed_F` / `top_mfeed`, `ded_ffeed_G` / `top_ffeed`, `ded_sfeed_G` / `top_sfeed`,
    `ded_digOK_F` / `top_digOK`, the digests' run contracts; `DCmdPre` from `EPre`, FeedLive's `dcmdpre_c`).
  * `fcmdpre_cgx`: `FCmdPre (xfG ..) (fInAt (fI0 x)) B1 B2` from `EPre` alone (ForsWin's `fcmdpre_cgs`).
  * `top_fors_chain_cgx`: FORS in the top vs the closed model's FORS at port completions of the same rank, from
    `EPre` up to `d1 + 1` / `d2 + 1` and the matched completions only.
  The layer forms of ForsLive (`top_layer_chain_cg`, `layer_outcome_cg`) never assumed `SWinPreK`: their hypotheses are
  `EPre`, `LCmdPre` up to the completions and the matched completions.
-/
import IP.PQC.Proof.SeedClosed
import IP.PQC.Proof.TopSeedFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SeedLive

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.DigestModel (RunOK)
open Sparkle.IP.PQC.Proof.ForsSplit (R FSim fReq freqs fPort fndone)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed
open Sparkle.IP.PQC.Proof.ForsWin (SWinPreK)
open Sparkle.IP.PQC.Proof.SeedWin
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- THE SEED WINDOWS for the top vs the closed model with its own FORS, from `EPre`. -/
theorem swinpre_cg (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) B1 B2) :
    SWinPreK (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (GDc (liveSponge F) ext g) (topW x) (topG x) B1 B2 := by
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (extG (liveSponge F) ext g) g)
  have okd1 : RunOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g) F :=
    Sparkle.IP.PQC.Proof.DigestModel.ded_runOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g)
      (svcF dom (liveSponge F) F (extG (liveSponge F) ext g) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (extG (liveSponge F) ext g) g dom F)
  have okd2 := Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO (extG (liveSponge F) ext g) g B1 B2 hep
  exact swinpre_of (ded_seqOK _ _) (top_seqOK x)
    (ded_seqE (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) g) (top_seqE x)
    (dfeed_F (liveSponge F) (extG (liveSponge F) ext g) g) (top_dfeed x)
    (mfeed_F (liveSponge F) (extG (liveSponge F) ext g) g) (Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed x)
    (ded_ffeed_G (liveSponge F) ext g) (top_ffeed x)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) ext g)
    (Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x)
    (ded_digOK_F (liveSponge F) (extG (liveSponge F) ext g) g) (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) okd1 okd2
    B1 B2 hc hep

/-- FORS'S IDLE COMMANDS for the top vs the closed model with its own FORS, from `EPre` ALONE. -/
theorem fcmdpre_cgx (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) B1 B2) :
    FCmdPre (xfG (liveSponge F) ext g) (fInAt (fI0 x)) B1 B2 :=
  Sparkle.IP.PQC.Proof.ForsWin.fcmdpre_cgs x busy F hS hO ext g B1 B2 hep
    (swinpre_cg x busy F hS hO ext g B1 B2 hep)

/-- FORS IN THE TOP vs THE CLOSED MODEL'S FORS at port completions of the same rank, from `EPre` up to `d1 + 1` /
    `d2 + 1` and the matched completions only. -/
theorem top_fors_chain_cgx (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) (d1 + 1) (d2 + 1))
    (hd1 : (xfG (liveSponge F) ext g d1).dn = true) (hd2 : (fInAt (fI0 x) d2).dn = true)
    (hn : fndone (xfG (liveSponge F) ext g) d1 = fndone (fInAt (fI0 x)) d2) :
    FSim (R (xfG (liveSponge F) ext g) (d1 + 1)) (R (fInAt (fI0 x)) (d2 + 1)) ∧
    fReq (R (xfG (liveSponge F) ext g) (d1 + 1)) = false ∧
    freqs (xfG (liveSponge F) ext g) (d1 + 1) = freqs (fInAt (fI0 x)) (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).ins 0 (d1 + 1) = (fPort (fInAt (fI0 x))).ins 0 (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).outs 0 (d1 + 1) = (fPort (fInAt (fI0 x))).outs 0 (d2 + 1) :=
  Sparkle.IP.PQC.Proof.ForsWin.top_fors_chain_cgs x busy F hS hO ext g d1 d2 hep
    (swinpre_cg x busy F hS hO ext g (d1 + 1) (d2 + 1) hep) hd1 hd2 hn

end Sparkle.IP.PQC.Proof.SeedLive

#print axioms Sparkle.IP.PQC.Proof.SeedLive.swinpre_cg
#print axioms Sparkle.IP.PQC.Proof.SeedLive.fcmdpre_cgx
#print axioms Sparkle.IP.PQC.Proof.SeedLive.top_fors_chain_cgx
