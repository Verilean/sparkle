/-
  IP.PQC.Proof.ForsLiveW — FORS's idle commands and FORS's chain for the top vs the closed model with its own FORS on
  the live sponge, with the block agreement DERIVED from `EPre` and the `LD_F` windows (notes/pqc/shared-sponge.md,
  section 15.25).

  * `fcmdpre_cgw`: `FCmdPre (xfG ..) (fInAt (fI0 x)) B1 B2` from `EPre` (the external offers of `dE ext g` and the
    top's) and `FWinPreK` (the `LD_F` windows) up to the bounds: `fblkpre_of` with `DCmdPre` from `EPre`
    (`FeedLive.dcmdpre_c`), the kinds from `BPre8`, the `LD_I` blocks from the digest states at the exits and the
    attempt's `nT` from the offers.
  * `top_fors_chain_cgw`: FORS's chain at port completions of the same rank, with `EPre` and `FWinPreK` up to
    `d1 + 1` / `d2 + 1` only.
-/
import IP.PQC.Proof.ForsLive
import IP.PQC.Proof.ForsBlk

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ForsLiveW

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsSplit (R FSim fReq freqs fPort fndone)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre f_chain_loc)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed
open Sparkle.IP.PQC.Proof.ForsBlk
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- FORS'S IDLE COMMANDS for the top vs the closed model with its own FORS, from `EPre` and the `LD_F` windows. -/
theorem fcmdpre_cgw (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (B1 B2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) B1 B2)
    (hw : FWinPreK (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (FDc (liveSponge F) (extG (liveSponge F) ext g) g) (GDc (liveSponge F) ext g) (topW x) (topF x) (topG x)
      B1 B2) :
    FCmdPre (xfG (liveSponge F) ext g) (fInAt (fI0 x)) B1 B2 := by
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (extG (liveSponge F) ext g) g)
  have okd1 : Sparkle.IP.PQC.Proof.DigestModel.RunOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g) F :=
    Sparkle.IP.PQC.Proof.DigestModel.ded_runOK (xDf (liveSponge F) (extG (liveSponge F) ext g) g)
      (svcF dom (liveSponge F) F (extG (liveSponge F) ext g) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (extG (liveSponge F) ext g) g dom F)
  have okd2 := Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO (extG (liveSponge F) ext g) g B1 B2 hep
  refine Sparkle.IP.PQC.Proof.ForsLive.fcmdpre_cg x busy F hS hO ext g B1 B2 ?_
  exact fblkpre_of (ded_seqOK _ _) (top_seqOK x)
    (ded_seqE (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g) g) (top_seqE x)
    (dfeed_F (liveSponge F) (extG (liveSponge F) ext g) g) (top_dfeed x) (ded_ffeed_G (liveSponge F) ext g)
    (top_ffeed x) (ded_digOK_F (liveSponge F) (extG (liveSponge F) ext g) g)
    (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) okd1 okd2 B1 B2 hep hc hw

/-- FORS IN THE TOP vs THE CLOSED MODEL'S FORS at port completions of the same rank, from `EPre` and the `LD_F`
    windows up to `d1 + 1` / `d2 + 1`. -/
theorem top_fors_chain_cgw (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) (d1 + 1) (d2 + 1))
    (hw : FWinPreK (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g))
      (FDc (liveSponge F) (extG (liveSponge F) ext g) g) (GDc (liveSponge F) ext g) (topW x) (topF x) (topG x)
      (d1 + 1) (d2 + 1))
    (hd1 : (xfG (liveSponge F) ext g d1).dn = true) (hd2 : (fInAt (fI0 x) d2).dn = true)
    (hn : fndone (xfG (liveSponge F) ext g) d1 = fndone (fInAt (fI0 x)) d2) :
    FSim (R (xfG (liveSponge F) ext g) (d1 + 1)) (R (fInAt (fI0 x)) (d2 + 1)) ∧
    fReq (R (xfG (liveSponge F) ext g) (d1 + 1)) = false ∧
    freqs (xfG (liveSponge F) ext g) (d1 + 1) = freqs (fInAt (fI0 x)) (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).ins 0 (d1 + 1) = (fPort (fInAt (fI0 x))).ins 0 (d2 + 1) ∧
    (fPort (xfG (liveSponge F) ext g)).outs 0 (d1 + 1) = (fPort (fInAt (fI0 x))).outs 0 (d2 + 1) :=
  f_chain_loc _ _ F (ded_fRunOK_G (liveSponge F) ext g dom F (liveSponge_ok dom F))
    (Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0 x busy F hS hO) (d1 + 1) (d2 + 1)
    (fcmdpre_cgw x busy F hS hO ext g (d1 + 1) (d2 + 1) hep hw) d1 d2 (by omega) (by omega) hd1 hd2 hn

end Sparkle.IP.PQC.Proof.ForsLiveW

#print axioms Sparkle.IP.PQC.Proof.ForsLiveW.fcmdpre_cgw
#print axioms Sparkle.IP.PQC.Proof.ForsLiveW.top_fors_chain_cgw
