/-
  IP.PQC.Proof.LayStage — ONE `LD_L` STAGE of the layer's command list, TOP vs THE CLOSED MODEL with its layer feeder
  (notes/pqc/shared-sponge.md, section 15.32, item 3 as far as done).

  For the generated top and the closed model `clR (liveSponge F) ext g r` (LayClosed; every wiring condition
  discharged on both sides: `SeqOK`, `LFeed` (`top_lfeed`, `cl_lfeed`), `SFeed`, the layer busy only in `L_W`
  (`g_inv`), the layers' and digests' run contracts, `DigOK`, the settings' lines):
  * `lblk_top`, `lblk_cl`: the block of an `LD_L` entry is `lblkD` of the entry data (LayFeed's `lblk_data`);
  * `lcmds_stage_cl`: equal command lists at `a1` / `a2`, no `LD_L` / `L_S` cycle up to the entry steps `t1` / `t2`,
    the `LD_L` entries at `t1 + 1` / `t2 + 1` and EQUAL BLOCK DATA at the entries
    (`lblkD (entOf ..)`, a function of the entry data only) give EQUAL COMMAND LISTS after the two `L_S` cycles
    (`t + 1 + 73`), and, when the closed model has no `LD_L` / `L_S` cycle over `[t1 + 74, b1)` (e.g. it waits in `L_W`
    up to its run's result cycle), `LCmdPre` up to `b1` and ANY bound `b2` of the top. Nothing at or after the
    entries is compared except the entry data, so no result of the run that follows is anticipated.
  NOT DONE HERE: the equality of the entry data at the first / next `LD_L` of a sign (the key-buffer and seed-buffer
  windows, `mCur` = FORS's public key / the previous layer's root, `lyR`, the digest's tree / leaf outputs, `h`,
  `bk`, `cap`), the base equality of the command lists before the first `LD_L`, and the restatement of
  `sig_out_agree` without `LCmdPre`.
-/
import IP.PQC.Proof.TopLayFeed
import IP.PQC.Proof.LayClosed
import IP.PQC.Proof.SeedLive

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayStage

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE)
open Sparkle.IP.PQC.Proof.CmdHist (topD top_seqDOK)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0 top_kq)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_ffeed)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre LRunOK run_inv)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok ded_hyps_live)
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)

variable {dom : DomainConfig}

/-- THE TOP'S BLOCKS ARE THEIR ENTRY DATA. -/
theorem lblk_top (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) (t0 : Nat)
    (h : (topW x).st t0 ≠ 14#5) (h14 : (topW x).st (t0 + 1) = 14#5) :
    lblk (lInAt (lI0 x)) t0 =
      lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t0 + 1)) := by
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  have hb : ∀ t, LayerSplit.lr_stR (LR (lInAt (lI0 x)) t) ≠ 0#5 → (topW x).st t = 16#5 := fun t c =>
    (g_inv (top_seqOK x) (top_kq x busy F hS hO) (top_linv2 x) t).2 c
  exact lblk_data (top_seqOK x) (top_lfeed x) (Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x) hb hok
    (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x) (top_dfeed x).ld
    (Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO) (top_ffeed x).hs (top_seqDOK x).bks
    (top_dfeed x).cps t0 h h14

/-- THE CLOSED MODEL'S BLOCKS ARE THEIR ENTRY DATA. -/
theorem lblk_cl (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t0 : Nat)
    (h : (WL (liveSponge F) ext g r).st t0 ≠ 14#5) (h14 : (WL (liveSponge F) ext g r).st (t0 + 1) = 14#5) :
    lblk (lxL (liveSponge F) ext g r) t0 =
      lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
        (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t0 + 1)) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eLL (liveSponge F) ext g r)
  obtain ⟨hWl, hWk, hW, -, -⟩ := ded_hyps_live dom F (eLL (liveSponge F) ext g r)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxL (liveSponge F) ext g r) _ _ _ _ hE hG hP hN
    oE oG oP oN hWl (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lxL (liveSponge F) ext g r) t) :=
    fun t => (run_inv (lxL (liveSponge F) ext g r) _ hok t).2
  have hko := Sparkle.IP.PQC.Proof.KeygenSplit.k_ded_runOK _ _ hK oK hWk
  have hqk : ∀ t, KeygenSplit.kReq (KR (kxD (liveSponge F) (eLL (liveSponge F) ext g r)) t) = false →
      (kxD (liveSponge F) (eLL (liveSponge F) ext g r) t).dn = false := fun t h => (hko.quiet t h).2
  have hb : ∀ t, LayerSplit.lr_stR (LR (lxL (liveSponge F) ext g r) t) ≠ 0#5 →
      (WL (liveSponge F) ext g r).st t = 16#5 := fun t c => (g_inv hW hqk hl1 t).2 c
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (E1L (liveSponge F) ext g r) g)
  have okd : DigestModel.RunOK (xDL (liveSponge F) ext g r) F :=
    DigestModel.ded_runOK (xDf (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (svcF dom (liveSponge F) F (E1L (liveSponge F) ext g r) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (E1L (liveSponge F) ext g r) g dom F)
  exact lblk_data hW (cl_lfeed (liveSponge F) ext g r)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g) hb (fE ▸ hok)
    (ded_digOK_F (liveSponge F) (E1L (liveSponge F) ext g r) g)
    (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g).ld okd
    (ded_ffeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g).hs
    (ded_seqDOK (liveSponge F) (eLL (liveSponge F) ext g r)).bks
    (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g).cps t0 h h14

/-- ONE STAGE, TOP vs CLOSED MODEL: equal lists before the two `LD_L` entries and equal block data at the entries give
    equal lists after the two `L_S` cycles, and `LCmdPre` up to any bound `b1` before the closed model's next
    `LD_L` / `L_S` cycle (and any bound `b2` of the top). -/
theorem lcmds_stage_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (a1 a2 t1 t2 b1 b2 : Nat) (ha1 : a1 ≤ t1) (ha2 : a2 ≤ t2)
    (heq : lcmds (lxL (liveSponge F) ext g r) a1 = lcmds (lInAt (lI0 x)) a2)
    (q1 : ∀ u, a1 ≤ u → u ≤ t1 → (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5)
    (q2 : ∀ u, a2 ≤ u → u ≤ t2 → (topW x).st u ≠ 14#5 ∧ (topW x).st u ≠ 15#5)
    (e1 : (WL (liveSponge F) ext g r).st (t1 + 1) = 14#5) (e2 : (topW x).st (t2 + 1) = 14#5)
    (hent : lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
        (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t1 + 1)) =
      lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t2 + 1)))
    (hq1 : ∀ u, t1 + 1 + 73 ≤ u → u < b1 →
      (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    lcmds (lxL (liveSponge F) ext g r) (t1 + 1 + 73) = lcmds (lInAt (lI0 x)) (t2 + 1 + 73) ∧
      LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  -- the wiring of both sides
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eLL (liveSponge F) ext g r)
  obtain ⟨hWl, hWk, hW, -, -⟩ := ded_hyps_live dom F (eLL (liveSponge F) ext g r)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxL (liveSponge F) ext g r) _ _ _ _ hE hG hP hN
    oE oG oP oN hWl (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lxL (liveSponge F) ext g r) t) :=
    fun t => (run_inv (lxL (liveSponge F) ext g r) _ hok t).2
  have hko := Sparkle.IP.PQC.Proof.KeygenSplit.k_ded_runOK _ _ hK oK hWk
  have hqk : ∀ t, KeygenSplit.kReq (KR (kxD (liveSponge F) (eLL (liveSponge F) ext g r)) t) = false →
      (kxD (liveSponge F) (eLL (liveSponge F) ext g r) t).dn = false := fun t h => (hko.quiet t h).2
  have b1' : ∀ t, LayerSplit.lr_stR (LR (lxL (liveSponge F) ext g r) t) ≠ 0#5 →
      (WL (liveSponge F) ext g r).st t = 16#5 := fun t c => (g_inv hW hqk hl1 t).2 c
  have b2' : ∀ t, LayerSplit.lr_stR (LR (lInAt (lI0 x)) t) ≠ 0#5 → (topW x).st t = 16#5 := fun t c =>
    (g_inv (top_seqOK x) (top_kq x busy F hS hO) (top_linv2 x) t).2 c
  have hblk : lblk (lxL (liveSponge F) ext g r) t1 = lblk (lInAt (lI0 x)) t2 := by
    rw [lblk_cl dom F ext g r t1 (q1 t1 ha1 (Nat.le_refl _)).1 e1, lblk_top x busy F hS hO t2 (q2 t2 ha2 (Nat.le_refl _)).1 e2,
      hent]
  have hst := lcmds_stage hW (top_seqOK x) (cl_lfeed (liveSponge F) ext g r) (top_lfeed x)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g)
    (Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x) b1' b2' a1 a2 t1 t2 ha1 ha2 heq q1 q2 e1 e2 hblk
  exact ⟨hst, lcmdpre_after hW (cl_lfeed (liveSponge F) ext g r) b1' b2 hst hq1⟩

end Sparkle.IP.PQC.Proof.LayStage

#print axioms Sparkle.IP.PQC.Proof.LayStage.lblk_top
#print axioms Sparkle.IP.PQC.Proof.LayStage.lblk_cl
#print axioms Sparkle.IP.PQC.Proof.LayStage.lcmds_stage_cl
