/-
  IP.PQC.Proof.LayFirstE — THE FIRST `LD_L` STAGE OF A SIGN with its entry data DERIVED, top vs the closed model
  (notes/pqc/shared-sponge.md, section 15.33, items 4-6).

  1. `top_kstep`, `cl_kstep`: the generated top and the closed model satisfy LayEnt's `KStep` (`pP` / `bMem` held
     outside the load phases; the top's lines `pp_step`, `pp6`, `bwe_off`, the closed model's `pInc` / `bWE`).
     `top_cap0`: the top's `capR` resets to 0 (kernel `rfl`), as the closed model's (and both `hR`, CopyLAgree's
     `top_h0`).
  2. `first_ent_cl`: at the `k`-th `F_W` exits `d1` (closed `clR (liveSponge F) ext g r`) / `d2` (top), from `EPre` up
     to the exits, the exit rank and `nTIn = 17`: the six entry-data equalities that LayFirst's `first_stage_cl`
     assumed, at the `LD_L` entries `u = d + 21 + 4 * 3740`: the key window (`hkw`, 21 bytes `bM` from `pP + 32`),
     the seed window (`hsw`), tree / leaf / height at layer 0 (`htr`, `hlf`, `hhi`), the attempt cap (`hcp`), and the
     offer histories at the entries are equal (LayEnt's `ent_first` with `DCmdPre` / `WinPre` from `EPre`,
     FeedLive's `dcmdpre_c` / `winpre_c`).
  3. `first_stage_cle`: `first_stage_cl` with those six discharged. Remaining: `EPre` up to the exits, the exit rank,
     `nTIn = 17`, `hbase` (equal command lists at `d + 1`), the closed model's quiet stretch up to the bound, the
     sponge contracts.
  4. `no_lay_first`, `lcmds_first` (any sequencer with `SeqOK` / `LFeed`, the layer busy only in `L_W`): before the
     first `F_W` exit (`nexit W d = 0`) no state of `CP_R` .. `CP_L` (12 .. 17) occurs, so the layer's command list at
     `d + 1` is EMPTY. `first_stage_cl0`: for the FIRST sign (`nexit = 0` on both sides) `hbase` is discharged too.
  NOT HERE: `hbase` for later signs (the blocks issued between consecutive exits; see LayBase), the next `LD_L`
  stages, `sig_out_agree` without `LCmdPre`.
-/
import IP.PQC.Proof.LayEnt

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayFirstE

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE top_seqE ded_seqE)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD topD)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 loop_fixS stNext)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed top_fd_run fd_dec_at)
open Sparkle.IP.PQC.Proof.TopFdView (fd_ptr fd_regs slCap tFd)
open Sparkle.IP.PQC.Proof.Bpre8 (ite_split)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG top_ffeed)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fState)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 itn)
open Sparkle.IP.PQC.Proof.ForsFeed (GS)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok ded_hyps_live)
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed pp_step bwe_off)
open Sparkle.IP.PQC.Proof.LayEnt

/-! ## 1. `KStep` for the top and the closed model -/

variable {dom : DomainConfig}

section TopK

noncomputable section

/-- The top's `pP` in `LD_F` (segment <> 0: held). -/
theorem pp6 (x : TIn dom) (t : Nat) (h6 : (topW x).st t = 6#5) (hs : (topF x).seg t ≠ 0#3) :
    (topF x).pP (t + 1) = (topF x).pP t := by
  obtain ⟨-, -, -, -, -, p6, -, -⟩ := top_fd_run x t
  obtain ⟨-, i2, -, -, -, n2, -, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
  obtain ⟨-, -, a4, a5, a6, -, -, a14⟩ := fd_dec_at x t _ rfl
  have hs' : ((tFd x).segR.val t == 0#3) = false := by simp only [beq_eq_false_iff_ne]; exact hs
  show (tFd x).pP.val (t + 1) = _
  rw [p6, n2, i2, a4, a5, a6, a14, h6]
  simp only [show (6#5 == 4#5) = false by decide, show (6#5 == 5#5) = false by decide,
    show (6#5 == 6#5) = true by decide, show (6#5 == 14#5) = false by decide, Bool.false_and, Bool.true_and,
    Bool.false_or, Bool.or_false, hs', Bool.false_eq_true, ite_false]
  rfl

theorem top_kstep (x : TIn dom) : KStep (topW x) (topF x) := by
  refine ⟨fun t h4 h5 h6 h14 => ?_, fun t h6 hs => pp6 x t h6 hs, fun t h0 h4 h5 => bwe_off x t h0 h4 h5⟩
  have e14 : ((topW x).st t == 14#5) = false := by simpa using h14
  rw [pp_step x t h4 h5 h6, e14]; rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The reset value of `capR` (kernel `rfl`). -/
theorem fd_cap0 (x : TIn dom) (live : Signal dom (HList TS)) : slCap ((tN x live).val 0) = 0#33 := by
  kernel_rfl

theorem top_cap0 (x : TIn dom) : (topF x).cap 0 = 0#33 :=
  (fd_regs x (Signal.loop (nextOf (tI x) (tB x))) 0).2.2.2.1.trans
    ((congrArg slCap (loop_fixS x 0)).trans (fd_cap0 x _))

end

end TopK

section ClK

variable {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

theorem cl_kstep : KStep (WD sp (extF sp ext g)) (FDc sp ext g) := by
  refine ⟨fun t h4 h5 h6 h14 => ?_, fun t h6 hs => ?_, fun t h0 h4 h5 => ?_⟩
  · rw [stF] at h4 h5 h6 h14
    show (if pInc (cfR sp ext g t) then _ else _) = _
    have e14 : ((cfR sp ext g t).m.st == 14#5) = false := by simpa using h14
    rw [pInc_off _ h4 h5 h6, e14]; rfl
  · rw [stF] at h6
    have hs' : ((cfR sp ext g t).seg == 0#3) = false := by simp only [beq_eq_false_iff_ne]; exact hs
    show (if pInc (cfR sp ext g t) then _ else _) = _
    have : pInc (cfR sp ext g t) = false := by simp [pInc, h6, hs']
    rw [this]; rfl
  · rw [stF] at h0 h4 h5
    show (if bWE (cfR sp ext g t) then _ else _) = _
    rw [bWE_off _ h0 h4 h5]; rfl

end ClK

/-! ## 2. The six entry equalities at the first `LD_L` -/

theorem dE_extG1 {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : dE (extG sp ext g) g = dE ext g :=
  (dE_extF sp (extG sp ext g) g).symm.trans (dE_extG sp ext g)

set_option maxHeartbeats 4000000 in
/-- THE ENTRY DATA OF THE FIRST `LD_L` OF A SIGN, top vs closed model (see the header, item 2). -/
theorem first_ent_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2) :
    eoff (WL (liveSponge F) ext g r) (dE ext g) u1 = eoff (topW x) (topE x) u2 ∧
    (∀ q, q ≤ 20 →
      (FL (liveSponge F) ext g r).bM u1 ((0#2 ++ itn inc20 q ((FL (liveSponge F) ext g r).pP u1)) + 32#7) =
        (topF x).bM u2 ((0#2 ++ itn inc20 q ((topF x).pP u2)) + 32#7)) ∧
    (∀ q, q < 32 →
      (GL (liveSponge F) ext g r).sM u1 (0#2 ++ ((GL (liveSponge F) ext g r).sP u1 + BitVec.ofNat 5 q)) =
        (topG x).sM u2 (0#2 ++ ((topG x).sP u2 + BitVec.ofNat 5 q))) ∧
    treeOf 0#2 (Bpre8.DR (xDL (liveSponge F) ext g r) u1) = treeOf 0#2 (Bpre8.DR (inAt (iD x)) u2) ∧
    leafOf 0#2 ((GL (liveSponge F) ext g r).h u1) ((DL (liveSponge F) ext g r).bk u1)
        (Bpre8.DR (xDL (liveSponge F) ext g r) u1) =
      leafOf 0#2 ((topG x).h u2) ((topD x).bk u2) (Bpre8.DR (inAt (iD x)) u2) ∧
    hOf 0#2 ((GL (liveSponge F) ext g r).h u1) ((DL (liveSponge F) ext g r).bk u1) =
      hOf 0#2 ((topG x).h u2) ((topD x).bk u2) ∧
    (FL (liveSponge F) ext g r).cap u1 = (topF x).cap u2 := by
  -- the timing (as in `first_stage_cl`)
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extO, dE_extL]; exact hep
  obtain ⟨p1, -, p2, -, f1, f2, -, -, l1, -, l2, -⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
  have hs1 : ∀ t, (WL (liveSponge F) ext g r).st t =
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have pre1 : ∀ w, d1 < w → w < u1 → (WL (liveSponge F) ext g r).st w = 12#5 ∨
      (WL (liveSponge F) ext g r).st w = 13#5 := by
    intro w a b
    by_cases c : w < d1 + 21
    · left; rw [hs1, show w = d1 + 1 + (w - d1 - 1) by omega]; exact p1 (w - d1 - 1) (by omega)
    · right; rw [hs1, show w = d1 + 21 + (w - d1 - 21) by omega]; exact f1 (w - d1 - 21) (by omega)
  have pre2 : ∀ w, d2 < w → w < u2 → (topW x).st w = 12#5 ∨ (topW x).st w = 13#5 := by
    intro w a b
    by_cases c : w < d2 + 21
    · left; rw [show w = d2 + 1 + (w - d2 - 1) by omega]; exact p2 (w - d2 - 1) (by omega)
    · right; rw [show w = d2 + 21 + (w - d2 - 21) by omega]; exact f2 (w - d2 - 21) (by omega)
  have e1 : (WL (liveSponge F) ext g r).st u1 = 14#5 := by
    have := l1 0 (by omega); rw [show d1 + 21 + 4 * 3740 + 0 = u1 by omega] at this; rw [hs1]; exact this
  have e2 : (topW x).st u2 = 14#5 := by
    have := l2 0 (by omega); rw [show d2 + 21 + 4 * 3740 + 0 = u2 by omega] at this; exact this
  -- the wiring of both sides
  have hsp := liveSponge_ok dom F (inpF (liveSponge F) (E1L (liveSponge F) ext g r) g)
  have okd : DigestModel.RunOK (xDL (liveSponge F) ext g r) F :=
    DigestModel.ded_runOK (xDf (liveSponge F) (E1L (liveSponge F) ext g r) g)
      (svcF dom (liveSponge F) F (E1L (liveSponge F) ext g r) g) hsp.1 hsp.2
      (ded_dwired_F (liveSponge F) (E1L (liveSponge F) ext g r) g dom F)
  have hepE : EPre (WL (liveSponge F) ext g r) (dE (eLL (liveSponge F) ext g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extG, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact hep
  have hep1 : EPre (WL (liveSponge F) ext g r) (dE (E1L (liveSponge F) ext g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extG1, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact hep
  have hc := Sparkle.IP.PQC.Proof.FeedLive.dcmdpre_c x busy F hS hO (E1L (liveSponge F) ext g r) g d1 d2 hep1
  have hw := Sparkle.IP.PQC.Proof.FeedLive.winpre_c x busy F hS hO (E1L (liveSponge F) ext g r) g d1 d2 hep1
  have hh0 : (GL (liveSponge F) ext g r).h 0 = (topG x).h 0 := by
    rw [Sparkle.IP.PQC.Proof.CopyLAgree.top_h0]; rfl
  have hc0 : (FL (liveSponge F) ext g r).cap 0 = (topF x).cap 0 := by rw [top_cap0]; rfl
  have H := ent_first (ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)) (top_seqOK x)
    (ded_seqE (liveSponge F) (eLL (liveSponge F) ext g r) g) (top_seqE x)
    (dfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (top_dfeed x)
    (mfeed_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed x)
    (ded_ffeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g) (top_ffeed x)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g)
    (Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x)
    (ded_digOK_F (liveSponge F) (E1L (liveSponge F) ext g r) g) (Sparkle.IP.PQC.Proof.Bpre8.top_digOK x)
    okd (Sparkle.IP.PQC.Proof.TopDigRun.top_dig_runOK x busy F hS hO)
    (cl_kstep (liveSponge F) (E1L (liveSponge F) ext g r) g) (top_kstep x) hh0 hc0
    d1 d2 u1 u2 hc hepE hw hx1 hx2 hn (by omega) (by omega) pre1 pre2 e1 e2
  rw [dE_extG, CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL] at H
  exact H

/-! ## 3. The first stage with the entry data discharged -/

/-- THE FIRST `LD_L` STAGE OF A SIGN, entry data derived (see the header, item 3). -/
theorem first_stage_cle (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 b1 b2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hq1 : ∀ u, u1 + 73 ≤ u → u < b1 →
      (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    mcL (liveSponge F) ext g r u1 = pkOfS (fState (fI0 x) d2) ∧ mcT x u2 = pkOfS (fState (fI0 x) d2) ∧
    lyB (WL (liveSponge F) ext g r) u1 = 0#2 ∧ lyB (topW x) u2 = 0#2 ∧
    lcmds (lxL (liveSponge F) ext g r) (u1 + 73) = lcmds (lInAt (lI0 x)) (u2 + 73) ∧
    LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  obtain ⟨-, hkw, hsw, htr, hlf, hhi, hcp⟩ :=
    first_ent_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 hu1 hu2 hep hx1 hx2 hn
  exact Sparkle.IP.PQC.Proof.LayFirst.first_stage_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 b1 b2 hu1 hu2 hep
    hx1 hx2 hn hbase hkw hsw htr hlf hhi hcp hq1

/-! ## 4. The first sign: no layer command before the first `F_W` exit -/

theorem into17 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 17#5) : s = 16#5 ∨ s = 17#5 := by into_tac

/-- The states `CP_R` .. `CP_L`. -/
def in1217 (s : BitVec 5) : Bool :=
  (((((s == 12#5) || s == 13#5) || s == 14#5) || s == 15#5) || s == 16#5) || s == 17#5

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DigestModel.DInV} {xf : Nat → ForsModel.FInV}

/-- BEFORE THE FIRST `F_W` EXIT no state of `CP_R` .. `CP_L` occurs. -/
theorem no_lay_first (hW : SeqOK W kx lx) : ∀ t, nexit W t = 0 → in1217 (W.st t) = false
  | 0, _ => by rw [hW.st0]; decide
  | t + 1, h => by
    have hs := Sparkle.IP.PQC.Proof.ForsFin.cnt_succ (isExit W) t
    unfold nexit at h
    rw [hs] at h
    have h0 : nexit W t = 0 := by unfold nexit; omega
    have hx : isExit W t = false := by
      cases c : isExit W t
      · rfl
      · rw [c] at h; simp at h
    have ih := no_lay_first hW t h0
    have n : ∀ s : BitVec 5, in1217 s = false → s ≠ 12#5 ∧ s ≠ 13#5 ∧ s ≠ 14#5 ∧ s ≠ 15#5 ∧ s ≠ 16#5 ∧ s ≠ 17#5 := by
      decide +kernel
    obtain ⟨n12, n13, n14, n15, n16, n17⟩ := n _ ih
    have hst := hW.step t
    cases c : in1217 (W.st (t + 1))
    · rfl
    · exfalso
      have k : ∀ s : BitVec 5, in1217 s = true →
          s = 12#5 ∨ s = 13#5 ∨ s = 14#5 ∨ s = 15#5 ∨ s = 16#5 ∨ s = 17#5 := by decide +kernel
      rcases k _ c with e | e | e | e | e | e <;> rw [hst] at e
      · rcases Sparkle.IP.PQC.Proof.CopyLay.into12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · have w11 := Sparkle.IP.PQC.Proof.ForsFeed.w_st11 hW t f
          rw [← hst] at e
          rw [e] at w11
          have hfd : W.fd t = true := by
            cases d : W.fd t
            · rw [d] at w11; exact absurd w11 (by decide)
            · rfl
          simp [isExit, f, hfd] at hx
        · exact n12 f
      · rcases Sparkle.IP.PQC.Proof.CopyLay.into13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · exact n12 f
        · exact n13 f
      · rcases into14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f | f
        · exact n13 f
        · exact n17 f
        · exact n14 f
      · rcases into15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · exact n14 f
        · exact n15 f
      · rcases Sparkle.IP.PQC.Proof.CopyLAgree.into16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · exact n15 f
        · exact n16 f
      · rcases into17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · exact n16 f
        · exact n17 f

/-- THE LAYER'S COMMAND LIST IS EMPTY UP TO THE FIRST `F_W` EXIT (inclusive). -/
theorem lcmds_first (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (d : Nat) (hn : nexit W d = 0)
    (hx : isExit W d = true) : lcmds lx (d + 1) = [] := by
  have h := lcmds_quiet hW hl hb 0 (d + 1) (fun m hm => by
    have hm0 : nexit W m = 0 := by
      have := Sparkle.IP.PQC.Proof.ForsFin.cnt_le (isExit W) m d (by omega)
      unfold nexit at hn ⊢; omega
    have := no_lay_first hW m hm0
    have n : ∀ s : BitVec 5, in1217 s = false → s ≠ 14#5 ∧ s ≠ 15#5 := by decide +kernel
    rw [Nat.zero_add]; exact n _ this)
  rw [Nat.zero_add] at h
  rw [h]; rfl

end G

/-- THE FIRST `LD_L` STAGE OF THE FIRST SIGN (`nexit = 0`): `hbase` and the entry data discharged. -/
theorem first_stage_cl0 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 b1 b2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn1 : nexit (WL (liveSponge F) ext g r) d1 = 0) (hn2 : nexit (topW x) d2 = 0)
    (hq1 : ∀ u, u1 + 73 ≤ u → u < b1 →
      (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    mcL (liveSponge F) ext g r u1 = pkOfS (fState (fI0 x) d2) ∧ mcT x u2 = pkOfS (fState (fI0 x) d2) ∧
    lyB (WL (liveSponge F) ext g r) u1 = 0#2 ∧ lyB (topW x) u2 = 0#2 ∧
    lcmds (lxL (liveSponge F) ext g r) (u1 + 73) = lcmds (lInAt (lI0 x)) (u2 + 73) ∧
    LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  -- the layer busy only in `L_W`, both sides (as in LayStage)
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) (eLL (liveSponge F) ext g r)
  obtain ⟨hWl, hWk, hW, -, -⟩ := ded_hyps_live dom F (eLL (liveSponge F) ext g r)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxL (liveSponge F) ext g r) _ _ _ _ hE hG hP hN
    oE oG oP oN hWl (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lxL (liveSponge F) ext g r) t) :=
    fun t => (Sparkle.IP.PQC.Proof.LayerChain.run_inv (lxL (liveSponge F) ext g r) _ hok t).2
  have hko := Sparkle.IP.PQC.Proof.KeygenSplit.k_ded_runOK _ _ hK oK hWk
  have hqk : ∀ t, KeygenSplit.kReq (KR (kxD (liveSponge F) (eLL (liveSponge F) ext g r)) t) = false →
      (kxD (liveSponge F) (eLL (liveSponge F) ext g r) t).dn = false := fun t h => (hko.quiet t h).2
  have b1' : ∀ t, lr_stR (LR (lxL (liveSponge F) ext g r) t) ≠ 0#5 →
      (WL (liveSponge F) ext g r).st t = 16#5 := fun t c => (g_inv hW hqk hl1 t).2 c
  have b2' : ∀ t, lr_stR (LR (lInAt (lI0 x)) t) ≠ 0#5 → (topW x).st t = 16#5 := fun t c =>
    (g_inv (top_seqOK x) (Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO) (top_linv2 x) t).2 c
  have hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) := by
    rw [lcmds_first hW (cl_lfeed (liveSponge F) ext g r) b1' d1 hn1 hx1,
      lcmds_first (top_seqOK x) (top_lfeed x) b2' d2 hn2 hx2]
  exact first_stage_cle x busy F hS hO hn17 ext g r d1 d2 u1 u2 b1 b2 hu1 hu2 hep hx1 hx2 (by rw [hn1, hn2])
    hbase hq1

end Sparkle.IP.PQC.Proof.LayFirstE

#print axioms Sparkle.IP.PQC.Proof.LayFirstE.pp6
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.top_kstep
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.top_cap0
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.cl_kstep
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.first_ent_cl
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.first_stage_cle
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.no_lay_first
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first
#print axioms Sparkle.IP.PQC.Proof.LayFirstE.first_stage_cl0
