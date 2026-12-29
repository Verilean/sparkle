/-
  IP.PQC.Proof.LayFirst — THE FIRST `LD_L` STAGE OF A SIGN, TOP vs THE CLOSED MODEL with its layer feeder
  (notes/pqc/shared-sponge.md, section 15.32, item 3, first stage; partial).

  1. `lblkD_congr` (`LEntEq`): two entry data give the same block when the 21 key-buffer bytes at
     `pP, inc20 pP, ..` (+ 32), the 32 seed-buffer bytes from `sP`, `mCur`, `lyR` and the tree / leaf / height /
     attempt-cap inputs agree (nothing else of the buffers is read).
  2. `mc_hold`, `mc_exit`, `ly_first` (any configuration with `LFeed`): `mCur` is held outside `SWP`, `F_W`, `L_W`,
     `LD_L`; at an `F_W` exit `d` it becomes FORS's public key at `d`; the layer counter is 0 from the sign command
     through `F_W` (OutSig's `lyc_zero`) and is not changed in `CP_R` / `CP_F`.
  3. `first_stage_cl`: at the `k`-th `F_W` exits `d1` / `d2` (closed model `clR (liveSponge F) ext g r`, the top), from
     `EPre` up to the exits, the exit rank and the profile's `nTIn = 17`: both enter `LD_L` at `u = d + 21 + 4 * 3740`
     (CopyLAgree's `cpf_copy_agree_x`), `mCur` at the entries is FORS's public key at the exits on both sides and THE
     TWO KEYS ARE EQUAL (ForsExit's `top_fors_exit_cgx`), `lyR` is 0 on both sides; with these, equal command lists
     at `d + 1` (the commands of earlier signs: `hbase`) and the remaining entry data equal (key / seed windows,
     tree / leaf / height / attempt cap: `hkw`, `hsw`, `htr`, `hlf`, `hhi`, `hcp`), the command lists are equal after
     the two `L_S` cycles, and `LCmdPre` holds up to any bound before the closed model's next `LD_L` / `L_S` cycle
     (in particular up to run 0's completion bound when it waits in `L_W` up to its result cycle), with ANY bound of
     the top. Nothing at or after the `LD_L` entries is compared, in particular no result of the run.
  STILL ASSUMED here (not derived): `hbase` and the six entry-data equalities listed above.
-/
import IP.PQC.Proof.LayStage
import IP.PQC.Proof.OutAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayFirst

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD topD)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0 st)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fU fState)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 itn)
open Sparkle.IP.PQC.Proof.ForsFeed (GS)
open Sparkle.IP.PQC.Proof.SeedWin (segL offL)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.LayStage
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok)
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)

/-! ## 1. Equal blocks from the data the block reads -/

/-- The parts of the entry data a block reads. -/
structure LEntEq (e1 e2 : LEnt) : Prop where
  kw : ∀ r, r ≤ 20 → e1.B ((0#2 ++ itn inc20 r e1.p) + 32#7) = e2.B ((0#2 ++ itn inc20 r e2.p) + 32#7)
  sw : ∀ r, r < 32 → e1.S (0#2 ++ (e1.q + BitVec.ofNat 5 r)) = e2.S (0#2 ++ (e2.q + BitVec.ofNat 5 r))
  m : e1.m = e2.m
  ly : e1.ly = e2.ly
  tr : e1.tr = e2.tr
  lf : e1.lf = e2.lf
  h : e1.h = e2.h
  cp : e1.cp = e2.cp

theorem lblkD_congr {e1 e2 : LEnt} (he : LEntEq e1 e2) : lblkD e1 = lblkD e2 := by
  unfold lblkD
  refine List.map_congr_left (fun r hr => ?_)
  have hr' : r < 73 := List.mem_range.mp hr
  unfold lrecD
  by_cases c : r < 72
  · simp only [c, ite_true]
    have hb : lbyteOf (segL r) (itn inc20 (min r 20) e1.p) (e1.q + BitVec.ofNat 5 (offL r)) e1.B e1.S
          (itn rot8 (r - 52) e1.m) =
        lbyteOf (segL r) (itn inc20 (min r 20) e2.p) (e2.q + BitVec.ofNat 5 (offL r)) e2.B e2.S
          (itn rot8 (r - 52) e2.m) := by
      unfold lbyteOf
      by_cases a : r < 20
      · have s0 : (segL r == 0#3) = true := by unfold segL; simp [a]
        rw [s0]; simp only [ite_true]
        rw [show min r 20 = r by omega]; exact he.kw r (by omega)
      · have s0 : (segL r == 0#3) = false := by unfold segL; by_cases b : r < 52 <;> simp [a, b]
        rw [s0]; simp only [Bool.false_eq_true, ite_false]
        by_cases b : r < 52
        · have s1 : (segL r == 1#3) = true := by unfold segL; simp [a, b]
          rw [s1]; simp only [ite_true]
          rw [show offL r = r - 20 by unfold offL; omega]; exact he.sw (r - 20) (by omega)
        · have s1 : (segL r == 1#3) = false := by unfold segL; simp [a, b]
          rw [s1]; simp only [Bool.false_eq_true, ite_false]; rw [he.m]
    rw [hb, he.ly, he.tr, he.lf, he.h, he.cp]
  · simp only [c, ite_false]
    have hb : lbyteOf 0#3 (itn inc20 20 e1.p) e1.q e1.B e1.S (itn rot8 20 e1.m) =
        lbyteOf 0#3 (itn inc20 20 e2.p) e2.q e2.B e2.S (itn rot8 20 e2.m) := by
      unfold lbyteOf; simp only [show (0#3 == 0#3) = true by decide, ite_true]; exact he.kw 20 (Nat.le_refl _)
    rw [hb, he.ly, he.tr, he.lf, he.h, he.cp]

/-! ## 2. `mCur` and the layer counter before the first `LD_L` (any configuration) -/

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DigestModel.DInV} {xf : Nat → ForsModel.FInV}

theorem mc_hold (hl : LFeed W D F G mc xD xf lx) (a : Nat) :
    ∀ n, (∀ m, m < n → W.st (a + m) ≠ 0#5 ∧ W.st (a + m) ≠ 11#5 ∧ W.st (a + m) ≠ 16#5 ∧ W.st (a + m) ≠ 14#5) →
      mc (a + n) = mc a
  | 0, _ => rfl
  | n + 1, h => by
    obtain ⟨h0, h11, h16, h14⟩ := h n (by omega)
    rw [← Nat.add_assoc, hl.mcs, mc_hold hl a n (fun m hm => h m (by omega))]
    have e0 : (W.st (a + n) == 0#5) = false := by simpa using h0
    have e11 : (W.st (a + n) == 11#5) = false := by simpa using h11
    have e16 : (W.st (a + n) == 16#5) = false := by simpa using h16
    have e14 : (W.st (a + n) == 14#5) = false := by simpa using h14
    simp [e0, e11, e16, e14]

theorem mc_exit (hl : LFeed W D F G mc xD xf lx) (d : Nat) (hx : isExit W d = true) :
    mc (d + 1) = pkOfS (ForsSplit.R xf d) := by
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx
  rw [hl.mcs, hx.1, hx.2]; rfl

end G

/-! ## 3. The first stage, top vs closed model -/

variable {dom : DomainConfig}

/-- THE FIRST `LD_L` STAGE OF A SIGN (see the header, item 3; `u1` / `u2` are the `LD_L` entries
    `d + 21 + 4 * 3740`). -/
theorem first_stage_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 b1 b2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hkw : ∀ q, q ≤ 20 →
      (FL (liveSponge F) ext g r).bM u1 ((0#2 ++ itn inc20 q ((FL (liveSponge F) ext g r).pP u1)) + 32#7) =
        (topF x).bM u2 ((0#2 ++ itn inc20 q ((topF x).pP u2)) + 32#7))
    (hsw : ∀ q, q < 32 →
      (GL (liveSponge F) ext g r).sM u1 (0#2 ++ ((GL (liveSponge F) ext g r).sP u1 + BitVec.ofNat 5 q)) =
        (topG x).sM u2 (0#2 ++ ((topG x).sP u2 + BitVec.ofNat 5 q)))
    (htr : treeOf 0#2 (Bpre8.DR (xDL (liveSponge F) ext g r) u1) = treeOf 0#2 (Bpre8.DR (inAt (iD x)) u2))
    (hlf : leafOf 0#2 ((GL (liveSponge F) ext g r).h u1) ((DL (liveSponge F) ext g r).bk u1)
        (Bpre8.DR (xDL (liveSponge F) ext g r) u1) =
      leafOf 0#2 ((topG x).h u2) ((topD x).bk u2) (Bpre8.DR (inAt (iD x)) u2))
    (hhi : hOf 0#2 ((GL (liveSponge F) ext g r).h u1) ((DL (liveSponge F) ext g r).bk u1) =
      hOf 0#2 ((topG x).h u2) ((topD x).bk u2))
    (hcp : (FL (liveSponge F) ext g r).cap u1 = (topF x).cap u2)
    (hq1 : ∀ u, u1 + 73 ≤ u → u < b1 →
      (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    mcL (liveSponge F) ext g r u1 = pkOfS (fState (fI0 x) d2) ∧ mcT x u2 = pkOfS (fState (fI0 x) d2) ∧
    lyB (WL (liveSponge F) ext g r) u1 = 0#2 ∧ lyB (topW x) u2 = 0#2 ∧
    lcmds (lxL (liveSponge F) ext g r) (u1 + 73) = lcmds (lInAt (lI0 x)) (u2 + 73) ∧
    LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  -- the timing (exit -> `CP_R` -> `CP_F` -> `LD_L` -> `L_S`), both sides
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extO, dE_extL]; exact hep
  obtain ⟨p1, -, p2, -, f1, f2, -, -, l1, -, l2, -⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
  have hs1 : ∀ t, (WL (liveSponge F) ext g r).st t =
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  -- states from the exit to the `LD_L` entry: 11, then 12 x 20, then 13 x 4 * 3740
  have pre1 : ∀ m, 1 ≤ m → d1 + m < u1 → (WL (liveSponge F) ext g r).st (d1 + m) = 12#5 ∨
      (WL (liveSponge F) ext g r).st (d1 + m) = 13#5 := by
    intro m h1 hm
    by_cases b : m < 21
    · left; rw [hs1, show d1 + m = d1 + 1 + (m - 1) by omega]; exact p1 (m - 1) (by omega)
    · right; rw [hs1, show d1 + m = d1 + 21 + (m - 21) by omega]; exact f1 (m - 21) (by omega)
  have pre2 : ∀ m, 1 ≤ m → d2 + m < u2 → (topW x).st (d2 + m) = 12#5 ∨ (topW x).st (d2 + m) = 13#5 := by
    intro m h1 hm
    by_cases b : m < 21
    · left; rw [show d2 + m = d2 + 1 + (m - 1) by omega]; exact p2 (m - 1) (by omega)
    · right; rw [show d2 + m = d2 + 21 + (m - 21) by omega]; exact f2 (m - 21) (by omega)
  have e1 : (WL (liveSponge F) ext g r).st u1 = 14#5 := by
    have := l1 0 (by omega); rw [show d1 + 21 + 4 * 3740 + 0 = u1 by omega] at this; rw [hs1]; exact this
  have e2 : (topW x).st u2 = 14#5 := by
    have := l2 0 (by omega); rw [show d2 + 21 + 4 * 3740 + 0 = u2 by omega] at this; exact this
  -- `mCur` at the entries
  have hl1 := cl_lfeed (liveSponge F) ext g r
  have hl2 := top_lfeed x
  have mc1 : mcL (liveSponge F) ext g r u1 = pkOfS (ForsSplit.R (xfL (liveSponge F) ext g r) d1) := by
    have h := mc_hold hl1 (d1 + 1) (u1 - (d1 + 1)) (fun m hm => by
      rcases pre1 (m + 1) (by omega) (by omega) with c | c <;> rw [show d1 + 1 + m = d1 + (m + 1) by omega, c] <;>
        exact ⟨by decide, by decide, by decide, by decide⟩)
    rw [show d1 + 1 + (u1 - (d1 + 1)) = u1 by omega] at h
    rw [h, mc_exit hl1 d1 hx1]
  have mc2 : mcT x u2 = pkOfS (ForsSplit.R (fInAt (fI0 x)) d2) := by
    have h := mc_hold hl2 (d2 + 1) (u2 - (d2 + 1)) (fun m hm => by
      rcases pre2 (m + 1) (by omega) (by omega) with c | c <;> rw [show d2 + 1 + m = d2 + (m + 1) by omega, c] <;>
        exact ⟨by decide, by decide, by decide, by decide⟩)
    rw [show d2 + 1 + (u2 - (d2 + 1)) = u2 by omega] at h
    rw [h, mc_exit hl2 d2 hx2]
  -- the two public keys (FORS's result at the exits, from `EPre` before them)
  have hepG : EPre (WD (liveSponge F) (FeedClosed.extF (liveSponge F) (extG (liveSponge F) (E0L (liveSponge F) ext g r) g) g))
      (dE (E0L (liveSponge F) ext g r) g) (topW x) (topE x) d1 d2 := by
    show EPre (WL (liveSponge F) ext g r) (dE (CopyClosed.extC (liveSponge F) (extX (liveSponge F)
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) g) g) (topW x) (topE x) d1 d2
    rw [CopyClosed.dE_extC, dE_extX, dE_extO, dE_extL]; exact hep
  obtain ⟨-, -, -, hout, -⟩ := Sparkle.IP.PQC.Proof.ForsExit.top_fors_exit_cgx x busy F hS hO
    (E0L (liveSponge F) ext g r) g d1 d2 hepG hx1 hx2 hn
  have hpk : pkOfS (ForsSplit.R (xfL (liveSponge F) ext g r) d1) = pkOfS (fState (fI0 x) d2) := by
    rw [(Sparkle.IP.PQC.Proof.ForsResult.f_outs (fI0 x) d2).1] at hout
    have o4 := congrArg (fun p => p.2.2.2.1) hout
    have o5 := congrArg (fun p => p.2.2.2.2.1) hout
    have o6 := congrArg (fun p => p.2.2.2.2.2.1) hout
    simp only [Sparkle.IP.PQC.Proof.ForsResult.fOutsS] at o4 o5 o6
    unfold pkOfS
    rw [o4, o5, o6]
  have mc2' : mcT x u2 = pkOfS (fState (fI0 x) d2) := by
    rw [mc2, Sparkle.IP.PQC.Proof.TopForsChain.f_R]
  -- the layer counter is 0
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have ly1 : lyB (WL (liveSponge F) ext g r) u1 = 0#2 := by
    have z := Sparkle.IP.PQC.Proof.OutSig.lyc_zero hW1 d1 (by rw [hx1'.1]; rfl)
    have h := Sparkle.IP.PQC.Proof.CopyLNext.lyc_hold hW1 d1 (u1 - d1) (fun m hm => by
      by_cases m0 : m = 0
      · subst m0; rw [Nat.add_zero, hx1'.1]; exact ⟨by decide, by decide⟩
      · rcases pre1 m (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
    unfold lyB; rw [show d1 + (u1 - d1) = u1 by omega] at h; rw [h, z]
  have ly2 : lyB (topW x) u2 = 0#2 := by
    have z := Sparkle.IP.PQC.Proof.OutSig.lyc_zero hW2 d2 (by rw [hx2'.1]; rfl)
    have h := Sparkle.IP.PQC.Proof.CopyLNext.lyc_hold hW2 d2 (u2 - d2) (fun m hm => by
      by_cases m0 : m = 0
      · subst m0; rw [Nat.add_zero, hx2'.1]; exact ⟨by decide, by decide⟩
      · rcases pre2 m (by omega) (by omega) with c | c <;> rw [c] <;> exact ⟨by decide, by decide⟩)
    unfold lyB; rw [show d2 + (u2 - d2) = u2 by omega] at h; rw [h, z]
  -- the entry steps `t = u - 1`
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 + 1 = u1 := ⟨u1 - 1, by omega⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 + 1 = u2 := ⟨u2 - 1, by omega⟩
  -- the entry data agree
  have hent : lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
        (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t1 + 1)) =
      lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t2 + 1)) := by
    rw [ht1, ht2]
    apply lblkD_congr
    refine ⟨hkw, hsw, by show mcL _ _ _ _ _ = mcT _ _; rw [mc1, hpk, mc2'], by show lyB _ _ = lyB _ _; rw [ly1, ly2],
      ?_, ?_, ?_, hcp⟩
    · show treeOf (lyB _ _) _ = treeOf (lyB _ _) _; rw [ly1, ly2]; exact htr
    · show leafOf (lyB _ _) _ _ _ = leafOf (lyB _ _) _ _ _; rw [ly1, ly2]; exact hlf
    · show hOf (lyB _ _) _ _ = hOf (lyB _ _) _ _; rw [ly1, ly2]; exact hhi
  -- the stage
  obtain ⟨hst, hpre⟩ := lcmds_stage_cl x busy F hS hO ext g r (d1 + 1) (d2 + 1) t1 t2 b1 b2 (by omega) (by omega)
    hbase
    (fun u a b => by
      rcases pre1 (u - d1) (by omega) (by omega) with c | c <;> rw [show d1 + (u - d1) = u by omega] at c <;>
        rw [c] <;> exact ⟨by decide, by decide⟩)
    (fun u a b => by
      rcases pre2 (u - d2) (by omega) (by omega) with c | c <;> rw [show d2 + (u - d2) = u by omega] at c <;>
        rw [c] <;> exact ⟨by decide, by decide⟩)
    (by rw [ht1]; exact e1) (by rw [ht2]; exact e2) hent (fun u a b => hq1 u (by omega) b)
  rw [ht1, ht2] at hst
  exact ⟨by rw [mc1, hpk], mc2', ly1, ly2, hst, hpre⟩

end Sparkle.IP.PQC.Proof.LayFirst

#print axioms Sparkle.IP.PQC.Proof.LayFirst.lblkD_congr
#print axioms Sparkle.IP.PQC.Proof.LayFirst.mc_hold
#print axioms Sparkle.IP.PQC.Proof.LayFirst.mc_exit
#print axioms Sparkle.IP.PQC.Proof.LayFirst.first_stage_cl
