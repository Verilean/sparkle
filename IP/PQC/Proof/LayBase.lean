/-
  IP.PQC.Proof.LayBase — THE LAYER COMMAND LISTS FROM ONE `F_W` EXIT TO THE NEXT, block by block, top vs the closed
  model (notes/pqc/shared-sponge.md, section 15.33, item 7: `hbase` for later signs, as far as done).

  1. `lents W a n`: the `LD_L` entry steps in `[a, a + n)` (`st t <> 14`, `st (t + 1) = 14`). `lcmds_seg` (any
     sequencer with `SeqOK`, `LFeed`, `SFeed`, the layer busy only in `L_W`): between two cycles outside `LD_L` /
     `L_S` the layer's command list grows by EXACTLY the blocks of the `LD_L` phases entered in between, in order
     (`LB lx (lents W a n)`; LayFeed's `lcmds_blk` per phase, `lcmds_quiet` elsewhere). Nothing is assumed about how
     many phases there are: a sign that fails or is aborted after its first or second layer contributes only the
     blocks it really issued.
  2. `lcmds_next` (two configurations): equal lists at `a1` / `a2` and pairwise equal blocks of the phases entered in
     between (same number of entries) give equal lists at the ends.
  3. `first_blk_cl`: at the `k`-th `F_W` exits (from `EPre` up to the exits, the exit rank, `nTIn = 17`) the blocks
     of the first `LD_L` phases after the exits are EQUAL (LayEnt / LayFirstE's entry data, `mCur` = FORS's public key,
     `lyR = 0`; no `hbase` needed).
  4. `hbase_next_cl`: equal lists at `d + 1` after the `k`-th exits (`hbase`), the first phases' blocks equal by item
     3, and pairwise equal entry data of the LATER `LD_L` phases entered from `u` up to the bound (`hlater`; same
     number of entries) give equal lists at the bounds (for example `d' + 1` after the next exits). So `hbase` for the
     `k + 1`-th sign follows from `hbase` for the `k`-th (LayFirstE's `lcmds_first` for the first sign) and the entry
     data of the later layer stages of sign `k`, which are NOT derived here (`mCur` = the previous layer's root needs
     the layer runs' results, `LSim`, at matched completions; listed as open).
-/
import IP.PQC.Proof.LayFirstE

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayBase

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE topE)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD topD)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF)
open Sparkle.IP.PQC.Proof.TopForsFeed (topG)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fState)
open Sparkle.IP.PQC.Proof.LayerLink (lInAt LInV)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre)
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 itn)
open Sparkle.IP.PQC.Proof.ForsFeed (GS)
open Sparkle.IP.PQC.Proof.SeedWin (SFeed ll_run)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)
open Sparkle.IP.PQC.Proof.Stutter (acc_append)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.LayStage
open Sparkle.IP.PQC.Proof.DedLive (liveSponge liveSponge_ok ded_hyps_live)
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)
open Sparkle.IP.PQC.Proof.LayFirst (LEntEq lblkD_congr mc_hold mc_exit)
open Sparkle.IP.PQC.Proof.LayFirstE (first_ent_cl)

/-! ## 1. The blocks between two cycles outside `LD_L` / `L_S` -/

/-- An `LD_L` entry step. -/
def isLE (W : SeqW) (t : Nat) : Bool := !(W.st t == 14#5) && (W.st (t + 1) == 14#5)
/-- The `LD_L` entry steps in `[a, a + n)`. -/
def lents (W : SeqW) (a n : Nat) : List Nat := acc (isLE W) id a n
/-- The blocks of a list of entry steps. -/
def LB (lx : Nat → LInV) (L : List Nat) : List LInV := (L.map (lblk lx)).flatten

theorem LB_append (lx : Nat → LInV) (A B : List Nat) : LB lx (A ++ B) = LB lx A ++ LB lx B := by
  simp [LB]

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DigestModel.DInV} {xf : Nat → ForsModel.FInV} {E : Nat → EIn} {M : Sparkle.IP.PQC.Proof.MemWin.MS}
  {wp : Nat → Bool}

theorem isLE_true {t : Nat} (h : isLE W t = true) : W.st t ≠ 14#5 ∧ W.st (t + 1) = 14#5 := by
  simp only [isLE, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  exact h

theorem lents_mem {a n t : Nat} (h : t ∈ lents W a n) : W.st t ≠ 14#5 ∧ W.st (t + 1) = 14#5 := by
  obtain ⟨k, -, hp, hv⟩ := Sparkle.IP.PQC.Proof.ArbClientOK.acc_mem (isLE W) id a t n h
  rw [← hv]; exact isLE_true hp

/-- THE COMMAND LIST BETWEEN TWO CYCLES OUTSIDE `LD_L` / `L_S` (see the header, item 1). -/
theorem lcmds_seg (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx) (hs : SFeed W E F G M wp)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) :
    ∀ N n a, n ≤ N → W.st a ≠ 14#5 → W.st a ≠ 15#5 → W.st (a + n) ≠ 14#5 → W.st (a + n) ≠ 15#5 →
      lcmds lx (a + n) = lcmds lx a ++ LB lx (lents W a n) := by
  intro N
  induction N with
  | zero =>
    intro n a hn _ _ _ _
    rw [show n = 0 by omega, Nat.add_zero]
    show lcmds lx a = lcmds lx a ++ []
    rw [List.append_nil]
  | succ N ih =>
    intro n a hn ha14 ha15 hn14 hn15
    by_cases hex : ∃ m, m < n ∧ (W.st (a + m) = 14#5 ∨ W.st (a + m) = 15#5)
    · -- the first `LD_L` / `L_S` cycle
      have hmin : ∀ P : Nat → Prop, ∀ j, P j → ∃ m, P m ∧ ∀ i, i < m → ¬ P i := by
        intro P j
        induction j using Nat.strongRecOn with
        | _ j ihj =>
          intro hj
          by_cases h : ∃ i, i < j ∧ P i
          · obtain ⟨i, hi, pi⟩ := h; exact ihj i hi pi
          · exact ⟨j, hj, fun i hi pi => h ⟨i, hi, pi⟩⟩
      obtain ⟨j, hj⟩ := hex
      obtain ⟨m, ⟨hmn, hm⟩, hlt⟩ := hmin (fun m => m < n ∧ (W.st (a + m) = 14#5 ∨ W.st (a + m) = 15#5)) j hj
      have nP : ∀ i, i < m → W.st (a + i) ≠ 14#5 ∧ W.st (a + i) ≠ 15#5 := by
        intro i hi
        have := hlt i hi
        exact ⟨fun e => this ⟨by omega, Or.inl e⟩, fun e => this ⟨by omega, Or.inr e⟩⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
        cases m with
        | zero =>
          exfalso
          rcases hm with e | e
          · rw [Nat.add_zero] at e; exact ha14 e
          · rw [Nat.add_zero] at e; exact ha15 e
        | succ k => exact ⟨k, rfl⟩
      obtain ⟨n14, n15⟩ := nP k (by omega)
      have h14 : W.st (a + k + 1) = 14#5 := by
        rcases hm with e | e
        · rwa [← Nat.add_assoc] at e
        · exact absurd (w_into15 hW (a + k) n15 (by rwa [← Nat.add_assoc] at e)) n14
      obtain ⟨hblk, h72, h73⟩ := lcmds_blk hW hl hs hb (a + k) n14 h14
      obtain ⟨H, -⟩ := ll_run hW hs (a + k) n14 h14
      -- the phase ends before `a + n`
      have hend : a + k + 74 ≤ a + n := by
        apply Classical.byContradiction; intro c
        by_cases c2 : n ≤ k + 72
        · have := (H (n - k - 1) (by omega)).st
          rw [show a + k + 1 + (n - k - 1) = a + n by omega] at this; exact hn14 this
        · rw [show a + k + 1 + 72 = a + n by omega] at h72; exact hn15 h72
      -- before the phase
      have hq := lcmds_quiet hW hl hb a (k + 1) (fun i hi => nP i hi)
      -- after the phase
      have h16 : W.st (a + k + 74) = 16#5 := by rw [show a + k + 74 = a + k + 1 + 73 by omega]; exact h73
      have ih' := ih (n - (k + 74)) (a + k + 74) (by omega) (by rw [h16]; decide) (by rw [h16]; decide)
        (by rw [show a + k + 74 + (n - (k + 74)) = a + n by omega]; exact hn14)
        (by rw [show a + k + 74 + (n - (k + 74)) = a + n by omega]; exact hn15)
      rw [show a + k + 74 + (n - (k + 74)) = a + n by omega] at ih'
      -- the entries
      have e1 : lents W a (k + 1) = [a + k] := by
        unfold lents
        have hnil : acc (isLE W) id a k = [] := acc_nil (isLE W) id a k (fun i hi => by
          cases c : isLE W (a + i)
          · rfl
          · exfalso
            have c2 := (isLE_true c).2
            have c3 := (nP (i + 1) (by omega)).1
            rw [show a + (i + 1) = a + i + 1 by omega] at c3
            exact c3 c2)
        have e14 : (W.st (a + k) == 14#5) = false := by simp only [beq_eq_false_iff_ne]; exact n14
        have hle : isLE W (a + k) = true := by
          unfold isLE; rw [e14, h14]; rfl
        rw [acc_succ, hnil, hle]; rfl
      have e2 : lents W (a + (k + 1)) 73 = [] := by
        unfold lents
        refine acc_nil (isLE W) id _ 73 (fun i hi => ?_)
        cases c : isLE W (a + (k + 1) + i)
        · rfl
        · obtain ⟨c1, c2⟩ := isLE_true c
          by_cases ci : i ≤ 71
          · have := (H i ci).st; rw [show a + k + 1 + i = a + (k + 1) + i by omega] at this; exact absurd this c1
          · rw [show a + (k + 1) + i + 1 = a + k + 74 by omega, h16] at c2; exact absurd c2 (by decide)
      have el : lents W a n = [a + k] ++ lents W (a + k + 74) (n - (k + 74)) := by
        unfold lents
        rw [show n = (k + 1) + 73 + (n - (k + 74)) by omega, acc_append, acc_append]
        have q1 : acc (isLE W) id a (k + 1) = [a + k] := e1
        have q2 : acc (isLE W) id (a + (k + 1)) 73 = [] := e2
        rw [q1, q2, show a + (k + 1 + 73) = a + k + 74 by omega, show k + 1 + 73 + (n - (k + 74)) - (k + 74) =
          n - (k + 74) by omega, List.append_nil]
      have hq' : lcmds lx (a + k + 1) = lcmds lx a := hq
      rw [ih', el, LB_append, show a + k + 74 = a + k + 1 + 73 by omega, hblk, hq']
      simp [LB, List.append_assoc]
    · -- no `LD_L` / `L_S` cycle in between
      have hq := lcmds_quiet hW hl hb a n (fun i hi => ⟨fun e => hex ⟨i, hi, Or.inl e⟩, fun e => hex ⟨i, hi, Or.inr e⟩⟩)
      rw [hq]
      have : lents W a n = [] := by
        unfold lents
        refine acc_nil (isLE W) id a n (fun i hi => ?_)
        cases c : isLE W (a + i)
        · rfl
        · have h14 := (isLE_true c).2
          by_cases ci : i + 1 < n
          · exact absurd ⟨i + 1, ci, Or.inl (by rw [← Nat.add_assoc]; exact h14)⟩ hex
          · rw [show a + i + 1 = a + n by omega] at h14; exact absurd h14 hn14
      rw [this]; simp [LB]

end G

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {F1 F2 : FdS} {G1 G2 : GS}
  {mc1 mc2 : Nat → BitVec 160} {xD1 xD2 : Nat → DigestModel.DInV} {xf1 xf2 : Nat → ForsModel.FInV}
  {E1 E2 : Nat → EIn} {M1 M2 : Sparkle.IP.PQC.Proof.MemWin.MS} {wp1 wp2 : Nat → Bool}

/-- Equal lists of blocks from pairwise equal blocks. -/
theorem LB_eq {L1 L2 : List Nat} (hlen : L1.length = L2.length)
    (h : ∀ (i : Nat) (t1 t2 : Nat), L1[i]? = some t1 → L2[i]? = some t2 → lblk lx1 t1 = lblk lx2 t2) : LB lx1 L1 = LB lx2 L2 := by
  unfold LB
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases c1 : L1[i]? with
  | none =>
    have : L2[i]? = none := by
      rw [List.getElem?_eq_none_iff] at c1 ⊢; omega
    rw [this]; rfl
  | some t1 =>
    cases c2 : L2[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at c2
      have : i < L1.length := by
        rcases Nat.lt_or_ge i L1.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at c1; exact absurd c1 (by simp)
      omega
    | some t2 => simp only [Option.map_some, h i t1 t2 c1 c2]

/-- TWO CONFIGURATIONS (see the header, item 2). -/
theorem lcmds_next (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2)
    (l1 : LFeed W1 D1 F1 G1 mc1 xD1 xf1 lx1) (l2 : LFeed W2 D2 F2 G2 mc2 xD2 xf2 lx2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2)
    (b1 : ∀ t, lr_stR (LR lx1 t) ≠ 0#5 → W1.st t = 16#5) (b2 : ∀ t, lr_stR (LR lx2 t) ≠ 0#5 → W2.st t = 16#5)
    (a1 a2 n1 n2 : Nat) (ha1 : W1.st a1 ≠ 14#5 ∧ W1.st a1 ≠ 15#5) (ha2 : W2.st a2 ≠ 14#5 ∧ W2.st a2 ≠ 15#5)
    (hn1 : W1.st (a1 + n1) ≠ 14#5 ∧ W1.st (a1 + n1) ≠ 15#5) (hn2 : W2.st (a2 + n2) ≠ 14#5 ∧ W2.st (a2 + n2) ≠ 15#5)
    (heq : lcmds lx1 a1 = lcmds lx2 a2) (hlen : (lents W1 a1 n1).length = (lents W2 a2 n2).length)
    (hblk : ∀ (i : Nat) (t1 t2 : Nat), (lents W1 a1 n1)[i]? = some t1 → (lents W2 a2 n2)[i]? = some t2 → lblk lx1 t1 = lblk lx2 t2) :
    lcmds lx1 (a1 + n1) = lcmds lx2 (a2 + n2) := by
  rw [lcmds_seg h1 l1 s1 b1 n1 n1 a1 (Nat.le_refl _) ha1.1 ha1.2 hn1.1 hn1.2,
    lcmds_seg h2 l2 s2 b2 n2 n2 a2 (Nat.le_refl _) ha2.1 ha2.2 hn2.1 hn2.2, heq, LB_eq hlen hblk]

end Two

/-! ## 2. Top vs closed model -/

variable {dom : DomainConfig}

/-- The closed model's layer is busy only in `L_W`. -/
theorem cl_busy (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) :
    ∀ t, lr_stR (LR (lxL (liveSponge F) ext g r) t) ≠ 0#5 → (WL (liveSponge F) ext g r).st t = 16#5 := by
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
  exact fun t c => (g_inv hW hqk hl1 t).2 c

/-- The top's layer is busy only in `L_W`. -/
theorem top_busy (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ t, lr_stR (LR (lInAt (lI0 x)) t) ≠ 0#5 → (topW x).st t = 16#5 := fun t c =>
  (g_inv (top_seqOK x) (Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO) (top_linv2 x) t).2 c

/-- THE BLOCKS OF THE FIRST `LD_L` PHASES AFTER MATCHED `F_W` EXITS ARE EQUAL (see the header, item 3). -/
theorem first_blk_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2) :
    lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
        (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) u1) =
      lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) u2) := by
  obtain ⟨-, hkw, hsw, htr, hlf, hhi, hcp⟩ :=
    first_ent_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 hu1 hu2 hep hx1 hx2 hn
  -- the timing (as in `first_stage_cl`)
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extO, dE_extL]; exact hep
  obtain ⟨p1, -, p2, -, f1, f2, -, -, -, -, -, -⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
  have hs1 : ∀ t, (WL (liveSponge F) ext g r).st t =
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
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
  -- `mCur` at the entries (as in `first_stage_cl`)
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
  apply lblkD_congr
  refine ⟨hkw, hsw, by show mcL _ _ _ _ _ = mcT _ _; rw [mc1, hpk, mc2'], by show lyB _ _ = lyB _ _; rw [ly1, ly2],
    ?_, ?_, ?_, hcp⟩
  · show treeOf (lyB _ _) _ = treeOf (lyB _ _) _; rw [ly1, ly2]; exact htr
  · show leafOf (lyB _ _) _ _ _ = leafOf (lyB _ _) _ _ _; rw [ly1, ly2]; exact hlf
  · show hOf (lyB _ _) _ _ = hOf (lyB _ _) _ _; rw [ly1, ly2]; exact hhi

/-- `hbase` FROM ONE `F_W` EXIT TO A LATER BOUND (see the header, item 4). -/
theorem hbase_next_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 m1 m2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hb1 : (WL (liveSponge F) ext g r).st (u1 + m1) ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st (u1 + m1) ≠ 15#5)
    (hb2 : (topW x).st (u2 + m2) ≠ 14#5 ∧ (topW x).st (u2 + m2) ≠ 15#5)
    (hlen : (lents (WL (liveSponge F) ext g r) u1 m1).length = (lents (topW x) u2 m2).length)
    (hlater : ∀ (i : Nat) (t1 t2 : Nat), (lents (WL (liveSponge F) ext g r) u1 m1)[i]? = some t1 →
      (lents (topW x) u2 m2)[i]? = some t2 →
      lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
          (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t1 + 1)) =
        lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t2 + 1))) :
    lcmds (lxL (liveSponge F) ext g r) (u1 + m1) = lcmds (lInAt (lI0 x)) (u2 + m2) := by
  -- the timing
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
  -- the entries from `d + 1`: the first `LD_L` entry, then the later ones
  have hfirst : ∀ {W : SeqW} (d u : Nat), d + 2 ≤ u → (∀ w, d < w → w < u → W.st w = 12#5 ∨ W.st w = 13#5) →
      W.st u = 14#5 → lents W (d + 1) (u - (d + 1)) = [u - 1] := by
    intro W d u hdu hpre hu
    unfold lents
    rw [show u - (d + 1) = (u - (d + 2)) + 1 by omega, acc_succ,
      acc_nil (isLE W) id (d + 1) (u - (d + 2)) (fun i hi => by
        cases c : isLE W (d + 1 + i)
        · rfl
        · have := (isLE_true c).2
          rcases hpre (d + 1 + i + 1) (by omega) (by omega) with e | e <;> rw [e] at this <;>
            exact absurd this (by decide))]
    have hu' : d + 1 + (u - (d + 2)) = u - 1 := by omega
    have : isLE W (u - 1) = true := by
      have a := hpre (u - 1) (by omega) (by omega)
      have b : W.st (u - 1 + 1) = 14#5 := by rw [show u - 1 + 1 = u by omega]; exact hu
      simp only [isLE, b, beq_self_eq_true, Bool.and_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      rcases a with e | e <;> rw [e] <;> decide
    rw [hu', this]; rfl
  have L1 : lents (WL (liveSponge F) ext g r) (d1 + 1) (u1 - (d1 + 1) + m1) =
      [u1 - 1] ++ lents (WL (liveSponge F) ext g r) u1 m1 := by
    unfold lents
    rw [acc_append]
    have := hfirst d1 u1 (by omega) pre1 e1
    unfold lents at this
    rw [this, show d1 + 1 + (u1 - (d1 + 1)) = u1 by omega]
  have L2 : lents (topW x) (d2 + 1) (u2 - (d2 + 1) + m2) = [u2 - 1] ++ lents (topW x) u2 m2 := by
    unfold lents
    rw [acc_append]
    have := hfirst d2 u2 (by omega) pre2 e2
    unfold lents at this
    rw [this, show d2 + 1 + (u2 - (d2 + 1)) = u2 by omega]
  -- the blocks
  have hblk0 : lblk (lxL (liveSponge F) ext g r) (u1 - 1) = lblk (lInAt (lI0 x)) (u2 - 1) := by
    have n1 : (WL (liveSponge F) ext g r).st (u1 - 1) ≠ 14#5 := by
      rcases pre1 (u1 - 1) (by omega) (by omega) with e | e <;> rw [e] <;> decide
    have n2 : (topW x).st (u2 - 1) ≠ 14#5 := by
      rcases pre2 (u2 - 1) (by omega) (by omega) with e | e <;> rw [e] <;> decide
    have c1 : (WL (liveSponge F) ext g r).st (u1 - 1 + 1) = 14#5 := by rw [show u1 - 1 + 1 = u1 by omega]; exact e1
    have c2 : (topW x).st (u2 - 1 + 1) = 14#5 := by rw [show u2 - 1 + 1 = u2 by omega]; exact e2
    rw [lblk_cl dom F ext g r (u1 - 1) n1 c1, lblk_top x busy F hS hO (u2 - 1) n2 c2,
      show u1 - 1 + 1 = u1 by omega, show u2 - 1 + 1 = u2 by omega]
    exact first_blk_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 hu1 hu2 hep hx1 hx2 hn
  have hlen' : (lents (WL (liveSponge F) ext g r) (d1 + 1) (u1 - (d1 + 1) + m1)).length =
      (lents (topW x) (d2 + 1) (u2 - (d2 + 1) + m2)).length := by
    rw [L1, L2]; simp [hlen]
  have hB : ∀ (i : Nat) (t1 t2 : Nat), (lents (WL (liveSponge F) ext g r) (d1 + 1) (u1 - (d1 + 1) + m1))[i]? = some t1 →
      (lents (topW x) (d2 + 1) (u2 - (d2 + 1) + m2))[i]? = some t2 →
      lblk (lxL (liveSponge F) ext g r) t1 = lblk (lInAt (lI0 x)) t2 := by
    intro i t1 t2 c1 c2
    rw [L1] at c1
    rw [L2] at c2
    cases i with
    | zero =>
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at c1 c2
      rw [← c1, ← c2]; exact hblk0
    | succ i =>
      simp only [List.singleton_append, List.getElem?_cons_succ] at c1 c2
      obtain ⟨n1, a1⟩ := lents_mem (List.mem_of_getElem? c1)
      obtain ⟨n2, a2⟩ := lents_mem (List.mem_of_getElem? c2)
      rw [lblk_cl dom F ext g r t1 n1 a1, lblk_top x busy F hS hO t2 n2 a2]
      exact hlater i t1 t2 c1 c2
  have H := lcmds_next (ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)) (top_seqOK x)
    (cl_lfeed (liveSponge F) ext g r) (top_lfeed x)
    (Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g)
    (Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x) (cl_busy dom F ext g r) (top_busy x busy F hS hO)
    (d1 + 1) (d2 + 1) (u1 - (d1 + 1) + m1) (u2 - (d2 + 1) + m2)
    (by rcases pre1 (d1 + 1) (by omega) (by omega) with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩)
    (by rcases pre2 (d2 + 1) (by omega) (by omega) with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩)
    (by rw [show d1 + 1 + (u1 - (d1 + 1) + m1) = u1 + m1 by omega]; exact hb1)
    (by rw [show d2 + 1 + (u2 - (d2 + 1) + m2) = u2 + m2 by omega]; exact hb2)
    hbase hlen' hB
  rwa [show d1 + 1 + (u1 - (d1 + 1) + m1) = u1 + m1 by omega,
    show d2 + 1 + (u2 - (d2 + 1) + m2) = u2 + m2 by omega] at H

/-- THE FIRST `LD_L` STAGE OF THE NEXT SIGN: `hbase` at the `k`-th exits and the entry data of the later layer stages
    of sign `k` (between `u` and the `k + 1`-th exits `e1` / `e2`) give the first stage of sign `k + 1` (LayFirstE's
    `first_stage_cle` with `hbase` from `hbase_next_cl`). -/
theorem next_stage_cl (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 u1 u2 e1 e2 v1 v2 b1 b2 : Nat)
    (hu1 : u1 = d1 + 21 + 4 * 3740) (hu2 : u2 = d2 + 21 + 4 * 3740)
    (hv1 : v1 = e1 + 21 + 4 * 3740) (hv2 : v2 = e2 + 21 + 4 * 3740)
    (hde1 : u1 ≤ e1) (hde2 : u2 ≤ e2)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) e1 e2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hy1 : isExit (WL (liveSponge F) ext g r) e1 = true) (hy2 : isExit (topW x) e2 = true)
    (hm : nexit (WL (liveSponge F) ext g r) e1 = nexit (topW x) e2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hlen : (lents (WL (liveSponge F) ext g r) u1 (e1 + 1 - u1)).length = (lents (topW x) u2 (e2 + 1 - u2)).length)
    (hlater : ∀ (i : Nat) (t1 t2 : Nat), (lents (WL (liveSponge F) ext g r) u1 (e1 + 1 - u1))[i]? = some t1 →
      (lents (topW x) u2 (e2 + 1 - u2))[i]? = some t2 →
      lblkD (entOf (WL (liveSponge F) ext g r) (DL (liveSponge F) ext g r) (FL (liveSponge F) ext g r)
          (GL (liveSponge F) ext g r) (mcL (liveSponge F) ext g r) (xDL (liveSponge F) ext g r) (t1 + 1)) =
        lblkD (entOf (topW x) (topD x) (topF x) (topG x) (mcT x) (inAt (iD x)) (t2 + 1)))
    (hq1 : ∀ u, v1 + 73 ≤ u → u < b1 →
      (WL (liveSponge F) ext g r).st u ≠ 14#5 ∧ (WL (liveSponge F) ext g r).st u ≠ 15#5) :
    mcL (liveSponge F) ext g r v1 = pkOfS (fState (fI0 x) e2) ∧ mcT x v2 = pkOfS (fState (fI0 x) e2) ∧
    lyB (WL (liveSponge F) ext g r) v1 = 0#2 ∧ lyB (topW x) v2 = 0#2 ∧
    lcmds (lxL (liveSponge F) ext g r) (v1 + 73) = lcmds (lInAt (lI0 x)) (v2 + 73) ∧
    LCmdPre (lxL (liveSponge F) ext g r) (lInAt (lI0 x)) b1 b2 := by
  have hepd : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2 :=
    fun T1 T2 a b => hep T1 T2 (by omega) (by omega)
  have s12 : ∀ {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}, SeqOK W kx lx → ∀ e, isExit W e = true →
      W.st (e + 1) ≠ 14#5 ∧ W.st (e + 1) ≠ 15#5 := by
    intro W kx lx hW e he
    simp only [isExit, Bool.and_eq_true, beq_iff_eq] at he
    rw [Sparkle.IP.PQC.Proof.ForsFeed.w_st11 hW e he.1, he.2]
    exact ⟨by decide, by decide⟩
  have hb := hbase_next_cl x busy F hS hO hn17 ext g r d1 d2 u1 u2 (e1 + 1 - u1) (e2 + 1 - u2) hu1 hu2 hepd hx1 hx2
    hn hbase (by rw [show u1 + (e1 + 1 - u1) = e1 + 1 by omega]; exact s12 (ded_seqOK _ _) e1 hy1)
    (by rw [show u2 + (e2 + 1 - u2) = e2 + 1 by omega]; exact s12 (top_seqOK x) e2 hy2) hlen hlater
  rw [show u1 + (e1 + 1 - u1) = e1 + 1 by omega, show u2 + (e2 + 1 - u2) = e2 + 1 by omega] at hb
  exact Sparkle.IP.PQC.Proof.LayFirstE.first_stage_cle x busy F hS hO hn17 ext g r e1 e2 v1 v2 b1 b2 hv1 hv2 hep
    hy1 hy2 hm hb hq1

end Sparkle.IP.PQC.Proof.LayBase

#print axioms Sparkle.IP.PQC.Proof.LayBase.lents_mem
#print axioms Sparkle.IP.PQC.Proof.LayBase.lcmds_seg
#print axioms Sparkle.IP.PQC.Proof.LayBase.LB_eq
#print axioms Sparkle.IP.PQC.Proof.LayBase.lcmds_next
#print axioms Sparkle.IP.PQC.Proof.LayBase.cl_busy
#print axioms Sparkle.IP.PQC.Proof.LayBase.top_busy
#print axioms Sparkle.IP.PQC.Proof.LayBase.first_blk_cl
#print axioms Sparkle.IP.PQC.Proof.LayBase.hbase_next_cl
#print axioms Sparkle.IP.PQC.Proof.LayBase.next_stage_cl
