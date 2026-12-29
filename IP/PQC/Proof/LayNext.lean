/-
  IP.PQC.Proof.LayNext — FROM ONE `LD_L` ENTRY TO THE NEXT, for ANY sequencer with the signer's wiring
  (notes/pqc/shared-sponge.md, section 15.34, items 1-3).

  1. `bk_hist`, `bk_eq`: the latched keygen parameter `bk` is a fold over the accepted command history (the `b` of the
     last accepted keygen command), so equal offer histories and equal reset values give equal `bk` (KeyHist's
     `hist_eoff`). (`bk` is read by the layer at `lyR = 2`: `hIn = 0 ++ bk`, `leafIn` masked by `mB bk`.)
  2. ONE CONFIGURATION, BETWEEN TWO `LD_L` ENTRIES (`ent_hold`): from an `LD_L` entry `t0 + 1` through its 72-cycle
     phase, `L_S`, then only `L_W` / `CP_L` up to `v`: `pP` is back (20 increments in segment 0, `pP < 20`,
     `itn20_20`), the key buffer `bM` is unchanged (not written in `LD_L`, `KStep.bm` elsewhere), the offer history,
     `h`, `bk`, `cap` are unchanged (no `IDLE`), and the digest state is held (no digest command, `dig_hold`). So the
     key window, the seed window (a function of the offer history at an entry, `seed_entryL`), tree / leaf (of the
     held digest state, for every `lyR`) and the height / cap inputs at the next entry are those of the first one.
     `mc_cpl`: `mCur` at the cycle after a `CP_L` stretch is the layer's root at the `L_W` exit (`rootOfS`).
  3. `PEq` (the layer-independent part of the entry data, two configurations): equal key windows, offer histories,
     tree / leaf for every layer index, `h`, `bk`, `cap`. `peq_hold`: carried from one entry pair to the next by
     `ent_hold`. `blk_of_peq`: `PEq`, equal `mCur` and equal `lyR` at two `LD_L` entries give equal blocks.
     `dig_first`: at the first entries after matched `F_W` exits the digest states agree for every layer index (the
     found exits of the same rank, LayEnt's argument, now not specialized to `lyR = 0`).
  4. AFTER A PHASE (`w_st16`, `no_lay_after`, `wait_back`, `lcmds_len_lt`, `quiet_of_eq`): from `L_W` the sequencer
     goes to `CP_L` on the layer's `done`, to the abort state 19 on its `fail`, else stays; from a state outside
     `CP_R` .. `CP_L` no state of `CP_R` .. `CP_L` occurs before the next `F_W` exit (so a failed or finished sign
     issues no further layer command until then); equal command lists at two cycles mean no `LD_L` / `L_S` in between.
-/
import IP.PQC.Proof.LayBase

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayNext

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR lr_doneR lr_failR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds)
open Sparkle.IP.PQC.Proof.ForsModel (FInV)
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt RunOK Sim dSt)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK DR bpre8_of dig_inv)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed itn inc20 sgn_off)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed ptr_lt itn20_20 eoff_const)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD SeqDOK Cmd hist hist_succ accepted cmdAt)
open Sparkle.IP.PQC.Proof.ForsFeed (FFeed GS dig_hold)
open Sparkle.IP.PQC.Proof.SeedWin (SFeed swin swOk ll_run)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.OutGen (in911 count_pos cnt89)
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayFirst (LEntEq lblkD_congr mc_hold)
open Sparkle.IP.PQC.Proof.LayEnt (KStep att_exit seed_entryL bout_fnd)
open Sparkle.IP.PQC.Proof.LayFirstE (in1217 into17)

/-! ## 1. `bk` as a fold over the accepted command history -/

/-- The `b` of the last accepted keygen command. -/
def bkH (b : BitVec 4) (L : List Cmd) : BitVec 4 := L.foldl (fun b c => if c.kg then c.b else b) b

theorem bk_hist {W : SeqW} {D : SeqD} {kx : Nat → KInV} (hd : SeqDOK W D kx) :
    ∀ T, D.bk T = bkH (D.bk 0) (hist W D T)
  | 0 => rfl
  | T + 1 => by
    rw [hd.bks, hist_succ, bk_hist hd T]
    unfold bkH
    cases c : W.cKg T
    · by_cases ha : accepted W T = true
      · simp [ha, List.foldl_append, cmdAt, c]
      · simp [ha]
    · have ha : accepted W T = true := by simp [accepted, c]
      simp [ha, List.foldl_append, cmdAt, c]

/-- EQUAL `bk` FROM EQUAL OFFER HISTORIES (and equal reset values). -/
theorem bk_eq {W1 W2 : SeqW} {D1 D2 : SeqD} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {E1 E2 : Nat → EIn}
    {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (d1 : SeqDOK W1 D1 kx1) (d2 : SeqDOK W2 D2 kx2) (h0 : D1.bk 0 = D2.bk 0)
    (T1 T2 : Nat) (heo : eoff W1 E1 T1 = eoff W2 E2 T2) : D1.bk T1 = D2.bk T2 := by
  rw [bk_hist d1, bk_hist d2, Sparkle.IP.PQC.Proof.KeyHist.hist_eoff h1 e1,
    Sparkle.IP.PQC.Proof.KeyHist.hist_eoff h2 e2, heo, h0]

/-! ## 2. One configuration between two `LD_L` entries -/

theorem fhold {α : Type} (f : Nat → α) (a : Nat) :
    ∀ n, (∀ m, m < n → f (a + m + 1) = f (a + m)) → f (a + n) = f a
  | 0, _ => rfl
  | n + 1, h => by rw [← Nat.add_assoc, h n (by omega), fhold f a n (fun m hm => h m (by omega))]

theorem stNext16 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 16#5 sw false false false false false kd se df dfl fd cp ld lf l2 false =
      (if ld then 17#5 else if lf then 19#5 else 16#5) := by
  cases ld <;> cases lf <;> rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DInV} {xf : Nat → FInV} {E : Nat → EIn} {M : MS} {wp : Nat → Bool}
  {F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- FROM AN `LD_L` ENTRY TO A LATER CYCLE THROUGH `L_S`, `L_W`, `CP_L` (see the header, item 2). -/
theorem ent_hold (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx) (hs : SFeed W E F G M wp)
    (hm : MFeed W E kx F M) (hk : KStep W F) (hd : DigOK W xD) (hdl : ∀ t, (xD t).loadEn = (W.st t == 5#5))
    (okd : RunOK xD F')
    (hhs : ∀ t, G.h (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).h else G.h t))
    (hbks : ∀ t, D.bk (t + 1) = (if W.cKg t then D.bI t else D.bk t))
    (hcps : ∀ t, F.cap (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).cap else F.cap t))
    (t0 v : Nat) (h : W.st t0 ≠ 14#5) (h14 : W.st (t0 + 1) = 14#5) (hv : t0 + 1 + 73 ≤ v)
    (hmid : ∀ w, t0 + 1 + 73 ≤ w → w < v → W.st w = 16#5 ∨ W.st w = 17#5) :
    F.pP v = F.pP (t0 + 1) ∧ F.bM v = F.bM (t0 + 1) ∧ eoff W E v = eoff W E (t0 + 1) ∧
    G.h v = G.h (t0 + 1) ∧ D.bk v = D.bk (t0 + 1) ∧ F.cap v = F.cap (t0 + 1) ∧
    Sim (DR xD v) (DR xD (t0 + 1)) := by
  obtain ⟨H, h15⟩ := ll_run hW hs t0 h h14
  have hst : ∀ w, t0 + 1 ≤ w → w < v →
      W.st w = 14#5 ∨ W.st w = 15#5 ∨ W.st w = 16#5 ∨ W.st w = 17#5 := by
    intro w a b
    by_cases c : w ≤ t0 + 1 + 71
    · left; have := (H (w - (t0 + 1)) (by omega)).st; rwa [show t0 + 1 + (w - (t0 + 1)) = w by omega] at this
    · by_cases c2 : w = t0 + 1 + 72
      · right; left; rw [c2]; exact h15
      · right; right; exact hmid w (by omega) b
  have k4 : ∀ s : BitVec 5, (s = 14#5 ∨ s = 15#5 ∨ s = 16#5 ∨ s = 17#5) →
      s ≠ 0#5 ∧ s ≠ 1#5 ∧ s ≠ 4#5 ∧ s ≠ 5#5 ∧ s ≠ 6#5 ∧ s ≠ 7#5 := by
    intro s hs
    rcases hs with e | e | e | e <;> subst e <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have n1 : ∀ w, t0 + 1 ≤ w → w < v → W.st w ≠ 1#5 := fun w a b => (k4 _ (hst w a b)).2.1
  -- `pP` / `bM` over the phase
  have hp : ∀ r, r ≤ 72 → F.pP (t0 + 1 + r) = itn inc20 (min r 20) (F.pP (t0 + 1)) ∧
      F.bM (t0 + 1 + r) = F.bM (t0 + 1) := by
    intro r; induction r with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨a, b⟩ := ih (by omega)
      have Hr := H r (by omega)
      obtain ⟨p1, b1⟩ := hl.run14 _ Hr.st
      rw [Hr.seg] at p1
      rw [← Nat.add_assoc]
      refine ⟨?_, by rw [b1, b]⟩
      rw [p1, segL_0 r (by omega), a]
      by_cases c20 : r < 20
      · simp [c20, show min (r + 1) 20 = min r 20 + 1 by omega, itn]
      · simp [c20, show min (r + 1) 20 = min r 20 by omega]
  obtain ⟨p72, b72⟩ := hp 72 (Nat.le_refl _)
  rw [show min 72 20 = 20 by rfl, itn20_20 _ (ptr_lt hW hm (t0 + 1)).1] at p72
  have hpb : ∀ m, m < v - (t0 + 1 + 72) → F.pP (t0 + 1 + 72 + m + 1) = F.pP (t0 + 1 + 72 + m) ∧
      F.bM (t0 + 1 + 72 + m + 1) = F.bM (t0 + 1 + 72 + m) := by
    intro m hm'
    have s : W.st (t0 + 1 + 72 + m) = 15#5 ∨ W.st (t0 + 1 + 72 + m) = 16#5 ∨ W.st (t0 + 1 + 72 + m) = 17#5 := by
      rcases Nat.eq_zero_or_pos m with e | e
      · subst e; left; rw [Nat.add_zero]; exact h15
      · right; exact hmid _ (by omega) (by omega)
    have q : W.st (t0 + 1 + 72 + m) ≠ 0#5 ∧ W.st (t0 + 1 + 72 + m) ≠ 4#5 ∧ W.st (t0 + 1 + 72 + m) ≠ 5#5 ∧
        W.st (t0 + 1 + 72 + m) ≠ 6#5 ∧ W.st (t0 + 1 + 72 + m) ≠ 14#5 := by
      rcases s with e | e | e <;> rw [e] <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    exact ⟨hk.pp _ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2, hk.bm _ q.1 q.2.1 q.2.2.1⟩
  have ev : t0 + 1 + 72 + (v - (t0 + 1 + 72)) = v := by omega
  have ev' : t0 + 1 + (v - (t0 + 1)) = v := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := fhold F.pP (t0 + 1 + 72) (v - (t0 + 1 + 72)) (fun m hm => (hpb m hm).1)
    rw [ev] at this; rw [this, p72]
  · have := fhold F.bM (t0 + 1 + 72) (v - (t0 + 1 + 72)) (fun m hm => (hpb m hm).2)
    rw [ev] at this; rw [this, b72]
  · have := eoff_const W E (t0 + 1) (v - (t0 + 1)) (fun w a b => n1 w a (by omega))
    rwa [ev'] at this
  · have := fhold G.h (t0 + 1) (v - (t0 + 1)) (fun m hm => by
      rw [hhs, sgn_off hW _ (n1 _ (by omega) (by omega))]; simp)
    rwa [ev'] at this
  · have := fhold D.bk (t0 + 1) (v - (t0 + 1)) (fun m hm => by
      rw [hbks, (hW.off _ (n1 _ (by omega) (by omega))).2.1]; simp)
    rwa [ev'] at this
  · have := fhold F.cap (t0 + 1) (v - (t0 + 1)) (fun m hm => by
      rw [hcps, sgn_off hW _ (n1 _ (by omega) (by omega))]; simp)
    rwa [ev'] at this
  · have h0 : dSt (DR xD (t0 + 1)) = 0#3 := (dig_inv hW hd (t0 + 1)).1 (by rw [h14]; decide)
    have := dig_hold okd (t0 + 1) h0 (v - (t0 + 1)) (fun j hj => by
      obtain ⟨-, -, -, a5, -, a7⟩ := k4 _ (hst (t0 + 1 + j) (by omega) (by omega))
      rw [hd.start, hdl]
      exact ⟨by simpa using a7, by simpa using a5⟩)
    rwa [ev'] at this

/-- `mCur` AFTER A `CP_L` STRETCH: the layer's root at the `L_W` exit `c`. -/
theorem mc_cpl (hl : LFeed W D F G mc xD xf lx) (c n : Nat) (h16 : W.st c = 16#5)
    (hdn : lr_doneR (LR lx c) = true) (hs : ∀ m, m < n → W.st (c + 1 + m) = 17#5) :
    mc (c + 1 + n) = rootOfS (LR lx c) := by
  have h1 : mc (c + 1) = rootOfS (LR lx c) := by
    rw [hl.mcs, h16, hdn]; rfl
  rw [mc_hold hl (c + 1) n (fun m hm => by rw [hs m hm]; exact ⟨by decide, by decide, by decide, by decide⟩), h1]

/-- THE `L_W` STEP: to `CP_L` on `done`, to 19 on `fail`, else stay. -/
theorem w_st16 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 16#5) :
    W.st (t + 1) = (if lr_doneR (LR lx t) then 17#5 else if lr_failR (LR lx t) then 19#5 else 16#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext16]

/-- NO `CP_R` .. `CP_L` STATE BEFORE THE NEXT `F_W` EXIT, from a state outside them. -/
theorem no_lay_after (hW : SeqOK W kx lx) (a : Nat) (ha : in1217 (W.st a) = false) :
    ∀ n, (∀ m, m < n → isExit W (a + m) = false) → in1217 (W.st (a + n)) = false
  | 0, _ => ha
  | n + 1, hxs => by
    have ih := no_lay_after hW a ha n (fun m hm => hxs m (by omega))
    have hx := hxs n (by omega)
    rw [← Nat.add_assoc]
    have nk : ∀ s : BitVec 5, in1217 s = false → s ≠ 12#5 ∧ s ≠ 13#5 ∧ s ≠ 14#5 ∧ s ≠ 15#5 ∧ s ≠ 16#5 ∧ s ≠ 17#5 := by
      decide +kernel
    obtain ⟨n12, n13, n14, n15, n16, n17⟩ := nk _ ih
    have hst := hW.step (a + n)
    cases c : in1217 (W.st (a + n + 1))
    · rfl
    · exfalso
      have k : ∀ s : BitVec 5, in1217 s = true →
          s = 12#5 ∨ s = 13#5 ∨ s = 14#5 ∨ s = 15#5 ∨ s = 16#5 ∨ s = 17#5 := by decide +kernel
      rcases k _ c with e | e | e | e | e | e <;> rw [hst] at e
      · rcases Sparkle.IP.PQC.Proof.CopyLay.into12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
        · have w11 := Sparkle.IP.PQC.Proof.ForsFeed.w_st11 hW (a + n) f
          rw [← hst] at e
          rw [e] at w11
          have hfd : W.fd (a + n) = true := by
            cases d : W.fd (a + n)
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

/-- `L_W` BACKWARDS: `L_W` at `b` and no `L_S` in `[a, b)` give `L_W` over `[a, b]`. -/
theorem wait_back (hW : SeqOK W kx lx) (a b : Nat) (hb : W.st b = 16#5)
    (hq : ∀ w, a ≤ w → w < b → W.st w ≠ 15#5) : ∀ w, a ≤ w → w ≤ b → W.st w = 16#5 := by
  have key : ∀ k, k ≤ b - a → W.st (b - k) = 16#5 := by
    intro k; induction k with
    | zero => intro _; simpa using hb
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have e : W.st (b - (k + 1) + 1) = 16#5 := by rw [show b - (k + 1) + 1 = b - k by omega]; exact h1
      rw [hW.step] at e
      rcases Sparkle.IP.PQC.Proof.CopyLAgree.into16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with f | f
      · exact absurd f (hq _ (by omega) (by omega))
      · exact f
  intro w a1 a2
  have := key (b - w) (by omega); rwa [show b - (b - w) = w by omega] at this

/-- A command between `T` and `T'` makes the list longer. -/
theorem lcmds_len_lt (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) {T w T' : Nat} (a : T ≤ w) (b : w < T')
    (hw : W.st w = 14#5 ∨ W.st w = 15#5) : (lcmds lx T).length < (lcmds lx T').length := by
  have p1 := (Sparkle.IP.PQC.Proof.LCmdExt.lcmds_le lx a).length_le
  have p2 := (Sparkle.IP.PQC.Proof.LCmdExt.lcmds_le lx (show w + 1 ≤ T' by omega)).length_le
  have s := lcmds_step hW hl hb w
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at s
  have : (lcmds lx (w + 1)).length = (lcmds lx w).length + 1 := by rw [s]; simp
  omega

/-- EQUAL LISTS AT TWO CYCLES: no `LD_L` / `L_S` in between. -/
theorem quiet_of_eq (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) {T T' : Nat} (heq : lcmds lx T' = lcmds lx T) :
    ∀ w, T ≤ w → w < T' → W.st w ≠ 14#5 ∧ W.st w ≠ 15#5 := by
  intro w a b
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := lcmds_len_lt hW hl hb a b (Or.inl e); rw [heq] at this; omega
  · have := lcmds_len_lt hW hl hb a b (Or.inr e); rw [heq] at this; omega

end G

/-! ## 3. Two configurations: the layer-independent entry data -/

/-- THE LAYER-INDEPENDENT ENTRY DATA ARE EQUAL at `u1` / `u2` (see the header, item 3). -/
structure PEq (W1 W2 : SeqW) (D1 D2 : SeqD) (F1 F2 : FdS) (G1 G2 : GS) (xD1 xD2 : Nat → DInV)
    (E1 E2 : Nat → EIn) (u1 u2 : Nat) : Prop where
  kw : ∀ q, q ≤ 20 → F1.bM u1 ((0#2 ++ itn inc20 q (F1.pP u1)) + 32#7) =
    F2.bM u2 ((0#2 ++ itn inc20 q (F2.pP u2)) + 32#7)
  eo : eoff W1 E1 u1 = eoff W2 E2 u2
  tr : ∀ ly, treeOf ly (DR xD1 u1) = treeOf ly (DR xD2 u2)
  lf : ∀ ly h b, leafOf ly h b (DR xD1 u1) = leafOf ly h b (DR xD2 u2)
  h : G1.h u1 = G2.h u2
  bk : D1.bk u1 = D2.bk u2
  cp : F1.cap u1 = F2.cap u2

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6} {xD1 xD2 : Nat → DInV} {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS}
  {M1 M2 : MS} {wp1 wp2 : Nat → Bool} {mc1 mc2 : Nat → BitVec 160}
  {Fs : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- `PEq` CARRIED to the next entries (the per-side facts of `ent_hold`). -/
theorem peq_hold {u1 u2 v1 v2 : Nat} (pe : PEq W1 W2 D1 D2 F1 F2 G1 G2 xD1 xD2 E1 E2 u1 u2)
    (a1 : F1.pP v1 = F1.pP u1 ∧ F1.bM v1 = F1.bM u1 ∧ eoff W1 E1 v1 = eoff W1 E1 u1 ∧ G1.h v1 = G1.h u1 ∧
      D1.bk v1 = D1.bk u1 ∧ F1.cap v1 = F1.cap u1 ∧ Sim (DR xD1 v1) (DR xD1 u1))
    (a2 : F2.pP v2 = F2.pP u2 ∧ F2.bM v2 = F2.bM u2 ∧ eoff W2 E2 v2 = eoff W2 E2 u2 ∧ G2.h v2 = G2.h u2 ∧
      D2.bk v2 = D2.bk u2 ∧ F2.cap v2 = F2.cap u2 ∧ Sim (DR xD2 v2) (DR xD2 u2)) :
    PEq W1 W2 D1 D2 F1 F2 G1 G2 xD1 xD2 E1 E2 v1 v2 := by
  obtain ⟨p1, b1, o1, h1, k1, c1, s1⟩ := a1
  obtain ⟨p2, b2, o2, h2, k2, c2, s2⟩ := a2
  exact ⟨fun q hq => by rw [p1, b1, p2, b2]; exact pe.kw q hq, by rw [o1, o2]; exact pe.eo,
    fun ly => by rw [treeOf_sim s1, treeOf_sim s2]; exact pe.tr ly,
    fun ly h b => by rw [leafOf_sim s1, leafOf_sim s2]; exact pe.lf ly h b,
    by rw [h1, h2]; exact pe.h, by rw [k1, k2]; exact pe.bk, by rw [c1, c2]; exact pe.cp⟩

/-- EQUAL BLOCKS FROM `PEq`, `mCur` and `lyR` at two `LD_L` entries (entered from `CP_F` / `CP_L`). -/
theorem blk_of_peq (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (m1 : MFeed W1 E1 kx1 F1 M1) (m2 : MFeed W2 E2 kx2 F2 M2)
    (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2) (t1 t2 : Nat)
    (p1 : W1.st t1 = 13#5 ∨ W1.st t1 = 17#5) (p2 : W2.st t2 = 13#5 ∨ W2.st t2 = 17#5)
    (l1 : W1.st (t1 + 1) = 14#5) (l2 : W2.st (t2 + 1) = 14#5)
    (pe : PEq W1 W2 D1 D2 F1 F2 G1 G2 xD1 xD2 E1 E2 (t1 + 1) (t2 + 1))
    (hmc : mc1 (t1 + 1) = mc2 (t2 + 1)) (hly : lyB W1 (t1 + 1) = lyB W2 (t2 + 1)) :
    lblkD (entOf W1 D1 F1 G1 mc1 xD1 (t1 + 1)) = lblkD (entOf W2 D2 F2 G2 mc2 xD2 (t2 + 1)) := by
  have w1 := seed_entryL h1 e1 m1 g1 s1 t1 (by rcases p1 with e | e <;> rw [e] <;> decide)
    (by rcases p1 with e | e <;> rw [e] <;> decide) (by rcases p1 with e | e <;> rw [e] <;> decide)
    (by rcases p1 with e | e <;> rw [e] <;> decide) l1
  have w2 := seed_entryL h2 e2 m2 g2 s2 t2 (by rcases p2 with e | e <;> rw [e] <;> decide)
    (by rcases p2 with e | e <;> rw [e] <;> decide) (by rcases p2 with e | e <;> rw [e] <;> decide)
    (by rcases p2 with e | e <;> rw [e] <;> decide) l2
  apply lblkD_congr
  refine ⟨pe.kw, fun q hq => ?_, hmc, hly, ?_, ?_, ?_, pe.cp⟩
  · show G1.sM (t1 + 1) (0#2 ++ (G1.sP (t1 + 1) + BitVec.ofNat 5 q)) =
      G2.sM (t2 + 1) (0#2 ++ (G2.sP (t2 + 1) + BitVec.ofNat 5 q))
    rw [w1 q hq, w2 q hq, pe.eo]
  · show treeOf (lyB W1 (t1 + 1)) (DR xD1 (t1 + 1)) = treeOf (lyB W2 (t2 + 1)) (DR xD2 (t2 + 1))
    rw [hly]; exact pe.tr _
  · show leafOf (lyB W1 (t1 + 1)) (G1.h (t1 + 1)) (D1.bk (t1 + 1)) (DR xD1 (t1 + 1)) =
      leafOf (lyB W2 (t2 + 1)) (G2.h (t2 + 1)) (D2.bk (t2 + 1)) (DR xD2 (t2 + 1))
    rw [hly, pe.h, pe.bk]; exact pe.lf _ _ _
  · show hOf (lyB W1 (t1 + 1)) (G1.h (t1 + 1)) (D1.bk (t1 + 1)) =
      hOf (lyB W2 (t2 + 1)) (G2.h (t2 + 1)) (D2.bk (t2 + 1))
    rw [hly, pe.h, pe.bk]

/-- THE DIGEST STATES AT THE FIRST `LD_L` ENTRIES AFTER MATCHED `F_W` EXITS AGREE for every layer index (LayEnt's
    `ent_first` argument, not specialized to `lyR = 0`). -/
theorem dig_first (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2)
    (df1 : DFeed W1 E1 xD1 F1) (df2 : DFeed W2 E2 xD2 F2)
    (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 Fs) (ok2 : RunOK xD2 Fs)
    (d1 d2 u1 u2 : Nat) (hc : DCmdPre xD1 xD2 d1 d2)
    (hx1 : isExit W1 d1 = true) (hx2 : isExit W2 d2 = true) (hn : nexit W1 d1 = nexit W2 d2)
    (hu1 : d1 + 1 < u1) (hu2 : d2 + 1 < u2)
    (r1 : ∀ w, d1 < w → w < u1 → W1.st w = 12#5 ∨ W1.st w = 13#5)
    (r2 : ∀ w, d2 < w → w < u2 → W2.st w = 12#5 ∨ W2.st w = 13#5) :
    (∀ ly, treeOf ly (DR xD1 u1) = treeOf ly (DR xD2 u2)) ∧
    (∀ ly h b, leafOf ly h b (DR xD1 u1) = leafOf ly h b (DR xD2 u2)) := by
  obtain ⟨c1, v1, hv1, hc1, a4, a5, a8, a9, adf, an, air, a78, a911, aidx⟩ := att_exit h1 df1 g1 d1 hx1
  obtain ⟨c2, v2, hv2, hc2, b4, b5, b8, b9, bdf, bn, bir, b78, b911, bidx⟩ := att_exit h2 df2 g2 d2 hx2
  have hb := bpre8_of h1 h2 hd1 hd2 ok1 ok2 d1 d2 hc
  have hcp := hb (c1 + 1) (c2 + 1) (by omega) (by omega)
  rw [bout_fnd _ c1 a8 a9, bout_fnd _ c2 b8 b9] at hcp
  have hk := count_pos (8#5, 9#5) _ _ hcp (by rw [cnt89, cnt89, an, bn, hn])
  have o1 : isOutS 8#5 W1 c1 = true := by unfold isOutS; rw [a8, a9]; rfl
  have o2 : isOutS 8#5 W2 c2 = true := by unfold isOutS; rw [b8, b9]; rfl
  have hdr : DR xD1 c1 = DR xD2 c2 :=
    Sparkle.IP.PQC.Proof.ForsBlk.exits8_st h1 h2 hd1 hd2 ok1 ok2 d1 d2 hc _ c1 c2 hc1 hc2 o1 o2 hk rfl
  have hi1 : dSt (DR xD1 c1) = 0#3 := by
    apply Classical.byContradiction; intro c
    have := (Sparkle.IP.PQC.Proof.DigRun.d_ff xD1 c1 c).1
    rw [← hd1.fo c1, adf] at this; exact absurd this (by decide)
  have hi2 : dSt (DR xD2 c2) = 0#3 := by
    apply Classical.byContradiction; intro c
    have := (Sparkle.IP.PQC.Proof.DigRun.d_ff xD2 c2 c).1
    rw [← hd2.fo c2, bdf] at this; exact absurd this (by decide)
  have n57 : ∀ s : BitVec 5, (s = 8#5 ∨ in911 s = true ∨ s = 12#5 ∨ s = 13#5) →
      (s == 7#5) = false ∧ (s == 5#5) = false := by
    decide +kernel
  have sim1 : Sim (DR xD1 u1) (DR xD1 c1) := by
    have := dig_hold ok1 c1 hi1 (u1 - c1) (fun j hj => by
      have hs : W1.st (c1 + j) = 8#5 ∨ in911 (W1.st (c1 + j)) = true ∨ W1.st (c1 + j) = 12#5 ∨
          W1.st (c1 + j) = 13#5 := by
        by_cases j0 : j = 0
        · left; rw [j0, Nat.add_zero, a8]
        · by_cases x2 : c1 + j ≤ d1
          · exact Or.inr (Or.inl (a911 _ (by omega) x2))
          · rcases r1 (c1 + j) (by omega) (by omega) with e | e
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr e))
      rw [hd1.start, df1.ld]; exact n57 _ hs)
    rwa [show c1 + (u1 - c1) = u1 by omega] at this
  have sim2 : Sim (DR xD2 u2) (DR xD2 c2) := by
    have := dig_hold ok2 c2 hi2 (u2 - c2) (fun j hj => by
      have hs : W2.st (c2 + j) = 8#5 ∨ in911 (W2.st (c2 + j)) = true ∨ W2.st (c2 + j) = 12#5 ∨
          W2.st (c2 + j) = 13#5 := by
        by_cases j0 : j = 0
        · left; rw [j0, Nat.add_zero, b8]
        · by_cases x2 : c2 + j ≤ d2
          · exact Or.inr (Or.inl (b911 _ (by omega) x2))
          · rcases r2 (c2 + j) (by omega) (by omega) with e | e
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr e))
      rw [hd2.start, df2.ld]; exact n57 _ hs)
    rwa [show c2 + (u2 - c2) = u2 by omega] at this
  exact ⟨fun ly => by rw [treeOf_sim sim1, treeOf_sim sim2, hdr],
    fun ly h b => by rw [leafOf_sim sim1, leafOf_sim sim2, hdr]⟩

end Two

end Sparkle.IP.PQC.Proof.LayNext

#print axioms Sparkle.IP.PQC.Proof.LayNext.bk_hist
#print axioms Sparkle.IP.PQC.Proof.LayNext.bk_eq
#print axioms Sparkle.IP.PQC.Proof.LayNext.ent_hold
#print axioms Sparkle.IP.PQC.Proof.LayNext.mc_cpl
#print axioms Sparkle.IP.PQC.Proof.LayNext.w_st16
#print axioms Sparkle.IP.PQC.Proof.LayNext.no_lay_after
#print axioms Sparkle.IP.PQC.Proof.LayNext.wait_back
#print axioms Sparkle.IP.PQC.Proof.LayNext.lcmds_len_lt
#print axioms Sparkle.IP.PQC.Proof.LayNext.quiet_of_eq
#print axioms Sparkle.IP.PQC.Proof.LayNext.peq_hold
#print axioms Sparkle.IP.PQC.Proof.LayNext.blk_of_peq
#print axioms Sparkle.IP.PQC.Proof.LayNext.dig_first
