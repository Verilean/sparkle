/-
  IP.PQC.Proof.LayFeed — THE LAYER'S FEEDER CONDITION (`LFeed`) and the layer's idle commands, one `LD_L` phase at a
  time (notes/pqc/shared-sponge.md, section 15.32).

  1. THE FEEDER CONDITION `LFeed W D F G mc xD xf lx` (for ANY sequencer `W`; `D` its data signals (`bk`), `F` the
     digest feeder's `FdS` (segment counter, `pP`, the key buffer `bM`, `cap`), `G` the FORS-side `GS` (`sP`, the seed
     buffer `sM`, the latched `h`), `mc` the register `mCur`, `xD` the digest's input stream, `xf` FORS's, `lx` the
     layer's): the layer's `loadEn` / `mLoadEn` are `LD_L` with segment <> 2 / = 2, its `layerIn` is `0 ++ lyR`
     (`lyR` read as the count `lyc` mod 4), its `treeIn` / `leafIn` are the digest's `tree0` / `leaf0` (layer 0),
     `tree1` / `leaf1` (layer 1), `0` / `leaf2` (layer 2) masked as generated (`m5 h`, `mB bk`), its `hIn` is
     `lyR == 2 ? 0 ++ bk : h`, its `attemptCap` is `cap`; the byte loaded at a cycle after `CP_F` / `LD_L` / `CP_L`
     is the registered read of `bM` at `pP + 32` (segment 0), `sM` at `sP` (segment 1), or `mCur[159:152]`
     (segment 2) (`lbyteOf`); `mCur` is cleared in `SWP`, loaded with FORS's public key at the `F_W` exit
     (`pkOfS`), with the layer's root at the layer's `done` in `L_W` (`rootOfS`), rotated by a byte in `LD_L`
     segment 2, held otherwise; on the entry into `LD_L` and in `LD_L` the key buffer is not written and `pP` steps
     as generated (segment 0); the `LD_L -> L_S` step restarts the segment counter.
  2. THE LAYER'S IDLE COMMANDS (`lisCmd_feed`, `lcmds_step`): with the layer busy only in `L_W` (`g_inv`), the cycles
     at which the layer accepts a command are exactly the `LD_L` (14) and `L_S` (15) cycles.
  3. ONE STAGE (`lcmds_blk`): an `LD_L` phase entered at `t0 + 1` (SeedWin's `ll_run`: 72 cycles, then `L_S`) adds
     exactly its 73 commands, `lblk lx t0` (the 72 loads and the start), to the command list; outside `LD_L` / `L_S`
     the list is constant (`lcmds_quiet`).
  4. THE BLOCK FROM THE ENTRY DATA (`lblk_data`): `lblk lx t0 = lblkD (entOf .. (t0 + 1))`, a function of the data AT
     THE ENTRY `t0 + 1` only (`pP`, `sP`, the two buffers, `mCur`, `lyR`, the digest's tree / leaf outputs, `h`, `bk`,
     `cap`), so a block is determined before anything the layer run computes.
  5. TWO CONFIGURATIONS (`lcmds_stage`, `lcmdpre_after`): equal command lists before two `LD_L` entries (with no
     command in between) and equal entry data give equal lists after the two `L_S` cycles; equal lists at `a1` /
     `a2` and no command of the first configuration over `[a1, b1)` give `LCmdPre` up to `b1` and ANY bound `b2`.
-/
import IP.PQC.Proof.CopyLNext

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayFeed

open Sparkle.Core
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerInv
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.CmdHist (SeqD SeqDOK)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.LyCount (lyc sgn cpl)
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 itn sgn_off)
open Sparkle.IP.PQC.Proof.ForsFeed (GS dTreeS dLeafS idxNowS dDRS sim_fo sim_dr dig_hold)
open Sparkle.IP.PQC.Proof.SeedWin (SFeed ll_run ll_ret RunL segL cL offL lvL w_st14)
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt RunOK Sim dSt)
open Sparkle.IP.PQC.Proof.DigRun (dFo)
open Sparkle.IP.PQC.Proof.Bpre8 (DR DigOK dig_inv ite_split)
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.ForsModel (FSt FInV)
open Sparkle.IP.PQC.Proof.CopyLNext (lyc_hold)

/-! ## 1. The layer's data as functions of the configuration's signals -/

/-- The digest's `tree1`, `leaf1`, `leaf2` (the generated outputs, as functions of its state). -/
def dTree1S (s : DSt) : BitVec 20 := if dFo s then (idxNowS s).extractLsb' 10 20 else 0#20
def dLeaf1S (s : DSt) : BitVec 5 := if dFo s then (idxNowS s).extractLsb' 5 5 else 0#5
def dLeaf2S (s : DSt) : BitVec 20 := if dFo s then (idxNowS s).extractLsb' 10 20 else 0#20

/-- The generated leaf masks (`mask5` from `hR`, `maskB` from `bkR`). -/
def m5 (h : BitVec 5) : BitVec 32 :=
  if h == 0#5 then 0#32 else if h == 1#5 then 1#32 else if h == 2#5 then 3#32 else if h == 3#5 then 7#32 else
  if h == 4#5 then 15#32 else 31#32
def mB (b : BitVec 4) : BitVec 32 :=
  if b == 0#4 then 0#32 else if b == 1#4 then 1#32 else if b == 2#4 then 3#32 else if b == 3#4 then 7#32 else
  if b == 4#4 then 15#32 else if b == 5#4 then 31#32 else if b == 6#4 then 63#32 else if b == 7#4 then 127#32 else
  if b == 8#4 then 255#32 else if b == 9#4 then 511#32 else 1023#32

/-- The layer's `treeIn`, `leafIn`, `hIn` (the generated `treeL`, `leafL`, `hL`). -/
def treeOf (ly : BitVec 2) (s : DSt) : BitVec 64 :=
  if ly == 0#2 then 0#39 ++ dTreeS s else if ly == 1#2 then 0#44 ++ dTree1S s else 0#64
def leafOf (ly : BitVec 2) (h : BitVec 5) (b : BitVec 4) (s : DSt) : BitVec 32 :=
  if ly == 0#2 then (0#27 ++ dLeafS s) &&& m5 h else if ly == 1#2 then (0#27 ++ dLeaf1S s) &&& m5 h else
  (0#12 ++ dLeaf2S s) &&& mB b
def hOf (ly : BitVec 2) (h : BitVec 5) (b : BitVec 4) : BitVec 5 := if ly == 2#2 then 0#1 ++ b else h

/-- The byte the layer is fed in segment `s` (the generated `layByte`: `bMem` at `pP + 32`, `sMem` at `sP`,
    `mCur[159:152]`). -/
def lbyteOf (s : BitVec 3) (p q : BitVec 5) (B S : BitVec 7 → BitVec 8) (m : BitVec 160) : BitVec 8 :=
  if s == 0#3 then B ((0#2 ++ p) + 32#7) else if s == 1#3 then S (0#2 ++ q) else m.extractLsb' 152 8

/-- The byte rotation of `mCur` in `LD_L` segment 2. -/
def rot8 (m : BitVec 160) : BitVec 160 := m.extractLsb' 0 152 ++ m.extractLsb' 152 8

/-- FORS's public key output `pkHi ++ pkMid ++ pkLo` and the layer's root output `rootHi ++ rootMid ++ rootLo`, from
    their states. -/
def pkOfS (s : FSt) : BitVec 160 :=
  ((if ForsSplit.fr_okR s then (ForsSplit.fr_curR s).extractLsb' 128 32 else 0#32) ++
    (if ForsSplit.fr_okR s then (ForsSplit.fr_curR s).extractLsb' 64 64 else 0#64)) ++
    (if ForsSplit.fr_okR s then (ForsSplit.fr_curR s).extractLsb' 0 64 else 0#64)
def rootOfS (s : LSt) : BitVec 160 :=
  ((if lr_okR s then (lr_rootR s).extractLsb' 128 32 else 0#32) ++
    (if lr_okR s then (lr_rootR s).extractLsb' 64 64 else 0#64)) ++
    (if lr_okR s then (lr_rootR s).extractLsb' 0 64 else 0#64)

/-- The two-bit layer counter read from the count since the sign command. -/
def lyB (W : SeqW) (t : Nat) : BitVec 2 := BitVec.ofNat 2 (lyc W t)

/-- THE LAYER FEEDER CONDITION (see the header, item 1). -/
structure LFeed (W : SeqW) (D : SeqD) (F : FdS) (G : GS) (mc : Nat → BitVec 160) (xD : Nat → DInV)
    (xf : Nat → FInV) (lx : Nat → LInV) : Prop where
  ld : ∀ t, (lx t).loadEn = (W.st t == 14#5 && !(F.seg t == 2#3))
  ml : ∀ t, (lx t).mLoadEn = (W.st t == 14#5 && F.seg t == 2#3)
  ly : ∀ t, (lx t).layerIn = 0#6 ++ lyB W t
  tr : ∀ t, (lx t).treeIn = treeOf (lyB W t) (DR xD t)
  lf : ∀ t, (lx t).leafIn = leafOf (lyB W t) (G.h t) (D.bk t) (DR xD t)
  hi : ∀ t, (lx t).hIn = hOf (lyB W t) (G.h t) (D.bk t)
  ca : ∀ t, (lx t).attemptCap = F.cap t
  byte : ∀ t, (W.st t = 13#5 ∨ W.st t = 14#5 ∨ W.st t = 17#5) →
    (lx (t + 1)).loadData = lbyteOf (F.seg (t + 1)) (F.pP (t + 1)) (G.sP (t + 1)) (F.bM t) (G.sM t) (mc (t + 1))
  mcs : ∀ t, mc (t + 1) = (if W.st t == 0#5 then 0#160 else
    if (W.st t == 11#5 && W.fd t) then pkOfS (ForsSplit.R xf t) else
    if (W.st t == 16#5 && lr_doneR (LR lx t)) then rootOfS (LR lx t) else
    if (W.st t == 14#5 && F.seg t == 2#3) then rot8 (mc t) else mc t)
  pre14 : ∀ t, (W.st t = 13#5 ∨ W.st t = 17#5) → F.pP (t + 1) = F.pP t ∧ F.bM (t + 1) = F.bM t
  run14 : ∀ t, W.st t = 14#5 →
    F.pP (t + 1) = (if F.seg t == 0#3 then inc20 (F.pP t) else F.pP t) ∧ F.bM (t + 1) = F.bM t
  ent15 : ∀ t, W.st t = 14#5 → W.st (t + 1) = 15#5 → F.seg (t + 1) = 0#3

/-! ## 2. The layer's idle commands are the `LD_L` / `L_S` cycles -/

/-- An idle layer has no port request. -/
theorem idle_noreq (s : LSt) (hI : LInv s) (h0 : lr_stR s = 0#5) : LNoReq s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hI.E.req]
    cases h : WencSplit.wer_opRunR s.E
    · rfl
    · have := hI.eB (by rw [(hI.E.op h).1]; decide); rw [h0] at this; exact absurd this (by decide)
  · rw [hI.G.req]
    cases h : WsgnSplit.wsr_opRunR s.G
    · rfl
    · have := hI.gB (g_w_noidle (hI.G.op h).1); rw [h0] at this; exact absurd this (by decide)
  · rw [hI.K.req]
    cases h : WpkSplit.wpr_opRunR s.K
    · rfl
    · have := hI.kB (k_w_noidle (hI.K.op h).1); rw [h0] at this; exact absurd this (by decide)
  · rw [hI.req]
    cases h : lr_opRunR s
    · rfl
    · have := (hI.op h).1; rw [h0] at this; exact absurd this (by decide)

/-- A command as an idle layer records it (`lxn` with no request and quiet ports). -/
def lcmdC (st ld ml : Bool) (b ly : BitVec 8) (tr : BitVec 64) (lf : BitVec 32) (h : BitVec 5) (cp : BitVec 33) :
    LInV :=
  ⟨st, ld, b, ml, ly, tr, lf, h, cp, 0#11, 0#8, false, false, 0#8, false, false, false, 0#8, false, false, false, 0#8,
   false, false, false, 0#8, false⟩

theorem lxn_idle (s : LSt) (y : LInV) (hI : LInv s) (h0 : lr_stR s = 0#5) (hq : LQuietOV s y) :
    lxn s y = lcmdC y.start y.loadEn y.mLoadEn y.loadData y.layerIn y.treeIn y.leafIn y.hIn y.attemptCap := by
  rw [lxn_quiet s y hI (idle_noreq s hI h0) hq]
  have hi : ll_isIDLE s = true := by simp [ll_isIDLE, h0]
  have ht : ll_isT_RD s = false := by simp [ll_isT_RD, h0]
  have hr : ll_isR_RD s = false := by simp [ll_isR_RD, h0]
  simp only [lxnQ, lcmdC, hi, ht, hr, vmux, Bool.true_and, Bool.false_or, Bool.false_and, ite_true, ite_false,
    Bool.false_eq_true]

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DInV} {xf : Nat → FInV}

/-- THE LAYER'S IDLE COMMANDS are exactly the `LD_L` / `L_S` cycles (the layer busy only in `L_W`). -/
theorem lisCmd_feed (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (t : Nat) :
    lIsCmd (LR lx t) (lx t) = (W.st t == 14#5 || W.st t == 15#5) := by
  show (((ll_isIDLE (LR lx t) && (lx t).start) || (ll_isIDLE (LR lx t) && (lx t).loadEn)) ||
    (ll_isIDLE (LR lx t) && (lx t).mLoadEn)) = (W.st t == 14#5 || W.st t == 15#5)
  rw [hW.lst, hl.ld, hl.ml]
  by_cases h : W.st t = 14#5 ∨ W.st t = 15#5
  · have h0 : lr_stR (LR lx t) = 0#5 := Classical.byContradiction fun c => by
      rcases h with e | e <;> rw [hb t c] at e <;> exact absurd e (by decide)
    have hi : ll_isIDLE (LR lx t) = true := by simp [ll_isIDLE, h0]
    rw [hi]
    rcases h with e | e <;> rw [e] <;> cases (F.seg t == 2#3) <;> rfl
  · have a : (W.st t == 14#5) = false := by simpa using fun e => h (Or.inl e)
    have b : (W.st t == 15#5) = false := by simpa using fun e => h (Or.inr e)
    rw [a, b]; simp

theorem lcmds_step (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (T : Nat) :
    lcmds lx (T + 1) = lcmds lx T ++
      (if (W.st T = 14#5 ∨ W.st T = 15#5) then [lxn (LR lx T) (lx T)] else []) := by
  rw [LCmdExt.lcmds_succ, lisCmd_feed hW hl hb T]
  by_cases h : W.st T = 14#5 ∨ W.st T = 15#5
  · have : (W.st T == 14#5 || W.st T == 15#5) = true := by rcases h with e | e <;> simp [e]
    simp [this, h]
  · have a : W.st T ≠ 14#5 := fun e => h (Or.inl e)
    have b : W.st T ≠ 15#5 := fun e => h (Or.inr e)
    simp [a, b]

/-- Outside `LD_L` / `L_S` the command list is constant. -/
theorem lcmds_quiet (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (a : Nat) :
    ∀ n, (∀ m, m < n → W.st (a + m) ≠ 14#5 ∧ W.st (a + m) ≠ 15#5) → lcmds lx (a + n) = lcmds lx a
  | 0, _ => rfl
  | n + 1, h => by
    rw [← Nat.add_assoc, lcmds_step hW hl hb, lcmds_quiet hW hl hb a n (fun m hm => h m (by omega))]
    obtain ⟨h1, h2⟩ := h n (by omega)
    simp [h1, h2]

end G

/-! ## 3. One stage: an `LD_L` phase and its `L_S` -/

theorem into14 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 14#5) : s = 13#5 ∨ s = 17#5 ∨ s = 14#5 := by
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simp at hc; exact hc.1) |
      (right; left; simp at hc; exact hc.1)))
  exact Or.inr (Or.inr hx)

theorem into15 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 15#5) : s = 14#5 ∨ s = 15#5 := by into_tac

section G2

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem w_into14 (hW : SeqOK W kx lx) (t : Nat) (hn : W.st t ≠ 14#5) (h : W.st (t + 1) = 14#5) :
    W.st t = 13#5 ∨ W.st t = 17#5 := by
  rw [hW.step] at h
  rcases into14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd e hn

theorem w_into15 (hW : SeqOK W kx lx) (t : Nat) (hn : W.st t ≠ 15#5) (h : W.st (t + 1) = 15#5) :
    W.st t = 14#5 := by
  rw [hW.step] at h
  rcases into15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with e | e
  · exact e
  · exact absurd e hn

theorem w_st15 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 15#5) : W.st (t + 1) = 16#5 := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h]
  exact Sparkle.IP.PQC.Proof.TopSeqInv.nx15 _ _ _ _ _ _ _ _ _ _

end G2

/-- THE BLOCK of an `LD_L` entry step `t0`: the 73 commands the layer records at `t0 + 1 .. t0 + 73`. -/
def lblk (lx : Nat → LInV) (t0 : Nat) : List LInV :=
  (List.range 73).map (fun r => lxn (LR lx (t0 + 1 + r)) (lx (t0 + 1 + r)))

section G3

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DInV} {xf : Nat → FInV} {E : Nat → EIn} {M : Sparkle.IP.PQC.Proof.MemWin.MS} {wp : Nat → Bool}

/-- ONE STAGE: an `LD_L` phase entered at `t0 + 1` adds exactly its block (72 loads and the `L_S` start). -/
theorem lcmds_blk (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx) (hs : SFeed W E F G M wp)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (t0 : Nat) (h : W.st t0 ≠ 14#5)
    (h14 : W.st (t0 + 1) = 14#5) :
    lcmds lx (t0 + 1 + 73) = lcmds lx (t0 + 1) ++ lblk lx t0 ∧ W.st (t0 + 1 + 72) = 15#5 ∧
      W.st (t0 + 1 + 73) = 16#5 := by
  obtain ⟨H, h15⟩ := ll_run hW hs t0 h h14
  have hk : ∀ k, k ≤ 73 → lcmds lx (t0 + 1 + k) = lcmds lx (t0 + 1) ++ (lblk lx t0).take k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, lcmds_step hW hl hb, ih (by omega)]
      have hst : W.st (t0 + 1 + k) = 14#5 ∨ W.st (t0 + 1 + k) = 15#5 := by
        by_cases c : k ≤ 71
        · exact Or.inl (H k c).st
        · rw [show k = 72 by omega]; exact Or.inr h15
      rw [ite_eq_left_of_eq_true _ _ (eq_true hst), List.append_assoc, List.take_add_one]
      congr 2
      have : (lblk lx t0)[k]? = some (lxn (LR lx (t0 + 1 + k)) (lx (t0 + 1 + k))) := by
        simp [lblk, List.getElem?_range (show k < 73 by omega)]
      rw [this]; rfl
  refine ⟨?_, h15, w_st15 hW _ h15⟩
  rw [hk 73 (Nat.le_refl _), List.take_of_length_le (by simp [lblk])]

end G3

/-! ## 4. The block from the data at the entry -/

/-- The data at an `LD_L` entry: `pP`, `sP`, the key and seed buffers, `mCur`, `lyR`, the tree / leaf / height /
    attempt-cap inputs. -/
structure LEnt where
  p : BitVec 5
  q : BitVec 5
  B : BitVec 7 → BitVec 8
  S : BitVec 7 → BitVec 8
  m : BitVec 160
  ly : BitVec 2
  tr : BitVec 64
  lf : BitVec 32
  h : BitVec 5
  cp : BitVec 33

/-- The `r`-th command of the block, from the entry data. -/
def lrecD (e : LEnt) (r : Nat) : LInV :=
  if r < 72 then
    lcmdC false (!(segL r == 2#3)) (segL r == 2#3)
      (lbyteOf (segL r) (itn inc20 (min r 20) e.p) (e.q + BitVec.ofNat 5 (offL r)) e.B e.S (itn rot8 (r - 52) e.m))
      (0#6 ++ e.ly) e.tr e.lf e.h e.cp
  else
    lcmdC true false false (lbyteOf 0#3 (itn inc20 20 e.p) e.q e.B e.S (itn rot8 20 e.m)) (0#6 ++ e.ly) e.tr e.lf
      e.h e.cp
def lblkD (e : LEnt) : List LInV := (List.range 73).map (lrecD e)

/-- The entry data of a configuration at `u`. -/
def entOf (W : SeqW) (D : SeqD) (F : FdS) (G : GS) (mc : Nat → BitVec 160) (xD : Nat → DInV) (u : Nat) : LEnt :=
  ⟨F.pP u, G.sP u, F.bM u, G.sM u, mc u, lyB W u, treeOf (lyB W u) (DR xD u),
   leafOf (lyB W u) (G.h u) (D.bk u) (DR xD u), hOf (lyB W u) (G.h u) (D.bk u), F.cap u⟩

theorem segL_0 (r : Nat) (hr : r ≤ 71) : (segL r == 0#3) = decide (r < 20) := by
  unfold segL; by_cases a : r < 20
  · simp [a]
  · by_cases b : r < 52 <;> simp [a, b]
theorem segL_2 (r : Nat) (hr : r ≤ 71) : (segL r == 2#3) = decide (52 ≤ r) := by
  unfold segL; by_cases a : r < 20
  · simp [a]; omega
  · by_cases b : r < 52 <;> simp [a, b] <;> omega

theorem treeOf_sim {s s' : DSt} (h : Sim s s') (ly : BitVec 2) : treeOf ly s = treeOf ly s' := by
  simp only [treeOf, dTreeS, dTree1S, idxNowS, sim_fo h, sim_dr h]
theorem leafOf_sim {s s' : DSt} (h : Sim s s') (ly : BitVec 2) (hh : BitVec 5) (b : BitVec 4) :
    leafOf ly hh b s = leafOf ly hh b s' := by
  simp only [leafOf, dLeafS, dLeaf1S, dLeaf2S, idxNowS, sim_fo h, sim_dr h]

section G4

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {F : FdS} {G : GS} {mc : Nat → BitVec 160}
  {xD : Nat → DInV} {xf : Nat → FInV} {E : Nat → EIn} {M : Sparkle.IP.PQC.Proof.MemWin.MS} {wp : Nat → Bool}
  {Fl F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE BLOCK IS DETERMINED BY THE ENTRY DATA. Hypotheses: the wiring (`SeqOK`, `LFeed`, `SFeed`), the layer busy
    only in `L_W` and its run contract, the digest read by the sequencer (`DigOK`, `loadEn` = `LD_D`, its run
    contract), and the settings `h` / `bk` / `cap` changed only by accepted commands. -/
theorem lblk_data (hW : SeqOK W kx lx) (hl : LFeed W D F G mc xD xf lx) (hs : SFeed W E F G M wp)
    (hb : ∀ t, lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) (ok : LRunOK lx Fl) (hd : DigOK W xD)
    (hdl : ∀ t, (xD t).loadEn = (W.st t == 5#5)) (okd : RunOK xD F')
    (hhs : ∀ t, G.h (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).h else G.h t))
    (hbks : ∀ t, D.bk (t + 1) = (if W.cKg t then D.bI t else D.bk t))
    (hcps : ∀ t, F.cap (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).cap else F.cap t))
    (t0 : Nat) (h : W.st t0 ≠ 14#5) (h14 : W.st (t0 + 1) = 14#5) :
    lblk lx t0 = lblkD (entOf W D F G mc xD (t0 + 1)) := by
  obtain ⟨H, h15⟩ := ll_run hW hs t0 h h14
  have hpre := w_into14 hW t0 h h14
  -- the states over the phase
  have hst : ∀ r, r ≤ 72 → W.st (t0 + 1 + r) = 14#5 ∨ W.st (t0 + 1 + r) = 15#5 := by
    intro r hr
    by_cases c : r ≤ 71
    · exact Or.inl (H r c).st
    · rw [show r = 72 by omega]; exact Or.inr h15
  have hn1 : ∀ r, r ≤ 72 → W.st (t0 + 1 + r) ≠ 1#5 := fun r hr => by
    rcases hst r hr with e | e <;> rw [e] <;> decide
  -- the settings are held
  have hly : ∀ r, r ≤ 72 → lyB W (t0 + 1 + r) = lyB W (t0 + 1) := fun r hr => by
    unfold lyB
    rw [lyc_hold hW (t0 + 1) r (fun m hm => by
      rcases hst m (by omega) with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩)]
  have hh : ∀ r, r ≤ 72 → G.h (t0 + 1 + r) = G.h (t0 + 1) := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih => intro hr; rw [← Nat.add_assoc, hhs, sgn_off hW _ (hn1 r (by omega))]; simpa using ih (by omega)
  have hbk : ∀ r, r ≤ 72 → D.bk (t0 + 1 + r) = D.bk (t0 + 1) := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← Nat.add_assoc, hbks, (hW.off _ (hn1 r (by omega))).2.1]; simpa using ih (by omega)
  have hcp : ∀ r, r ≤ 72 → F.cap (t0 + 1 + r) = F.cap (t0 + 1) := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih => intro hr; rw [← Nat.add_assoc, hcps, sgn_off hW _ (hn1 r (by omega))]; simpa using ih (by omega)
  have hdg : ∀ r, r ≤ 72 → Sim (DR xD (t0 + 1 + r)) (DR xD (t0 + 1)) := by
    intro r hr
    have h0 : dSt (DR xD (t0 + 1)) = 0#3 := (dig_inv hW hd (t0 + 1)).1 (by rw [h14]; decide)
    refine dig_hold okd (t0 + 1) h0 r (fun j hj => ?_)
    rcases hst j (by omega) with e | e
    · rw [hd.start, hdl, e]; decide
    · rw [hd.start, hdl, e]; decide
  -- the pointers, the buffers and `mCur` over the phase
  have hp : ∀ r, r ≤ 72 → F.pP (t0 + 1 + r) = itn inc20 (min r 20) (F.pP (t0 + 1)) ∧
      F.bM (t0 + 1 + r) = F.bM (t0 + 1) ∧
      mc (t0 + 1 + r) = itn rot8 (r - 52) (mc (t0 + 1)) := by
    intro r; induction r with
    | zero => intro _; exact ⟨rfl, rfl, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨a, b, c⟩ := ih (by omega)
      have Hr := H r (by omega)
      obtain ⟨p1, b1⟩ := hl.run14 _ Hr.st
      have hm := hl.mcs (t0 + 1 + r)
      rw [Hr.st, Hr.seg] at hm
      rw [Hr.seg] at p1
      rw [← Nat.add_assoc]
      refine ⟨?_, by rw [b1, b], ?_⟩
      · rw [p1, segL_0 r (by omega), a]
        by_cases c20 : r < 20
        · simp [c20, show min (r + 1) 20 = min r 20 + 1 by omega, itn]
        · simp [c20, show min (r + 1) 20 = min r 20 by omega]
      · rw [hm, segL_2 r (by omega)]
        simp only [show (14#5 == 0#5) = false by decide, show (14#5 == 11#5) = false by decide,
          show (14#5 == 16#5) = false by decide, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
        by_cases c52 : 52 ≤ r
        · simp [c52, c, show r + 1 - 52 = r - 52 + 1 by omega, itn]
        · simp [c52, c, show r + 1 - 52 = r - 52 by omega]
  -- the seed buffer before the entry
  have hsm0 : G.sM t0 = G.sM (t0 + 1) := by
    have := (hs.soth t0 (by rcases hpre with e | e <;> rw [e] <;> decide)
      (by rcases hpre with e | e <;> rw [e] <;> decide)).1
    exact this.symm
  have hbm0 : F.bM t0 = F.bM (t0 + 1) := (hl.pre14 t0 hpre).2.symm
  -- each command
  unfold lblk lblkD
  refine List.map_congr_left (fun r hr => ?_)
  have hr' : r < 73 := List.mem_range.mp hr
  have h0 : lr_stR (LR lx (t0 + 1 + r)) = 0#5 := Classical.byContradiction fun c => by
    rcases hst r (by omega) with e | e <;> rw [hb _ c] at e <;> exact absurd e (by decide)
  rw [lxn_idle _ _ (run_inv lx Fl ok _).1 h0 (ok.quiet _)]
  rw [hW.lst, hl.ld, hl.ml, hl.ly, hl.tr, hl.lf, hl.hi, hl.ca, hly r (by omega), hh r (by omega),
    hbk r (by omega), hcp r (by omega), treeOf_sim (hdg r (by omega)), leafOf_sim (hdg r (by omega))]
  -- the byte
  have hbyte : (lx (t0 + 1 + r)).loadData = lbyteOf (F.seg (t0 + 1 + r)) (F.pP (t0 + 1 + r)) (G.sP (t0 + 1 + r))
      (F.bM (t0 + 1)) (G.sM (t0 + 1)) (mc (t0 + 1 + r)) := by
    cases r with
    | zero =>
      rw [hl.byte t0 (by rcases hpre with e | e; exact Or.inl e; exact Or.inr (Or.inr e)), hbm0, hsm0]
    | succ r =>
      have Hr := H r (by omega)
      rw [← Nat.add_assoc, hl.byte _ (Or.inr (Or.inl Hr.st)), Hr.sm, (hp r (by omega)).2.1]
  rw [hbyte]
  unfold lrecD entOf
  by_cases c : r < 72
  · have Hr := H r (by omega)
    obtain ⟨a, -, m⟩ := hp r (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true c), Hr.st, Hr.seg, Hr.q, a, m]
    simp only [show (14#5 == 15#5) = false by decide, show (14#5 == 14#5) = true by decide, Bool.true_and]
  · have e72 : r = 72 := by omega
    subst e72
    obtain ⟨a, -, m⟩ := hp 72 (by omega)
    have Hr := H 71 (by omega)
    have hseg : F.seg (t0 + 1 + 72) = 0#3 := by
      rw [show t0 + 1 + 72 = t0 + 1 + 71 + 1 by omega]
      exact hl.ent15 _ Hr.st (by rw [show t0 + 1 + 71 + 1 = t0 + 1 + 72 by omega]; exact h15)
    rw [ite_eq_right_of_eq_false _ _ (eq_false c), h15, hseg, a, m, (ll_ret hW hs t0 h h14).1]
    simp only [show (15#5 == 15#5) = true by decide, show (15#5 == 14#5) = false by decide, Bool.false_and]
    rfl

end G4

/-! ## 5. Two configurations -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV}
  {D1 D2 : SeqD} {F1 F2 : FdS} {G1 G2 : GS} {mc1 mc2 : Nat → BitVec 160} {xD1 xD2 : Nat → DInV}
  {xf1 xf2 : Nat → FInV} {E1 E2 : Nat → EIn} {M1 M2 : Sparkle.IP.PQC.Proof.MemWin.MS} {wp1 wp2 : Nat → Bool}

/-- ONE STAGE, TWO CONFIGURATIONS: equal command lists at `a1` / `a2`, no `LD_L` / `L_S` cycle up to the entry steps
    `t1` / `t2`, and equal blocks give equal command lists after the two `L_S` cycles. -/
theorem lcmds_stage (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2)
    (l1 : LFeed W1 D1 F1 G1 mc1 xD1 xf1 lx1) (l2 : LFeed W2 D2 F2 G2 mc2 xD2 xf2 lx2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2)
    (b1 : ∀ t, lr_stR (LR lx1 t) ≠ 0#5 → W1.st t = 16#5) (b2 : ∀ t, lr_stR (LR lx2 t) ≠ 0#5 → W2.st t = 16#5)
    (a1 a2 t1 t2 : Nat) (ha1 : a1 ≤ t1) (ha2 : a2 ≤ t2) (heq : lcmds lx1 a1 = lcmds lx2 a2)
    (q1 : ∀ u, a1 ≤ u → u ≤ t1 → W1.st u ≠ 14#5 ∧ W1.st u ≠ 15#5)
    (q2 : ∀ u, a2 ≤ u → u ≤ t2 → W2.st u ≠ 14#5 ∧ W2.st u ≠ 15#5)
    (e1 : W1.st (t1 + 1) = 14#5) (e2 : W2.st (t2 + 1) = 14#5) (hblk : lblk lx1 t1 = lblk lx2 t2) :
    lcmds lx1 (t1 + 1 + 73) = lcmds lx2 (t2 + 1 + 73) := by
  have c1 := lcmds_quiet h1 l1 b1 a1 (t1 + 1 - a1) (fun m hm => q1 (a1 + m) (by omega) (by omega))
  have c2 := lcmds_quiet h2 l2 b2 a2 (t2 + 1 - a2) (fun m hm => q2 (a2 + m) (by omega) (by omega))
  rw [show a1 + (t1 + 1 - a1) = t1 + 1 by omega] at c1
  rw [show a2 + (t2 + 1 - a2) = t2 + 1 by omega] at c2
  rw [(lcmds_blk h1 l1 s1 b1 t1 (q1 t1 ha1 (Nat.le_refl _)).1 e1).1,
    (lcmds_blk h2 l2 s2 b2 t2 (q2 t2 ha2 (Nat.le_refl _)).1 e2).1, c1, c2, heq, hblk]

/-- `LCmdPre` FROM EQUAL LISTS: equal command lists at `a1` / `a2` and no command of the first configuration over
    `[a1, b1)` give `LCmdPre` up to `b1` and ANY bound `b2` (LCmdExt's `lcmdpre_extend` with the quiet stretch read
    from the states). -/
theorem lcmdpre_after (h1 : SeqOK W1 kx1 lx1) (l1 : LFeed W1 D1 F1 G1 mc1 xD1 xf1 lx1)
    (b1' : ∀ t, lr_stR (LR lx1 t) ≠ 0#5 → W1.st t = 16#5) {a1 a2 b1 : Nat} (b2 : Nat)
    (heq : lcmds lx1 a1 = lcmds lx2 a2) (hq : ∀ u, a1 ≤ u → u < b1 → W1.st u ≠ 14#5 ∧ W1.st u ≠ 15#5) :
    LCmdPre lx1 lx2 b1 b2 := by
  intro T1 T2 hT1 hT2
  have p1 : lcmds lx1 T1 <+: lcmds lx1 a1 := by
    by_cases c : T1 ≤ a1
    · exact LCmdExt.lcmds_le lx1 c
    · have := lcmds_quiet h1 l1 b1' a1 (T1 - a1) (fun m hm => hq (a1 + m) (by omega) (by omega))
      rw [Nat.add_sub_cancel' (by omega)] at this; rw [this]; exact List.prefix_refl _
  by_cases c2 : T2 ≤ a2
  · exact List.prefix_or_prefix_of_prefix p1 (heq ▸ LCmdExt.lcmds_le lx2 c2)
  · exact Or.inl (p1.trans (heq ▸ LCmdExt.lcmds_le lx2 (by omega)))

end Two

end Sparkle.IP.PQC.Proof.LayFeed

#print axioms Sparkle.IP.PQC.Proof.LayFeed.idle_noreq
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lxn_idle
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lisCmd_feed
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lcmds_step
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lcmds_quiet
#print axioms Sparkle.IP.PQC.Proof.LayFeed.w_into14
#print axioms Sparkle.IP.PQC.Proof.LayFeed.w_into15
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lcmds_blk
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lblk_data
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lcmds_stage
#print axioms Sparkle.IP.PQC.Proof.LayFeed.lcmdpre_after
