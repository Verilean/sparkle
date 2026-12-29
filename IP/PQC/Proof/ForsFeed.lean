/-
  IP.PQC.Proof.ForsFeed — FORS IN THE SEQUENCER and FORS's idle commands (`FCmdPre`) DERIVED from the feeder, for ANY
  sequencer whose FORS unit is started, read and fed the way the generated top does it
  (notes/pqc/shared-sponge.md, section 15.25).

  1. THE READ CONDITION `FOK W xf`: FORS's `start` is `F_S` (state 10) and the sequencer's `fors.done` input `fd` is
     the `doneR` register of the FORS run on `xf` (the top: `top_fOK`, TopForsFeed). `fors_inv`: with FORS's run
     contract (quiet port), outside `F_W` (11) FORS is idle; in `F_W` it is busy or shows `done` (a FORS run leaves
     its busy states only through `FE`, which sets `doneR`: `f_busy_idle`).
  2. THE FEEDER CONDITION `FFeed W E xf F G xD` (`F` the digest feeder's signals `FdS` of DigFeed: segment / byte
     counters, `pP`, the key buffer `bM`; `G` the FORS-side signals `GS`: the seed buffer pointer `sP` and contents
     `sM`, the index shift register `idx`, the latched settings `nT`, `h`; `xD` the digest's input stream, whose state
     gives the digest outputs): `loadEn` = `LD_F` (6), `loadIdxEn` = `LD_I` (9), `loadIdx` = `idx[175:166]`,
     `treeIn` / `leafIn` = the digest's `tree0` / `leaf0` (as functions of the digest state, `dTreeS` / `dLeafS`),
     `nTIn` = `nT`; `nT` / `h` latched at an accepted sign command from the external offer; `idx` cleared at `SWP`,
     loaded with the digest's 176 index bits at `D_W` with `found`, shifted by 10 in `LD_I`, held otherwise; the step
     end in `LD_F` / `LD_I` (segment ends 19 / 31 and 16); the `LD_D -> LD_F` step restarts the counters and leaves
     `pP`, `sP`, `bM`, `sM` unchanged; in `LD_F` `pP` advances (mod 20) in segment 0, `sP` (+1) in segment 1, the
     memories are not written; and the byte loaded at a cycle in `LD_F` is the registered read (contents before the
     previous cycle's write) of `bM` at `pP + 32` (segment 0) or `sM` at `sP` (segment 1).
  3. ONE `LD_F` PHASE (`lf_run`, `lf_byte`): 52 cycles, the bytes are `fwinAt` (the contents at the entry: 20 bytes of
     `bM` from `pP + 32`, 32 bytes of `sM` from `sP`). ONE `LD_I` PHASE (`li_run`, `li_idx`): 17 cycles, the indices
     are the 10-bit chunks of the digest's index bits at the `D_W -> LD_I` step, then `F_S` with the digest's
     `tree0` / `leaf0` (held: the digest is idle and given no command) and `nT`.
  4. THE COMMAND LIST (`fcmds_pre_blocks`): `fcmds xf T` is a prefix of the concatenation of the blocks of the FORS
     phases entered before `T` (`pent`: the `LD_D -> LD_F` and `D_W -> LD_I` steps; an `LD_F` block is its 52 loads,
     an `LD_I` block its 17 index loads and the start).
  5. THE PHASE KINDS (`pkind_bout`): the kinds of the phase entries are a function of the digest's outcome list
     (`boutS 8`: found -> an `LD_I` follows the attempt's `LD_F`) and of whether an attempt is pending.
  6. MAIN (`fcmdpre_feed`): two configurations with `SeqOK`, `FOK`, `FFeed`, FORS run contracts, `BPre8` up to the
     bounds and `FBlkPre` (the blocks of the phase entries with the same index before the bounds are equal) give
     `FCmdPre xf1 xf2 B1 B2`.
-/
import IP.PQC.Proof.DigFeed
import IP.PQC.Proof.ForsLoc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsFeed

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.ForsSplit (fP R fr_stR fn_stR fr_doneR fn_doneR fl_isFE fcmds fIsCmd FRunOK fReq InvF
  run_invF fr_stR_fP fr_doneR_fP)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre)
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK DR ite_split)
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 wr itn w_st5 w_st6 w_into6 sgn_off acc_le compat_of_pre idx_of_compat
  compat_of_idx compat_flatten)

/-! ## 1. FORS read by the sequencer -/

/-- THE READ CONDITION: FORS is started at `F_S` (10) and the sequencer's `fd` is FORS's `doneR`. -/
structure FOK (W : SeqW) (xf : Nat → FInV) : Prop where
  start : ∀ t, (xf t).start = (W.st t == 10#5)
  fd : ∀ t, W.fd t = fr_doneR (R xf t)

open Sparkle.IP.PQC.Proof.ForsSplit in
/-- An idle FORS goes to `SC_L` on `start` and stays idle otherwise. -/
theorem f_st_idle (s : FSt) (x : FInV) (h : fr_stR s = 0#6) : fn_stR s x = (if x.start then 1#6 else 0#6) := by
  cases hs : x.start <;>
  simp [fn_stR, vmux, fl_isIDLE, fl_isSC_L, fl_isSC_W, fl_isSC_D, fl_isJ, fl_isCS_L, fl_isCS_W, fl_isCS_D, fl_isWS_L,
    fl_isWS_W, fl_isWS_D, fl_isLF_L, fl_isLF_W, fl_isLF_D, fl_isEV, fl_isPW_L, fl_isPW_W, fl_isPW_D, fl_isEV2,
    fl_isND_L, fl_isND_W, fl_isND_D, fl_isSP_L, fl_isSP_W, fl_isSP_D, fl_isNX, fl_isRW_L, fl_isRW_W, fl_isRW_D,
    fl_isTN, fl_isRT_L, fl_isRT_W, fl_isRT_D, fl_isFE, h, hs]

open Sparkle.IP.PQC.Proof.ForsSplit in
/-- A busy FORS becomes idle only from `FE`, which sets `doneR`. -/
theorem f_busy_idle (s : FSt) (x : FInV) (h : fr_stR s ≠ 0#6) (h0 : fn_stR s x = 0#6) : fn_doneR s x = true := by
  show fl_isFE s = true
  unfold fn_stR at h0
  simp only [vmux] at h0
  iterate 40 (rcases ite_split h0 with ⟨hc, h0⟩ | ⟨-, h0⟩ <;>
    try (first | exact absurd h0 (by decide) | exact hc))
  exact absurd h0 h

theorem stNext_11_in (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 11#5) : s = 10#5 ∨ s = 11#5 := by
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simpa using hc)))
  exact Or.inr hx

theorem stNext11 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 11#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if fd then 12#5 else 11#5) := by
  cases fd <;> rfl

theorem stNext10 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 10#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = 11#5 := rfl

theorem stNext9 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 9#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 10#5 else 9#5) := by
  cases se <;> rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {xf : Nat → FInV}

theorem w_st11 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 11#5) :
    W.st (t + 1) = (if W.fd t then 12#5 else 11#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext11]
theorem w_st10 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 10#5) : W.st (t + 1) = 11#5 := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext10]
theorem w_st9 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 9#5) : W.st (t + 1) = (if W.se t then 10#5 else 9#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext9]
theorem w_into11 (hW : SeqOK W kx lx) (t : Nat) (hn : W.st t ≠ 11#5) (h : W.st (t + 1) = 11#5) : W.st t = 10#5 := by
  rw [hW.step] at h
  rcases stNext_11_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with e | e
  · exact e
  · exact absurd e hn

/-- FORS IN THE SEQUENCER: outside `F_W` FORS is idle; in `F_W` it is busy or shows `done`. -/
theorem fors_inv (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false) :
    ∀ t, (W.st t ≠ 11#5 → fr_stR (R xf t) = 0#6) ∧ (W.st t = 11#5 → fr_stR (R xf t) ≠ 0#6 ∨ W.fd t = true)
  | 0 => ⟨fun _ => rfl, fun e => by rw [hW.st0] at e; exact absurd e (by decide)⟩
  | t + 1 => by
    obtain ⟨iA, iB⟩ := fors_inv hW hf hq t
    have hstep : R xf (t + 1) = fP (R xf t) (xf t) := rfl
    refine ⟨fun hn => ?_, fun h11 => ?_⟩
    · by_cases ht : W.st t = 11#5
      · have hx := w_st11 hW t ht
        have hfd : W.fd t = true := by
          cases c : W.fd t
          · rw [c] at hx; exact absurd hx (by simpa using hn)
          · rfl
        have i0 : fr_stR (R xf t) = 0#6 := (run_invF xf hq t).dn (by rw [← hf.fd]; exact hfd)
        rw [hstep, fr_stR_fP, f_st_idle _ _ i0, hf.start t, ht]; rfl
      · have i0 := iA ht
        have n10 : W.st t ≠ 10#5 := fun e => hn (w_st10 hW t e)
        rw [hstep, fr_stR_fP, f_st_idle _ _ i0, hf.start t]
        simp [n10]
    · by_cases ht : W.st t = 11#5
      · have hx := w_st11 hW t ht
        have hfd : W.fd t = false := by
          cases c : W.fd t
          · rfl
          · rw [c, h11] at hx; exact absurd hx (by decide)
        have hb : fr_stR (R xf t) ≠ 0#6 := by
          rcases iB ht with q | q
          · exact q
          · rw [hfd] at q; exact absurd q (by decide)
        by_cases h0 : fr_stR (R xf (t + 1)) = 0#6
        · right
          rw [hf.fd, hstep, fr_doneR_fP]
          rw [hstep, fr_stR_fP] at h0
          exact f_busy_idle _ _ hb h0
        · exact Or.inl h0
      · have h10 := w_into11 hW t ht h11
        left
        rw [hstep, fr_stR_fP, f_st_idle _ _ (iA ht), hf.start t, h10]; decide

end G

/-! ## 2. The digest's outputs as functions of its state, the FORS-side signals and the feeder condition -/

open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt dPhi dSt dLaunch dOpRun Sim RunOK acc_step clrDone)
open Sparkle.IP.PQC.Proof.DigRun (dFo dFa)

/-- The digest's register `dR` (216 bits). -/
abbrev dDRS (s : DSt) : BitVec 216 := s.L.2.2.2.2.2.2.2.2.1
/-- The digest's `idxNow`, `bitsAll` and its outputs `tree0`, `leaf0`, `bitHi ++ bitMid ++ bitLo` (the generated lets,
    as functions of the state). -/
def idxNowS (s : DSt) : BitVec 30 := (dDRS s).extractLsb' 8 25 ++ (dDRS s).extractLsb' 0 5
def bitsAllS (s : DSt) : BitVec 176 := (dDRS s).extractLsb' 40 176
def dTreeS (s : DSt) : BitVec 25 := if dFo s then (idxNowS s).extractLsb' 5 25 else 0#25
def dLeafS (s : DSt) : BitVec 5 := if dFo s then (idxNowS s).extractLsb' 0 5 else 0#5
def dBitsS (s : DSt) : BitVec 176 :=
  ((if dFo s then (bitsAllS s).extractLsb' 112 64 else 0#64) ++ (if dFo s then (bitsAllS s).extractLsb' 48 64 else 0#64))
    ++ (if dFo s then (bitsAllS s).extractLsb' 0 48 else 0#48)

/-- The FORS-side signals of one configuration: the seed buffer pointer `sP` and contents `sM`, the index shift
    register `idx`, the latched settings `nT`, `h`. -/
structure GS where
  sP : Nat → BitVec 5
  sM : Nat → BitVec 7 → BitVec 8
  idx : Nat → BitVec 176
  nT : Nat → BitVec 5
  h : Nat → BitVec 5

/-- The last byte index of each `LD_F` segment (the generated `segLastV` in state 6). -/
def lvF (s : BitVec 3) : BitVec 8 := if s == 0#3 then 19#8 else if s == 1#3 then 31#8 else 0#8

/-- The last index of the `LD_I` segment (the generated `segLastV` in state 9). -/
def lvI (s : BitVec 3) : BitVec 8 := if s == 0#3 then 16#8 else 0#8

/-- The byte FORS is fed in segment `s` (the generated `forsByte`: `bMem` at `pP + 32` in segment 0, `sMem` at `sP`
    otherwise). -/
def fbyteOf (s : BitVec 3) (p q : BitVec 5) (B S : BitVec 7 → BitVec 8) : BitVec 8 :=
  if s == 0#3 then B ((0#2 ++ p) + 32#7) else S (0#2 ++ q)

/-- The shift of the index register in `LD_I`. -/
def shl10 (v : BitVec 176) : BitVec 176 := v.extractLsb' 0 166 ++ 0#10

/-- THE FORS FEEDER CONDITION (see the header, item 2). -/
structure FFeed (W : SeqW) (E : Nat → EIn) (xf : Nat → FInV) (F : FdS) (G : GS) (xD : Nat → DInV) : Prop where
  ld : ∀ t, (xf t).loadEn = (W.st t == 6#5)
  li : ∀ t, (xf t).loadIdxEn = (W.st t == 9#5)
  ix : ∀ t, (xf t).loadIdx = (G.idx t).extractLsb' 166 10
  tr : ∀ t, (xf t).treeIn = 0#39 ++ dTreeS (DR xD t)
  lf : ∀ t, (xf t).leafIn = 0#27 ++ dLeafS (DR xD t)
  nt : ∀ t, (xf t).nTIn = G.nT t
  nts : ∀ t, G.nT (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).nT else G.nT t)
  hs : ∀ t, G.h (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).h else G.h t)
  idxs : ∀ t, G.idx (t + 1) = (if W.st t == 0#5 then 0#176 else if (W.st t == 8#5 && W.df t) then dBitsS (DR xD t)
    else if W.st t == 9#5 then shl10 (G.idx t) else G.idx t)
  se6 : ∀ t, W.st t = 6#5 → W.se t = ((F.c t == lvF (F.seg t)) && (F.seg t == 1#3))
  se9 : ∀ t, W.st t = 9#5 → W.se t = ((F.c t == 16#8) && (F.seg t == 0#3))
  ent6 : ∀ t, W.st t = 5#5 → W.st (t + 1) = 6#5 →
    F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8 ∧ F.pP (t + 1) = F.pP t ∧ G.sP (t + 1) = G.sP t ∧
    F.bM (t + 1) = F.bM t ∧ G.sM (t + 1) = G.sM t
  run6 : ∀ t, W.st t = 6#5 → W.st (t + 1) = 6#5 →
    F.c (t + 1) = (if F.c t == lvF (F.seg t) then 0#8 else F.c t + 1#8) ∧
    F.seg (t + 1) = (if F.c t == lvF (F.seg t) then F.seg t + 1#3 else F.seg t) ∧
    F.pP (t + 1) = (if F.seg t == 0#3 then inc20 (F.pP t) else F.pP t) ∧
    G.sP (t + 1) = (if F.seg t == 1#3 then G.sP t + 1#5 else G.sP t) ∧
    F.bM (t + 1) = F.bM t ∧ G.sM (t + 1) = G.sM t
  ent9 : ∀ t, W.st t = 8#5 → W.st (t + 1) = 9#5 → F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8
  run9 : ∀ t, W.st t = 9#5 → W.st (t + 1) = 9#5 →
    F.c (t + 1) = (if F.c t == lvI (F.seg t) then 0#8 else F.c t + 1#8) ∧
    F.seg (t + 1) = (if F.c t == lvI (F.seg t) then F.seg t + 1#3 else F.seg t)
  byte6 : ∀ t, W.st (t + 1) = 6#5 → (W.st t = 5#5 ∨ W.st t = 6#5) →
    (xf (t + 1)).loadData = fbyteOf (F.seg (t + 1)) (F.pP (t + 1)) (G.sP (t + 1)) (F.bM t) (G.sM t)

/-! ## 3. FORS's idle commands are the cycles in `LD_F`, `LD_I`, `F_S` -/

/-- A load, an index load and a start command as FORS records them (`cmdX`). -/
def fldC (b : BitVec 8) : FInV := ⟨false, true, b, false, 0#10, 0#64, 0#32, 0#5, 0#12, false, false, 0#8, false⟩
def fliC (i : BitVec 10) : FInV := ⟨false, false, 0#8, true, i, 0#64, 0#32, 0#5, 0#12, false, false, 0#8, false⟩
def fstC (tr : BitVec 64) (lf : BitVec 32) (n : BitVec 5) : FInV :=
  ⟨true, false, 0#8, false, 0#10, tr, lf, n, 0#12, false, false, 0#8, false⟩

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {xf : Nat → FInV} {F : FdS} {G : GS}
  {xD : Nat → DInV}

theorem fisCmd_feed (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (hg : FFeed W E xf F G xD) (t : Nat) : fIsCmd xf t = ((W.st t == 6#5 || W.st t == 9#5) || W.st t == 10#5) := by
  unfold fIsCmd
  rw [hf.start t, hg.ld t, hg.li t]
  by_cases h : ((W.st t == 6#5 || W.st t == 9#5) || W.st t == 10#5) = true
  · have h11 : W.st t ≠ 11#5 := by
      intro e; rw [e] at h; exact absurd h (by decide)
    rw [(fors_inv hW hf hq t).1 h11]
    revert h; cases W.st t == 6#5 <;> cases W.st t == 9#5 <;> cases W.st t == 10#5 <;> decide
  · simp only [Bool.not_eq_true] at h
    rw [h]
    revert h; cases W.st t == 6#5 <;> cases W.st t == 9#5 <;> cases W.st t == 10#5 <;> simp

theorem fcmds_step (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (hg : FFeed W E xf F G xD) (T : Nat) :
    fcmds xf (T + 1) = fcmds xf T ++
      (if W.st T = 6#5 then [fldC (xf T).loadData] else if W.st T = 9#5 then [fliC (xf T).loadIdx]
       else if W.st T = 10#5 then [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] else []) := by
  unfold fcmds
  rw [acc_step, ← fcmds, fisCmd_feed hW hf hq hg]
  congr 1
  have hs := hf.start T
  have hl := hg.ld T
  have hi := hg.li T
  by_cases h6 : W.st T = 6#5
  · rw [h6] at hs hl hi
    simp at hs hl hi
    simp [h6, Sparkle.IP.PQC.Proof.ForsSplit.cmdX, fldC, hs, hl, hi]
  · by_cases h9 : W.st T = 9#5
    · rw [h9] at hs hl hi
      simp at hs hl hi
      simp [h9, Sparkle.IP.PQC.Proof.ForsSplit.cmdX, fliC, hs, hl, hi]
    · by_cases h10 : W.st T = 10#5
      · rw [h10] at hs hl hi
        simp at hs hl hi
        simp [h10, Sparkle.IP.PQC.Proof.ForsSplit.cmdX, fstC, hs, hl, hi]
      · simp [h6, h9, h10]

end G

/-! ## 4. One `LD_F` phase and one `LD_I` phase in closed form -/

/-- The segment / byte counters `r` cycles after an `LD_F` entry. -/
def segF (r : Nat) : BitVec 3 := if r < 20 then 0#3 else 1#3
def cF (r : Nat) : BitVec 8 := BitVec.ofNat 8 (if r < 20 then r else r - 20)
/-- The pointers `r` cycles after an `LD_F` entry at `u`. -/
def pPF (F : FdS) (u r : Nat) : BitVec 5 := itn inc20 (min r 20) (F.pP u)
def sPF (G : GS) (u r : Nat) : BitVec 5 := G.sP u + BitVec.ofNat 5 (r - 20)
/-- THE `LD_F` WINDOW: the byte at offset `r` of the phase entered at `u`, from the contents AT THE ENTRY. -/
def fwinAt (F : FdS) (G : GS) (u r : Nat) : BitVec 8 :=
  fbyteOf (segF r) (pPF F u r) (sPF G u r) (F.bM u) (G.sM u)
def fwinL (F : FdS) (G : GS) (u : Nat) : List (BitVec 8) := (List.range 52).map (fwinAt F G u)

theorem segF_step : ∀ r : Fin 51,
    (if cF r.1 == lvF (segF r.1) then segF r.1 + 1#3 else segF r.1) = segF (r.1 + 1) ∧
    (if cF r.1 == lvF (segF r.1) then 0#8 else cF r.1 + 1#8) = cF (r.1 + 1) ∧
    ((cF r.1 == lvF (segF r.1)) && (segF r.1 == 1#3)) = false := by
  decide +kernel

theorem segF_end : ((cF 51 == lvF (segF 51)) && (segF 51 == 1#3)) = true := by decide +kernel

theorem segF_0 (r : Nat) : (segF r == 0#3) = decide (r < 20) := by
  unfold segF; by_cases h : r < 20 <;> simp [h]
theorem segF_1 (r : Nat) : (segF r == 1#3) = decide (20 ≤ r) := by
  unfold segF; by_cases h : r < 20 <;> simp [h] <;> omega

/-- The run invariant of an `LD_F` phase entered at `u`. -/
structure RunF (W : SeqW) (F : FdS) (G : GS) (u r : Nat) : Prop where
  st : W.st (u + r) = 6#5
  seg : F.seg (u + r) = segF r
  c : F.c (u + r) = cF r
  p : F.pP (u + r) = pPF F u r
  q : G.sP (u + r) = sPF G u r
  bm : F.bM (u + r) = F.bM u
  sm : G.sM (u + r) = G.sM u

/-- The counters `r` cycles after an `LD_I` entry, the index register, the setting. -/
structure RunI (W : SeqW) (F : FdS) (G : GS) (u r : Nat) : Prop where
  st : W.st (u + r) = 9#5
  seg : F.seg (u + r) = 0#3
  c : F.c (u + r) = BitVec.ofNat 8 r
  ix : G.idx (u + r) = itn shl10 r (G.idx u)
  nt : G.nT (u + r) = G.nT u

theorem c16 : ∀ r : Fin 16, (BitVec.ofNat 8 r.1 == 16#8) = false ∧ BitVec.ofNat 8 r.1 + 1#8 = BitVec.ofNat 8 (r.1 + 1) := by
  decide +kernel

theorem stNext_9_in (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 9#5) : s = 8#5 ∨ s = 9#5 := by
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simpa using hc) | (left; simp at hc; exact hc.1)))
  exact Or.inr hx

theorem stNext_10_in (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 10#5) : s = 9#5 ∨ s = 10#5 := by
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simpa using hc) | (left; simp at hc; exact hc.1)))
  exact Or.inr hx

theorem stNext8' (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 8#5 sw false false false false false kd se df dfl fd cp ld lf l2 false =
      (if df then 9#5 else if dfl then 19#5 else 8#5) := by
  cases df <;> cases dfl <;> rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {xf : Nat → FInV} {F : FdS} {G : GS}
  {xD : Nat → DInV}

theorem w_into9 (hW : SeqOK W kx lx) (t : Nat) (h : W.st (t + 1) = 9#5) : W.st t = 8#5 ∨ W.st t = 9#5 := by
  rw [hW.step] at h; exact stNext_9_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
theorem w_into10 (hW : SeqOK W kx lx) (t : Nat) (h : W.st (t + 1) = 10#5) : W.st t = 9#5 := by
  have h' := h
  rw [hW.step] at h
  rcases stNext_10_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with e | e
  · exact e
  · rw [w_st10 hW t e] at h'; exact absurd h' (by decide)
theorem w_st8 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 8#5) :
    W.st (t + 1) = (if W.df t then 9#5 else if W.dfl t then 19#5 else 8#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext8']

theorem lf_run0 (hg : FFeed W E xf F G xD) (t0 : Nat) (h5 : W.st t0 = 5#5) (h6 : W.st (t0 + 1) = 6#5) :
    RunF W F G (t0 + 1) 0 := by
  obtain ⟨a, b, -, -, -, -⟩ := hg.ent6 t0 h5 h6
  exact ⟨h6, a, b, by simp [pPF, itn], by simp [sPF], rfl, rfl⟩

theorem lf_step (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (u r : Nat) (hr : r < 51) (H : RunF W F G u r) :
    RunF W F G u (r + 1) := by
  have hse : W.se (u + r) = false := by
    rw [hg.se6 _ H.st, H.c, H.seg]; exact (segF_step ⟨r, hr⟩).2.2
  have hs1 : W.st (u + r + 1) = 6#5 := by rw [w_st6 hW _ H.st, hse]; rfl
  obtain ⟨ec, es, ep, eq, eb, esm⟩ := hg.run6 _ H.st hs1
  rw [H.c, H.seg] at ec es
  rw [H.seg] at ep eq
  rw [(segF_step ⟨r, hr⟩).1] at es
  rw [(segF_step ⟨r, hr⟩).2.1] at ec
  have e : u + (r + 1) = u + r + 1 := by omega
  refine ⟨by rw [e]; exact hs1, by rw [e]; exact es, by rw [e]; exact ec, ?_, ?_, by rw [e, eb, H.bm],
    by rw [e, esm, H.sm]⟩ <;> rw [e]
  · rw [ep, H.p, segF_0]
    by_cases h : r < 20
    · simp only [h, decide_true, ite_true, pPF, show min (r + 1) 20 = min r 20 + 1 by omega]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      unfold pPF; rw [show min (r + 1) 20 = min r 20 by omega]
  · rw [eq, H.q, segF_1]
    by_cases h : 20 ≤ r
    · simp only [h, decide_true, ite_true, sPF]
      rw [show r + 1 - 20 = (r - 20) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      unfold sPF; rw [show r + 1 - 20 = r - 20 by omega]

/-- ONE `LD_F` PHASE: from the entry `t0 + 1` (`LD_D -> LD_F` at `t0`), 52 cycles in `LD_F`, then `D_S`. -/
theorem lf_run (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (t0 : Nat) (h5 : W.st t0 = 5#5)
    (h6 : W.st (t0 + 1) = 6#5) : (∀ r, r ≤ 51 → RunF W F G (t0 + 1) r) ∧ W.st (t0 + 1 + 52) = 7#5 := by
  have H : ∀ r, r ≤ 51 → RunF W F G (t0 + 1) r := by
    intro r
    induction r with
    | zero => intro _; exact lf_run0 hg t0 h5 h6
    | succ r ih => intro hr; exact lf_step hW hg _ r (by omega) (ih (by omega))
  refine ⟨H, ?_⟩
  have H1 := H 51 (by omega)
  have hse : W.se (t0 + 1 + 51) = true := by rw [hg.se6 _ H1.st, H1.c, H1.seg]; exact segF_end
  rw [show t0 + 1 + 52 = t0 + 1 + 51 + 1 by omega, w_st6 hW _ H1.st, hse]; rfl

/-- THE BYTE FORS LOADS at offset `r` of an `LD_F` phase is the window byte (contents at the entry). -/
theorem lf_byte (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (t0 : Nat) (h5 : W.st t0 = 5#5)
    (h6 : W.st (t0 + 1) = 6#5) (r : Nat) (hr : r ≤ 51) : (xf (t0 + 1 + r)).loadData = fwinAt F G (t0 + 1) r := by
  obtain ⟨H, -⟩ := lf_run hW hg t0 h5 h6
  cases r with
  | zero =>
    obtain ⟨a, b, cp, cs, cb, csm⟩ := hg.ent6 t0 h5 h6
    have H0 := H 0 (by omega)
    rw [Nat.add_zero, hg.byte6 t0 h6 (Or.inl h5), ← cb, ← csm]
    have e0 := H0.seg; have e1 := H0.p; have e2 := H0.q
    rw [Nat.add_zero] at e0 e1 e2
    rw [e0, e1, e2]; rfl
  | succ r =>
    have Hr := H r (by omega)
    have Hr1 := H (r + 1) hr
    have hs : W.st (t0 + 1 + r + 1) = 6#5 := by
      have := Hr1.st; rwa [show t0 + 1 + (r + 1) = t0 + 1 + r + 1 by omega] at this
    rw [show t0 + 1 + (r + 1) = t0 + 1 + r + 1 by omega, hg.byte6 _ hs (Or.inr Hr.st), Hr.bm, Hr.sm]
    rw [show t0 + 1 + r + 1 = t0 + 1 + (r + 1) by omega, Hr1.seg, Hr1.p, Hr1.q]; rfl

theorem li_run0 (hg : FFeed W E xf F G xD) (t0 : Nat) (h8 : W.st t0 = 8#5) (h9 : W.st (t0 + 1) = 9#5) :
    RunI W F G (t0 + 1) 0 := by
  obtain ⟨a, b⟩ := hg.ent9 t0 h8 h9
  exact ⟨h9, a, b, rfl, rfl⟩

theorem li_step (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (u r : Nat) (hr : r < 16) (H : RunI W F G u r) :
    RunI W F G u (r + 1) := by
  have hse : W.se (u + r) = false := by
    rw [hg.se9 _ H.st, H.c, H.seg, (c16 ⟨r, hr⟩).1]; rfl
  have hs1 : W.st (u + r + 1) = 9#5 := by rw [w_st9 hW _ H.st, hse]; rfl
  obtain ⟨ec, es⟩ := hg.run9 _ H.st hs1
  rw [H.c, H.seg, show lvI 0#3 = 16#8 from rfl, (c16 ⟨r, hr⟩).1] at ec es
  have e : u + (r + 1) = u + r + 1 := by omega
  refine ⟨by rw [e]; exact hs1, by rw [e, es]; rfl, by rw [e, ec, (c16 ⟨r, hr⟩).2]; rfl, ?_, ?_⟩ <;> rw [e]
  · rw [hg.idxs, H.ix]
    have a0 : (W.st (u + r) == 0#5) = false := by rw [H.st]; decide
    have a8 : (W.st (u + r) == 8#5) = false := by rw [H.st]; decide
    rw [a0, a8, H.st]; rfl
  · rw [hg.nts, sgn_off hW _ (by rw [H.st]; decide)]; exact H.nt

/-- ONE `LD_I` PHASE: from the entry `t0 + 1` (`D_W -> LD_I` at `t0`), 17 cycles in `LD_I`, then `F_S`. -/
theorem li_run (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (t0 : Nat) (h8 : W.st t0 = 8#5)
    (h9 : W.st (t0 + 1) = 9#5) : (∀ r, r ≤ 16 → RunI W F G (t0 + 1) r) ∧ W.st (t0 + 1 + 17) = 10#5 := by
  have H : ∀ r, r ≤ 16 → RunI W F G (t0 + 1) r := by
    intro r
    induction r with
    | zero => intro _; exact li_run0 hg t0 h8 h9
    | succ r ih => intro hr; exact li_step hW hg _ r (by omega) (ih (by omega))
  refine ⟨H, ?_⟩
  have H1 := H 16 (by omega)
  have hse : W.se (t0 + 1 + 16) = true := by rw [hg.se9 _ H1.st, H1.c, H1.seg]; decide
  rw [show t0 + 1 + 17 = t0 + 1 + 16 + 1 by omega, w_st9 hW _ H1.st, hse]; rfl

/-- At an `LD_I` entry the index register holds the digest's index bits at the `D_W -> LD_I` step. -/
theorem li_idx0 (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (t0 : Nat) (h8 : W.st t0 = 8#5)
    (h9 : W.st (t0 + 1) = 9#5) : G.idx (t0 + 1) = dBitsS (DR xD t0) := by
  have hdf : W.df t0 = true := by
    have := w_st8 hW t0 h8
    rw [h9] at this
    cases c : W.df t0
    · rw [c] at this; revert this; cases W.dfl t0 <;> decide
    · rfl
  rw [hg.idxs, h8, hdf]; rfl

end G

/-! ## 5. The digest held from its found exit to `F_S` -/

theorem sim_fo {s s' : DSt} (h : Sim s s') : dFo s = dFo s' := by
  have := congrArg (fun L => L.2.2.2.2.2.2.2.2.2.2.2.2.1) h.1; exact this
theorem sim_dr {s s' : DSt} (h : Sim s s') : dDRS s = dDRS s' := by
  have := congrArg (fun L => L.2.2.2.2.2.2.2.2.1) h.1; exact this
theorem sim_outs {s s' : DSt} (h : Sim s s') :
    dTreeS s = dTreeS s' ∧ dLeafS s = dLeafS s' ∧ dBitsS s = dBitsS s' := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dTreeS, dLeafS, dBitsS, idxNowS, bitsAllS, sim_fo h, sim_dr h]

open Sparkle.IP.PQC.Proof.DigestModel (sim_trans sim_ctl d_idle_hold) in
/-- An idle digest given no command keeps its state (up to the read latch and the `done` pulse). -/
theorem dig_hold {xD : Nat → DInV} {F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}
    (ok : RunOK xD F') (a : Nat) (h0 : dSt (DR xD a) = 0#3) :
    ∀ n, (∀ j, j < n → (xD (a + j)).start = false ∧ (xD (a + j)).loadEn = false) → Sim (DR xD (a + n)) (DR xD a) := by
  intro n
  induction n with
  | zero => intro _; exact Sparkle.IP.PQC.Proof.DigestModel.sim_refl _
  | succ n ih =>
    intro h
    have e := ih (fun j hj => h j (by omega))
    have hst : dSt (DR xD (a + n)) = 0#3 := by rw [(sim_ctl e).1]; exact h0
    obtain ⟨hop, hla, hdn⟩ := Sparkle.IP.PQC.Proof.DigRun.d_idle_q ok (a + n) hst
    have hov := (ok.quiet _ hop).1
    obtain ⟨hs, hl⟩ := h n (by omega)
    have s1 : DR xD (a + (n + 1)) = dPhi (DR xD (a + n)) (xD (a + n)) := rfl
    rw [s1]
    exact sim_trans (d_idle_hold _ _ hst hop hla hs hl hov hdn) e

/-! ## 6. The command list: blocks of the FORS phases -/

/-- The phase entry steps: `LD_D -> LD_F` and `D_W -> LD_I` (at `t`, the phase is entered at `t + 1`). -/
def isPE (W : SeqW) (t : Nat) : Bool :=
  ((W.st t == 5#5) && (W.st (t + 1) == 6#5)) || ((W.st t == 8#5) && (W.st (t + 1) == 9#5))
def pent (W : SeqW) (T : Nat) : List Nat := acc (isPE W) id 0 T

/-- The block of an `LD_I` entry step `t0`: the 17 index loads (the digest's index bits at `t0`, 10 bits at a time) and
    the start with the digest's `tree0` / `leaf0` at `t0` and the latched `nT`. -/
def iblk (G : GS) (xD : Nat → DInV) (t0 : Nat) : List FInV :=
  (List.range 17).map (fun r => fliC ((itn shl10 r (dBitsS (DR xD t0))).extractLsb' 166 10)) ++
    [fstC (0#39 ++ dTreeS (DR xD t0)) (0#27 ++ dLeafS (DR xD t0)) (G.nT t0)]
/-- THE BLOCK of a phase entry step `t0`: the 52 window loads of an `LD_F` phase, or the `LD_I` block. -/
def fblk (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (t0 : Nat) : List FInV :=
  if W.st t0 = 5#5 then (fwinL F G (t0 + 1)).map fldC else iblk G xD t0
def FBF (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (L : List Nat) : List FInV :=
  (L.map (fblk W F G xD)).flatten

theorem FBF_snoc (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (P : List Nat) (t0 : Nat) :
    FBF W F G xD (P ++ [t0]) = FBF W F G xD P ++ fblk W F G xD t0 := by
  simp [FBF]

theorem fblkF_take_succ (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (t0 r : Nat) (h5 : W.st t0 = 5#5)
    (hr : r < 52) :
    (fblk W F G xD t0).take r ++ [fldC (fwinAt F G (t0 + 1) r)] = (fblk W F G xD t0).take (r + 1) := by
  rw [List.take_succ]
  congr 1
  have : (fblk W F G xD t0)[r]? = some (fldC (fwinAt F G (t0 + 1) r)) := by
    simp [fblk, h5, fwinL, List.getElem?_range hr]
  rw [this]; rfl

theorem fblkF_all (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (t0 : Nat) (h5 : W.st t0 = 5#5) :
    (fblk W F G xD t0).take 52 = fblk W F G xD t0 :=
  List.take_of_length_le (by simp [fblk, h5, fwinL])

theorem iblk_take_succ (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (t0 r : Nat) (h8 : W.st t0 = 8#5)
    (hr : r < 17) :
    (fblk W F G xD t0).take r ++ [fliC ((itn shl10 r (dBitsS (DR xD t0))).extractLsb' 166 10)] =
      (fblk W F G xD t0).take (r + 1) := by
  rw [List.take_succ]
  congr 1
  have h5 : W.st t0 ≠ 5#5 := by rw [h8]; decide
  have : (fblk W F G xD t0)[r]? = some (fliC ((itn shl10 r (dBitsS (DR xD t0))).extractLsb' 166 10)) := by
    simp only [fblk, h5, ite_false, iblk]
    rw [List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_range hr]
  rw [this]; rfl

theorem iblk_all (W : SeqW) (F : FdS) (G : GS) (xD : Nat → DInV) (t0 : Nat) (h8 : W.st t0 = 8#5) :
    (fblk W F G xD t0).take 17 ++ [fstC (0#39 ++ dTreeS (DR xD t0)) (0#27 ++ dLeafS (DR xD t0)) (G.nT t0)] =
      fblk W F G xD t0 := by
  have h5 : W.st t0 ≠ 5#5 := by rw [h8]; decide
  simp only [fblk, h5, ite_false, iblk]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem pent_step (W : SeqW) (T : Nat) : pent W (T + 1) = pent W T ++ (if isPE W T then [T] else []) := by
  unfold pent; rw [acc_step]; rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {xf : Nat → FInV} {F : FdS} {G : GS}
  {xD : Nat → DInV} {F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE START AT `F_S`: `t0 + 18` after an `LD_I` entry step `t0`, FORS is started with the digest's `tree0` / `leaf0`
    AT `t0` (the digest is idle and given no command in between) and the setting latched at `t0`. -/
theorem fs_cmd (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (hd : DigOK W xD)
    (hdl : ∀ t, (xD t).loadEn = (W.st t == 5#5)) (okd : RunOK xD F') (t0 : Nat) (h8 : W.st t0 = 8#5)
    (h9 : W.st (t0 + 1) = 9#5) :
    W.st (t0 + 18) = 10#5 ∧ (xf (t0 + 18)).treeIn = 0#39 ++ dTreeS (DR xD t0) ∧
    (xf (t0 + 18)).leafIn = 0#27 ++ dLeafS (DR xD t0) ∧ (xf (t0 + 18)).nTIn = G.nT t0 := by
  obtain ⟨H, h10⟩ := li_run hW hg t0 h8 h9
  have h10' : W.st (t0 + 18) = 10#5 := by rw [show t0 + 18 = t0 + 1 + 17 by omega]; exact h10
  -- the digest is idle at the exit
  have hdf : W.df t0 = true := by
    have := w_st8 hW t0 h8
    rw [h9] at this
    cases c : W.df t0
    · rw [c] at this; revert this; cases W.dfl t0 <;> decide
    · rfl
  have hi0 : dSt (DR xD t0) = 0#3 := by
    apply Classical.byContradiction; intro c
    have := (Sparkle.IP.PQC.Proof.DigRun.d_ff xD t0 c).1
    rw [← hd.fo t0, hdf] at this; exact absurd this (by decide)
  have hst : ∀ j, j < 18 → W.st (t0 + j) = 8#5 ∨ W.st (t0 + j) = 9#5 := by
    intro j hj
    cases j with
    | zero => exact Or.inl h8
    | succ j => right; have := (H j (by omega)).st; rwa [show t0 + 1 + j = t0 + (j + 1) by omega] at this
  have hs := dig_hold okd t0 hi0 18 (fun j hj => by
    rcases hst j hj with e | e
    · rw [hd.start, hdl, e]; decide
    · rw [hd.start, hdl, e]; decide)
  obtain ⟨a, b, -⟩ := sim_outs hs
  have hn : G.nT (t0 + 18) = G.nT t0 := by
    have H16 := H 16 (by omega)
    have e17 : t0 + 1 + 16 = t0 + 17 := by omega
    have s17 : W.st (t0 + 17) = 9#5 := by rw [← e17]; exact H16.st
    have n17 : G.nT (t0 + 17) = G.nT (t0 + 1) := by rw [← e17]; exact H16.nt
    rw [show t0 + 18 = t0 + 17 + 1 by omega, hg.nts, sgn_off hW _ (by rw [s17]; decide)]
    simp only [Bool.false_eq_true, ite_false]
    rw [n17, hg.nts, sgn_off hW _ (by rw [h8]; decide)]
    simp
  exact ⟨h10', by rw [hg.tr, a], by rw [hg.lf, b], by rw [hg.nt, hn]⟩

/-- The phase invariant of FORS's command list. -/
def PhF (W : SeqW) (xf : Nat → FInV) (F : FdS) (G : GS) (xD : Nat → DInV) (T : Nat) : Prop :=
  (W.st T ≠ 6#5 ∧ W.st T ≠ 9#5 ∧ W.st T ≠ 10#5 ∧ fcmds xf T = FBF W F G xD (pent W T)) ∨
  (∃ P t0, pent W T = P ++ [t0] ∧ W.st t0 = 5#5 ∧ W.st (t0 + 1) = 6#5 ∧ t0 + 1 ≤ T ∧ W.st T = 6#5 ∧
    T - (t0 + 1) ≤ 51 ∧ fcmds xf T = FBF W F G xD P ++ (fblk W F G xD t0).take (T - (t0 + 1))) ∨
  (∃ P t0, pent W T = P ++ [t0] ∧ W.st t0 = 8#5 ∧ W.st (t0 + 1) = 9#5 ∧ t0 + 1 ≤ T ∧
    ((W.st T = 9#5 ∧ T - (t0 + 1) ≤ 16) ∨ (W.st T = 10#5 ∧ T = t0 + 18)) ∧
    fcmds xf T = FBF W F G xD P ++ (fblk W F G xD t0).take (T - (t0 + 1)))

theorem phF (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (hg : FFeed W E xf F G xD) (hd : DigOK W xD) (hdl : ∀ t, (xD t).loadEn = (W.st t == 5#5)) (okd : RunOK xD F') :
    ∀ T, PhF W xf F G xD T
  | 0 => Or.inl ⟨by rw [hW.st0]; decide, by rw [hW.st0]; decide, by rw [hW.st0]; decide, rfl⟩
  | T + 1 => by
    have ih := phF hW hf hq hg hd hdl okd T
    rw [PhF, fcmds_step hW hf hq hg, pent_step]
    rcases ih with ⟨n6, n9, n10, hc⟩ | ⟨P, t0, he, h5, h6, hle, a6, hr, hc⟩ | ⟨P, t0, he, h8, h9, hle, hph, hc⟩
    · -- complete: no command at `T`
      have hif : (if W.st T = 6#5 then [fldC (xf T).loadData] else if W.st T = 9#5 then [fliC (xf T).loadIdx]
          else if W.st T = 10#5 then [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] else []) = [] := by
        simp [n6, n9, n10]
      rw [hif, List.append_nil]
      by_cases hF : W.st T = 5#5 ∧ W.st (T + 1) = 6#5
      · have hi : isPE W T = true := by simp [isPE, hF.1, hF.2]
        refine Or.inr (Or.inl ⟨pent W T, T, by rw [hi]; rfl, hF.1, hF.2, by omega, hF.2, by omega, ?_⟩)
        rw [hc]; simp
      · by_cases hI : W.st T = 8#5 ∧ W.st (T + 1) = 9#5
        · have hi : isPE W T = true := by simp [isPE, hI.1, hI.2]
          refine Or.inr (Or.inr ⟨pent W T, T, by rw [hi]; rfl, hI.1, hI.2, by omega, Or.inl ⟨hI.2, by omega⟩, ?_⟩)
          rw [hc]; simp
        · have hi : isPE W T = false := by
            simp only [isPE, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            refine ⟨?_, ?_⟩
            · by_cases a : W.st T = 5#5
              · exact Or.inr (fun b => hF ⟨a, b⟩)
              · exact Or.inl a
            · by_cases a : W.st T = 8#5
              · exact Or.inr (fun b => hI ⟨a, b⟩)
              · exact Or.inl a
          rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
          refine Or.inl ⟨fun e => ?_, fun e => ?_, fun e => ?_, hc⟩
          · rcases w_into6 hW T e with a | a
            · exact hF ⟨a, e⟩
            · exact n6 a
          · rcases w_into9 hW T e with a | a
            · exact hI ⟨a, e⟩
            · exact n9 a
          · exact n9 (w_into10 hW T e)
    · -- in `LD_F`: one load
      have hi : isPE W T = false := by simp [isPE, a6]
      rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
      have hT : T = t0 + 1 + (T - (t0 + 1)) := by omega
      have hb := lf_byte hW hg t0 h5 h6 (T - (t0 + 1)) hr
      rw [← hT] at hb
      have hif : (if W.st T = 6#5 then [fldC (xf T).loadData] else if W.st T = 9#5 then [fliC (xf T).loadIdx]
          else if W.st T = 10#5 then [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] else []) =
          [fldC (xf T).loadData] := by simp [a6]
      rw [hif, hc, hb, List.append_assoc, fblkF_take_succ W F G xD t0 _ h5 (by omega)]
      have hs := w_st6 hW T a6
      by_cases hse : W.se T = true
      · rw [hse] at hs
        have h51 : T - (t0 + 1) = 51 := by
          apply Classical.byContradiction; intro c
          have := ((lf_run hW hg t0 h5 h6).1 (T - (t0 + 1) + 1) (by omega)).st
          rw [show t0 + 1 + (T - (t0 + 1) + 1) = T + 1 by omega, hs] at this
          exact absurd this (by decide)
        have h7 : W.st (T + 1) = 7#5 := by rw [hs]; rfl
        refine Or.inl ⟨by rw [h7]; decide, by rw [h7]; decide, by rw [h7]; decide, ?_⟩
        rw [h51, fblkF_all W F G xD t0 h5, he, FBF_snoc]
      · simp only [Bool.not_eq_true] at hse
        rw [hse] at hs
        have hs' : W.st (T + 1) = 6#5 := by rw [hs]; rfl
        refine Or.inr (Or.inl ⟨P, t0, he, h5, h6, by omega, hs', ?_, by
          rw [show T + 1 - (t0 + 1) = T - (t0 + 1) + 1 by omega]⟩)
        apply Classical.byContradiction; intro c
        have := (lf_run hW hg t0 h5 h6).2
        rw [show t0 + 1 + 52 = T + 1 by omega, hs'] at this
        exact absurd this (by decide)
    · have hi : isPE W T = false := by
        rcases hph with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [isPE, a]
      rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
      rcases hph with ⟨a9, hr⟩ | ⟨a10, hT⟩
      · -- in `LD_I`: one index load
        have hT : T = t0 + 1 + (T - (t0 + 1)) := by omega
        obtain ⟨H, h10⟩ := li_run hW hg t0 h8 h9
        have Hr := H (T - (t0 + 1)) hr
        have hix : (xf T).loadIdx = (itn shl10 (T - (t0 + 1)) (dBitsS (DR xD t0))).extractLsb' 166 10 := by
          have e := Hr.ix
          rw [← hT] at e
          rw [hg.ix, e, li_idx0 hW hg t0 h8 h9]
        have hif : (if W.st T = 6#5 then [fldC (xf T).loadData] else if W.st T = 9#5 then [fliC (xf T).loadIdx]
            else if W.st T = 10#5 then [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] else []) =
            [fliC (xf T).loadIdx] := by simp [a9]
        rw [hif, hc, hix, List.append_assoc, iblk_take_succ W F G xD t0 _ h8 (by omega)]
        have hs := w_st9 hW T a9
        by_cases hse : W.se T = true
        · rw [hse] at hs
          have h16 : T - (t0 + 1) = 16 := by
            apply Classical.byContradiction; intro c
            have := (H (T - (t0 + 1) + 1) (by omega)).st
            rw [show t0 + 1 + (T - (t0 + 1) + 1) = T + 1 by omega, hs] at this
            exact absurd this (by decide)
          refine Or.inr (Or.inr ⟨P, t0, he, h8, h9, by omega, Or.inr ⟨by rw [hs]; rfl, by omega⟩, by
            rw [show T + 1 - (t0 + 1) = T - (t0 + 1) + 1 by omega]⟩)
        · simp only [Bool.not_eq_true] at hse
          rw [hse] at hs
          have hs' : W.st (T + 1) = 9#5 := by rw [hs]; rfl
          refine Or.inr (Or.inr ⟨P, t0, he, h8, h9, by omega, Or.inl ⟨hs', ?_⟩, by
            rw [show T + 1 - (t0 + 1) = T - (t0 + 1) + 1 by omega]⟩)
          apply Classical.byContradiction; intro c
          rw [show t0 + 1 + 17 = T + 1 by omega, hs'] at h10
          exact absurd h10 (by decide)
      · -- at `F_S`: the start
        obtain ⟨-, htr, hlf, hnt⟩ := fs_cmd hW hg hd hdl okd t0 h8 h9
        rw [← hT] at htr hlf hnt
        have n6 : W.st T ≠ 6#5 := by rw [a10]; decide
        have n9 : W.st T ≠ 9#5 := by rw [a10]; decide
        have hif : (if W.st T = 6#5 then [fldC (xf T).loadData] else if W.st T = 9#5 then [fliC (xf T).loadIdx]
            else if W.st T = 10#5 then [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] else []) =
            [fstC (xf T).treeIn (xf T).leafIn (xf T).nTIn] := by simp [n6, n9, a10]
        have h11 := w_st10 hW T a10
        refine Or.inl ⟨by rw [h11]; decide, by rw [h11]; decide, by rw [h11]; decide, ?_⟩
        rw [hif, hc, htr, hlf, hnt, show T - (t0 + 1) = 17 by omega, List.append_assoc, iblk_all W F G xD t0 h8,
          he, FBF_snoc]

/-- FORS'S COMMAND LIST IS A PREFIX OF THE BLOCKS of the phases entered before `T`. -/
theorem fcmds_pre_blocks (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (hg : FFeed W E xf F G xD) (hd : DigOK W xD) (hdl : ∀ t, (xD t).loadEn = (W.st t == 5#5)) (okd : RunOK xD F')
    (T : Nat) : fcmds xf T <+: FBF W F G xD (pent W T) := by
  rcases phF hW hf hq hg hd hdl okd T with ⟨-, -, -, hc⟩ | ⟨P, t0, he, -, -, -, -, -, hc⟩ |
    ⟨P, t0, he, -, -, -, -, hc⟩
  · rw [hc]; exact List.prefix_refl _
  · rw [he, FBF_snoc, hc]; exact List.prefix_append_right_inj _ |>.mpr (List.take_prefix _ _)
  · rw [he, FBF_snoc, hc]; exact List.prefix_append_right_inj _ |>.mpr (List.take_prefix _ _)

end G

/-! ## 7. Two configurations: `FCmdPre` from the blocks -/

/-- THE BLOCKS AGREE: the phase entries with the same index before the bounds have equal blocks. -/
def FBlkPre (W1 : SeqW) (F1 : FdS) (G1 : GS) (xD1 : Nat → DInV) (W2 : SeqW) (F2 : FdS) (G2 : GS)
    (xD2 : Nat → DInV) (B1 B2 : Nat) : Prop :=
  ∀ (k t1 t2 : Nat), (pent W1 B1)[k]? = some t1 → (pent W2 B2)[k]? = some t2 →
    fblk W1 F1 G1 xD1 t1 = fblk W2 F2 G2 xD2 t2

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {E1 E2 : Nat → EIn}
  {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS} {xD1 xD2 : Nat → DInV}
  {Fa Fb : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- MAIN: `FCmdPre` from the block agreement (+ the read / feeder conditions and the run contracts on both sides). -/
theorem fcmdpre_feed (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hf1 : FOK W1 xf1) (hf2 : FOK W2 xf2)
    (hq1 : ∀ t, fReq (R xf1 t) = false → (xf1 t).dn = false) (hq2 : ∀ t, fReq (R xf2 t) = false → (xf2 t).dn = false)
    (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (hl1 : ∀ t, (xD1 t).loadEn = (W1.st t == 5#5)) (hl2 : ∀ t, (xD2 t).loadEn = (W2.st t == 5#5))
    (ok1 : RunOK xD1 Fa) (ok2 : RunOK xD2 Fb) (B1 B2 : Nat)
    (hb : FBlkPre W1 F1 G1 xD1 W2 F2 G2 xD2 B1 B2) : FCmdPre xf1 xf2 B1 B2 := by
  have hB : (pent W1 B1).map (fblk W1 F1 G1 xD1) <+: (pent W2 B2).map (fblk W2 F2 G2 xD2) ∨
      (pent W2 B2).map (fblk W2 F2 G2 xD2) <+: (pent W1 B1).map (fblk W1 F1 G1 xD1) := by
    refine compat_of_idx _ _ (fun k b1 b2 hb1 hb2 => ?_)
    rw [List.getElem?_map] at hb1 hb2
    cases hu1 : (pent W1 B1)[k]? with
    | none => rw [hu1] at hb1; exact absurd hb1 (by simp)
    | some u1 =>
      cases hu2 : (pent W2 B2)[k]? with
      | none => rw [hu2] at hb2; exact absurd hb2 (by simp)
      | some u2 =>
        rw [hu1] at hb1; rw [hu2] at hb2
        simp only [Option.map_some, Option.some.injEq] at hb1 hb2
        subst hb1 hb2
        exact hb k u1 u2 hu1 hu2
  have hF := compat_flatten hB
  intro T1 T2 hT1 hT2
  refine compat_of_pre ((fcmds_pre_blocks h1 hf1 hq1 g1 hd1 hl1 ok1 T1).trans ?_)
    ((fcmds_pre_blocks h2 hf2 hq2 g2 hd2 hl2 ok2 T2).trans ?_) hF
  · unfold FBF; obtain ⟨r, hr⟩ := acc_le (isPE W1) id hT1
    exact ⟨(r.map (fblk W1 F1 G1 xD1)).flatten, by rw [← List.flatten_append, ← List.map_append]; unfold pent; rw [hr]⟩
  · unfold FBF; obtain ⟨r, hr⟩ := acc_le (isPE W2) id hT2
    exact ⟨(r.map (fblk W2 F2 G2 xD2)).flatten, by rw [← List.flatten_append, ← List.map_append]; unfold pent; rw [hr]⟩

end Two

end Sparkle.IP.PQC.Proof.ForsFeed

#print axioms Sparkle.IP.PQC.Proof.ForsFeed.f_st_idle
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.f_busy_idle
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fors_inv
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fisCmd_feed
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fcmds_step
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.lf_run
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.lf_byte
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.li_run
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.li_idx0
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.dig_hold
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fs_cmd
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.phF
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fcmds_pre_blocks
#print axioms Sparkle.IP.PQC.Proof.ForsFeed.fcmdpre_feed
