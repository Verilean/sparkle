/-
  IP.PQC.Proof.DigFeed — the digest's idle commands (`DCmdPre`) DERIVED from the sign acceptance history and the
  contents of the two byte memories at the digest's load phases, for ANY sequencer whose digest is fed the way the
  generated top feeds its own (notes/pqc/shared-sponge.md, section 15.21).

  `DCmdPre x1 x2 B1 B2` (DigestLoc) is the prefix compatibility of the digest's idle commands `cmds` up to the
  bounds. In the top those commands are the byte loads at `LD_D` (state 5, `loadEn` = `isLD_D`, data `digByte`) and
  the start at `D_S` (state 7, with the latched `bdR` / `capR`). Here:
  1. THE FEEDER CONDITION `DFeed W E x F` on a sequencer `W` (external inputs `E`), a digest input stream `x` and the
     feeder's signals `F` (`FdS`: the segment / byte counters `seg`, `c`, the four memory pointers `fP`, `pP`, `tP`,
     `mP`, the CONTENTS of the two byte memories `bM` (keys / randomizer bytes) and `mM` (message), the latched sign
     settings `bd`, `cap`), stated precisely: `loadEn` = (`st` == 5), `bIn` = `bd`, `attemptCap` = `cap`; `bd` /
     `cap` latched at an accepted sign command (`cSOk || cSNo`) from the external `bD` / `cap`; in state 5 the
     segment end is `c == lvD seg` (31 / 19 / 19 / 39) and `stEnd` the end of segment 3; the counters / pointers /
     memories step as the generated lines do in state 5 (segment 0 reads `bM` at `fP` and clears it, segment 1 reads
     `bM` at `pP + 32`, segment 2 at `tP + 64`, segment 3 reads `mM` at `mP`; `mM` is not written); at the `RD -> LD_D`
     step the counters restart at 0 and `fP` advances past the one address `RD` last wrote; and the byte loaded at a
     cycle in state 5 is the registered read (`Signal.memory`: the contents BEFORE the previous cycle's write) at the
     address the pointers designate at that cycle (`byteOf`). `TopDigFeed.top_dfeed`: the generated top satisfies it.
  2. ONE LOAD PHASE (`ld_run`, `ld_byte`): from the entry `u` (`RD -> LD_D` at `u - 1`) the sequencer stays in
     `LD_D` for exactly 112 cycles (`st (u + 112) = 6`), with the counters and pointers in closed form (`segOf`,
     `cOf`, `fPOf`, `pPOf`, `tPOf`, `mPOf`: 32 + 20 + 20 + 40 bytes), and the byte loaded at `u + r` is `winAt F u r`:
     the contents of `bM` / `mM` AT THE ENTRY at the address designated by the entry pointers and `r` (the clears of
     segment 0 never hit an address read later; `mM` is unchanged).
  3. THE COMMAND LIST (`cmds_pre_blocks`): `cmds x T` is a prefix of the concatenation of the blocks of the load
     phases entered before `T` (`blkAt F t0` = the 112 loads `winAt F (t0 + 1)` and the start with `bd t0`, `cap t0`).
  4. THE SIGN SETTINGS FROM EXTERNAL OFFERS (`sacc_eoff`): the settings `(bD, cap)` of the accepted sign-OK commands
     (`sacc`) are a function of the external offer history `eoff` (an idle machine over (`keyValidR`, `seedCntR`):
     the branch outcomes never change those registers between two `IDLE` visits), and the settings at the load phases
     are a prefix of `sacc` (`setl_sacc`). So `EPre` alone gives the settings, with no branch outcome and no
     `LCmdPre`.
  5. MAIN (`dcmdpre_feed`): for two configurations with `SeqOK`, `SeqE`, `DigOK` and `DFeed`, `EPre` up to the bounds
     and `WinPre` (the windows `winL` agree at the load phases with the same index entered before the bounds) give
     `DCmdPre x1 x2 B1 B2`. No bound depends on a digest result, a layer command or any branch outcome.
-/
import IP.PQC.Proof.Bpre8

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.DigFeed

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt dPhi cmds isCmd dSt acc_step cmdX)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK DR dig_inv ite_split st7)

/-! ## 1. The feeder signals and the condition -/

/-- The feeder's signals of one configuration (see the header). -/
structure FdS where
  seg : Nat → BitVec 3
  c : Nat → BitVec 8
  fP : Nat → BitVec 5
  pP : Nat → BitVec 5
  tP : Nat → BitVec 5
  mP : Nat → BitVec 6
  bM : Nat → BitVec 7 → BitVec 8
  mM : Nat → BitVec 7 → BitVec 8
  bd : Nat → BitVec 5
  cap : Nat → BitVec 33

/-- The last byte index of each `LD_D` segment (the generated `segLastV` in state 5). -/
def lvD (s : BitVec 3) : BitVec 8 :=
  if s == 0#3 then 31#8 else if s == 1#3 then 19#8 else if s == 2#3 then 19#8 else if s == 3#3 then 39#8 else 0#8

/-- The generated wrap-around increments of `pP` / `tP` (mod 20) and `mP` (mod 40). -/
def inc20 (p : BitVec 5) : BitVec 5 := if p == 19#5 then 0#5 else p + 1#5
def inc40 (m : BitVec 6) : BitVec 6 := if m == 39#6 then 0#6 else m + 1#6

/-- One memory write. -/
def wr (M : BitVec 7 → BitVec 8) (a : BitVec 7) (v : BitVec 8) : BitVec 7 → BitVec 8 :=
  fun b => if b == a then v else M b

/-- The byte the feeder presents in segment `s` with pointers `f`, `p`, `q`, `m` and memory contents `B`, `M`
    (the generated `digByte`: `bMem` in segments 0, 1, 2, `mMem` otherwise; the generated read addresses). -/
def byteOf (s : BitVec 3) (f p q : BitVec 5) (m : BitVec 6) (B M : BitVec 7 → BitVec 8) : BitVec 8 :=
  if s == 0#3 then B (0#2 ++ f) else if s == 1#3 then B ((0#2 ++ p) + 32#7) else
  if s == 2#3 then B ((0#2 ++ q) + 64#7) else M (0#1 ++ m)

/-- THE FEEDER CONDITION (see the header, item 1). -/
structure DFeed (W : SeqW) (E : Nat → EIn) (x : Nat → DInV) (F : FdS) : Prop where
  ld : ∀ t, (x t).loadEn = (W.st t == 5#5)
  bi : ∀ t, (x t).bIn = F.bd t
  ca : ∀ t, (x t).attemptCap = F.cap t
  bds : ∀ t, F.bd (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).bD else F.bd t)
  cps : ∀ t, F.cap (t + 1) = (if (W.cSOk t || W.cSNo t) then (E t).cap else F.cap t)
  se5 : ∀ t, W.st t = 5#5 → W.se t = ((F.c t == lvD (F.seg t)) && (F.seg t == 3#3))
  ent : ∀ t, W.st t = 4#5 → W.st (t + 1) = 5#5 →
    F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8 ∧ F.fP (t + 1) = F.fP t + 1#5 ∧
    (∀ a, a ≠ (0#2 ++ F.fP t) → F.bM (t + 1) a = F.bM t a)
  run5 : ∀ t, W.st t = 5#5 → W.st (t + 1) = 5#5 →
    F.c (t + 1) = (if F.c t == lvD (F.seg t) then 0#8 else F.c t + 1#8) ∧
    F.seg (t + 1) = (if F.c t == lvD (F.seg t) then F.seg t + 1#3 else F.seg t) ∧
    F.fP (t + 1) = (if F.seg t == 0#3 then F.fP t + 1#5 else F.fP t) ∧
    F.pP (t + 1) = (if F.seg t == 1#3 then inc20 (F.pP t) else F.pP t) ∧
    F.tP (t + 1) = (if F.seg t == 2#3 then inc20 (F.tP t) else F.tP t) ∧
    F.mP (t + 1) = (if F.seg t == 3#3 then inc40 (F.mP t) else F.mP t) ∧
    F.bM (t + 1) = (if F.seg t == 0#3 then wr (F.bM t) (0#2 ++ F.fP t) 0#8 else F.bM t) ∧
    F.mM (t + 1) = F.mM t
  byte : ∀ t, W.st (t + 1) = 5#5 → (W.st t = 4#5 ∨ (F.seg t).toNat < 4) →
    (x (t + 1)).loadData =
      byteOf (F.seg (t + 1)) (F.fP (t + 1)) (F.pP (t + 1)) (F.tP (t + 1)) (F.mP (t + 1)) (F.bM t) (F.mM t)

/-! ## 2. The sequencer around `LD_D` -/

/-- Iteration. -/
def itn {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (itn f n a)

theorem stNext4 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 4#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 5#5 else 4#5) := by
  cases se <;> rfl
theorem stNext5 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 5#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 6#5 else 5#5) := by
  cases se <;> rfl
theorem stNext6 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 6#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 7#5 else 6#5) := by
  cases se <;> rfl

set_option hygiene false in
macro "into_tac" : tactic => `(tactic| (
  unfold stNext at hx
  iterate 27 (rcases ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simpa using hc) | (left; simp at hc; exact hc.1)))
  exact Or.inr hx))

/-- `LD_D` (5) is entered only from `RD` (4). -/
theorem into5 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 5#5) : s = 4#5 ∨ s = 5#5 := by into_tac
/-- `LD_F` (6) is entered only from `LD_D` (5). -/
theorem into6 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 6#5) : s = 5#5 ∨ s = 6#5 := by into_tac
/-- `D_S` (7) is entered only from `LD_F` (6). -/
theorem into7 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 7#5) : s = 6#5 ∨ s = 7#5 := by into_tac
/-- `RD` (4) is entered only by an accepted sign-OK command. -/
theorem into4 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 4#5) : d = true ∨ s = 4#5 := by into_tac
/-- `KG_S` (2) is entered only by an accepted keygen command. -/
theorem into2 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 2#5) : c = true ∨ s = 2#5 := by into_tac
/-- `KG_W` (3) is entered only from `KG_S` (2). -/
theorem into3 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 3#5) : s = 2#5 ∨ s = 3#5 := by into_tac

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem w_into5 (hW : SeqOK W kx lx) (t : Nat) (h : W.st (t + 1) = 5#5) : W.st t = 4#5 ∨ W.st t = 5#5 := by
  rw [hW.step] at h; exact into5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
theorem w_into6 (hW : SeqOK W kx lx) (t : Nat) (h : W.st (t + 1) = 6#5) : W.st t = 5#5 ∨ W.st t = 6#5 := by
  rw [hW.step] at h; exact into6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
theorem w_into7 (hW : SeqOK W kx lx) (t : Nat) (h : W.st (t + 1) = 7#5) : W.st t = 6#5 := by
  have h' := h
  rw [hW.step] at h
  rcases into7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with e | e
  · exact e
  · rw [st7 hW t e] at h'; exact absurd h' (by decide)

theorem w_st4 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 4#5) : W.st (t + 1) = (if W.se t then 5#5 else 4#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext4]
theorem w_st5 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 5#5) : W.st (t + 1) = (if W.se t then 6#5 else 5#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext5]
theorem w_st6 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 6#5) : W.st (t + 1) = (if W.se t then 7#5 else 6#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext6]

end G

/-! ## 3. One load phase in closed form -/

/-- The segment / byte counter `r` cycles after the entry. -/
def segOf (r : Nat) : BitVec 3 := if r < 32 then 0#3 else if r < 52 then 1#3 else if r < 72 then 2#3 else 3#3
def cOf (r : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (if r < 32 then r else if r < 52 then r - 32 else if r < 72 then r - 52 else r - 72)

/-- The pointers `r` cycles after an entry at `u`. -/
def fPOf (F : FdS) (u r : Nat) : BitVec 5 := F.fP u + BitVec.ofNat 5 (min r 32)
def pPOf (F : FdS) (u r : Nat) : BitVec 5 := itn inc20 (min (r - 32) 20) (F.pP u)
def tPOf (F : FdS) (u r : Nat) : BitVec 5 := itn inc20 (min (r - 52) 20) (F.tP u)
def mPOf (F : FdS) (u r : Nat) : BitVec 6 := itn inc40 (r - 72) (F.mP u)

/-- THE WINDOW: the byte at offset `r` of the load phase entered at `u`, read from the memory contents AT THE ENTRY
    at the address designated by the entry pointers and `r`. -/
def winAt (F : FdS) (u r : Nat) : BitVec 8 :=
  byteOf (segOf r) (fPOf F u r) (pPOf F u r) (tPOf F u r) (mPOf F u r) (F.bM u) (F.mM u)

theorem seg_step : ∀ r : Fin 111,
    (if cOf r.1 == lvD (segOf r.1) then segOf r.1 + 1#3 else segOf r.1) = segOf (r.1 + 1) ∧
    (if cOf r.1 == lvD (segOf r.1) then 0#8 else cOf r.1 + 1#8) = cOf (r.1 + 1) ∧
    ((cOf r.1 == lvD (segOf r.1)) && (segOf r.1 == 3#3)) = false := by
  decide +kernel

theorem seg_end : ((cOf 111 == lvD (segOf 111)) && (segOf 111 == 3#3)) = true := by decide +kernel

theorem segOf_lt (r : Nat) : (segOf r).toNat < 4 := by
  unfold segOf; split <;> (try split) <;> (try split) <;> decide

theorem segOf_0 (r : Nat) : (segOf r == 0#3) = decide (r < 32) := by
  unfold segOf; by_cases h1 : r < 32 <;> simp [h1] <;> split <;> (try split) <;> decide
theorem segOf_1 (r : Nat) : (segOf r == 1#3) = decide (32 ≤ r ∧ r < 52) := by
  unfold segOf; by_cases h1 : r < 32 <;> by_cases h2 : r < 52 <;> simp [h1, h2] <;>
    (try split) <;> (try omega) <;> decide
theorem segOf_2 (r : Nat) : (segOf r == 2#3) = decide (52 ≤ r ∧ r < 72) := by
  unfold segOf; by_cases h1 : r < 32 <;> by_cases h2 : r < 52 <;> by_cases h3 : r < 72 <;> simp [h1, h2, h3] <;>
    (try omega) <;> decide
theorem segOf_3 (r : Nat) : (segOf r == 3#3) = decide (72 ≤ r) := by
  unfold segOf; by_cases h1 : r < 32 <;> by_cases h2 : r < 52 <;> by_cases h3 : r < 72 <;> simp [h1, h2, h3] <;>
    (try omega) <;> decide

theorem add_one_ne (f : BitVec 5) : f + 1#5 ≠ f := by
  revert f; decide +kernel
theorem app_inj (a b : BitVec 5) (h : (0#2 ++ a) = (0#2 ++ b)) : a = b := by
  revert a b; decide +kernel
theorem app32_ne (p f : BitVec 5) : (0#2 ++ p) + 32#7 ≠ 0#2 ++ f := by
  revert p f; decide +kernel
theorem app64_ne (p f : BitVec 5) : (0#2 ++ p) + 64#7 ≠ 0#2 ++ f := by
  revert p f; decide +kernel

theorem ofNat5_ne (j r : Nat) (hj : j < r) (hr : r < 32) (f : BitVec 5) :
    f + BitVec.ofNat 5 r ≠ f + BitVec.ofNat 5 j := by
  intro h
  have h2 : BitVec.ofNat 5 r = BitVec.ofNat 5 j := by
    have := congrArg (fun z => z - f) h
    simpa [BitVec.add_comm f, BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  simp [BitVec.toNat_ofNat] at h3
  omega

/-- The run invariant of a load phase entered at `u`. -/
structure RunInv (W : SeqW) (F : FdS) (u r : Nat) : Prop where
  st : W.st (u + r) = 5#5
  seg : F.seg (u + r) = segOf r
  c : F.c (u + r) = cOf r
  f : F.fP (u + r) = fPOf F u r
  p : F.pP (u + r) = pPOf F u r
  q : F.tP (u + r) = tPOf F u r
  m : F.mP (u + r) = mPOf F u r
  bm : ∀ a, (∀ j, j < r → j < 32 → a ≠ 0#2 ++ fPOf F u j) → F.bM (u + r) a = F.bM u a
  mm : F.mM (u + r) = F.mM u

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {x : Nat → DInV} {F : FdS}

theorem ld_run0 (hW : SeqOK W kx lx) (hf : DFeed W E x F) (t0 : Nat) (h4 : W.st t0 = 4#5)
    (h5 : W.st (t0 + 1) = 5#5) : RunInv W F (t0 + 1) 0 := by
  obtain ⟨a, b, -, -⟩ := hf.ent t0 h4 h5
  refine ⟨h5, a, b, ?_, ?_, ?_, ?_, fun a _ => rfl, rfl⟩
  · simp [fPOf]
  · simp [pPOf, itn]
  · simp [tPOf, itn]
  · simp [mPOf, itn]

theorem ld_step (hW : SeqOK W kx lx) (hf : DFeed W E x F) (u r : Nat) (hr : r < 111) (H : RunInv W F u r) :
    RunInv W F u (r + 1) := by
  have hse : W.se (u + r) = false := by
    rw [hf.se5 _ H.st, H.c, H.seg]; exact (seg_step ⟨r, hr⟩).2.2
  have hs1 : W.st (u + r + 1) = 5#5 := by rw [w_st5 hW _ H.st, hse]; rfl
  obtain ⟨ec, es, ef, ep, eq, em, eb, emm⟩ := hf.run5 _ H.st hs1
  rw [H.c, H.seg] at ec es
  rw [H.seg] at ef ep eq em eb
  rw [(seg_step ⟨r, hr⟩).1] at es
  rw [(seg_step ⟨r, hr⟩).2.1] at ec
  have e : u + (r + 1) = u + r + 1 := by omega
  refine ⟨by rw [e]; exact hs1, by rw [e]; exact es, by rw [e]; exact ec, ?_, ?_, ?_, ?_, ?_,
    by rw [e, emm, H.mm]⟩ <;> rw [e]
  · rw [ef, H.f, segOf_0]
    by_cases h : r < 32
    · simp only [h, decide_true, ite_true, fPOf]
      rw [show min (r + 1) 32 = min r 32 + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      unfold fPOf; rw [show min (r + 1) 32 = min r 32 by omega]
  · rw [ep, H.p, segOf_1]
    by_cases h : 32 ≤ r ∧ r < 52
    · simp only [h, decide_true, ite_true, pPOf, show min (r + 1 - 32) 20 = min (r - 32) 20 + 1 by omega]; rfl
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      unfold pPOf; rw [show min (r + 1 - 32) 20 = min (r - 32) 20 by omega]
  · rw [eq, H.q, segOf_2]
    by_cases h : 52 ≤ r ∧ r < 72
    · simp only [h, decide_true, ite_true, tPOf, show min (r + 1 - 52) 20 = min (r - 52) 20 + 1 by omega]; rfl
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      unfold tPOf; rw [show min (r + 1 - 52) 20 = min (r - 52) 20 by omega]
  · rw [em, H.m, segOf_3]
    by_cases h : 72 ≤ r
    · simp only [h, decide_true, ite_true, mPOf, show r + 1 - 72 = r - 72 + 1 by omega]; rfl
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      unfold mPOf; rw [show r + 1 - 72 = r - 72 by omega]
  · intro a ha
    rw [eb, segOf_0]
    by_cases h : r < 32
    · simp only [h, decide_true, ite_true, wr]
      have hne : a ≠ 0#2 ++ F.fP (u + r) := by rw [H.f]; exact ha r (by omega) h
      simp only [beq_iff_eq, hne, ite_false]
      exact H.bm a (fun j hj hj32 => ha j (by omega) hj32)
    · simp only [h, decide_false]
      exact H.bm a (fun j hj hj32 => ha j (by omega) hj32)

/-- ONE LOAD PHASE: from the entry `t0 + 1` (`RD -> LD_D` at `t0`), 112 cycles in `LD_D` with the counters and
    pointers in closed form, then `LD_F`. -/
theorem ld_run (hW : SeqOK W kx lx) (hf : DFeed W E x F) (t0 : Nat) (h4 : W.st t0 = 4#5)
    (h5 : W.st (t0 + 1) = 5#5) : (∀ r, r ≤ 111 → RunInv W F (t0 + 1) r) ∧ W.st (t0 + 1 + 112) = 6#5 := by
  have H : ∀ r, r ≤ 111 → RunInv W F (t0 + 1) r := by
    intro r
    induction r with
    | zero => intro _; exact ld_run0 hW hf t0 h4 h5
    | succ r ih => intro hr; exact ld_step hW hf _ r (by omega) (ih (by omega))
  refine ⟨H, ?_⟩
  have H1 := H 111 (by omega)
  have hse : W.se (t0 + 1 + 111) = true := by rw [hf.se5 _ H1.st, H1.c, H1.seg]; exact seg_end
  rw [show t0 + 1 + 112 = t0 + 1 + 111 + 1 by omega, w_st5 hW _ H1.st, hse]; rfl

/-- THE LOADED BYTE at offset `r` of a load phase is the window byte (memory contents at the entry). -/
theorem ld_byte (hW : SeqOK W kx lx) (hf : DFeed W E x F) (t0 : Nat) (h4 : W.st t0 = 4#5)
    (h5 : W.st (t0 + 1) = 5#5) (r : Nat) (hr : r ≤ 111) : (x (t0 + 1 + r)).loadData = winAt F (t0 + 1) r := by
  obtain ⟨H, -⟩ := ld_run hW hf t0 h4 h5
  cases r with
  | zero =>
    obtain ⟨a, b, cf, cb⟩ := hf.ent t0 h4 h5
    rw [Nat.add_zero, hf.byte t0 h5 (Or.inl h4), a]
    simp only [byteOf, winAt, segOf, fPOf, show (0 < 32) = True by decide, ite_true, beq_self_eq_true,
      Nat.min_eq_left (Nat.zero_le 32), BitVec.ofNat_eq_ofNat, Nat.add_zero]
    rw [show F.fP (t0 + 1) + BitVec.ofNat 5 0 = F.fP (t0 + 1) by simp]
    rw [cb]
    rw [cf]; intro e; exact add_one_ne _ (app_inj _ _ e)
  | succ r =>
    have Hr := H r (by omega)
    have Hr1 := H (r + 1) hr
    have hs : W.st (t0 + 1 + r + 1) = 5#5 := by
      have := Hr1.st; rwa [show t0 + 1 + (r + 1) = t0 + 1 + r + 1 by omega] at this
    rw [show t0 + 1 + (r + 1) = t0 + 1 + r + 1 by omega,
      hf.byte _ hs (Or.inr (by rw [Hr.seg]; exact segOf_lt r))]
    rw [show t0 + 1 + r + 1 = t0 + 1 + (r + 1) by omega, Hr1.seg, Hr1.f, Hr1.p, Hr1.q, Hr1.m, Hr.mm]
    unfold winAt byteOf
    by_cases h0 : segOf (r + 1) == 0#3
    · simp only [h0, ite_true]
      have hlt : r + 1 < 32 := by rw [segOf_0] at h0; simpa using h0
      refine Hr.bm _ (fun j hj _ e => ?_)
      exact ofNat5_ne j (r + 1) (by omega) hlt (F.fP (t0 + 1))
        (by have := app_inj _ _ e; simpa [fPOf, Nat.min_eq_left (show r + 1 ≤ 32 by omega),
          Nat.min_eq_left (show j ≤ 32 by omega)] using this)
    · simp only [h0]
      by_cases h1 : segOf (r + 1) == 1#3
      · simp only [h1, ite_true]
        exact Hr.bm _ (fun j _ _ e => app32_ne _ _ e)
      · simp only [h1]
        by_cases h2 : segOf (r + 1) == 2#3
        · simp only [h2, ite_true]
          exact Hr.bm _ (fun j _ _ e => app64_ne _ _ e)
        · simp only [h2, Bool.false_eq_true, ite_false]

end G

/-! ## 4. The command list: blocks of the load phases -/

/-- Generic list facts. -/
theorem acc_le {α : Type} (p : Nat → Bool) (v : Nat → α) {T B : Nat} (h : T ≤ B) : acc p v 0 T <+: acc p v 0 B := by
  induction B with
  | zero => rw [show T = 0 by omega]; exact List.prefix_refl _
  | succ B ih =>
    rcases Nat.lt_or_ge T (B + 1) with hl | hl
    · exact (ih (by omega)).trans (by rw [acc_step]; exact List.prefix_append _ _)
    · rw [show T = B + 1 by omega]; exact List.prefix_refl _

theorem compat_of_pre {α : Type} {a b A B : List α} (ha : a <+: A) (hb : b <+: B) (h : A <+: B ∨ B <+: A) :
    a <+: b ∨ b <+: a := by
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix (ha.trans h) hb
  · exact List.prefix_or_prefix_of_prefix ha (hb.trans h)

theorem idx_of_pre {α : Type} {l1 l2 : List α} (h : l1 <+: l2) {k : Nat} {a : α} (ha : l1[k]? = some a) :
    l2[k]? = some a := by
  obtain ⟨r, rfl⟩ := h
  have hk : k < l1.length := by
    rcases Nat.lt_or_ge k l1.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; exact absurd ha (by simp)
  rw [List.getElem?_append_left hk]; exact ha

theorem idx_of_compat {α : Type} {l1 l2 : List α} (h : l1 <+: l2 ∨ l2 <+: l1) {k : Nat} {a b : α}
    (ha : l1[k]? = some a) (hb : l2[k]? = some b) : a = b := by
  rcases h with h | h
  · rw [idx_of_pre h ha] at hb; exact Option.some.inj hb
  · rw [idx_of_pre h hb] at ha; exact (Option.some.inj ha).symm

theorem compat_of_idx {α : Type} : ∀ (l1 l2 : List α), (∀ (k : Nat) (a b : α), l1[k]? = some a → l2[k]? = some b → a = b) →
    l1 <+: l2 ∨ l2 <+: l1
  | [], l2, _ => Or.inl (List.nil_prefix)
  | _ :: _, [], _ => Or.inr (List.nil_prefix)
  | a :: l1, b :: l2, h => by
    have hab : a = b := h 0 a b rfl rfl
    subst hab
    rcases compat_of_idx l1 l2 (fun k x y hx hy => h (k + 1) x y hx hy) with e | e
    · exact Or.inl (List.prefix_cons_inj a |>.mpr e)
    · exact Or.inr (List.prefix_cons_inj a |>.mpr e)

theorem compat_flatten {α : Type} {L1 L2 : List (List α)} (h : L1 <+: L2 ∨ L2 <+: L1) :
    L1.flatten <+: L2.flatten ∨ L2.flatten <+: L1.flatten := by
  rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Or.inl ⟨r.flatten, by rw [List.flatten_append]⟩
  · exact Or.inr ⟨r.flatten, by rw [List.flatten_append]⟩

/-- The entry steps `RD -> LD_D` (at `t`, the phase is entered at `t + 1`) before `T`. -/
def isEnt (W : SeqW) (t : Nat) : Bool := (W.st t == 4#5) && (W.st (t + 1) == 5#5)
def ent (W : SeqW) (T : Nat) : List Nat := acc (isEnt W) id 0 T

/-- A load command and a start command as the digest records them (`cmdX`). -/
def ldC (b : BitVec 8) : DInV := ⟨false, true, b, 0#5, 0#33, false, false, 0#8, false⟩
def stC (bd : BitVec 5) (cap : BitVec 33) : DInV := ⟨true, false, 0#8, bd, cap, false, false, 0#8, false⟩

/-- The 112 window bytes of the load phase entered at `u`. -/
def winL (F : FdS) (u : Nat) : List (BitVec 8) := (List.range 112).map (winAt F u)
/-- THE BLOCK of the load phase whose entry step is `t0`: its 112 loads and the start with the latched settings. -/
def blkAt (F : FdS) (t0 : Nat) : List DInV := (winL F (t0 + 1)).map ldC ++ [stC (F.bd t0) (F.cap t0)]
def FB (F : FdS) (L : List Nat) : List DInV := (L.map (blkAt F)).flatten

theorem FB_snoc (F : FdS) (P : List Nat) (t0 : Nat) : FB F (P ++ [t0]) = FB F P ++ blkAt F t0 := by
  simp [FB]

theorem blk_take_succ (F : FdS) (t0 r : Nat) (hr : r < 112) :
    (blkAt F t0).take r ++ [ldC (winAt F (t0 + 1) r)] = (blkAt F t0).take (r + 1) := by
  rw [List.take_succ]
  congr 1
  have : (blkAt F t0)[r]? = some (ldC (winAt F (t0 + 1) r)) := by
    unfold blkAt winL
    rw [List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_range hr]
  rw [this]; rfl

theorem blk_take_all (F : FdS) (t0 : Nat) : (blkAt F t0).take 112 ++ [stC (F.bd t0) (F.cap t0)] = blkAt F t0 := by
  unfold blkAt
  rw [List.take_append_of_le_length (by simp [winL]), List.take_of_length_le (by simp [winL])]

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {x : Nat → DInV} {F : FdS}

/-- The digest's idle commands are exactly the cycles in `LD_D` and `D_S`. -/
theorem isCmd_feed (hW : SeqOK W kx lx) (hd : DigOK W x) (hf : DFeed W E x F) (t : Nat) :
    isCmd x t = (W.st t == 5#5 || W.st t == 7#5) := by
  unfold isCmd
  rw [hd.start t, hf.ld t]
  by_cases h : (W.st t == 5#5 || W.st t == 7#5) = true
  · have h8 : W.st t ≠ 8#5 := by
      intro e; rw [e] at h; exact absurd h (by decide)
    rw [(dig_inv hW hd t).1 h8]
    cases h5 : W.st t == 5#5 <;> cases h7 : W.st t == 7#5 <;> simp_all
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    have a : (W.st t == 5#5) = false := by simpa using h.1
    have b : (W.st t == 7#5) = false := by simpa using h.2
    rw [a, b]; simp

theorem cmds_step (hW : SeqOK W kx lx) (hd : DigOK W x) (hf : DFeed W E x F) (T : Nat) :
    cmds x (T + 1) = cmds x T ++
      (if W.st T = 5#5 then [ldC (x T).loadData] else if W.st T = 7#5 then [stC (F.bd T) (F.cap T)] else []) := by
  unfold cmds
  rw [acc_step, ← cmds, isCmd_feed hW hd hf]
  congr 1
  by_cases h5 : W.st T = 5#5
  · have hs : (x T).start = false := by rw [hd.start, h5]; decide
    have hl : (x T).loadEn = true := by rw [hf.ld, h5]; decide
    simp [h5, Sparkle.IP.PQC.Proof.DigestModel.cmdX, ldC, hs, hl]
  · by_cases h7 : W.st T = 7#5
    · have hs : (x T).start = true := by rw [hd.start, h7]; decide
      have hl : (x T).loadEn = false := by rw [hf.ld, h7]; decide
      simp [h7, Sparkle.IP.PQC.Proof.DigestModel.cmdX, stC, hs, hl, hf.bi, hf.ca]
    · simp [h5, h7]

theorem ent_step (W : SeqW) (T : Nat) : ent W (T + 1) = ent W T ++ (if isEnt W T then [T] else []) := by
  unfold ent; rw [acc_step]; rfl

theorem sgn_off (hW : SeqOK W kx lx) (t : Nat) (h : W.st t ≠ 1#5) : (W.cSOk t || W.cSNo t) = false := by
  obtain ⟨-, -, a, b, -, -⟩ := hW.off t h; rw [a, b]; rfl

/-- The phase invariant of the command list (see the header, item 3). -/
def PhI (W : SeqW) (x : Nat → DInV) (F : FdS) (T : Nat) : Prop :=
  (W.st T ≠ 5#5 ∧ W.st T ≠ 6#5 ∧ W.st T ≠ 7#5 ∧ cmds x T = FB F (ent W T)) ∨
  (∃ P t0, ent W T = P ++ [t0] ∧ W.st t0 = 4#5 ∧ W.st (t0 + 1) = 5#5 ∧ t0 + 1 ≤ T ∧
    F.bd T = F.bd t0 ∧ F.cap T = F.cap t0 ∧
    ((W.st T = 5#5 ∧ T - (t0 + 1) ≤ 111 ∧ cmds x T = FB F P ++ (blkAt F t0).take (T - (t0 + 1))) ∨
     ((W.st T = 6#5 ∨ W.st T = 7#5) ∧ cmds x T = FB F P ++ (blkAt F t0).take 112)))

theorem phI (hW : SeqOK W kx lx) (hd : DigOK W x) (hf : DFeed W E x F) : ∀ T, PhI W x F T
  | 0 => Or.inl ⟨by rw [hW.st0]; decide, by rw [hW.st0]; decide, by rw [hW.st0]; decide, rfl⟩
  | T + 1 => by
    have ih := phI hW hd hf T
    rw [PhI, cmds_step hW hd hf, ent_step]
    rcases ih with ⟨n5, n6, n7, hc⟩ | ⟨P, t0, he, h4, h5, hle, hbd, hcp, hph⟩
    · -- complete: no command at `T`
      have hif : (if W.st T = 5#5 then [ldC (x T).loadData] else if W.st T = 7#5 then [stC (F.bd T) (F.cap T)]
          else []) = [] := by simp [n5, n7]
      rw [hif, List.append_nil]
      by_cases hen : W.st T = 4#5 ∧ W.st (T + 1) = 5#5
      · have hi : isEnt W T = true := by simp [isEnt, hen.1, hen.2]
        refine Or.inr ⟨ent W T, T, by rw [hi]; rfl, hen.1, hen.2, by omega, ?_, ?_, Or.inl ⟨hen.2, by omega, ?_⟩⟩
        · rw [hf.bds, sgn_off hW T (by rw [hen.1]; decide)]; rfl
        · rw [hf.cps, sgn_off hW T (by rw [hen.1]; decide)]; rfl
        · rw [hc]; simp
      · have hi : isEnt W T = false := by
          simp only [isEnt, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          by_cases a : W.st T = 4#5
          · exact Or.inr (fun b => hen ⟨a, b⟩)
          · exact Or.inl a
        rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
        refine Or.inl ⟨fun e => ?_, fun e => ?_, fun e => ?_, hc⟩
        · rcases w_into5 hW T e with a | a
          · exact hen ⟨a, e⟩
          · exact n5 a
        · rcases w_into6 hW T e with a | a
          · exact n5 a
          · exact n6 a
        · exact n6 (w_into7 hW T e)
    · have hn4 : W.st T ≠ 4#5 := by
        rcases hph with ⟨a, -⟩ | ⟨a, -⟩
        · rw [a]; decide
        · rcases a with a | a <;> rw [a] <;> decide
      have hi : isEnt W T = false := by simp [isEnt, hn4]
      rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
      have hsg := sgn_off hW T (by
        rcases hph with ⟨a, -⟩ | ⟨a, -⟩
        · rw [a]; decide
        · rcases a with a | a <;> rw [a] <;> decide)
      have hbd' : F.bd (T + 1) = F.bd t0 := by rw [hf.bds, hsg]; exact hbd
      have hcp' : F.cap (T + 1) = F.cap t0 := by rw [hf.cps, hsg]; exact hcp
      rcases hph with ⟨a5, hr, hc⟩ | ⟨a67, hc⟩
      · -- in `LD_D`: one load
        have hT : T = t0 + 1 + (T - (t0 + 1)) := by omega
        have hb := ld_byte hW hf t0 h4 h5 (T - (t0 + 1)) hr
        rw [← hT] at hb
        have hif : (if W.st T = 5#5 then [ldC (x T).loadData] else if W.st T = 7#5 then [stC (F.bd T) (F.cap T)]
            else []) = [ldC (x T).loadData] := by simp [a5]
        rw [hif, hc, hb, List.append_assoc, blk_take_succ F t0 _ (by omega)]
        rcases w_st5 hW T a5 ▸ (rfl : W.st (T + 1) = W.st (T + 1)) with -
        have hs := w_st5 hW T a5
        by_cases hse : W.se T = true
        · rw [hse] at hs
          refine Or.inr ⟨P, t0, he, h4, h5, by omega, hbd', hcp', Or.inr ⟨Or.inl (by rw [hs]; rfl), ?_⟩⟩
          have h111 : T - (t0 + 1) = 111 := by
            apply Classical.byContradiction; intro c
            have H := (ld_run hW hf t0 h4 h5).1 (T - (t0 + 1) + 1) (by omega)
            have := H.st
            rw [show t0 + 1 + (T - (t0 + 1) + 1) = T + 1 by omega, hs] at this
            exact absurd this (by decide)
          rw [h111]
        · simp only [Bool.not_eq_true] at hse
          rw [hse] at hs
          have hs' : W.st (T + 1) = 5#5 := by rw [hs]; rfl
          refine Or.inr ⟨P, t0, he, h4, h5, by omega, hbd', hcp', Or.inl ⟨hs', ?_, by
            rw [show T + 1 - (t0 + 1) = T - (t0 + 1) + 1 by omega]⟩⟩
          apply Classical.byContradiction; intro c
          have h111 : T - (t0 + 1) = 111 := by omega
          have := (ld_run hW hf t0 h4 h5).2
          rw [show t0 + 1 + 112 = T + 1 by omega, hs'] at this
          exact absurd this (by decide)
      · rcases a67 with a6 | a7
        · -- in `LD_F`: no command
          have n5 : W.st T ≠ 5#5 := by rw [a6]; decide
          have n7 : W.st T ≠ 7#5 := by rw [a6]; decide
          have hif : (if W.st T = 5#5 then [ldC (x T).loadData] else if W.st T = 7#5 then [stC (F.bd T) (F.cap T)]
              else []) = [] := by simp [n5, n7]
          rw [hif, List.append_nil]
          have hs := w_st6 hW T a6
          refine Or.inr ⟨P, t0, he, h4, h5, by omega, hbd', hcp', Or.inr ⟨?_, hc⟩⟩
          by_cases hse : W.se T = true
          · rw [hse] at hs; exact Or.inr (by rw [hs]; rfl)
          · simp only [Bool.not_eq_true] at hse; rw [hse] at hs; exact Or.inl (by rw [hs]; rfl)
        · -- in `D_S`: the start
          have n5 : W.st T ≠ 5#5 := by rw [a7]; decide
          have hif : (if W.st T = 5#5 then [ldC (x T).loadData] else if W.st T = 7#5 then [stC (F.bd T) (F.cap T)]
              else []) = [stC (F.bd T) (F.cap T)] := by simp [n5, a7]
          rw [hif]
          have h8 := st7 hW T a7
          refine Or.inl ⟨by rw [h8]; decide, by rw [h8]; decide, by rw [h8]; decide, ?_⟩
          rw [hc, hbd, hcp, List.append_assoc, blk_take_all, he, FB_snoc]

/-- THE COMMAND LIST IS A PREFIX OF THE BLOCKS of the load phases entered before `T`. -/
theorem cmds_pre_blocks (hW : SeqOK W kx lx) (hd : DigOK W x) (hf : DFeed W E x F) (T : Nat) :
    cmds x T <+: FB F (ent W T) := by
  rcases phI hW hd hf T with ⟨-, -, -, hc⟩ | ⟨P, t0, he, -, -, -, -, -, hph⟩
  · rw [hc]; exact List.prefix_refl _
  · rw [he, FB_snoc]
    rcases hph with ⟨-, -, hc⟩ | ⟨-, hc⟩ <;> rw [hc] <;>
      exact List.prefix_append_right_inj (FB F P) |>.mpr (List.take_prefix _ _)

end G

/-! ## 5. The sign settings from the external offers -/

/-- The settings `(bD, cap)` of the accepted sign-OK commands before `T`. -/
def sacc (W : SeqW) (E : Nat → EIn) (T : Nat) : List (BitVec 5 × BitVec 33) :=
  acc (fun t => W.cSOk t) (fun t => ((E t).bD, (E t).cap)) 0 T

/-- The settings at a load phase's entry step. -/
def setAt (F : FdS) (t0 : Nat) : BitVec 5 × BitVec 33 := (F.bd t0, F.cap t0)

/-- The idle machine over (`keyValidR` as of the next `IDLE`, `seedCntR`): one offer. -/
def sgS (s : Bool × BitVec 6) (e : EIn) : Bool × BitVec 6 :=
  (if aKg 1#5 s.2 e then true else if aClr 1#5 e then false else if aLd 1#5 e then false else s.1, scNext 1#5 s.2 e)
def sOut (s : Bool × BitVec 6) (e : EIn) : List (BitVec 5 × BitVec 33) :=
  if aSOk 1#5 s.1 e then [(e.bD, e.cap)] else []
/-- The accepted sign-OK settings as a function of the offer list. -/
def sAccL : Bool × BitVec 6 → List EIn → List (BitVec 5 × BitVec 33)
  | _, [] => []
  | s, e :: L => sOut s e ++ sAccL (sgS s e) L

theorem sAccL_append : ∀ (s : Bool × BitVec 6) (L M : List EIn), sAccL s (L ++ M) = sAccL s L ++ sAccL (L.foldl sgS s) M
  | s, [], M => rfl
  | s, e :: L, M => by
    show sOut s e ++ sAccL (sgS s e) (L ++ M) = (sOut s e ++ sAccL (sgS s e) L) ++ _
    rw [sAccL_append (sgS s e) L M, List.append_assoc]; rfl

theorem sAccL_compat (s : Bool × BitVec 6) {L1 L2 : List EIn} (h : L1 <+: L2 ∨ L2 <+: L1) :
    sAccL s L1 <+: sAccL s L2 ∨ sAccL s L2 <+: sAccL s L1 := by
  rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Or.inl ⟨_, (sAccL_append s L1 r).symm⟩
  · exact Or.inr ⟨_, (sAccL_append s L2 r).symm⟩

/-- `keyValidR` normalized to the next `IDLE` (true during a key generation) and `seedCntR`. -/
def nuOf (W : SeqW) (sc : Nat → BitVec 6) (t : Nat) : Bool × BitVec 6 :=
  (if (W.st t == 2#5 || W.st t == 3#5) then true else W.kv t, sc t)

/-- One `IDLE` step with an offer, normalized (the generated command lets, `idleTgt`, the `keyValidR` and `seedCntR`
    lines). -/
theorem idle_nu (e : EIn) (kv kd : Bool) (sc : BitVec 6) :
    ((if (idleTgt (aClr 1#5 e) (aKg 1#5 sc e) (aSOk 1#5 kv e) (aSNo 1#5 kv e) (aKNo 1#5 sc e) == 2#5 ||
          idleTgt (aClr 1#5 e) (aKg 1#5 sc e) (aSOk 1#5 kv e) (aSNo 1#5 kv e) (aKNo 1#5 sc e) == 3#5) then true
      else (if aClr 1#5 e then false else if aLd 1#5 e then false else if aKg 1#5 sc e then false else
        if (1#5 == 3#5 && kd) then true else kv)), scNext 1#5 sc e) = sgS (kv, sc) e := by
  unfold sgS
  congr 1
  rcases e with ⟨c, k, sg, l, _, _, _, _, _, _, _, _⟩
  simp only [aClr, aKg, aKgAny, aLd, aSOk, aSNo, aKNo, aSign, aIdle]
  cases c <;> cases k <;> cases l <;> cases sg <;> cases kv <;> by_cases hq : (sc == 32#6) = true <;>
    simp [hq, idleTgt]

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E : Nat → EIn}
  {sc : Nat → BitVec 6}

theorem eoff_step (W : SeqW) (E : Nat → EIn) (T : Nat) :
    eoff W E (T + 1) = eoff W E T ++ (if (aIdle (W.st T) && presented (E T)) then [mask (E T)] else []) := by
  unfold eoff; rw [acc_step]

theorem nu_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) : ∀ t, nuOf W sc t = (eoff W E t).foldl sgS (false, 0#6)
  | 0 => by
    show nuOf W sc 0 = (false, 0#6)
    simp [nuOf, hW.st0, he.sc0, hW.kv0]
  | t + 1 => by
    rw [eoff_step, List.foldl_append, ← nu_eoff hW he t]
    have hsc := he.scs t
    have hkv := hW.kvs t
    have hst := hW.step t
    by_cases h1 : W.st t = 1#5
    · rw [he.clr, he.kg, he.sok, he.sno, he.kno, hW.dlo t (by rw [h1]; decide), h1, stNext_idle] at hst
      rw [he.clr, he.ld, he.kg, h1] at hkv
      rw [h1] at hsc
      simp only [nuOf, h1, hst, hkv, hsc, aIdle]
      cases hp : presented (E t)
      · obtain ⟨a, b, c, d, -⟩ := not_presented hp
        simp [sgS, aClr, aKg, aKgAny, aLd, aSOk, aSNo, aKNo, aSign, aIdle, idleTgt, scNext, a, b, c, d]
      · simp only [beq_self_eq_true, Bool.true_and, if_true, List.foldl_cons, List.foldl_nil]
        show _ = sgS (W.kv t, sc t) (E t)
        rw [← idle_nu (E t) (W.kv t) (kr_doneR (KR kx t)) (sc t)]
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hW.off t h1
      rw [a1, a2, a3, a4, a5] at hst
      rw [a1, a6, a2] at hkv
      have hsc' : sc (t + 1) = sc t := by
        rw [hsc]; simp [scNext, aClr, aKgAny, aLd, aIdle, h1]
      simp only [aIdle, show (W.st t == 1#5) = false by simpa using h1, Bool.false_and, Bool.false_eq_true,
        if_false, List.foldl_nil]
      simp only [nuOf, hsc']
      congr 1
      by_cases h2 : W.st t = 2#5
      · have : W.st (t + 1) = 3#5 := by rw [hst, h2]; rfl
        simp [this, h2]
      · by_cases h3 : W.st t = 3#5
        · have : W.st (t + 1) = (if kr_doneR (KR kx t) then 1#5 else 3#5) := by
            rw [hst, h3, hW.dlo t (by rw [h3]; decide)]; cases kr_doneR (KR kx t) <;> rfl
          rw [hkv, this, h3]
          cases kr_doneR (KR kx t) <;> simp
        · have n2 : W.st (t + 1) ≠ 2#5 := by
            intro e; rw [hst] at e
            rcases into2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with c | c
            · exact absurd c (by decide)
            · exact h2 c
          have n3 : W.st (t + 1) ≠ 3#5 := by
            intro e; rw [hst] at e
            rcases into3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e with c | c
            · exact h2 c
            · exact h3 c
          have hkv' : W.kv (t + 1) = W.kv t := by rw [hkv]; simp [h3]
          simp [n2, n3, h2, h3, hkv']

/-- THE ACCEPTED SIGN SETTINGS ARE A FUNCTION OF THE EXTERNAL OFFERS. -/
theorem sacc_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) : ∀ T, sacc W E T = sAccL (false, 0#6) (eoff W E T)
  | 0 => rfl
  | T + 1 => by
    have ih := sacc_eoff hW he T
    unfold sacc at ih ⊢
    rw [acc_step, ih, eoff_step, sAccL_append]
    congr 1
    by_cases h1 : W.st T = 1#5
    · have hn := nu_eoff hW he T
      simp only [nuOf, h1] at hn
      rw [he.sok, h1]
      simp only [aIdle, beq_self_eq_true, Bool.true_and]
      cases hp : presented (E T)
      · obtain ⟨-, -, c, -, -⟩ := not_presented hp
        simp [aSOk, aSign, c, sAccL]
      · simp only [if_true, ← hn]
        show _ = sOut (W.kv T, sc T) (mask (E T)) ++ []
        simp only [sOut, List.append_nil]
        cases hs : aSOk 1#5 (W.kv T) (E T)
        · have : aSOk 1#5 (W.kv T) (mask (E T)) = false := hs
          simp [this]
        · have : aSOk 1#5 (W.kv T) (mask (E T)) = true := hs
          have hsg : (E T).sign = true := by
            simp only [aSOk, aSign, Bool.and_eq_true] at hs; exact hs.1.1.2
          rw [this]; simp [mask, hsg]
    · rw [(hW.off T h1).2.2.1]
      simp [aIdle, h1, sAccL]

theorem sok_lets {st : BitVec 5} {kv : Bool} {sc : BitVec 6} {e : EIn} (h : aSOk st kv e = true) :
    aClr st e = false ∧ aKg st sc e = false := by
  unfold aSOk aSign at h
  revert h; unfold aKg
  cases aClr st e <;> cases aKgAny st e <;> simp

/-- The settings at the load phases are a prefix of the accepted sign settings. -/
theorem setl_sacc (hW : SeqOK W kx lx) (he : SeqE W D E sc) {x : Nat → DInV} {F : FdS} (hf : DFeed W E x F) :
    ∀ T, (W.st T = 4#5 ∧ (ent W T).map (setAt F) ++ [setAt F T] = sacc W E T) ∨
      (W.st T ≠ 4#5 ∧ (ent W T).map (setAt F) = sacc W E T)
  | 0 => Or.inr ⟨by rw [hW.st0]; decide, rfl⟩
  | T + 1 => by
    have ih := setl_sacc hW he hf T
    have hs : sacc W E (T + 1) = sacc W E T ++ (if W.cSOk T then [((E T).bD, (E T).cap)] else []) := by
      unfold sacc; rw [acc_step]
    rw [ent_step, hs]
    rcases ih with ⟨h4, hm⟩ | ⟨h4, hm⟩
    · have hok : W.cSOk T = false := (hW.off T (by rw [h4]; decide)).2.2.1
      have hsg := sgn_off hW T (by rw [h4]; decide)
      rw [hok]; simp only [Bool.false_eq_true, if_false, List.append_nil]
      have hst := w_st4 hW T h4
      by_cases hse : W.se T = true
      · rw [hse] at hst
        have hi : isEnt W T = true := by simp [isEnt, h4, hst]
        refine Or.inr ⟨by rw [hst]; decide, ?_⟩
        rw [hi]; simpa using hm
      · simp only [Bool.not_eq_true] at hse
        rw [hse] at hst
        have hi : isEnt W T = false := by simp [isEnt, hst]
        refine Or.inl ⟨by rw [hst]; rfl, ?_⟩
        rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
        rw [← hm]; simp [setAt, hf.bds, hf.cps, hsg]
    · have hi : isEnt W T = false := by simp [isEnt, h4]
      rw [hi]; simp only [Bool.false_eq_true, if_false, List.append_nil]
      by_cases hn : W.st (T + 1) = 4#5
      · have hst := hW.step T
        rw [hn] at hst
        rcases into4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst.symm with c | c
        · rw [c]
          refine Or.inl ⟨hn, ?_⟩
          rw [← hm]; simp [setAt, hf.bds, hf.cps, c]
        · exact absurd c h4
      · have hok : W.cSOk T = false := by
          cases c : W.cSOk T
          · rfl
          · exfalso; apply hn
            have h1 : W.st T = 1#5 := by
              apply Classical.byContradiction; intro n
              rw [(hW.off T n).2.2.1] at c; exact absurd c (by decide)
            have hst := hW.step T
            have hsok := he.sok T
            rw [c] at hsok
            have hcl : W.cClr T = false := by rw [he.clr]; exact (sok_lets (sc := sc T) hsok.symm).1
            have hkg : W.cKg T = false := by rw [he.kg]; exact (sok_lets (sc := sc T) hsok.symm).2
            rw [hst, hcl, hkg, c, hW.dlo T (by rw [h1]; decide), h1, stNext_idle]
            rfl
        rw [hok]; simp only [Bool.false_eq_true, if_false, List.append_nil]
        exact Or.inr ⟨hn, hm⟩

theorem setl_pre (hW : SeqOK W kx lx) (he : SeqE W D E sc) {x : Nat → DInV} {F : FdS} (hf : DFeed W E x F)
    (T : Nat) : (ent W T).map (setAt F) <+: sacc W E T := by
  rcases setl_sacc hW he hf T with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← h]; exact List.prefix_append _ _
  · rw [h]; exact List.prefix_refl _

end G

/-! ## 6. `DCmdPre` -/

/-- THE WINDOW CONDITION: at the load phases with the same index entered before the bounds, the 112 bytes the entry
    pointers designate in the two memories (contents at the entry) agree. -/
def WinPre (W1 : SeqW) (F1 : FdS) (W2 : SeqW) (F2 : FdS) (B1 B2 : Nat) : Prop :=
  ∀ (k u1 u2 : Nat), (ent W1 B1)[k]? = some u1 → (ent W2 B2)[k]? = some u2 → winL F1 (u1 + 1) = winL F2 (u2 + 1)

theorem winpre_mono {W1 W2 : SeqW} {F1 F2 : FdS} {B1 B2 B1' B2' : Nat} (h1 : B1' ≤ B1) (h2 : B2' ≤ B2)
    (h : WinPre W1 F1 W2 F2 B1 B2) : WinPre W1 F1 W2 F2 B1' B2' :=
  fun k u1 u2 a b => h k u1 u2 (idx_of_pre (acc_le _ _ h1) a) (idx_of_pre (acc_le _ _ h2) b)

section G

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6} {x1 x2 : Nat → DInV} {F1 F2 : FdS}

/-- THE DIGEST'S IDLE COMMANDS AGREE UP TO THE BOUNDS, from the external offers (`EPre`, which gives the sign
    settings) and the windows (`WinPre`, the memory contents at the load phases). -/
theorem dcmdpre_feed (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (hd1 : DigOK W1 x1) (hd2 : DigOK W2 x2) (f1 : DFeed W1 E1 x1 F1)
    (f2 : DFeed W2 E2 x2 F2) (B1 B2 : Nat) (hep : EPre W1 E1 W2 E2 B1 B2) (hw : WinPre W1 F1 W2 F2 B1 B2) :
    DCmdPre x1 x2 B1 B2 := by
  -- the settings
  have hS : (ent W1 B1).map (setAt F1) <+: (ent W2 B2).map (setAt F2) ∨
      (ent W2 B2).map (setAt F2) <+: (ent W1 B1).map (setAt F1) := by
    refine compat_of_pre (setl_pre h1 e1 f1 B1) (setl_pre h2 e2 f2 B2) ?_
    rw [sacc_eoff h1 e1, sacc_eoff h2 e2]
    exact sAccL_compat _ (hep B1 B2 (Nat.le_refl _) (Nat.le_refl _))
  -- the blocks
  have hB : (ent W1 B1).map (blkAt F1) <+: (ent W2 B2).map (blkAt F2) ∨
      (ent W2 B2).map (blkAt F2) <+: (ent W1 B1).map (blkAt F1) := by
    refine compat_of_idx _ _ (fun k b1 b2 hb1 hb2 => ?_)
    rw [List.getElem?_map] at hb1 hb2
    cases hu1 : (ent W1 B1)[k]? with
    | none => rw [hu1] at hb1; exact absurd hb1 (by simp)
    | some u1 =>
      cases hu2 : (ent W2 B2)[k]? with
      | none => rw [hu2] at hb2; exact absurd hb2 (by simp)
      | some u2 =>
        rw [hu1] at hb1; rw [hu2] at hb2
        simp only [Option.map_some, Option.some.injEq] at hb1 hb2
        subst hb1 hb2
        have hs := idx_of_compat hS (k := k) (a := setAt F1 u1) (b := setAt F2 u2)
          (by rw [List.getElem?_map, hu1]; rfl) (by rw [List.getElem?_map, hu2]; rfl)
        simp only [setAt, Prod.mk.injEq] at hs
        unfold blkAt
        rw [hw k u1 u2 hu1 hu2, hs.1, hs.2]
  have hF := compat_flatten hB
  intro T1 T2 hT1 hT2
  refine compat_of_pre ((cmds_pre_blocks h1 hd1 f1 T1).trans ?_) ((cmds_pre_blocks h2 hd2 f2 T2).trans ?_) hF
  · unfold FB; obtain ⟨r, hr⟩ := acc_le (isEnt W1) id hT1
    exact ⟨(r.map (blkAt F1)).flatten, by rw [← List.flatten_append, ← List.map_append]; unfold ent; rw [hr]⟩
  · unfold FB; obtain ⟨r, hr⟩ := acc_le (isEnt W2) id hT2
    exact ⟨(r.map (blkAt F2)).flatten, by rw [← List.flatten_append, ← List.map_append]; unfold ent; rw [hr]⟩

end G

end Sparkle.IP.PQC.Proof.DigFeed

#print axioms Sparkle.IP.PQC.Proof.DigFeed.into5
#print axioms Sparkle.IP.PQC.Proof.DigFeed.into4
#print axioms Sparkle.IP.PQC.Proof.DigFeed.seg_step
#print axioms Sparkle.IP.PQC.Proof.DigFeed.ld_run
#print axioms Sparkle.IP.PQC.Proof.DigFeed.ld_byte
#print axioms Sparkle.IP.PQC.Proof.DigFeed.isCmd_feed
#print axioms Sparkle.IP.PQC.Proof.DigFeed.phI
#print axioms Sparkle.IP.PQC.Proof.DigFeed.cmds_pre_blocks
#print axioms Sparkle.IP.PQC.Proof.DigFeed.idle_nu
#print axioms Sparkle.IP.PQC.Proof.DigFeed.nu_eoff
#print axioms Sparkle.IP.PQC.Proof.DigFeed.sacc_eoff
#print axioms Sparkle.IP.PQC.Proof.DigFeed.setl_pre
#print axioms Sparkle.IP.PQC.Proof.DigFeed.dcmdpre_feed
