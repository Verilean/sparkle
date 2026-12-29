/-
  IP.PQC.Proof.SeedWin — THE SEED WINDOWS (`SWinPreK`, the 32 seed-buffer bytes `sM` from `sP` at the `LD_F` entries)
  DERIVED from the external seed loads, for ANY sequencer whose seed buffer is wired as the generated top's
  (notes/pqc/shared-sponge.md, section 15.26).

  1. THE SEED-BUFFER WIRING CONDITION `SFeed W E F G M wp` (`G` the FORS-side signals `GS` of ForsFeed: `sP`, `sM`;
     `M` the memory-side signals of MemWin, for the sweep counter `sw`; `wp` the wipe flag), in EVERY state: the
     buffer is 0 at reset and `wp` is false; `wp` is set by an accepted clear (`cClr`) and cleared at the end of a
     sweep (`SWP` with `sw`); at `IDLE` an offered seed byte (`ld`, WHATEVER command comes with it) is written at `sP`
     and `sP` advances; at `SWP` `sP` holds and the byte at `sw[6:0]` is cleared ONLY when `wp` is set (the clear-wipe;
     the normal sweep after a sign / an error leaves the buffer as it is); elsewhere the buffer holds and `sP` advances
     only in `LD_F` / `LD_L` segment 1; the `LD_L` counters (entry, segment ends 19 / 31 / 19 = `lvL`, step end).
  2. THE PHASES RETURN THE POINTER (`lf_ret`, `ll_run`, `ll_ret`): an `LD_F` phase (52 cycles) and an `LD_L` phase
     (72 cycles: 20 + 32 + 20) advance `sP` exactly 32 times (in segment 1), so `sP` is back at its entry value
     (5-bit pointer) and the buffer is unchanged at the exit.
  3. THE WIPE (`wp_off`, `wipe_inv`, `wipe_end`): `wp` is false outside `SWP`; in a sweep with `wp`, every address
     below `sw` holds 0; at the step `SWP -> IDLE` of such a sweep every byte is 0 (`sw` reaches 8191 > 127).
  4. THE SEED WINDOW OF THE OFFERS (`sStep`, `swin`): over the external offer history `eoff` (MemWin): a clear gives
     the zero window (the byte offered with it, if any, is written first and then wiped); otherwise an offered seed
     byte is shifted in (the write at `sP` followed by the increment: the 32 bytes from the new `sP` are the old ones
     shifted by one with the new byte last); other offers leave it. The order of a simultaneous offer is the
     generated one: the seed write happens at `IDLE` whatever command comes with it (a sign or a keygen offered with
     a seed byte is refused, `aSOk` / `aKg` require `!ld`, the byte stays).
  5. THE INVARIANT (`sq`): outside `LD_F` / `LD_L` and outside a wiping sweep, the 32 bytes from `sP` are
     `swin (eoff W E t)`; in a wiping sweep the window of the offers is 0 and the swept part of the buffer is 0; in
     `LD_F` / `LD_L` the invariant holds at the entry step of the phase. Independent of the other configuration (no
     layer count, no phase count is compared). `seed_entry`: at an `LD_F` entry,
     `swinL G (t0 + 1) = (List.range 32).map (swin (eoff W E (t0 + 1)))`.
  6. TWO CONFIGURATIONS (`pent_att`, `swinpre_of`): the `k`-th phase entries (both `LD_F`) lie in the attempts with the
     same index (phase kinds from `BPre8`, as in ForsWin), whose offer histories end with the same accepted sign-OK
     offer, so `EPre` makes them EQUAL (`eq_of_last`); `swinpre_of`: `SWinPreK` from `EPre` (+ `DCmdPre` for the
     attempt index). `fwinpre_s`: `FWinPreK` from `WinPre` + `EPre` (no `SWinPreK`).
-/
import IP.PQC.Proof.ForsWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.SeedWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestModel (DInV RunOK)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK bpre8_of)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed ent isEnt itn wr w_st5 w_st6 w_into5 w_into6 idx_of_pre acc_le eoff_step
  WinPre)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed w_st0 ext7 eoff_const eoff_off idle_step idleTgt_cases acc_mem eoff_entry
  eq_of_last)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsBlk
open Sparkle.IP.PQC.Proof.ForsWin (swinL SWinPreK fwinpre_of)

/-! ## 1. The seed-buffer wiring condition -/

/-- The last byte index of each `LD_L` segment (the generated `segLastV` in state 14). -/
def lvL (s : BitVec 3) : BitVec 8 :=
  if s == 0#3 then 19#8 else if s == 1#3 then 31#8 else if s == 2#3 then 19#8 else 0#8

/-- THE SEED-BUFFER WIRING CONDITION (see the header, item 1). -/
structure SFeed (W : SeqW) (E : Nat → EIn) (F : FdS) (G : GS) (M : MS) (wp : Nat → Bool) : Prop where
  sm0 : ∀ a, G.sM 0 a = 0#8
  wp0 : wp 0 = false
  wps : ∀ t, wp (t + 1) = (if W.cClr t then true else if (W.st t == 0#5 && W.sw t) then false else wp t)
  sid : ∀ t, W.st t = 1#5 → G.sP (t + 1) = (if (E t).ld then G.sP t + 1#5 else G.sP t) ∧
    G.sM (t + 1) = (if (E t).ld then wr (G.sM t) (0#2 ++ G.sP t) (E t).ldD else G.sM t)
  ssw : ∀ t, W.st t = 0#5 → G.sP (t + 1) = G.sP t ∧
    G.sM (t + 1) = (if wp t then wr (G.sM t) ((M.sw t).extractLsb' 0 7) 0#8 else G.sM t)
  soth : ∀ t, W.st t ≠ 0#5 → W.st t ≠ 1#5 → G.sM (t + 1) = G.sM t ∧
    G.sP (t + 1) = (if ((W.st t == 6#5 || W.st t == 14#5) && F.seg t == 1#3) then G.sP t + 1#5 else G.sP t)
  len : ∀ t, W.st t ≠ 14#5 → W.st (t + 1) = 14#5 → F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8
  lrun : ∀ t, W.st t = 14#5 → W.st (t + 1) = 14#5 →
    F.c (t + 1) = (if F.c t == lvL (F.seg t) then 0#8 else F.c t + 1#8) ∧
    F.seg (t + 1) = (if F.c t == lvL (F.seg t) then F.seg t + 1#3 else F.seg t)
  lse : ∀ t, W.st t = 14#5 → W.se t = ((F.c t == lvL (F.seg t)) && (F.seg t == 2#3))

/-- At `IDLE` the seed write is the one the accepted-command record names (`cmdAt`'s `ld` / `ldD` fields are `W.ld`
    and `D.ldD`, `SeqE`). -/
theorem sid_cmd {W : SeqW} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6} (he : SeqE W D E sc) (t : Nat)
    (h1 : W.st t = 1#5) : W.ld t = (E t).ld ∧ D.ldD t = (E t).ldD := by
  rw [he.ld, he.dld, h1]; exact ⟨by simp [aLd, aIdle], rfl⟩

/-! ## 2. The `LD_F` and `LD_L` phases return the pointer -/

theorem stNext14 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 14#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 15#5 else 14#5) := by
  cases se <;> rfl

/-- The `LD_L` counters `r` cycles after the entry, and the pointer offset. -/
def segL (r : Nat) : BitVec 3 := if r < 20 then 0#3 else if r < 52 then 1#3 else 2#3
def cL (r : Nat) : BitVec 8 := BitVec.ofNat 8 (if r < 20 then r else if r < 52 then r - 20 else r - 52)
def offL (r : Nat) : Nat := min (r - 20) 32

theorem segL_step : ∀ r : Fin 71,
    (if cL r.1 == lvL (segL r.1) then segL r.1 + 1#3 else segL r.1) = segL (r.1 + 1) ∧
    (if cL r.1 == lvL (segL r.1) then 0#8 else cL r.1 + 1#8) = cL (r.1 + 1) ∧
    ((cL r.1 == lvL (segL r.1)) && (segL r.1 == 2#3)) = false := by
  decide +kernel

theorem segL_end : ((cL 71 == lvL (segL 71)) && (segL 71 == 2#3)) = true := by decide +kernel

theorem segL_1 (r : Nat) : (segL r == 1#3) = decide (20 ≤ r ∧ r < 52) := by
  unfold segL
  by_cases a : r < 20
  · simp [a]; omega
  · by_cases b : r < 52 <;> simp [a, b] <;> omega

/-- The run invariant of an `LD_L` phase entered at `u`. -/
structure RunL (W : SeqW) (F : FdS) (G : GS) (u r : Nat) : Prop where
  st : W.st (u + r) = 14#5
  seg : F.seg (u + r) = segL r
  c : F.c (u + r) = cL r
  q : G.sP (u + r) = G.sP u + BitVec.ofNat 5 (offL r)
  sm : G.sM (u + r) = G.sM u

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}
  {x : Nat → DInV} {xf : Nat → FInV} {F : FdS} {G : GS} {M : MS} {wp : Nat → Bool} {xD : Nat → DInV}

theorem w_st14 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 14#5) :
    W.st (t + 1) = (if W.se t then 15#5 else 14#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext14]

theorem ll_step (hW : SeqOK W kx lx) (hs : SFeed W E F G M wp) (u r : Nat) (hr : r < 71) (H : RunL W F G u r) :
    RunL W F G u (r + 1) := by
  have hse : W.se (u + r) = false := by
    rw [hs.lse _ H.st, H.c, H.seg]; exact (segL_step ⟨r, hr⟩).2.2
  have hs1 : W.st (u + r + 1) = 14#5 := by rw [w_st14 hW _ H.st, hse]; rfl
  obtain ⟨ec, es⟩ := hs.lrun _ H.st hs1
  obtain ⟨em, eq⟩ := hs.soth _ (by rw [H.st]; decide) (by rw [H.st]; decide)
  rw [H.c, H.seg, (segL_step ⟨r, hr⟩).1] at es
  rw [H.c, H.seg, (segL_step ⟨r, hr⟩).2.1] at ec
  rw [H.st, H.seg] at eq
  have e : u + (r + 1) = u + r + 1 := by omega
  refine ⟨by rw [e]; exact hs1, by rw [e]; exact es, by rw [e]; exact ec, ?_, by rw [e, em, H.sm]⟩
  rw [e, eq, H.q, segL_1]
  simp only [show (14#5 == 6#5) = false by decide, show (14#5 == 14#5) = true by decide, Bool.false_or,
    Bool.true_and]
  by_cases h : 20 ≤ r ∧ r < 52
  · simp only [h, decide_true, ite_true, offL]
    rw [show min (r + 1 - 20) 32 = min (r - 20) 32 + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, offL]
    rw [show min (r + 1 - 20) 32 = min (r - 20) 32 by omega]

/-- ONE `LD_L` PHASE: from its entry `t0 + 1`, 72 cycles in `LD_L` (20 + 32 + 20 bytes), then `L_S`. -/
theorem ll_run (hW : SeqOK W kx lx) (hs : SFeed W E F G M wp) (t0 : Nat) (h : W.st t0 ≠ 14#5)
    (h14 : W.st (t0 + 1) = 14#5) : (∀ r, r ≤ 71 → RunL W F G (t0 + 1) r) ∧ W.st (t0 + 1 + 72) = 15#5 := by
  have H : ∀ r, r ≤ 71 → RunL W F G (t0 + 1) r := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨a, b⟩ := hs.len t0 h h14
      exact ⟨h14, a, b, by simp [offL], rfl⟩
    | succ r ih => intro hr; exact ll_step hW hs _ r (by omega) (ih (by omega))
  refine ⟨H, ?_⟩
  have H1 := H 71 (by omega)
  have hse : W.se (t0 + 1 + 71) = true := by rw [hs.lse _ H1.st, H1.c, H1.seg]; exact segL_end
  rw [show t0 + 1 + 72 = t0 + 1 + 71 + 1 by omega, w_st14 hW _ H1.st, hse]; rfl

theorem ofNat32 (p : BitVec 5) : p + BitVec.ofNat 5 31 + 1#5 = p := by revert p; decide +kernel

/-- `LD_L` RETURNS THE POINTER: `sP` advanced exactly 32 times, the buffer unchanged. -/
theorem ll_ret (hW : SeqOK W kx lx) (hs : SFeed W E F G M wp) (t0 : Nat) (h : W.st t0 ≠ 14#5)
    (h14 : W.st (t0 + 1) = 14#5) :
    G.sP (t0 + 1 + 72) = G.sP (t0 + 1) ∧ G.sM (t0 + 1 + 72) = G.sM (t0 + 1) := by
  obtain ⟨H, -⟩ := ll_run hW hs t0 h h14
  have H1 := H 71 (by omega)
  obtain ⟨em, eq⟩ := hs.soth _ (by rw [H1.st]; decide) (by rw [H1.st]; decide)
  rw [show t0 + 1 + 72 = t0 + 1 + 71 + 1 by omega, em, eq, H1.sm, H1.st, H1.seg, H1.q]
  refine ⟨?_, rfl⟩
  have : (segL 71 == 1#3) = false := by decide
  simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
  show G.sP (t0 + 1) + BitVec.ofNat 5 32 = _
  rw [show BitVec.ofNat 5 32 = 0#5 by decide, BitVec.add_zero]

/-- `LD_F` RETURNS THE POINTER: `sP` advanced exactly 32 times, the buffer unchanged. -/
theorem lf_ret (hW : SeqOK W kx lx) (hg : FFeed W E xf F G xD) (hs : SFeed W E F G M wp) (t0 : Nat)
    (h5 : W.st t0 = 5#5) (h6 : W.st (t0 + 1) = 6#5) :
    G.sP (t0 + 1 + 52) = G.sP (t0 + 1) ∧ G.sM (t0 + 1 + 52) = G.sM (t0 + 1) := by
  obtain ⟨H, -⟩ := lf_run hW hg t0 h5 h6
  have H1 := H 51 (by omega)
  obtain ⟨em, eq⟩ := hs.soth _ (by rw [H1.st]; decide) (by rw [H1.st]; decide)
  rw [show t0 + 1 + 52 = t0 + 1 + 51 + 1 by omega, em, eq, H1.sm, H1.st, H1.seg, H1.q]
  refine ⟨?_, rfl⟩
  simp only [show (6#5 == 6#5) = true by decide, Bool.true_or, Bool.true_and,
    show (segF 51 == 1#3) = true by decide, ite_true, sPF]
  exact ofNat32 _

/-! ## 3. The wipe -/

theorem wp_hold (hW : SeqOK W kx lx) (hs : SFeed W E F G M wp) (t : Nat) (h0 : W.st t ≠ 0#5)
    (h1 : W.st t ≠ 1#5) : wp (t + 1) = wp t := by
  rw [hs.wps, (hW.off t h1).1]
  have : (W.st t == 0#5) = false := by simpa using h0
  simp [this]

theorem stNext0' (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 0#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if sw then 1#5 else 0#5) := by
  cases sw <;> rfl

/-- `wp` is false outside `SWP`. -/
theorem wp_off (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hs : SFeed W E F G M wp) :
    ∀ t, W.st t ≠ 0#5 → wp t = false
  | 0, h => absurd hW.st0 h
  | t + 1, h => by
    by_cases a : W.st t = 0#5
    · have hst := w_st0 hW t a
      cases c : W.sw t
      · rw [c] at hst; exact absurd hst h
      · rw [hs.wps, (hW.off t (by rw [a]; decide)).1, a, c]; rfl
    by_cases b : W.st t = 1#5
    · rw [hs.wps]
      cases c : W.cClr t
      · have : (W.st t == 0#5) = false := by simpa using a
        simp only [this, Bool.false_and, Bool.false_eq_true, ite_false]
        exact wp_off hW he hs t a
      · exfalso; apply h
        rw [idle_step hW he t b]
        have : aClr 1#5 (E t) = true := by rw [← b, ← he.clr]; exact c
        rw [this]; rfl
    · rw [wp_hold hW hs t a b]; exact wp_off hW he hs t a

/-- WHICH SWEEP WIPES: a sweep entered from a state other than `SWP` wipes exactly when it was entered by an accepted
    clear (`wp` at the first `SWP` cycle is `cClr` of the step before). -/
theorem wp_entry (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hs : SFeed W E F G M wp) (t : Nat)
    (h0 : W.st t ≠ 0#5) : wp (t + 1) = W.cClr t := by
  rw [hs.wps]
  have : (W.st t == 0#5) = false := by simpa using h0
  cases W.cClr t <;> simp [this, wp_off hW he hs t h0]

/-- THE NORMAL SWEEP (after a sign, an error or the reset; `wp` false) leaves the seed buffer and its pointer. -/
theorem normal_sweep (hs : SFeed W E F G M wp) (t : Nat) (h0 : W.st t = 0#5) (hw : wp t = false) :
    G.sM (t + 1) = G.sM t ∧ G.sP (t + 1) = G.sP t := by
  obtain ⟨a, b⟩ := hs.ssw t h0
  rw [hw] at b; exact ⟨b, a⟩

end G

/-! ## 4. The seed window of the offers -/

def zs : Nat → BitVec 8 := fun _ => 0#8
/-- One seed byte written at `sP`, then `sP` advanced: the 32 bytes from the new `sP` are the old ones shifted. -/
def spush (w : Nat → BitVec 8) (b : BitVec 8) : Nat → BitVec 8 := fun j => if j = 31 then b else w (j + 1)
/-- One offer: a clear wipes, otherwise an offered seed byte is shifted in. -/
def sStep (w : Nat → BitVec 8) (e : EIn) : Nat → BitVec 8 := if e.clr then zs else if e.ld then spush w e.ldD else w
/-- THE SEED WINDOW of an offer history. -/
def swin (L : List EIn) : Nat → BitVec 8 := L.foldl sStep zs

/-- The 32 bytes of the buffer from `sP` are `w`. -/
def swOk (G : GS) (t : Nat) (w : Nat → BitVec 8) : Prop :=
  ∀ j, j < 32 → G.sM t (0#2 ++ (G.sP t + BitVec.ofNat 5 j)) = w j

theorem sStep_mask (w : Nat → BitVec 8) (e : EIn) : sStep w (mask e) = sStep w e := by
  unfold sStep mask
  cases e.clr <;> cases h : e.ld <;> simp [h]

theorem swin_snoc (L : List EIn) (e : EIn) : swin (L ++ [e]) = sStep (swin L) e := by
  unfold swin; rw [List.foldl_append]; rfl

theorem app_ne : ∀ (p : BitVec 5) (j : Fin 32),
    ((0#2 ++ (p + 1#5 + BitVec.ofNat 5 j.1)) == (0#2 ++ p)) = (j.1 == 31) := by decide +kernel

theorem add_one_ofNat (p : BitVec 5) (j : Nat) : p + 1#5 + BitVec.ofNat 5 j = p + BitVec.ofNat 5 (j + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#5]

/-- The window after a seed write at `sP` and the increment. -/
theorem swOk_push (G : GS) (t : Nat) (w : Nat → BitVec 8) (b : BitVec 8) (hw : swOk G t w)
    (hq : G.sP (t + 1) = G.sP t + 1#5) (hm : G.sM (t + 1) = wr (G.sM t) (0#2 ++ G.sP t) b) :
    swOk G (t + 1) (spush w b) := by
  intro j hj
  rw [hm, hq]
  unfold wr spush
  rw [app_ne (G.sP t) ⟨j, hj⟩]
  by_cases h : j = 31
  · subst h; simp
  · have : (j == 31) = false := by simpa using h
    rw [this]; simp only [Bool.false_eq_true, ite_false, h]
    rw [add_one_ofNat]; exact hw (j + 1) (by omega)

/-! ## 5. The invariant -/

/-- The seed invariant at a cycle outside `LD_F` / `LD_L`. -/
def SP (W : SeqW) (E : Nat → EIn) (G : GS) (M : MS) (wp : Nat → Bool) (t : Nat) : Prop :=
  (W.st t ≠ 0#5 → wp t = false) ∧
  (W.st t = 0#5 → wp t = true →
    (∀ a : BitVec 7, a.toNat < (M.sw t).toNat → G.sM t a = 0#8) ∧ swin (eoff W E t) = zs) ∧
  (¬ (W.st t = 0#5 ∧ wp t = true) → swOk G t (swin (eoff W E t)))

/-- The seed invariant at every cycle (inside `LD_F` / `LD_L`: at the entry step of the phase). -/
def SQ (W : SeqW) (E : Nat → EIn) (G : GS) (M : MS) (wp : Nat → Bool) (t : Nat) : Prop :=
  ((W.st t ≠ 6#5 ∧ W.st t ≠ 14#5) → SP W E G M wp t) ∧
  (W.st t = 6#5 → ∃ t0, W.st t0 = 5#5 ∧ W.st (t0 + 1) = 6#5 ∧ t0 < t ∧ t ≤ t0 + 52 ∧ SP W E G M wp t0) ∧
  (W.st t = 14#5 → ∃ t0, W.st t0 ≠ 14#5 ∧ W.st (t0 + 1) = 14#5 ∧ t0 < t ∧ t ≤ t0 + 72 ∧ SP W E G M wp t0)

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}
  {x : Nat → DInV} {xf : Nat → FInV} {F : FdS} {G : GS} {M : MS} {wp : Nat → Bool} {xD : Nat → DInV}

/-- Over a stretch without `SWP` / `IDLE` where the buffer and the pointer return, the invariant carries over. -/
theorem sp_hold (hW : SeqOK W kx lx) (hs : SFeed W E F G M wp) (a b : Nat) (hP : SP W E G M wp a)
    (ha0 : W.st a ≠ 0#5) (hab : a ≤ b) (hr : ∀ v, a ≤ v → v < b → W.st v ≠ 0#5 ∧ W.st v ≠ 1#5)
    (hq : G.sP b = G.sP a) (hm : G.sM b = G.sM a) : SP W E G M wp b := by
  have hw0 := hP.1 ha0
  have hw := hP.2.2 (fun c => ha0 c.1)
  have heo : eoff W E b = eoff W E a := by
    rw [show b = a + (b - a) by omega]
    exact eoff_const W E a (b - a) (fun v p q => (hr v p (by omega)).2)
  have hwp : ∀ n, a + n ≤ b → wp (a + n) = wp a := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      obtain ⟨c0, c1⟩ := hr (a + n) (by omega) (by omega)
      rw [show a + (n + 1) = a + n + 1 by omega, wp_hold hW hs _ c0 c1, ih (by omega)]
  have hwb : wp b = false := by rw [show b = a + (b - a) by omega, hwp _ (by omega), hw0]
  refine ⟨fun _ => hwb, fun _ c => by rw [hwb] at c; exact absurd c (by decide), fun _ => ?_⟩
  intro j hj; rw [heo, hq, hm]; exact hw j hj

/-- The wiping sweep, one step. -/
theorem wipe_step (hm : MFeed W E kx F M) (hs : SFeed W E F G M wp) (t : Nat) (h0 : W.st t = 0#5)
    (hsw : W.sw t = false) (hw : wp t = true)
    (hz : ∀ a : BitVec 7, a.toNat < (M.sw t).toNat → G.sM t a = 0#8) (h0' : W.st (t + 1) = 0#5) :
    ∀ a : BitVec 7, a.toNat < (M.sw (t + 1)).toNat → G.sM (t + 1) a = 0#8 := by
  intro a ha
  rw [hm.sws t h0'] at ha; simp only [h0, ↓reduceIte] at ha
  have hne : M.sw t ≠ 8191#13 := by
    intro e; rw [hm.swe, e] at hsw; exact absurd hsw (by decide)
  have hlt : (M.sw t).toNat < 8191 := by
    have := (M.sw t).isLt
    have h2 : (M.sw t).toNat ≠ 8191 := fun e => hne (BitVec.eq_of_toNat_eq (by simpa using e))
    omega
  have e1 : (M.sw t + 1#13).toNat = (M.sw t).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  rw [e1] at ha
  rw [(hs.ssw t h0).2, hw]; simp only [ite_true]
  unfold wr
  split
  · rfl
  · rename_i hb
    by_cases hl : a.toNat < (M.sw t).toNat
    · exact hz a hl
    · exfalso; apply hb
      have ea : a.toNat = (M.sw t).toNat := by omega
      simp only [beq_iff_eq]
      have es : M.sw t = BitVec.ofNat 13 a.toNat := BitVec.eq_of_toNat_eq (by simp; have := a.isLt; omega)
      rw [es]; exact (ext7 a).symm

/-- AT THE END OF A WIPING SWEEP THE SEED BUFFER IS CLEAR. -/
theorem wipe_end (hm : MFeed W E kx F M) (hs : SFeed W E F G M wp) (t : Nat) (h0 : W.st t = 0#5)
    (hsw : W.sw t = true) (hw : wp t = true)
    (hz : ∀ a : BitVec 7, a.toNat < (M.sw t).toNat → G.sM t a = 0#8) (a : BitVec 7) : G.sM (t + 1) a = 0#8 := by
  rw [hm.swe] at hsw
  have e : M.sw t = 8191#13 := by simpa using hsw
  rw [(hs.ssw t h0).2, hw]; simp only [ite_true]
  unfold wr
  split
  · rfl
  · exact hz a (by rw [e]; have := a.isLt; simp; omega)

theorem sp_idle (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hm : MFeed W E kx F M) (hs : SFeed W E F G M wp)
    (t : Nat) (h1 : W.st t = 1#5) (hP : SP W E G M wp t) : SP W E G M wp (t + 1) := by
  have hw0 : wp t = false := hP.1 (by rw [h1]; decide)
  have hw := hP.2.2 (fun c => by rw [h1] at c; exact absurd c.1 (by decide))
  have hst := idle_step hW he t h1
  obtain ⟨hq, hsm⟩ := hs.sid t h1
  have hwps := hs.wps t
  rw [he.clr, h1, hw0] at hwps
  simp only [show (1#5 == 0#5) = false by decide, Bool.false_and, Bool.false_eq_true, ite_false] at hwps
  cases hp : presented (E t)
  · obtain ⟨a, b, c, d, f⟩ := not_presented hp
    have he' : eoff W E (t + 1) = eoff W E t := by rw [eoff_step]; simp [hp]
    have hwp : wp (t + 1) = false := by rw [hwps]; simp [aClr, aIdle, a]
    rw [d] at hq hsm; simp only [Bool.false_eq_true, ite_false] at hq hsm
    refine ⟨fun _ => hwp, fun _ c => by rw [hwp] at c; exact absurd c (by decide), fun _ => ?_⟩
    intro j hj; rw [he', hq, hsm]; exact hw j hj
  · have he' : eoff W E (t + 1) = eoff W E t ++ [mask (E t)] := by rw [eoff_step]; simp [hp, aIdle, h1]
    rw [SP, he', swin_snoc, sStep_mask]
    cases hc : (E t).clr
    · have hwp : wp (t + 1) = false := by rw [hwps]; simp [aClr, aIdle, hc]
      refine ⟨fun _ => hwp, fun _ c => by rw [hwp] at c; exact absurd c (by decide), fun _ => ?_⟩
      unfold sStep; rw [hc]; simp only [Bool.false_eq_true, ite_false]
      cases hl : (E t).ld
      · rw [hl] at hq hsm; simp only [Bool.false_eq_true, ite_false] at hq hsm
        intro j hj; rw [hq, hsm]; exact hw j hj
      · rw [hl] at hq hsm; simp only [ite_true] at hq hsm
        exact swOk_push G t _ _ hw hq hsm
    · have hwp : wp (t + 1) = true := by rw [hwps]; simp [aClr, aIdle, hc]
      have h0 : W.st (t + 1) = 0#5 := by rw [hst]; simp [aClr, aIdle, hc, idleTgt]
      have hsw0 : M.sw (t + 1) = 0#13 := by rw [hm.sws t h0]; simp [h1]
      have hz : sStep (swin (eoff W E t)) (E t) = zs := by unfold sStep; rw [hc]; rfl
      refine ⟨fun c => absurd h0 c, fun _ _ => ⟨fun a ha => by rw [hsw0] at ha; simp at ha, hz⟩,
        fun c => absurd ⟨h0, hwp⟩ c⟩

theorem sp_swp (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (hs : SFeed W E F G M wp) (t : Nat)
    (h0 : W.st t = 0#5) (hP : SP W E G M wp t) : SP W E G M wp (t + 1) := by
  have he' := eoff_off W E t (by rw [h0]; decide)
  obtain ⟨hq, hsm⟩ := hs.ssw t h0
  have hst := w_st0 hW t h0
  have hwps := hs.wps t
  rw [(hW.off t (by rw [h0]; decide)).1, h0] at hwps
  rw [SP, he']
  cases c : W.sw t
  · rw [c] at hst hwps; simp only [Bool.false_eq_true, ite_false] at hst
    simp only [beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ite_false] at hwps
    rw [hwps]
    cases hw : wp t
    · have hok := hP.2.2 (fun d => by rw [hw] at d; exact absurd d.2 (by decide))
      rw [hw] at hsm; simp only [Bool.false_eq_true, ite_false] at hsm
      refine ⟨fun d => absurd hst d, fun _ d => absurd d (by decide), fun _ => ?_⟩
      intro j hj; rw [hq, hsm]; exact hok j hj
    · obtain ⟨hz, hzw⟩ := hP.2.1 h0 hw
      exact ⟨fun d => absurd hst d, fun _ _ => ⟨wipe_step hm hs t h0 c hw hz hst, hzw⟩,
        fun d => absurd ⟨hst, rfl⟩ d⟩
  · rw [c] at hst hwps; simp only [ite_true] at hst
    simp only [beq_self_eq_true, Bool.and_true, ite_true] at hwps
    refine ⟨fun _ => hwps, fun d => absurd d (by rw [hst]; decide), fun _ => ?_⟩
    cases hw : wp t
    · have hok := hP.2.2 (fun d => by rw [hw] at d; exact absurd d.2 (by decide))
      rw [hw] at hsm; simp only [Bool.false_eq_true, ite_false] at hsm
      intro j hj; rw [hq, hsm]; exact hok j hj
    · obtain ⟨hz, hzw⟩ := hP.2.1 h0 hw
      intro j hj; rw [hzw]; exact wipe_end hm hs t h0 c hw hz _

/-- THE SEED INVARIANT AT EVERY CYCLE. -/
theorem sq (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hm : MFeed W E kx F M) (hg : FFeed W E xf F G xD)
    (hs : SFeed W E F G M wp) : ∀ t, SQ W E G M wp t
  | 0 => by
    refine ⟨fun _ => ⟨fun h => absurd hW.st0 h, fun _ h => by rw [hs.wp0] at h; exact absurd h (by decide),
      fun _ => ?_⟩, fun h => by rw [hW.st0] at h; exact absurd h (by decide),
      fun h => by rw [hW.st0] at h; exact absurd h (by decide)⟩
    intro j hj; rw [hs.sm0]; rfl
  | t + 1 => by
    obtain ⟨q1, q6, q14⟩ := sq hW he hm hg hs t
    by_cases a6 : W.st t = 6#5
    · obtain ⟨t0, h5, h6, hlt, hle, hP⟩ := q6 a6
      obtain ⟨H, h7⟩ := lf_run hW hg t0 h5 h6
      by_cases b : W.st (t + 1) = 6#5
      · refine ⟨fun c => absurd b c.1, fun _ => ⟨t0, h5, h6, by omega, ?_, hP⟩,
          fun c => by rw [b] at c; exact absurd c (by decide)⟩
        apply Classical.byContradiction; intro c
        rw [show t0 + 1 + 52 = t + 1 by omega, b] at h7; exact absurd h7 (by decide)
      · have ht : t = t0 + 52 := by
          apply Classical.byContradiction; intro c
          have := (H (t + 1 - (t0 + 1)) (by omega)).st
          rw [show t0 + 1 + (t + 1 - (t0 + 1)) = t + 1 by omega] at this
          exact b this
        have hs7 : W.st (t + 1) = 7#5 := by rw [ht]; exact h7
        refine ⟨fun _ => ?_, fun c => absurd c b, fun c => by rw [hs7] at c; exact absurd c (by decide)⟩
        obtain ⟨rq, rm⟩ := lf_ret hW hg hs t0 h5 h6
        rw [ht]
        apply sp_hold hW hs t0 (t0 + 53) hP (by rw [h5]; decide) (by omega)
        · intro v p q
          by_cases e : v = t0
          · rw [e, h5]; decide
          · have := (H (v - (t0 + 1)) (by omega)).st
            rw [show t0 + 1 + (v - (t0 + 1)) = v by omega] at this
            rw [this]; decide
        · rw [show t0 + 53 = t0 + 1 + 52 by omega, rq]
          exact (hs.soth t0 (by rw [h5]; decide) (by rw [h5]; decide)).2.trans (by simp [h5])
        · rw [show t0 + 53 = t0 + 1 + 52 by omega, rm]
          exact (hs.soth t0 (by rw [h5]; decide) (by rw [h5]; decide)).1
    by_cases a14 : W.st t = 14#5
    · obtain ⟨t0, h13, h14, hlt, hle, hP⟩ := q14 a14
      obtain ⟨H, h15⟩ := ll_run hW hs t0 h13 h14
      have n0 : W.st t0 ≠ 0#5 := by
        intro e; have := w_st0 hW t0 e; rw [h14] at this
        revert this; cases W.sw t0 <;> decide
      have n1 : W.st t0 ≠ 1#5 := by
        intro e; have := idle_step hW he t0 e; rw [h14] at this
        rcases idleTgt_cases (aClr 1#5 (E t0)) (aKg 1#5 (sc t0) (E t0)) (aSOk 1#5 (W.kv t0) (E t0))
          (aSNo 1#5 (W.kv t0) (E t0)) (aKNo 1#5 (sc t0) (E t0)) with c | c | c | c | c <;>
          rw [c] at this <;> exact absurd this (by decide)
      have n6 : W.st t0 ≠ 6#5 := by
        intro e; have := w_st6 hW t0 e; rw [h14] at this
        revert this; cases W.se t0 <;> decide
      by_cases b : W.st (t + 1) = 14#5
      · refine ⟨fun c => absurd b c.2, fun c => by rw [b] at c; exact absurd c (by decide),
          fun _ => ⟨t0, h13, h14, by omega, ?_, hP⟩⟩
        apply Classical.byContradiction; intro c
        rw [show t0 + 1 + 72 = t + 1 by omega, b] at h15; exact absurd h15 (by decide)
      · have ht : t = t0 + 72 := by
          apply Classical.byContradiction; intro c
          have := (H (t + 1 - (t0 + 1)) (by omega)).st
          rw [show t0 + 1 + (t + 1 - (t0 + 1)) = t + 1 by omega] at this
          exact b this
        have hs15 : W.st (t + 1) = 15#5 := by rw [ht]; exact h15
        refine ⟨fun _ => ?_, fun c => by rw [hs15] at c; exact absurd c (by decide), fun c => absurd c b⟩
        obtain ⟨rq, rm⟩ := ll_ret hW hs t0 h13 h14
        have e0 := hs.soth t0 n0 n1
        have hq0 : G.sP (t0 + 1) = G.sP t0 := by
          rw [e0.2]
          have : (W.st t0 == 6#5 || W.st t0 == 14#5) = false := by simp [n6, h13]
          simp [this]
        rw [ht]
        apply sp_hold hW hs t0 (t0 + 73) hP n0 (by omega)
        · intro v p q
          by_cases e : v = t0
          · rw [e]; exact ⟨n0, n1⟩
          · have := (H (v - (t0 + 1)) (by omega)).st
            rw [show t0 + 1 + (v - (t0 + 1)) = v by omega] at this
            rw [this]; decide
        · rw [show t0 + 73 = t0 + 1 + 72 by omega, rq, hq0]
        · rw [show t0 + 73 = t0 + 1 + 72 by omega, rm, e0.1]
    · have hP := q1 ⟨a6, a14⟩
      by_cases b6 : W.st (t + 1) = 6#5
      · rcases w_into6 hW t b6 with c | c
        · exact ⟨fun d => absurd b6 d.1, fun _ => ⟨t, c, b6, by omega, by omega, hP⟩,
            fun d => by rw [b6] at d; exact absurd d (by decide)⟩
        · exact absurd c a6
      by_cases b14 : W.st (t + 1) = 14#5
      · exact ⟨fun d => absurd b14 d.2, fun d => by rw [b14] at d; exact absurd d (by decide),
          fun _ => ⟨t, a14, b14, by omega, by omega, hP⟩⟩
      refine ⟨fun _ => ?_, fun d => absurd d b6, fun d => absurd d b14⟩
      by_cases h1 : W.st t = 1#5
      · exact sp_idle hW he hm hs t h1 hP
      by_cases h0 : W.st t = 0#5
      · exact sp_swp hW hm hs t h0 hP
      · obtain ⟨em, eq⟩ := hs.soth t h0 h1
        apply sp_hold hW hs t (t + 1) hP h0 (by omega)
        · intro v p q; rw [show v = t by omega]; exact ⟨h0, h1⟩
        · rw [eq]; have : (W.st t == 6#5 || W.st t == 14#5) = false := by simp [a6, a14]
          simp [this]
        · exact em

/-- THE SEED WINDOW AT AN `LD_F` ENTRY: the 32 bytes of the buffer from `sP` are the window of the external offers up
    to the entry (no layer count, no phase count involved). -/
theorem seed_entry (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hm : MFeed W E kx F M) (hg : FFeed W E xf F G xD)
    (hs : SFeed W E F G M wp) (t0 : Nat) (h5 : W.st t0 = 5#5) (h6 : W.st (t0 + 1) = 6#5) :
    swinL G (t0 + 1) = (List.range 32).map (swin (eoff W E (t0 + 1))) := by
  have hP := (sq hW he hm hg hs t0).1 ⟨by rw [h5]; decide, by rw [h5]; decide⟩
  obtain ⟨em, eq⟩ := hs.soth t0 (by rw [h5]; decide) (by rw [h5]; decide)
  have hP1 := sp_hold hW hs t0 (t0 + 1) hP (by rw [h5]; decide) (by omega)
    (fun v p q => by rw [show v = t0 by omega, h5]; decide) (by rw [eq]; simp [h5]) em
  have hw := hP1.2.2 (fun c => by rw [h6] at c; exact absurd c.1 (by decide))
  unfold swinL
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  exact hw j hj

end G

/-! ## 6. Two configurations -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {E1 E2 : Nat → EIn}
  {D1 D2 : SeqD} {sc1 sc2 : Nat → BitVec 6}
  {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS} {xD1 xD2 : Nat → DInV} {M1 M2 : MS} {wp1 wp2 : Nat → Bool}
  {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE ATTEMPT OF THE `k`-TH PHASE ENTRY (both `LD_F`): the attempts' `RD -> LD_D` steps have the same index in `ent`
    (phase kinds from `BPre8`, as in ForsWin's `fwinpre_of`), and the offer history at each phase entry is the one at
    its attempt's `LD_D` entry. -/
theorem pent_att (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 F) (ok2 : RunOK xD2 F) (B1 B2 : Nat) (hc : DCmdPre xD1 xD2 B1 B2)
    (k t1 t2 : Nat) (ht1 : (pent W1 B1)[k]? = some t1) (ht2 : (pent W2 B2)[k]? = some t2) (a5 : W1.st t1 = 5#5)
    (b5 : W2.st t2 = 5#5) :
    ∃ (j w1 w2 : Nat), (ent W1 B1)[j]? = some w1 ∧ (ent W2 B2)[j]? = some w2 ∧
      eoff W1 E1 (t1 + 1) = eoff W1 E1 (w1 + 1) ∧ eoff W2 E2 (t2 + 1) = eoff W2 E2 (w2 + 1) := by
  obtain ⟨p1, tB1, tk1, -⟩ := pent_take ht1
  obtain ⟨p2, tB2, tk2, -⟩ := pent_take ht2
  have hb8 := bpre8_of h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc
  have hK : Compat (pk W1 B1) (pk W2 B2) := by
    rw [(pk_form h1 B1).1, (pk_form h2 B2).1]
    exact pk_compat_of _ _ _ _ (hb8 B1 B2 (Nat.le_refl _) (Nat.le_refl _))
  have hpre : pk W1 t1 = pk W2 t2 := by
    have g1k : (pk W1 B1)[k]? = some (W1.st t1) := by simp [pk, List.getElem?_map, ht1]
    have g2k : (pk W2 B2)[k]? = some (W2.st t2) := by simp [pk, List.getElem?_map, ht2]
    have a1 : pk W1 t1 = (pk W1 B1).take k := by simp [pk, tk1, List.map_take]
    have a2 : pk W2 t2 = (pk W2 B2).take k := by simp [pk, tk2, List.map_take]
    rw [a1, a2]
    have l1 : k < (pk W1 B1).length := by
      rcases Nat.lt_or_ge k (pk W1 B1).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g1k; exact absurd g1k (by simp)
    have l2 : k < (pk W2 B2).length := by
      rcases Nat.lt_or_ge k (pk W2 B2).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g2k; exact absurd g2k (by simp)
    rcases hK with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr, List.take_append_of_le_length (by omega)]
    · rw [← hr, List.take_append_of_le_length (by omega)]
  have f1 := pk_form h1 t1
  have f2 := pk_form h2 t2
  have pe1 : pend (W1.st t1) = false := by rw [a5]; decide
  have pe2 : pend (W2.st t2) = false := by rw [b5]; decide
  have ia1 : inA (W1.st t1) = true := by rw [a5]; decide
  have ia2 : inA (W2.st t2) = true := by rw [b5]; decide
  rw [pe1] at f1; rw [pe2] at f2; rw [ia1] at f1; rw [ia2] at f2
  simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil] at f1 f2
  have hlen : (boutS 8#5 W1 t1).length = (boutS 8#5 W2 t2).length := by
    rw [← cnt5_Fl, ← cnt5_Fl, ← f1.1, ← f2.1, hpre]
  obtain ⟨w1, hw1, -, eo1⟩ := ent_last (E := E1) h1 t1 ia1
  obtain ⟨w2, hw2, -, eo2⟩ := ent_last (E := E2) h2 t2 ia2
  have hj : (ent W1 t1).length - 1 = (ent W2 t2).length - 1 := by rw [f1.2, f2.2, hlen]
  have hu1 : (ent W1 B1)[(ent W1 t1).length - 1]? = some w1 := idx_of_pre (acc_le (isEnt W1) id (by omega)) hw1
  have hu2 : (ent W2 B2)[(ent W1 t1).length - 1]? = some w2 := by
    rw [hj]; exact idx_of_pre (acc_le (isEnt W2) id (by omega)) hw2
  refine ⟨(ent W1 t1).length - 1, w1, w2, hu1, hu2, ?_, ?_⟩
  · rw [eoff_off W1 E1 t1 (by rw [a5]; decide), eo1]
  · rw [eoff_off W2 E2 t2 (by rw [b5]; decide), eo2]

/-- `SWINPREK` DERIVED: equal external offers (`EPre`) give equal seed windows at the `k`-th phase entries (both
    `LD_F`), for two configurations with the seed-buffer wiring (`SFeed`); `DCmdPre` (derived from `EPre` in the live
    forms) only aligns the attempt index. -/
theorem swinpre_of (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (df1 : DFeed W1 E1 xD1 F1) (df2 : DFeed W2 E2 xD2 F2) (m1 : MFeed W1 E1 kx1 F1 M1)
    (m2 : MFeed W2 E2 kx2 F2 M2) (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 F) (ok2 : RunOK xD2 F) (B1 B2 : Nat) (hc : DCmdPre xD1 xD2 B1 B2)
    (hep : EPre W1 E1 W2 E2 B1 B2) : SWinPreK W1 G1 W2 G2 B1 B2 := by
  intro k t1 t2 ht1 ht2 a5 b5
  obtain ⟨p1, -, -, -⟩ := pent_take ht1
  obtain ⟨p2, -, -, -⟩ := pent_take ht2
  have a6 : W1.st (t1 + 1) = 6#5 := by
    simp only [isPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p1
    rcases p1 with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · rw [a5] at c; exact absurd c (by decide)
  have b6 : W2.st (t2 + 1) = 6#5 := by
    simp only [isPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p2
    rcases p2 with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · rw [b5] at c; exact absurd c (by decide)
  obtain ⟨j, w1, w2, hu1, hu2, eo1, eo2⟩ :=
    pent_att (E1 := E1) (E2 := E2) h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc k t1 t2 ht1 ht2 a5 b5
  obtain ⟨-, -, aB, P1, c1, hP1, ha1, hb1⟩ := eoff_entry h1 e1 df1 B1 j w1 hu1
  obtain ⟨-, -, bB, P2, c2, hP2, ha2, hb2⟩ := eoff_entry h2 e2 df2 B2 j w2 hu2
  have hL := eq_of_last (false, 0#6) _ _ P1 P2 c1 c2 j (hep (w1 + 1) (w2 + 1) (by omega) (by omega)) hP1 hP2
    ha1 hb1 ha2 hb2
  rw [seed_entry h1 e1 m1 g1 s1 t1 a5 a6, seed_entry h2 e2 m2 g2 s2 t2 b5 b6, eo1, eo2, hL]

/-- `FWINPREK` WITHOUT `SWINPREK`: the key part from the digest's load windows (`WinPre`, ForsWin), the seed part from
    the external offers (`swinpre_of`). -/
theorem fwinpre_s (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (df1 : DFeed W1 E1 xD1 F1) (df2 : DFeed W2 E2 xD2 F2) (m1 : MFeed W1 E1 kx1 F1 M1)
    (m2 : MFeed W2 E2 kx2 F2 M2) (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 F) (ok2 : RunOK xD2 F) (B1 B2 : Nat) (hc : DCmdPre xD1 xD2 B1 B2)
    (hep : EPre W1 E1 W2 E2 B1 B2) (hw : WinPre W1 F1 W2 F2 B1 B2) : FWinPreK W1 F1 G1 W2 F2 G2 B1 B2 :=
  fwinpre_of h1 h2 df1 df2 m1 m2 g1 g2 hd1 hd2 ok1 ok2 B1 B2 hc hw
    (swinpre_of h1 h2 e1 e2 df1 df2 m1 m2 g1 g2 s1 s2 hd1 hd2 ok1 ok2 B1 B2 hc hep)

end Two

end Sparkle.IP.PQC.Proof.SeedWin

#print axioms Sparkle.IP.PQC.Proof.SeedWin.sid_cmd
#print axioms Sparkle.IP.PQC.Proof.SeedWin.ll_run
#print axioms Sparkle.IP.PQC.Proof.SeedWin.ll_ret
#print axioms Sparkle.IP.PQC.Proof.SeedWin.lf_ret
#print axioms Sparkle.IP.PQC.Proof.SeedWin.wp_off
#print axioms Sparkle.IP.PQC.Proof.SeedWin.wp_entry
#print axioms Sparkle.IP.PQC.Proof.SeedWin.normal_sweep
#print axioms Sparkle.IP.PQC.Proof.SeedWin.wipe_step
#print axioms Sparkle.IP.PQC.Proof.SeedWin.wipe_end
#print axioms Sparkle.IP.PQC.Proof.SeedWin.sq
#print axioms Sparkle.IP.PQC.Proof.SeedWin.seed_entry
#print axioms Sparkle.IP.PQC.Proof.SeedWin.pent_att
#print axioms Sparkle.IP.PQC.Proof.SeedWin.swinpre_of
#print axioms Sparkle.IP.PQC.Proof.SeedWin.fwinpre_s
