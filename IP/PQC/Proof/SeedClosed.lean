/-
  IP.PQC.Proof.SeedClosed — the closed dedicated model's seed buffer (ForsClosed's `cgR`: `sM`, `sP`, the wipe flag
  `wp`, stepped from the model's own sequencer state with the top's register lines) is wired as `SFeed` (SeedWin) says,
  BY CONSTRUCTION, for any sponge definition, `ext` and `g` (notes/pqc/shared-sponge.md, section 15.26).

  `ded_sfeed_G`: the buffer is 0 and `wp` false at reset; `wp` set by the model's accepted clear (`cClrD`), cleared at
  `SWP` with the sweep end (`sw == 8191`, the model's `sw` input); at `IDLE` the offered seed byte `ext.loadData` is
  written at `sP` when `ext.loadEn` (whatever command comes with it) and `sP` advances; at `SWP` the byte at `sw[6:0]`
  is cleared only with `wp`; elsewhere the buffer holds and `sP` advances in `LD_F` / `LD_L` segment 1; the `LD_L`
  counters from FeedClosed's generated `segN` / `ccN` lines and the step end `seF`.
-/
import IP.PQC.Proof.ForsClosed
import IP.PQC.Proof.SeedWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.SeedClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.DigFeed (FdS wr)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.SeedWin

variable {σ : Type}

theorem segLV_14 : ∀ s : BitVec 3, segLV 14#5 s = lvL s := by decide +kernel
theorem lastSeg_14 : ∀ s : BitVec 3, lastSeg 14#5 s = (s == 2#3) := by decide +kernel
theorem bStep_14 : ∀ k : BitVec 2, bStep 14#5 k = true := by decide +kernel

section Feed
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- THE CLOSED MODEL'S SEED BUFFER SATISFIES `SFeed`. -/
theorem ded_sfeed_G :
    SFeed (WD sp (extF sp (extG sp ext g) g)) (dE (extF sp (extG sp ext g) g) g) (FDc sp (extG sp ext g) g)
      (GDc sp ext g) (MDc sp (extG sp ext g) g) (fun t => (cgR sp ext g t).wp) := by
  rw [fdc_eq]
  have hst := stG sp ext g
  have hq := cg_q sp ext g
  have hclr : ∀ t, (WD sp (extF sp (extG sp ext g) g)).cClr t =
      cClrD (cgR sp ext g t).q.m (mixF (setFd (ext t) (cgR sp ext g t)) (cgR sp ext g t).q) := fun t => by
    show cClrD (dR sp (extF sp (extG sp ext g) g) t) (extF sp (extG sp ext g) g t) = _
    rw [dR_extF, ← hq]; rfl
  have hsw : ∀ t, (WD sp (extF sp (extG sp ext g) g)).sw t = ((cgR sp ext g t).q.sw == 8191#13) := fun t => by
    show ((cfR sp (extG sp ext g) g t).sw == 8191#13) = _; rw [hq]
  have hM : ∀ t, (MDc sp (extG sp ext g) g).sw t = (cgR sp ext g t).q.sw := fun t => by
    show (cfR sp (extG sp ext g) g t).sw = _; rw [hq]
  have hse : ∀ t, (WD sp (extF sp (extG sp ext g) g)).se t = seF (cgR sp ext g t).q := fun t => by
    show seF (cfR sp (extG sp ext g) g t) = _; rw [hq]
  have hchg : ∀ t, chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st =
      !((WD sp (extF sp (extG sp ext g) g)).st (t + 1) == (WD sp (extF sp (extG sp ext g) g)).st t) := fun t => by
    rw [hst, hst]; rfl
  refine ⟨fun a => rfl, rfl, fun t => ?_, fun t h1 => ?_, fun t h0 => ?_, fun t h0 h1 => ?_, fun t h h14 => ?_,
    fun t h14 h14' => ?_, fun t h14 => ?_⟩
  · -- the wipe flag
    show (if cClrD (cgR sp ext g t).q.m (mixF (setFd (ext t) (cgR sp ext g t)) (cgR sp ext g t).q) then true
      else if ((cgR sp ext g t).q.m.st == 0#5 && (cgR sp ext g t).q.sw == 8191#13) then false
      else (cgR sp ext g t).wp) = _
    rw [hclr, hsw, hst]
  · -- `IDLE`: the seed byte
    rw [hst] at h1
    refine ⟨?_, ?_⟩
    · show (if (((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) ||
          ((cgR sp ext g t).q.m.st == 6#5 && (cgR sp ext g t).q.seg == 1#3)) ||
          ((cgR sp ext g t).q.m.st == 14#5 && (cgR sp ext g t).q.seg == 1#3) then (cgR sp ext g t).sP + 1#5
        else (cgR sp ext g t).sP) = (if (ext t).loadEn then (cgR sp ext g t).sP + 1#5 else (cgR sp ext g t).sP)
      rw [h1]; cases (ext t).loadEn <;> rfl
    · show (if ((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) then
          wr (cgR sp ext g t).sM (0#2 ++ (cgR sp ext g t).sP) (ext t).loadData
        else if ((cgR sp ext g t).q.m.st == 0#5 && (cgR sp ext g t).wp) then
          wr (cgR sp ext g t).sM ((cgR sp ext g t).q.sw.extractLsb' 0 7) 0#8 else (cgR sp ext g t).sM) =
        (if (ext t).loadEn then wr (cgR sp ext g t).sM (0#2 ++ (cgR sp ext g t).sP) (ext t).loadData
         else (cgR sp ext g t).sM)
      rw [h1]; cases (ext t).loadEn <;> rfl
  · -- `SWP`
    rw [hst] at h0
    refine ⟨?_, ?_⟩
    · show (if (((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) ||
          ((cgR sp ext g t).q.m.st == 6#5 && (cgR sp ext g t).q.seg == 1#3)) ||
          ((cgR sp ext g t).q.m.st == 14#5 && (cgR sp ext g t).q.seg == 1#3) then (cgR sp ext g t).sP + 1#5
        else (cgR sp ext g t).sP) = (cgR sp ext g t).sP
      rw [h0]; rfl
    · show (if ((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) then
          wr (cgR sp ext g t).sM (0#2 ++ (cgR sp ext g t).sP) (ext t).loadData
        else if ((cgR sp ext g t).q.m.st == 0#5 && (cgR sp ext g t).wp) then
          wr (cgR sp ext g t).sM ((cgR sp ext g t).q.sw.extractLsb' 0 7) 0#8 else (cgR sp ext g t).sM) =
        (if (cgR sp ext g t).wp then wr (cgR sp ext g t).sM (((MDc sp (extG sp ext g) g).sw t).extractLsb' 0 7) 0#8
         else (cgR sp ext g t).sM)
      rw [hM, h0]; cases (cgR sp ext g t).wp <;> rfl
  · -- elsewhere
    rw [hst] at h0 h1 ⊢
    have b0 : ((cgR sp ext g t).q.m.st == 0#5) = false := by simpa using h0
    have b1 : ((cgR sp ext g t).q.m.st == 1#5) = false := by simpa using h1
    refine ⟨?_, ?_⟩
    · show (if ((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) then
          wr (cgR sp ext g t).sM (0#2 ++ (cgR sp ext g t).sP) (ext t).loadData
        else if ((cgR sp ext g t).q.m.st == 0#5 && (cgR sp ext g t).wp) then
          wr (cgR sp ext g t).sM ((cgR sp ext g t).q.sw.extractLsb' 0 7) 0#8 else (cgR sp ext g t).sM) =
        (cgR sp ext g t).sM
      rw [b0, b1]; rfl
    · show (if (((cgR sp ext g t).q.m.st == 1#5 && (ext t).loadEn) ||
          ((cgR sp ext g t).q.m.st == 6#5 && (cgR sp ext g t).q.seg == 1#3)) ||
          ((cgR sp ext g t).q.m.st == 14#5 && (cgR sp ext g t).q.seg == 1#3) then (cgR sp ext g t).sP + 1#5
        else (cgR sp ext g t).sP) =
        (if (((cgR sp ext g t).q.m.st == 6#5 || (cgR sp ext g t).q.m.st == 14#5) && (cgR sp ext g t).q.seg == 1#3)
         then (cgR sp ext g t).sP + 1#5 else (cgR sp ext g t).sP)
      rw [b1]
      cases ((cgR sp ext g t).q.m.st == 6#5) <;> cases ((cgR sp ext g t).q.m.st == 14#5) <;> simp
  · -- the entry into `LD_L`
    have hch := hchg t
    rw [h14] at hch
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = true := by
      rw [hch]
      have : ((14#5 : BitVec 5) == (WD sp (extF sp (extG sp ext g) g)).st t) = false := by
        cases e : ((14#5 : BitVec 5) == (WD sp (extF sp (extG sp ext g) g)).st t)
        · rfl
        · exact absurd (by simpa using e) (Ne.symm h)
      rw [this]; rfl
    refine ⟨?_, ?_⟩
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold segN; rw [hch']; rfl
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold ccN; rw [hch']; rfl
  · -- one step inside `LD_L`
    have hch := hchg t
    rw [h14, h14'] at hch
    rw [hst] at h14 h14'
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = false := by rw [hch]; decide
    refine ⟨?_, ?_⟩
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold ccN; rw [hch', h14, bStep_14, segLV_14]; rfl
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold segN; rw [hch', h14, bStep_14, segLV_14]; rfl
  · -- the end of `LD_L`
    rw [hst] at h14
    rw [hse]; unfold seF; rw [h14, bStep_14, segLV_14, lastSeg_14, Bool.true_and]; rfl

end Feed

end Sparkle.IP.PQC.Proof.SeedClosed

#print axioms Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G
