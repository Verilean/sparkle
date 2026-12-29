/-
  IP.PQC.Proof.CprFeed — THE `CP_R` PHASE BETWEEN FORS's EXIT AND THE FORS COPY, for any sequencer, and for the closed
  model by construction (notes/pqc/shared-sponge.md, section 15.28, item 1).

  `RFeed W F`: the `CP_R` (12) counters as the generated top has them (FeedClosed's `segN` / `ccN` lines, segment end
  `segLastV 12 0 = 19`, last segment 0): restarted at the entry, counting by one per cycle in `CP_R`, and the step end
  `se` = the count at 19 in segment 0.
  * `cpr_run`: for any sequencer with `SeqOK` and `RFeed`, after an `F_W` exit at `d` (`st = 11` with `fd`) the
    sequencer is in `CP_R` exactly over `d + 1 .. d + 20` and enters `CP_F` at `d + 21`.
  * `cpr_entry`: the same written as the entry hypotheses of the `CP_F` copy theorems (`e = d + 20`: `d <= e`, no
    `LD_L` over `d + 1 .. e`, `CP_F` at `e + 1`, not at `e`).
  * `ded_rfeed_G`: ForsClosed's closed model `cgR sp ext g` satisfies `RFeed` (for any sponge definition, `ext`, `g`).
-/
import IP.PQC.Proof.ForsClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CprFeed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.DigFeed (FdS)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopSeqInv (nx11 nx12)

/-- The last byte index of the `CP_R` segment (the generated `segLastV` in state 12). -/
def lv12 (s : BitVec 3) : BitVec 8 := if s == 0#3 then 19#8 else 0#8

/-- THE `CP_R` COUNTERS of a sequencer (`F` the feeder's segment / byte counters). -/
structure RFeed (W : SeqW) (F : FdS) : Prop where
  ren : ∀ t, W.st t ≠ 12#5 → W.st (t + 1) = 12#5 → F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8
  rrun : ∀ t, W.st t = 12#5 → W.st (t + 1) = 12#5 →
    F.c (t + 1) = (if F.c t == lv12 (F.seg t) then 0#8 else F.c t + 1#8) ∧
    F.seg (t + 1) = (if F.c t == lv12 (F.seg t) then F.seg t + 1#3 else F.seg t)
  rse : ∀ t, W.st t = 12#5 → W.se t = ((F.c t == lv12 (F.seg t)) && (F.seg t == 0#3))

theorem bv8_beq19 (r : Nat) (h : r < 20) : (BitVec.ofNat 8 r == 19#8) = decide (r = 19) := by
  by_cases e : r = 19
  · subst e; rfl
  · have : BitVec.ofNat 8 r ≠ 19#8 := fun c => e (by
      have := congrArg BitVec.toNat c; simp at this; omega)
    simp [this, e]

theorem bv8_succ (r : Nat) : BitVec.ofNat 8 r + 1#8 = BitVec.ofNat 8 (r + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

section G
variable {W : SeqW} {kx : Nat → KeygenModel.KInV} {lx : Nat → LayerLink.LInV} {F : FdS}

/-- THE `CP_R` PHASE: after an `F_W` exit at `d` the sequencer is in `CP_R` over `d + 1 .. d + 20` (counter `r` at
    offset `r`) and in `CP_F` at `d + 21`. -/
theorem cpr_run (hW : SeqOK W kx lx) (hr : RFeed W F) (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    (∀ r, r < 20 → W.st (d + 1 + r) = 12#5) ∧ W.st (d + 21) = 13#5 := by
  have s1 : W.st (d + 1) = 12#5 := by
    rw [g_st_step hW d (by rw [h11]; decide) (by rw [h11]; decide), h11, hfd]; exact nx11 _ _ _ _ _ _ _ _ _
  have H : ∀ r, r < 20 → W.st (d + 1 + r) = 12#5 ∧ F.seg (d + 1 + r) = 0#3 ∧ F.c (d + 1 + r) = BitVec.ofNat 8 r := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨a, b⟩ := hr.ren d (by rw [h11]; decide) s1
      exact ⟨s1, a, b⟩
    | succ r ih =>
      intro hr20
      obtain ⟨a, b, c⟩ := ih (by omega)
      have hse : W.se (d + 1 + r) = false := by
        rw [hr.rse _ a, b, c]; simp only [lv12, show (0#3 == 0#3) = true by rfl, ite_true]
        rw [bv8_beq19 r (by omega)]; simp; omega
      have hs : W.st (d + 1 + r + 1) = 12#5 := by
        rw [g_st_step hW _ (by rw [a]; decide) (by rw [a]; decide), a, nx12, hse]; rfl
      obtain ⟨c1, s1'⟩ := hr.rrun _ a hs
      rw [show d + 1 + (r + 1) = d + 1 + r + 1 by omega]
      refine ⟨hs, ?_, ?_⟩
      · rw [s1', b, c]; simp only [lv12, show (0#3 == 0#3) = true by rfl, ite_true]
        rw [bv8_beq19 r (by omega)]; simp; omega
      · rw [c1, b, c]; simp only [lv12, show (0#3 == 0#3) = true by rfl, ite_true]
        rw [bv8_beq19 r (by omega)]
        have : r ≠ 19 := by omega
        simp [this, bv8_succ]
  refine ⟨fun r h => (H r h).1, ?_⟩
  obtain ⟨a, b, c⟩ := H 19 (by omega)
  have hse : W.se (d + 1 + 19) = true := by
    rw [hr.rse _ a, b, c]; rfl
  rw [show d + 21 = d + 1 + 19 + 1 by omega, g_st_step hW _ (by rw [a]; decide) (by rw [a]; decide), a, nx12, hse]
  rfl

/-- `cpr_run` as the `CP_F` entry hypotheses (`e = d + 20`). -/
theorem cpr_entry (hW : SeqOK W kx lx) (hr : RFeed W F) (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    d ≤ d + 20 ∧ (∀ j, d < j → j ≤ d + 20 → W.st j ≠ 14#5) ∧ W.st (d + 20 + 1) = 13#5 ∧ W.st (d + 20) ≠ 13#5 := by
  obtain ⟨a, b⟩ := cpr_run hW hr d h11 hfd
  refine ⟨by omega, fun j h1 h2 => ?_, b, ?_⟩
  · rw [show j = d + 1 + (j - d - 1) by omega, a _ (by omega)]; decide
  · rw [show d + 20 = d + 1 + 19 by omega, a 19 (by omega)]; decide

end G

/-! ## The closed model -/

theorem segLV_12 : ∀ s : BitVec 3, segLV 12#5 s = lv12 s := by decide +kernel
theorem lastSeg_12 : ∀ s : BitVec 3, lastSeg 12#5 s = (s == 0#3) := by decide +kernel
theorem bStep_12 : ∀ k : BitVec 2, bStep 12#5 k = true := by decide +kernel

section Closed
variable {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- THE CLOSED MODEL'S `CP_R` COUNTERS SATISFY `RFeed` (FeedClosed's generated `segN` / `ccN` / `seF`). -/
theorem ded_rfeed_G : RFeed (WD sp (extF sp (extG sp ext g) g)) (FDc sp (extG sp ext g) g) := by
  rw [fdc_eq]
  have hst := stG sp ext g
  have hq := cg_q sp ext g
  have hse : ∀ t, (WD sp (extF sp (extG sp ext g) g)).se t = seF (cgR sp ext g t).q := fun t => by
    show seF (cfR sp (extG sp ext g) g t) = _; rw [hq]
  have hchg : ∀ t, chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st =
      !((WD sp (extF sp (extG sp ext g) g)).st (t + 1) == (WD sp (extF sp (extG sp ext g) g)).st t) := fun t => by
    rw [hst, hst]; rfl
  refine ⟨fun t h h12 => ?_, fun t h12 h12' => ?_, fun t h12 => ?_⟩
  · have hch := hchg t
    rw [h12] at hch
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = true := by
      rw [hch]
      have : ((12#5 : BitVec 5) == (WD sp (extF sp (extG sp ext g) g)).st t) = false := by
        cases e : ((12#5 : BitVec 5) == (WD sp (extF sp (extG sp ext g) g)).st t)
        · rfl
        · exact absurd (by simpa using e) (Ne.symm h)
      rw [this]; rfl
    refine ⟨?_, ?_⟩
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold segN; rw [hch']; rfl
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold ccN; rw [hch']; rfl
  · have hch := hchg t
    rw [h12, h12'] at hch
    rw [hst] at h12 h12'
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = false := by rw [hch]; decide
    refine ⟨?_, ?_⟩
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold ccN; rw [hch', h12, bStep_12, segLV_12]; rfl
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold segN; rw [hch', h12, bStep_12, segLV_12]; rfl
  · rw [hst] at h12
    rw [hse]; unfold seF; rw [h12, bStep_12, segLV_12, lastSeg_12, Bool.true_and]; rfl

end Closed

end Sparkle.IP.PQC.Proof.CprFeed

#print axioms Sparkle.IP.PQC.Proof.CprFeed.cpr_run
#print axioms Sparkle.IP.PQC.Proof.CprFeed.cpr_entry
#print axioms Sparkle.IP.PQC.Proof.CprFeed.ded_rfeed_G
