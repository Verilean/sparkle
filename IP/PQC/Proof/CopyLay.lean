/-
  IP.PQC.Proof.CopyLay — THE CLOSED MODEL'S LAYER COPY `CP_L`: the layer reads at the real copy address from the start,
  the `CP_L` copy end and the `L_W` length by construction, and the copied byte sequence (notes/pqc/shared-sponge.md,
  section 15.28, item 2).

  THE MODEL (`cxR sp ext g`, state CopyClosed's `CC`): CopyClosed's `ccR` with three changes, all the generated top's
  lines, stepped from the model's own state:
  * the layer's read address `rdAddr` is `aR[10:0]` at EVERY cycle (the top's wiring), not a free input: `setX`
    overrides the external `lRd` with it. So the layer's sig read latch `Dsig` is driven exactly as in the top,
    including the reads while the layer is idle outside `CP_L` and the latch values that reach `POP`; nothing about
    those reads has to be argued away. (Independently, the layer relation used by the chain / result forms already
    ignores `rdAddr`: `lxn` zeroes it and `LSim` compares `Dsig` only in `POP`.)
  * the copy end in `CP_L` is the generated `cpEnd` (`kph = 3 && aR + 1 == lenR`), fed back as `cp` in `CP_F` AND
    `CP_L` (`setX`); outside the copy states the external `cp` passes unchanged (it is not read there);
  * `lenR` is also set when the sequencer sees the layer's `done` in `L_W`: `lLenV lyR h` with the model's own `lyR`
    counter (FeedClosed's `c`) and its latched `h` (the top's `lenR` line, `lenR_step`).
  `cx_cc`: the model IS `ccR` on the input stream `extX` (the external input with these overrides): same closed
  component, `aR`, sig latch, and the same `lenR` in `CP_R` / `CP_F` (the `L_W` setting is overwritten at every `F_W`
  exit before `CP_R` is entered). So every CopyClosed / CopyAgree / CopyFAgree theorem applies with `ext := extX`
  (the external offers are unchanged, `dE_extX`).
  Facts: `stX` (the sequencer), `lX_run` (the layer state), `lxX_rd` (the layer's `rdAddr` is `aR[10:0]`), `cpX17`
  (the copy end in `CP_L`), `lenX` (the `lenR` line), `lyX` (`lyR` = the copy-end count, `LyCount.lyc`, mod 4).
-/
import IP.PQC.Proof.CopyFAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CopyLay

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsSplit (fr_doneR)
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.TopHistView (fLenV lLenV)
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.TopSeqInv (nx11)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_doneR)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.Bpre8 (ite_split)

variable {σ : Type}

/-! ## 1. The model -/

/-- The external input with the copy end fed back in `CP_F` / `CP_L` and the layer's read address `aR[10:0]`. -/
def setX (e : DIn) (s : CC σ) : DIn :=
  { e with cp := if (s.c.q.m.st == 13#5 || s.c.q.m.st == 17#5) then cpEndC s else e.cp,
           lRd := s.aR.extractLsb' 0 11 }

/-- ONE CYCLE of the model: ForsClosed's step on `setX`, the copy address, `lenR` (set at `F_W` and at `L_W`), the
    FORS sig latch. -/
def cxStep (sp : Sponge σ) (s : CC σ) (e : DIn) (g : MIn) : CC σ :=
  let n := cgStep sp s.c (setX e s) g
  let st := s.c.q.m.st
  ⟨n,
   (if !(n.q.m.st == st) then 0#12 else if ((st == 13#5 || st == 17#5) && s.c.q.kph == 3#2) then s.aR + 1#12
    else s.aR),
   (if (st == 11#5 && fr_doneR s.c.f) then fLenV s.c.nT
    else if (st == 16#5 && lr_doneR s.c.q.m.l) then lLenV s.c.q.c s.c.h else s.lenR),
   s.c.f.Msig s.aR⟩

/-- THE CLOSED RUN WITH THE LAYER COPY FEEDER. -/
def cxR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → CC σ
  | 0 => cc0 sp
  | t + 1 => cxStep sp (cxR sp ext g t) (ext t) (g t)

/-- The model's input stream for CopyClosed's `ccR`. -/
def extX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : DIn := setX (ext t) (cxR sp ext g t)

/-- The model's sequencer, layer input stream and state. -/
abbrev WX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : SeqW := WC sp (extX sp ext g) g
abbrev eX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → DIn :=
  extF sp (extG sp (extC sp (extX sp ext g) g) g) g
abbrev lxX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → LayerLink.LInV := lxD sp (eX sp ext g)
abbrev stx (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : BitVec 5 := (cxR sp ext g t).c.q.m.st

/-! ## 2. The model is `ccR` on `extX` -/

theorem into12 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 12#5) : s = 11#5 ∨ s = 12#5 := by into_tac
theorem into13 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 13#5) : s = 12#5 ∨ s = 13#5 := by into_tac

/-- The `cp` override agrees with `setCp` when the copy registers agree. -/
theorem setCp_X (e : DIn) (A B : CC σ) (hc : A.c = B.c) (ha : A.aR = B.aR)
    (hl : B.c.q.m.st = 13#5 → A.lenR = B.lenR) : setCp (setX e B) A = setX e B := by
  unfold setCp
  by_cases h : B.c.q.m.st = 13#5
  · have hA : A.c.q.m.st = 13#5 := by rw [hc]; exact h
    have hcp : cpEndC A = cpEndC B := by unfold cpEndC; rw [hc, ha, hl h]
    simp only [hA, beq_self_eq_true, ite_true, hcp]
    unfold setX; simp [h]
  · have hA : (A.c.q.m.st == 13#5) = false := by rw [hc]; simpa using h
    simp only [hA, Bool.false_eq_true, ite_false]

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- THE MODEL IS `ccR` ON `extX`: the closed component, `aR` and the sig latch agree at every cycle, and `lenR` in
    `CP_R` / `CP_F`. -/
theorem cx_cc : ∀ t, (ccR sp (extX sp ext g) g t).c = (cxR sp ext g t).c ∧
    (ccR sp (extX sp ext g) g t).aR = (cxR sp ext g t).aR ∧
    (ccR sp (extX sp ext g) g t).dsig = (cxR sp ext g t).dsig ∧
    ((cxR sp ext g t).c.q.m.st = 12#5 ∨ (cxR sp ext g t).c.q.m.st = 13#5 →
      (ccR sp (extX sp ext g) g t).lenR = (cxR sp ext g t).lenR)
  | 0 => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | t + 1 => by
    obtain ⟨hc, ha, hd, hl⟩ := cx_cc t
    have hs : setCp (extX sp ext g t) (ccR sp (extX sp ext g) g t) = setX (ext t) (cxR sp ext g t) :=
      setCp_X _ _ _ hc ha (fun h => hl (Or.inr h))
    have hC : (ccR sp (extX sp ext g) g (t + 1)).c = (cxR sp ext g (t + 1)).c := by
      show cgStep sp (ccR sp (extX sp ext g) g t).c (setCp (extX sp ext g t) (ccR sp (extX sp ext g) g t)) (g t) =
        cgStep sp (cxR sp ext g t).c (setX (ext t) (cxR sp ext g t)) (g t)
      rw [hs, hc]
    refine ⟨hC, ?_, ?_, fun h => ?_⟩
    · rw [aRC]
      show _ = (if !((cxR sp ext g (t + 1)).c.q.m.st == (cxR sp ext g t).c.q.m.st) then 0#12 else
        if (((cxR sp ext g t).c.q.m.st == 13#5 || (cxR sp ext g t).c.q.m.st == 17#5) &&
          (cxR sp ext g t).c.q.kph == 3#2) then (cxR sp ext g t).aR + 1#12 else (cxR sp ext g t).aR)
      rw [hC, hc, ha]
    · show (ccR sp (extX sp ext g) g t).c.f.Msig (ccR sp (extX sp ext g) g t).aR =
        (cxR sp ext g t).c.f.Msig (cxR sp ext g t).aR
      rw [hc, ha]
    · -- `lenR` entering / inside `CP_R` / `CP_F`
      have hW := ded_seqOK sp (eX sp ext g)
      have hst0 : (WX sp ext g).st t = (cxR sp ext g t).c.q.m.st := by rw [stC, hc]
      have hst1 : (WX sp ext g).st (t + 1) = (cxR sp ext g (t + 1)).c.q.m.st := by rw [stC, hC]
      rw [lenC]
      show _ = (if ((cxR sp ext g t).c.q.m.st == 11#5 && fr_doneR (cxR sp ext g t).c.f) then
          fLenV (cxR sp ext g t).c.nT
        else if ((cxR sp ext g t).c.q.m.st == 16#5 && lr_doneR (cxR sp ext g t).c.q.m.l) then
          lLenV (cxR sp ext g t).c.q.c (cxR sp ext g t).c.h else (cxR sp ext g t).lenR)
      rw [hc]
      have hstep := hW.step t
      rw [hst0, hst1] at hstep
      have hprev : (cxR sp ext g t).c.q.m.st = 11#5 ∨ (cxR sp ext g t).c.q.m.st = 12#5 ∨
          (cxR sp ext g t).c.q.m.st = 13#5 := by
        rcases h with h | h
        · rw [h] at hstep
          rcases into12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep.symm with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · rw [h] at hstep
          rcases into13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep.symm with e | e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr e)
      rcases hprev with e | e | e
      · -- from `F_W`: FORS's `done`, both set to `fLenV nT`
        have hW11 : (WX sp ext g).st t = 11#5 := by rw [hst0]; exact e
        have h11 := Sparkle.IP.PQC.Proof.ForsFeed.w_st11 hW t hW11
        rw [hst1] at h11
        have hfd : (WX sp ext g).fd t = true := by
          cases c : (WX sp ext g).fd t
          · rw [c] at h11; rcases h with h | h <;> rw [h] at h11 <;> exact absurd h11 (by decide)
          · rfl
        rw [fdC, hc] at hfd
        rw [e, hfd]; rfl
      · rw [e]; simp only [show (12#5 == 11#5) = false by decide, show (12#5 == 16#5) = false by decide,
          Bool.false_and, Bool.false_eq_true, ite_false]
        exact hl (Or.inl e)
      · rw [e]; simp only [show (13#5 == 11#5) = false by decide, show (13#5 == 16#5) = false by decide,
          Bool.false_and, Bool.false_eq_true, ite_false]
        exact hl (Or.inr e)

/-- The external offers are unchanged. -/
theorem dE_extX : dE (extX sp ext g) g = dE ext g := rfl

/-- The model's sequencer state. -/
theorem stX (t : Nat) : (WX sp ext g).st t = stx sp ext g t := by rw [stC, (cx_cc sp ext g t).1]

theorem stc_X (t : Nat) : stc sp (extX sp ext g) g t = stx sp ext g t := by
  show (ccR sp (extX sp ext g) g t).c.q.m.st = _; rw [(cx_cc sp ext g t).1]

/-- The model's layer state is the layer's run on `lxX`. -/
theorem lX_run (t : Nat) : LayerChain.R (lxX sp ext g) t = (cxR sp ext g t).c.q.m.l := by
  have h1 : LayerChain.R (lxX sp ext g) t = (dR sp (eX sp ext g) t).l := lR_ded sp (eX sp ext g) t
  rw [h1, dR_extF, ← cg_q, ← cc_c, (cx_cc sp ext g t).1]

/-- THE LAYER READS AT `aR[10:0]`. -/
theorem lxX_rd (t : Nat) : (lxX sp ext g t).rdAddr = (cxR sp ext g t).aR.extractLsb' 0 11 := rfl

/-- The layer's `start` is `L_S`. -/
theorem lxX_start (t : Nat) : (lxX sp ext g t).start = (stx sp ext g t == 15#5) := by
  rw [← stX]; exact (ded_seqOK sp (eX sp ext g)).lst t

/-- The copy end in `CP_L` is the generated `cpEnd` of the model. -/
theorem cpX17 (t : Nat) (h : stx sp ext g t = 17#5) : (WX sp ext g).cp t = cpEndC (cxR sp ext g t) := by
  have hA : (ccR sp (extX sp ext g) g t).c.q.m.st = 17#5 := by rw [(cx_cc sp ext g t).1]; exact h
  show (setCp (extX sp ext g t) (ccR sp (extX sp ext g) g t)).cp = _
  simp only [setCp, hA, show (17#5 == 13#5) = false by decide, Bool.false_eq_true, ite_false]
  show (if ((cxR sp ext g t).c.q.m.st == 13#5 || (cxR sp ext g t).c.q.m.st == 17#5) then _ else _) = _
  simp only [stx] at h
  rw [h]; rfl

/-- The `lenR` line. -/
theorem lenX (t : Nat) : (cxR sp ext g (t + 1)).lenR =
    (if (stx sp ext g t == 11#5 && fr_doneR (cxR sp ext g t).c.f) then fLenV (cxR sp ext g t).c.nT
     else if (stx sp ext g t == 16#5 && lr_doneR (cxR sp ext g t).c.q.m.l) then
       lLenV (cxR sp ext g t).c.q.c (cxR sp ext g t).c.h else (cxR sp ext g t).lenR) := rfl

/-- The `kph` / `aR` lines: as `ccR`'s. -/
theorem kphX (t : Nat) : (cxR sp ext g t).c.q.kph = (ccR sp (extX sp ext g) g t).c.q.kph := by
  rw [(cx_cc sp ext g t).1]
theorem aRX (t : Nat) : (cxR sp ext g t).aR = (ccR sp (extX sp ext g) g t).aR := (cx_cc sp ext g t).2.1.symm

/-- THE MODEL'S `lyR` IS THE COPY-END COUNT since the sign command, mod 4. -/
theorem lyX (t : Nat) : (cxR sp ext g t).c.q.c = BitVec.ofNat 2 (lyc (WX sp ext g) t) := by
  rw [← (cx_cc sp ext g t).1, cc_c, cg_q]
  exact (lyc_extF sp (extG sp (extC sp (extX sp ext g) g) g) g t).symm

/-- The model's latched `h` is ForsClosed's `h` (the FORS-side signal `GDc.h`). -/
theorem hX (t : Nat) : (cxR sp ext g t).c.h = (GDc sp (extC sp (extX sp ext g) g) g).h t := by
  show _ = (cgR sp (extC sp (extX sp ext g) g) g t).h
  rw [← cc_c, (cx_cc sp ext g t).1]

end Facts

/-! ## 3. The `CP_L` copy of the model -/

open Sparkle.IP.PQC.Proof.LayerSplit (lr_okR lr_stR lr_vR)
open Sparkle.IP.PQC.Proof.LayerResult (lRdData)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.CopyLen (lLenV_ge)

/-- The copy writes: enable `kph = 3` in a copy state (the top's `wEn`), data FORS's `rdData` in `CP_F` and the
    layer's `rdData` in `CP_L` (the top's `wData`). -/
def wEnX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : Bool := wEnC sp (extX sp ext g) g t
def wDataX (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : BitVec 8 :=
  if stx sp ext g t == 13#5 then fRd (fCC sp (extX sp ext g) g t)
  else if stx sp ext g t == 17#5 then lRdData (cxR sp ext g t).c.q.m.l else 0#8

section CopyL
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- In `CP_F` the writes are CopyClosed's (`wEnC` / `wDataC` on `extX`). -/
theorem wX_cpf (t : Nat) (h : stx sp ext g t = 13#5) :
    wEnX sp ext g t = wEnC sp (extX sp ext g) g t ∧ wDataX sp ext g t = wDataC sp (extX sp ext g) g t := by
  refine ⟨rfl, ?_⟩
  unfold wDataX wDataC
  have hA : (ccR sp (extX sp ext g) g t).c.q.m.st = 13#5 := by rw [(cx_cc sp ext g t).1]; exact h
  rw [h, hA]; rfl

/-- The step out of `CP_L`: to `LD_L` / `OUT` at the generated copy end, else stay. -/
theorem stX17 (t : Nat) (h : stx sp ext g t = 17#5) :
    stx sp ext g (t + 1) = (if cpEndC (cxR sp ext g t) && (WX sp ext g).ly2 t then 18#5
      else if cpEndC (cxR sp ext g t) then 14#5 else 17#5) := by
  have hW := ded_seqOK sp (eX sp ext g)
  have h' : (WX sp ext g).st t = 17#5 := by rw [stX]; exact h
  have e := g_st_step hW t (by rw [h']; decide) (by rw [h']; decide)
  rw [h', Sparkle.IP.PQC.Proof.TopCopy.nx17, cpX17 sp ext g t h] at e
  rw [← stX, e]

/-- THE `CP_L` STRETCH AND ITS BYTES IN THE MODEL: after the model's sequencer sees the layer's `done` in `L_W` at `c`,
    `CP_L` lasts `4 L` cycles with `L = lLenV lyR h` (taken at `c`, `>= 804`), it is left to `LD_L` / `OUT`, and the
    bytes written over it are the layer's signature memory AT `c` at addresses `0 .. L - 1` (`aR[10:0]`), gated by
    `okR` AT `c` (the layer idle and given no `start` from `c` on; idle loads change neither its signature memory nor
    `okR`). -/
theorem cplX_seq (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (c : Nat) (h16 : stx (DedLive.liveSponge F) ext g c = 16#5)
    (hld : lr_doneR (cxR (DedLive.liveSponge F) ext g c).c.q.m.l = true) :
    let L := (lLenV (cxR (DedLive.liveSponge F) ext g c).c.q.c (cxR (DedLive.liveSponge F) ext g c).c.h).toNat
    804 ≤ L ∧ (∀ m, m < 4 * L → stx (DedLive.liveSponge F) ext g (c + 1 + m) = 17#5) ∧
    (stx (DedLive.liveSponge F) ext g (c + 1 + 4 * L) = 14#5 ∨ stx (DedLive.liveSponge F) ext g (c + 1 + 4 * L) = 18#5) ∧
    acc (wEnX (DedLive.liveSponge F) ext g) (wDataX (DedLive.liveSponge F) ext g) (c + 1) (4 * L) =
      (List.range L).map (fun j => if lr_okR (cxR (DedLive.liveSponge F) ext g c).c.q.m.l then
        (cxR (DedLive.liveSponge F) ext g c).c.q.m.l.Msig ((BitVec.ofNat 12 j).extractLsb' 0 11) else 0#8) := by
  intro L
  let sp := DedLive.liveSponge F
  have hW := ded_seqOK sp (eX sp ext g)
  have hGe : 804 ≤ L := lLenV_ge _ _
  have hLt : L < 4096 := (lLenV (cxR sp ext g c).c.q.c (cxR sp ext g c).c.h).isLt
  -- the entry into `CP_L`
  have he : stx sp ext g (c + 1) = 17#5 := by
    have hc' : (WX sp ext g).st c = 16#5 := by rw [stX]; exact h16
    have e := g_st_step hW c (by rw [hc']; decide) (by rw [hc']; decide)
    have hl : LR (lxD sp (eX sp ext g)) c = (cxR sp ext g c).c.q.m.l := lX_run sp ext g c
    rw [hc', hl, hld] at e
    rw [← stX, e]; exact Sparkle.IP.PQC.Proof.TopCopy.nx16d _ _ _ _ _ _ _ _ _
  have hpre : stx sp ext g c ≠ 17#5 := by rw [h16]; decide
  have hlen1 : (cxR sp ext g (c + 1)).lenR = lLenV (cxR sp ext g c).c.q.c (cxR sp ext g c).c.h := by
    rw [lenX, h16, hld]; rfl
  -- addresses (CopyClosed's `cpC_addr` on `extX`)
  have haddr : ∀ m, (∀ i, i ≤ m → stx sp ext g (c + 1 + i) = 17#5) →
      (cxR sp ext g (c + 1 + m)).c.q.kph = BitVec.ofNat 2 (m % 4) ∧
      (cxR sp ext g (c + 1 + m)).aR = BitVec.ofNat 12 (m / 4) := by
    intro m hs
    have := cpC_addr sp (extX sp ext g) g c 17#5 (Or.inr rfl) (by rw [stc_X]; exact he) (by rw [stc_X]; exact hpre) m
      (fun i hi => by rw [stc_X]; exact hs i hi)
    rw [kphX, aRX]; exact this
  -- `lenR` held in `CP_L`
  have hlen : ∀ m, (∀ i, i ≤ m → stx sp ext g (c + 1 + i) = 17#5) →
      (cxR sp ext g (c + 1 + m)).lenR = (cxR sp ext g (c + 1)).lenR := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hs
      rw [show c + 1 + (m + 1) = (c + 1 + m) + 1 by omega, lenX, ← ih (fun i hi => hs i (by omega)),
        hs m (by omega)]
      rfl
  have hcp : ∀ m, m < 4 * L → (∀ i, i ≤ m → stx sp ext g (c + 1 + i) = 17#5) →
      cpEndC (cxR sp ext g (c + 1 + m)) = decide (m % 4 = 3 ∧ m / 4 + 1 = L) := by
    intro m hm hs
    obtain ⟨k, a⟩ := haddr m hs
    unfold cpEndC
    have hLv : (lLenV (cxR sp ext g c).c.q.c (cxR sp ext g c).c.h).toNat = L := rfl
    rw [k, a, hlen m hs, hlen1, Sparkle.IP.PQC.Proof.CopyLen.bv_succ12, bv_beq_ofNat12 _ _ (by omega), hLv]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  have hstay : ∀ m, m < 4 * L → ∀ i, i ≤ m → stx sp ext g (c + 1 + i) = 17#5 := by
    intro m
    induction m with
    | zero => intro _ i hi; rw [show i = 0 by omega]; exact he
    | succ m ih =>
      intro hm i hi
      by_cases hi' : i ≤ m
      · exact ih (by omega) i hi'
      rw [show i = m + 1 by omega]
      have hs := ih (by omega)
      have hcf : cpEndC (cxR sp ext g (c + 1 + m)) = false := by
        rw [hcp m (by omega) hs]; simp <;> omega
      rw [show c + 1 + (m + 1) = (c + 1 + m) + 1 by omega, stX17 sp ext g _ (hs m (Nat.le_refl _)), hcf]
      simp
  have hsL := hstay (4 * L - 1) (by omega)
  have hend : cpEndC (cxR sp ext g (c + 1 + (4 * L - 1))) = true := by
    rw [hcp _ (by omega) hsL]; simp <;> omega
  have hlast : stx sp ext g (c + 1 + 4 * L) = 14#5 ∨ stx sp ext g (c + 1 + 4 * L) = 18#5 := by
    rw [show c + 1 + 4 * L = (c + 1 + (4 * L - 1)) + 1 by omega, stX17 sp ext g _ (hsL _ (Nat.le_refl _)), hend]
    cases (WX sp ext g).ly2 (c + 1 + (4 * L - 1)) <;> simp
  refine ⟨hGe, fun m hm => hstay m hm m (Nat.le_refl _), hlast, ?_⟩
  -- the writes: offsets `4 j + 3`
  have hw : ∀ m, m < 4 * L → wEnX sp ext g (c + 1 + m) = decide (m % 4 = 3) := by
    intro m hm
    have hs := hstay m hm
    obtain ⟨k, -⟩ := haddr m (fun i hi => hstay m hm i hi)
    unfold wEnX wEnC
    have hA : (ccR sp (extX sp ext g) g (c + 1 + m)).c.q.m.st = 17#5 := by
      rw [(cx_cc sp ext g _).1]; exact hs m (Nat.le_refl _)
    rw [hA, ← kphX, k]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  have key : ∀ j, j ≤ L →
      acc (wEnX sp ext g) (wDataX sp ext g) (c + 1) (4 * j) =
        (List.range j).map (fun j => wDataX sp ext g (c + 1 + (4 * j + 3))) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by omega, acc_succ, acc_succ, acc_succ, acc_succ, ih (by omega),
        hw (4 * j) (by omega), hw (4 * j + 1) (by omega), hw (4 * j + 2) (by omega), hw (4 * j + 3) (by omega),
        List.range_succ, List.map_append]
      simp [show (4 * j) % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
        show (4 * j + 3) % 4 = 3 by omega]
  rw [key L (Nat.le_refl _)]
  -- the layer held from `c`
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom sp F (DedLive.liveSponge_ok dom F) (eX sp ext g)
  obtain ⟨hWl, -⟩ := DedLive.ded_hyps_live dom F (eX sp ext g)
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxX sp ext g) _ _ _ _ hE hG hP hN oE oG oP oN hWl
    (fG.trans fE.symm) (fP.trans fE.symm) (fN.trans fE.symm)
  have hinv := LayerChain.run_inv (lxX sp ext g) _ hok
  have hst16 : ∀ m, m ≤ 4 * L → stx sp ext g (c + m) = 16#5 ∨ stx sp ext g (c + m) = 17#5 := by
    intro m hm
    match m, hm with
    | 0, _ => exact Or.inl h16
    | m + 1, hm => right; rw [show c + (m + 1) = c + 1 + m by omega]; exact hstay m (by omega) m (Nat.le_refl _)
  have hhold : ∀ m, m ≤ 4 * L → lr_stR (cxR sp ext g (c + m)).c.q.m.l = 0#5 ∧
      (cxR sp ext g (c + m)).c.q.m.l.Msig = (cxR sp ext g c).c.q.m.l.Msig ∧
      lr_okR (cxR sp ext g (c + m)).c.q.m.l = lr_okR (cxR sp ext g c).c.q.m.l := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, rfl, rfl⟩
      have := (hinv c).2.lD
      rw [lX_run] at this
      exact this hld
    | succ m ih =>
      intro hm
      obtain ⟨i0, iM, iO⟩ := ih (by omega)
      have hs : (lxX sp ext g (c + m)).start = false := by
        rw [lxX_start]; rcases hst16 m (by omega) with h | h <;> rw [h] <;> rfl
      have hv : lr_vR (cxR sp ext g (c + m)).c.q.m.l = false := by
        cases h : lr_vR (cxR sp ext g (c + m)).c.q.m.l
        · rfl
        · have := (hinv (c + m)).1.v
          rw [lX_run] at this
          rw [this h] at i0; exact absurd i0 (by decide)
      have hstep : (cxR sp ext g (c + m + 1)).c.q.m.l =
          LayerPhi.lP (cxR sp ext g (c + m)).c.q.m.l (lxX sp ext g (c + m)) := by
        rw [← lX_run, ← lX_run]; rfl
      obtain ⟨eM, eO⟩ := Sparkle.IP.PQC.Proof.TopCopy.l_idle_mem _ (lxX sp ext g (c + m)) i0 hv hs
      rw [show c + (m + 1) = c + m + 1 by omega, hstep]
      exact ⟨Sparkle.IP.PQC.Proof.TopSeqInv.l_idle_stay _ _ i0 hs, eM.trans iM, eO.trans iO⟩
  apply List.map_congr_left
  intro j hj
  have hj' : j < L := List.mem_range.mp hj
  have hu17 : stx sp ext g (c + 1 + (4 * j + 3)) = 17#5 := hstay _ (by omega) _ (Nat.le_refl _)
  have hd : wDataX sp ext g (c + 1 + (4 * j + 3)) = lRdData (cxR sp ext g (c + 1 + (4 * j + 3))).c.q.m.l := by
    unfold wDataX; rw [hu17]; rfl
  obtain ⟨-, a2⟩ := haddr (4 * j + 2) (fun i hi => hstay (4 * j + 2) (by omega) i hi)
  obtain ⟨v0, vM, -⟩ := hhold (1 + (4 * j + 2)) (by omega)
  obtain ⟨-, -, uO⟩ := hhold (1 + (4 * j + 3)) (by omega)
  rw [show c + (1 + (4 * j + 2)) = c + 1 + (4 * j + 2) by omega] at v0 vM
  rw [show c + (1 + (4 * j + 3)) = c + 1 + (4 * j + 3) by omega] at uO
  have hstep : (cxR sp ext g (c + 1 + (4 * j + 3))).c.q.m.l =
      LayerPhi.lP (cxR sp ext g (c + 1 + (4 * j + 2))).c.q.m.l (lxX sp ext g (c + 1 + (4 * j + 2))) := by
    rw [← lX_run, ← lX_run, show c + 1 + (4 * j + 3) = c + 1 + (4 * j + 2) + 1 by omega]; rfl
  rw [hd]
  unfold lRdData
  rw [uO]
  rw [hstep, Sparkle.IP.PQC.Proof.TopCopy.l_idle_rd _ _ v0, lxX_rd, a2, vM,
    show (4 * j + 2) / 4 = j by omega]

end CopyL

end Sparkle.IP.PQC.Proof.CopyLay

#print axioms Sparkle.IP.PQC.Proof.CopyLay.into12
#print axioms Sparkle.IP.PQC.Proof.CopyLay.into13
#print axioms Sparkle.IP.PQC.Proof.CopyLay.cx_cc
#print axioms Sparkle.IP.PQC.Proof.CopyLay.stX
#print axioms Sparkle.IP.PQC.Proof.CopyLay.lX_run
#print axioms Sparkle.IP.PQC.Proof.CopyLay.lxX_rd
#print axioms Sparkle.IP.PQC.Proof.CopyLay.lxX_start
#print axioms Sparkle.IP.PQC.Proof.CopyLay.cpX17
#print axioms Sparkle.IP.PQC.Proof.CopyLay.lyX
#print axioms Sparkle.IP.PQC.Proof.CopyLay.hX
#print axioms Sparkle.IP.PQC.Proof.CopyLay.wX_cpf
#print axioms Sparkle.IP.PQC.Proof.CopyLay.stX17
#print axioms Sparkle.IP.PQC.Proof.CopyLay.cplX_seq
