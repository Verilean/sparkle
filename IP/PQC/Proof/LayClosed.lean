/-
  IP.PQC.Proof.LayClosed — THE CLOSED MODEL'S LAYER FEEDER by construction (notes/pqc/shared-sponge.md, section
  15.32, item 2).

  THE MODEL (`clR sp ext g r`, state `CL`): OutClosed's `coR` plus the generated top's `mCur` register, with the
  layer's command inputs DRIVEN FROM THE MODEL'S OWN STATE (`setL` overrides the external `lLd`, `lByte`, `lMLd`,
  `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`; they are no longer inputs):
  * `lLd` / `lMLd` = `LD_L` with the model's segment counter <> 2 / = 2; `lLayer` = `0 ++ lyR` (the model's own
    counter `c`); `lTree` / `lLeaf` / `lH` = `treeOf` / `leafOf` / `hOf` of `lyR`, the model's own digest state, its
    latched `h` and its `bk` (the top's `treeL`, `leafL`, `hL` with the masks); `lCap` = its latched `cap`;
  * `lByte` = `lbyteOf` of the segment, `pP`, `sP`, the PREVIOUS contents of the key buffer and the seed buffer (`pb`,
    `psM`: the registered read of the top's `bMem` / `sMem`) and `mCur[159:152]`;
  * `mCur` (160 bits): 0 in `SWP`, FORS's public key (`pkOfS` of the model's FORS) when the sequencer sees FORS's
    `done` in `F_W`, the layer's root (`rootOfS` of the model's layer) at the layer's `done` in `L_W`, rotated by a
    byte in `LD_L` segment 2, else held (the top's line).
  `cl_o`: the closed component IS `coR` on the input stream `extL` (the external input with the layer inputs
  overridden); so every earlier closed-model theorem (FeedClosed .. OutAgree) applies with `ext := extL sp ext g r`;
  the offers are unchanged (`dE_extL`). `cl_lfeed`: `LFeed` for the model, for ANY sponge definition `sp`, `ext`,
  `g`, `r`, by construction.
-/
import IP.PQC.Proof.OutClosed
import IP.PQC.Proof.LayFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.DigFeed (inc20)
open Sparkle.IP.PQC.Proof.ForsSplit (fr_doneR)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_doneR)
open Sparkle.IP.PQC.Proof.LyCount (lyc)

variable {σ : Type}

/-! ## 1. The model -/

/-- The model with the layer feeder. -/
structure CL (σ : Type) where
  o : CO σ
  mc : BitVec 160

/-- The layer's command inputs driven from the model's state. -/
def setL (e : DIn) (s : CL σ) : DIn :=
  { e with lLd := (s.o.x.c.q.m.st == 14#5 && !(s.o.x.c.q.seg == 2#3)),
           lMLd := (s.o.x.c.q.m.st == 14#5 && s.o.x.c.q.seg == 2#3),
           lByte := lbyteOf s.o.x.c.q.seg s.o.x.c.q.pP s.o.x.c.sP s.o.x.c.q.pb s.o.x.c.psM s.mc,
           lLayer := 0#6 ++ s.o.x.c.q.c,
           lTree := treeOf s.o.x.c.q.c s.o.x.c.q.d,
           lLeaf := leafOf s.o.x.c.q.c s.o.x.c.h s.o.x.c.q.m.bk s.o.x.c.q.d,
           lH := hOf s.o.x.c.q.c s.o.x.c.h s.o.x.c.q.m.bk,
           lCap := s.o.x.c.q.cap }

/-- The `mCur` line (the top's). -/
def mcN (s : CL σ) : BitVec 160 :=
  if s.o.x.c.q.m.st == 0#5 then 0#160 else
  if (s.o.x.c.q.m.st == 11#5 && fr_doneR s.o.x.c.f) then pkOfS s.o.x.c.f else
  if (s.o.x.c.q.m.st == 16#5 && lr_doneR s.o.x.c.q.m.l) then rootOfS s.o.x.c.q.m.l else
  if (s.o.x.c.q.m.st == 14#5 && s.o.x.c.q.seg == 2#3) then rot8 s.mc else s.mc

/-- ONE CYCLE: OutClosed's step on `setL`, and `mCur`. -/
def clStep (sp : Sponge σ) (s : CL σ) (e : DIn) (g : MIn) (r : Bool) : CL σ :=
  ⟨coStep sp s.o (setL e s) g r, mcN s⟩

def cl0 (sp : Sponge σ) : CL σ := ⟨co0 sp, 0#160⟩

/-- THE CLOSED RUN WITH THE LAYER FEEDER. -/
def clR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → CL σ
  | 0 => cl0 sp
  | t + 1 => clStep sp (clR sp ext g r t) (ext t) (g t) (r t)

/-- The model's input stream for OutClosed's `coR`. -/
def extL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t : Nat) : DIn :=
  setL (ext t) (clR sp ext g r t)

/-- The nested input streams of the components: of ForsClosed's `cgR` (`E0L`), of FeedClosed's `cfR` (`E1L`), of
    the DedModel (`eLL`). -/
abbrev E0L (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → DIn :=
  extC sp (extX sp (extO sp (extL sp ext g r) g r) g) g
abbrev E1L (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → DIn :=
  extG sp (E0L sp ext g r) g
abbrev eLL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → DIn :=
  extF sp (E1L sp ext g r) g

/-- The model's sequencer, data, feeder signals, digest / FORS / layer input streams and `mCur`. -/
abbrev WL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : SeqW := WD sp (eLL sp ext g r)
abbrev DL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := DD sp (eLL sp ext g r)
abbrev FL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := FDc sp (E1L sp ext g r) g
abbrev GL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := GDc sp (E0L sp ext g r) g
abbrev xDL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := xDf sp (E1L sp ext g r) g
abbrev xfL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := xfG sp (E0L sp ext g r) g
abbrev lxL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) := lxD sp (eLL sp ext g r)
def mcL (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t : Nat) : BitVec 160 :=
  (clR sp ext g r t).mc

/-! ## 2. The model is `coR` on `extL` -/

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool)

/-- THE CLOSED COMPONENT IS OUTCLOSED's RUN on `extL`. -/
theorem cl_o : ∀ t, (clR sp ext g r t).o = coR sp (extL sp ext g r) g r t
  | 0 => rfl
  | t + 1 => by
    show coStep sp (clR sp ext g r t).o (extL sp ext g r t) (g t) (r t) = coStep sp (coR sp (extL sp ext g r) g r t) _ _ _
    rw [cl_o t]

/-- The external offers are unchanged. -/
theorem dE_extL : dE (extL sp ext g r) g = dE ext g := rfl

/-- The components along the run. -/
theorem cl_c (t : Nat) : (clR sp ext g r t).o.x.c = cgR sp (E0L sp ext g r) g t := by
  rw [cl_o, co_x, ← (cx_cc sp (extO sp (extL sp ext g r) g r) g t).1, cc_c]
theorem cl_q (t : Nat) : (clR sp ext g r t).o.x.c.q = cfR sp (E1L sp ext g r) g t := by
  rw [cl_c, cg_q]
theorem cl_m (t : Nat) : dR sp (eLL sp ext g r) t = (clR sp ext g r t).o.x.c.q.m := by
  rw [dR_extF, cl_q]
theorem cl_st (t : Nat) : (WL sp ext g r).st t = (clR sp ext g r t).o.x.c.q.m.st := by
  rw [stF, cl_q]
theorem cl_ly (t : Nat) : lyB (WL sp ext g r) t = (clR sp ext g r t).o.x.c.q.c := by
  unfold lyB; rw [lyc_extF, cl_q]
theorem cl_dg (t : Nat) : Bpre8.DR (xDL sp ext g r) t = (clR sp ext g r t).o.x.c.q.d := by
  rw [Bpre8.DR, dg_runF, cl_q]
theorem cl_l (t : Nat) : LR (lxL sp ext g r) t = (clR sp ext g r t).o.x.c.q.m.l := by
  rw [lR_ded, cl_m]
theorem cl_f (t : Nat) : ForsSplit.R (xfL sp ext g r) t = (clR sp ext g r t).o.x.c.f := by
  rw [fR_G, cl_c]

/-- The layer's command inputs in the model are `setL`'s. -/
theorem cl_lx (t : Nat) :
    (lxL sp ext g r t).loadEn = (setL (ext t) (clR sp ext g r t)).lLd ∧
    (lxL sp ext g r t).mLoadEn = (setL (ext t) (clR sp ext g r t)).lMLd ∧
    (lxL sp ext g r t).loadData = (setL (ext t) (clR sp ext g r t)).lByte ∧
    (lxL sp ext g r t).layerIn = (setL (ext t) (clR sp ext g r t)).lLayer ∧
    (lxL sp ext g r t).treeIn = (setL (ext t) (clR sp ext g r t)).lTree ∧
    (lxL sp ext g r t).leafIn = (setL (ext t) (clR sp ext g r t)).lLeaf ∧
    (lxL sp ext g r t).hIn = (setL (ext t) (clR sp ext g r t)).lH ∧
    (lxL sp ext g r t).attemptCap = (setL (ext t) (clR sp ext g r t)).lCap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The feeder registers one step on (FeedClosed's `cfStep` / ForsClosed's `cgStep`). -/
theorem cl_q_succ (t : Nat) : cfR sp (E1L sp ext g r) g (t + 1) =
    cfStep sp (cfR sp (E1L sp ext g r) g t) (E1L sp ext g r t) (g t) := rfl
theorem cl_c_succ (t : Nat) : cgR sp (E0L sp ext g r) g (t + 1) =
    cgStep sp (cgR sp (E0L sp ext g r) g t) (E0L sp ext g r t) (g t) := rfl

end Facts

/-! ## 3. `LFeed` by construction -/

section Feed
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool)

theorem pInc_off (q : CF σ) (h4 : q.m.st ≠ 4#5) (h5 : q.m.st ≠ 5#5) (h6 : q.m.st ≠ 6#5) :
    pInc q = (q.m.st == 14#5 && q.seg == 0#3) := by
  have e4 : (q.m.st == 4#5) = false := by simpa using h4
  have e5 : (q.m.st == 5#5) = false := by simpa using h5
  have e6 : (q.m.st == 6#5) = false := by simpa using h6
  unfold pInc; rw [e4, e5, e6]; simp

theorem bWE_off (q : CF σ) (h0 : q.m.st ≠ 0#5) (h4 : q.m.st ≠ 4#5) (h5 : q.m.st ≠ 5#5) : bWE q = false := by
  have e0 : (q.m.st == 0#5) = false := by simpa using h0
  have e4 : (q.m.st == 4#5) = false := by simpa using h4
  have e5 : (q.m.st == 5#5) = false := by simpa using h5
  unfold bWE; rw [e0, e4, e5]; simp

/-- THE CLOSED MODEL FEEDS ITS LAYER AS `LFeed` SAYS (any sponge definition, `ext`, `g`, `r`). -/
theorem cl_lfeed : LFeed (WL sp ext g r) (DL sp ext g r) (FL sp ext g r) (GL sp ext g r) (mcL sp ext g r)
    (xDL sp ext g r) (xfL sp ext g r) (lxL sp ext g r) := by
  have hq := cl_q sp ext g r
  have hc := cl_c sp ext g r
  have hst := cl_st sp ext g r
  have hx := cl_lx sp ext g r
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t hpre => ?_, fun t => ?_, fun t hpre => ?_, fun t h14 => ?_, fun t h14 h15 => ?_⟩
  · rw [(hx t).1, hst]; show _ = (_ && !((cfR sp (E1L sp ext g r) g t).seg == 2#3)); rw [← hq]; rfl
  · rw [(hx t).2.1, hst]; show _ = (_ && ((cfR sp (E1L sp ext g r) g t).seg == 2#3)); rw [← hq]; rfl
  · rw [(hx t).2.2.2.1, cl_ly]; rfl
  · rw [(hx t).2.2.2.2.1, cl_ly, cl_dg]; rfl
  · rw [(hx t).2.2.2.2.2.1, cl_ly, cl_dg]
    show _ = leafOf _ (cgR sp (E0L sp ext g r) g t).h (dR sp (eLL sp ext g r) t).bk _
    rw [← hc, cl_m]; rfl
  · rw [(hx t).2.2.2.2.2.2.1, cl_ly]
    show _ = hOf _ (cgR sp (E0L sp ext g r) g t).h (dR sp (eLL sp ext g r) t).bk
    rw [← hc, cl_m]; rfl
  · rw [(hx t).2.2.2.2.2.2.2]
    show _ = (cfR sp (E1L sp ext g r) g t).cap; rw [← hq]; rfl
  · -- the byte: the registered reads are the previous contents
    rw [(hx (t + 1)).2.2.1]
    show lbyteOf (clR sp ext g r (t + 1)).o.x.c.q.seg (clR sp ext g r (t + 1)).o.x.c.q.pP
      (clR sp ext g r (t + 1)).o.x.c.sP (clR sp ext g r (t + 1)).o.x.c.q.pb (clR sp ext g r (t + 1)).o.x.c.psM
      (clR sp ext g r (t + 1)).mc =
      lbyteOf (cfR sp (E1L sp ext g r) g (t + 1)).seg (cfR sp (E1L sp ext g r) g (t + 1)).pP
        (cgR sp (E0L sp ext g r) g (t + 1)).sP (cfR sp (E1L sp ext g r) g t).bM
        (cgR sp (E0L sp ext g r) g t).sM (clR sp ext g r (t + 1)).mc
    rw [hq, hc]
    rfl
  · -- `mCur`
    show mcN (clR sp ext g r t) = _
    have hfd : (WL sp ext g r).fd t = fr_doneR (clR sp ext g r t).o.x.c.f := by
      rw [(ded_fOK_G sp (E0L sp ext g r) g).fd, cl_f]
    unfold mcN
    rw [hst, hfd, cl_f, cl_l]
    show _ = (if _ then _ else if _ then _ else if _ then _ else
      if (_ && (cfR sp (E1L sp ext g r) g t).seg == 2#3) then rot8 (clR sp ext g r t).mc else (clR sp ext g r t).mc)
    rw [← hq]
  · -- the entry into `LD_L`
    have hs : (cfR sp (E1L sp ext g r) g t).m.st = 13#5 ∨ (cfR sp (E1L sp ext g r) g t).m.st = 17#5 := by
      rw [← stF]; exact hpre
    have h0 : (cfR sp (E1L sp ext g r) g t).m.st ≠ 0#5 := by rcases hs with e | e <;> rw [e] <;> decide
    have h4 : (cfR sp (E1L sp ext g r) g t).m.st ≠ 4#5 := by rcases hs with e | e <;> rw [e] <;> decide
    have h5 : (cfR sp (E1L sp ext g r) g t).m.st ≠ 5#5 := by rcases hs with e | e <;> rw [e] <;> decide
    have h6 : (cfR sp (E1L sp ext g r) g t).m.st ≠ 6#5 := by rcases hs with e | e <;> rw [e] <;> decide
    have h14 : ((cfR sp (E1L sp ext g r) g t).m.st == 14#5) = false := by
      rcases hs with e | e <;> rw [e] <;> decide
    refine ⟨?_, ?_⟩
    · show (cfR sp (E1L sp ext g r) g (t + 1)).pP = (cfR sp (E1L sp ext g r) g t).pP
      rw [cl_q_succ]
      show (if pInc _ then _ else _) = _
      rw [pInc_off _ h4 h5 h6, h14]; rfl
    · show (cfR sp (E1L sp ext g r) g (t + 1)).bM = (cfR sp (E1L sp ext g r) g t).bM
      rw [cl_q_succ]
      show (if bWE _ then _ else _) = _
      rw [bWE_off _ h0 h4 h5]; rfl
  · -- in `LD_L`
    have hs : (cfR sp (E1L sp ext g r) g t).m.st = 14#5 := by rw [← stF]; exact h14
    refine ⟨?_, ?_⟩
    · show (cfR sp (E1L sp ext g r) g (t + 1)).pP = _
      rw [cl_q_succ]
      show (if pInc _ then _ else _) = _
      rw [pInc_off _ (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide), hs]
      simp only [show (14#5 == 14#5) = true by decide, Bool.true_and]
      rfl
    · show (cfR sp (E1L sp ext g r) g (t + 1)).bM = (cfR sp (E1L sp ext g r) g t).bM
      rw [cl_q_succ]
      show (if bWE _ then _ else _) = _
      rw [bWE_off _ (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide)]; rfl
  · -- `LD_L -> L_S` restarts the segment counter
    show (cfR sp (E1L sp ext g r) g (t + 1)).seg = 0#3
    have h1 : (cfR sp (E1L sp ext g r) g (t + 1)).m.st = 15#5 := by rw [← stF]; exact h15
    have h0 : (cfR sp (E1L sp ext g r) g t).m.st = 14#5 := by rw [← stF]; exact h14
    rw [cl_q_succ]
    show segN _ _ = _
    have hn : (dStep sp (cfR sp (E1L sp ext g r) g t).m (mixF (E1L sp ext g r t) (cfR sp (E1L sp ext g r) g t))).st
        = 15#5 := h1
    unfold segN chg
    rw [hn, h0]; rfl

end Feed

end Sparkle.IP.PQC.Proof.LayClosed

#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_o
#print axioms Sparkle.IP.PQC.Proof.LayClosed.dE_extL
#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_c
#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_q
#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_m
#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_lx
#print axioms Sparkle.IP.PQC.Proof.LayClosed.cl_lfeed
