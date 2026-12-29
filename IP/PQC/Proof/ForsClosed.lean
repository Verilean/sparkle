/-
  IP.PQC.Proof.ForsClosed — THE CLOSED DEDICATED MODEL WITH ITS OWN FORS UNIT: the closed model of FeedClosed (model,
  `lyR`, digest with its sponge, digest feeder) and, stepped from the SAME sequencer state, a dedicated FORS unit
  (`fP`, the generated register function of `forsSignHWPortMem`) on its OWN sponge instance with its edge register,
  the seed buffer `sM` / pointer `sP` with the wipe flag `wp`, the index shift register `idx`, and the sign settings
  `nT`, `h` latched at the accepted sign command as the top latches `nTR` / `hR` (notes/pqc/shared-sponge.md,
  section 15.25).

  THE FEEDBACK: the sequencer's `fors.done` input `fd` is FORS's `doneR` (`setFd`); every other field of the external
  input `ext` is passed to the closed model of FeedClosed unchanged. So the closed component of the run IS
  `cfR sp (extG sp ext g) g` (`cg_q`) for the input stream `extG` with `fd` fed back, and every theorem of FeedClosed /
  FeedLive applies to it (`ext := extG sp ext g`); the external offers are unchanged (`dE_extG`).

  FORS's INPUTS (`fInG`), the generated top's wiring as value-level functions of the closed state: `start` = `F_S`,
  `loadEn` = `LD_F`, `loadData` = the generated `forsByte` (`bM` at `pP + 32` in segment 0, `sM` at `sP` otherwise, the
  registered read modelled by the previous contents `pb` / `psM` as in FeedClosed), `loadIdxEn` = `LD_I`, `loadIdx` =
  `idx[175:166]`, tree / leaf = `0 ++` the dedicated digest's `tree0` / `leaf0` (`dTreeS`, `dLeafS` of its state),
  `nTIn` = `nT`, its port = its own sponge's outputs. DEVIATION (stated): `rdAddr` (the copy read address, `aR` in the
  top) is 0: the copy phase is not modelled; it is not read by FORS's commands, by its run contract or by `FDedWired`.
  The register lines: `sP` advances on an idle seed load (`idle & loadEn`, whatever command comes with it) and in
  `LD_F` / `LD_L` segment 1; `sM` written at `idle & loadEn` (the offered seed byte at `sP`) and at `SWP` with `wp`
  (0 at `sw[6:0]`); `wp` set by an accepted clear, cleared at the end of the sweep; `idx` cleared at `SWP`, loaded
  with `dBitsS` of the digest state at `D_W` with `found`, shifted in `LD_I`; `nT` / `h` latched from `g.nT` / `g.h`
  at `cSOk || cSNo`.

  PROVED for ANY sponge definition `sp`, ANY `ext`, ANY `g`: `ded_fOK_G` (`FOK`), `ded_ffeed_G` (`FFeed`),
  `ded_fwired_G` (`FDedWired`: FORS on its own sponge), `ded_fRunOK_G` (FORS's run contract, given `SpongeOK`).
-/
import IP.PQC.Proof.FeedClosed
import IP.PQC.Proof.ForsFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.DigRun (dFo dFa)
open Sparkle.IP.PQC.Proof.DigFeed (FdS inc20 wr w_st5)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.ForsSplit (fP R fr_doneR fReq fDs fLen fl_inValidS fl_theByte fl_inLastS fPort FRunOK)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.Stutter (run)

variable {σ : Type}

/-! ## 1. The closed state with FORS, its inputs and its step -/

/-- The closed state: FeedClosed's state, FORS, its sponge and edge register, the seed buffer, the index register,
    the settings, the wipe flag. -/
structure CG (σ : Type) where
  q : CF σ
  f : FSt
  sf : σ
  pf : Bool
  sP : BitVec 5
  sM : BitVec 7 → BitVec 8
  psM : BitVec 7 → BitVec 8
  idx : BitVec 176
  nT : BitVec 5
  h : BitVec 5
  wp : Bool

/-- The external input with FORS's `done` fed back. -/
def setFd (e : DIn) (s : CG σ) : DIn := { e with fd := fr_doneR s.f }

/-- FORS's sponge request side: rising edge of its request register, its latched `ds` / `len`, its offered pair. -/
def spFin (s : FSt) (p : Bool) : SpIn := ⟨fReq s && !p, fDs s, fLen s, fl_inValidS s, fl_theByte s, fl_inLastS s⟩

/-- FORS's inputs (see the header). -/
def fInG (sp : Sponge σ) (s : CG σ) : FInV :=
  ⟨s.q.m.st == 10#5, s.q.m.st == 6#5, fbyteOf s.q.seg s.q.pP s.sP s.q.pb s.psM, s.q.m.st == 9#5,
   s.idx.extractLsb' 166 10, 0#39 ++ dTreeS s.q.d, 0#27 ++ dLeafS s.q.d, s.nT, 0#12, (sp.out s.sf).rdy,
   (sp.out s.sf).ov, (sp.out s.sf).ob, (sp.out s.sf).dn⟩

/-- ONE CYCLE OF THE CLOSED MODEL WITH FORS. -/
def cgStep (sp : Sponge σ) (s : CG σ) (e : DIn) (g : MIn) : CG σ :=
  let e' := setFd e s
  let i := mixF e' s.q
  let st := s.q.m.st
  ⟨cfStep sp s.q e' g, fP s.f (fInG sp s), sp.step s.sf (spFin s.f s.pf), fReq s.f,
   (if ((st == 1#5 && e.loadEn) || (st == 6#5 && s.q.seg == 1#3)) || (st == 14#5 && s.q.seg == 1#3) then s.sP + 1#5
    else s.sP),
   (if (st == 1#5 && e.loadEn) then wr s.sM (0#2 ++ s.sP) e.loadData
    else if (st == 0#5 && s.wp) then wr s.sM (s.q.sw.extractLsb' 0 7) 0#8 else s.sM),
   s.sM,
   (if st == 0#5 then 0#176 else if (st == 8#5 && dFo s.q.d) then dBitsS s.q.d else if st == 9#5 then shl10 s.idx
    else s.idx),
   (if (cSOkD s.q.m i || cSNoD s.q.m i) then g.nT else s.nT),
   (if (cSOkD s.q.m i || cSNoD s.q.m i) then g.h else s.h),
   (if cClrD s.q.m i then true else if (st == 0#5 && s.q.sw == 8191#13) then false else s.wp)⟩

/-- Reset: FeedClosed's reset, FORS's reset, the sponge's reset, the registers and the buffer 0. -/
def cg0 (sp : Sponge σ) : CG σ :=
  ⟨cf0 sp, fS0, sp.s0, false, 0#5, fun _ => 0#8, fun _ => 0#8, 0#176, 0#5, 0#5, false⟩

/-- THE CLOSED RUN WITH FORS. -/
def cgR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → CG σ
  | 0 => cg0 sp
  | t + 1 => cgStep sp (cgR sp ext g t) (ext t) (g t)

/-- The input stream of FeedClosed's model: `ext` with FORS's `done` fed back. -/
def extG (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : DIn := setFd (ext t) (cgR sp ext g t)
/-- FORS's input stream, its sponge request stream and its sponge. -/
def xfG (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : FInV := fInG sp (cgR sp ext g t)
def inpG (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : SpIn :=
  spFin (cgR sp ext g t).f (cgR sp ext g t).pf
def svcFs (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) : SpArbiter.Svc dom := svcOf dom sp F (inpG sp ext g)
/-- The FORS-side signals. -/
def GDc (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : GS :=
  ⟨fun t => (cgR sp ext g t).sP, fun t => (cgR sp ext g t).sM, fun t => (cgR sp ext g t).idx,
   fun t => (cgR sp ext g t).nT, fun t => (cgR sp ext g t).h⟩

/-! ## 2. The components of the closed run -/

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- THE CLOSED COMPONENT IS FEEDCLOSED'S RUN on `ext` with FORS's `done` fed back. -/
theorem cg_q : ∀ t, (cgR sp ext g t).q = cfR sp (extG sp ext g) g t
  | 0 => rfl
  | t + 1 => by
    show cfStep sp (cgR sp ext g t).q (setFd (ext t) (cgR sp ext g t)) (g t) = cfStep sp (cfR sp (extG sp ext g) g t) _ _
    rw [cg_q t]; rfl

/-- The external offers are unchanged. -/
theorem dE_extG : dE (extF sp (extG sp ext g) g) g = dE ext g := rfl

theorem fR_G : ∀ t, R (xfG sp ext g) t = (cgR sp ext g t).f
  | 0 => rfl
  | t + 1 => by
    show fP (R (xfG sp ext g) t) (xfG sp ext g t) = _
    rw [fR_G t]; rfl

theorem sf_runG : ∀ t, (cgR sp ext g t).sf = run sp.step sp.s0 (inpG sp ext g) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (cgR sp ext g t).sf (inpG sp ext g t) = sp.step (run sp.step sp.s0 (inpG sp ext g) t) _
    rw [sf_runG t]

theorem stG (t : Nat) : (WD sp (extF sp (extG sp ext g) g)).st t = (cgR sp ext g t).q.m.st := by
  rw [stF, cg_q]

/-- THE CLOSED MODEL READS ITS OWN FORS (`FOK`). -/
theorem ded_fOK_G : FOK (WD sp (extF sp (extG sp ext g) g)) (xfG sp ext g) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · show ((cgR sp ext g t).q.m.st == 10#5) = _; rw [stG]
  · show (extG sp ext g t).fd = _; rw [fR_G]; rfl

/-- FORS IS ON ITS OWN SPONGE (`FDedWired`). -/
theorem ded_fwired_G (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    Sparkle.IP.PQC.Proof.ForsSplit.FDedWired (xfG sp ext g) (svcFs dom sp F ext g) := by
  have hf := fR_G sp ext g
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · show (fReq (cgR sp ext g t).f && !(cgR sp ext g t).pf) = Sparkle.IP.PQC.Proof.ForsSplit.freqEdge (xfG sp ext g) t
    cases t with
    | zero => show (fReq fS0 && !false) = fReq (R (xfG sp ext g) 0); rw [hf]; simp; rfl
    | succ t =>
      show _ = (fReq (R (xfG sp ext g) (t + 1)) && !fReq (R (xfG sp ext g) t))
      rw [hf, hf]; rfl
  · show fDs (cgR sp ext g t).f = _; rw [hf]
  · show fLen (cgR sp ext g t).f = _; rw [hf]
  · show fl_inValidS (cgR sp ext g t).f = fl_inValidS (R (xfG sp ext g) t); rw [hf]
  · show fl_theByte (cgR sp ext g t).f = fl_theByte (R (xfG sp ext g) t); rw [hf]
  · show fl_inLastS (cgR sp ext g t).f = fl_inLastS (R (xfG sp ext g) t); rw [hf]
  · show (sp.out (cgR sp ext g t).sf).rdy = _; rw [sf_runG]; rfl
  · show (sp.out (cgR sp ext g t).sf).ov = _; rw [sf_runG]; rfl
  · show (sp.out (cgR sp ext g t).sf).ob = _; rw [sf_runG]; rfl
  · show (sp.out (cgR sp ext g t).sf).dn = _; rw [sf_runG]; rfl

/-- FORS's run contract, given the sponge definition's `SpongeOK`. -/
theorem ded_fRunOK_G (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hsp : SpongeOK dom sp F) : FRunOK (xfG sp ext g) F :=
  Sparkle.IP.PQC.Proof.ForsSplit.f_ded_runOK (xfG sp ext g) (svcFs dom sp F ext g) (hsp _).1 (hsp _).2
    (ded_fwired_G sp ext g dom F)

end Facts

/-! ## 3. The FORS feeder condition holds by construction -/

theorem segLV_6 : ∀ s : BitVec 3, segLV 6#5 s = lvF s := by decide +kernel
theorem segLV_9 : ∀ s : BitVec 3, segLV 9#5 s = lvI s := by decide +kernel
theorem lastSeg_6 : ∀ s : BitVec 3, lastSeg 6#5 s = (s == 1#3) := by decide +kernel
theorem lastSeg_9 : ∀ s : BitVec 3, lastSeg 9#5 s = (s == 0#3) := by decide +kernel
theorem bStep_6 : ∀ k : BitVec 2, bStep 6#5 k = true := by decide +kernel
theorem bStep_9 : ∀ k : BitVec 2, bStep 9#5 k = true := by decide +kernel
theorem lvI_and : ∀ (c : BitVec 8) (s : BitVec 3), ((c == lvI s) && (s == 0#3)) = ((c == 16#8) && (s == 0#3)) := by
  decide +kernel

section Feed
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- The feeder signals of the closed run, read from its own state. -/
def FDg : FdS :=
  ⟨fun t => (cgR sp ext g t).q.seg, fun t => (cgR sp ext g t).q.cc, fun t => (cgR sp ext g t).q.fP,
   fun t => (cgR sp ext g t).q.pP, fun t => (cgR sp ext g t).q.tP, fun t => (cgR sp ext g t).q.mP,
   fun t => (cgR sp ext g t).q.bM, fun t => (cgR sp ext g t).q.mM, fun t => (cgR sp ext g t).q.bd,
   fun t => (cgR sp ext g t).q.cap⟩

theorem fdc_eq : FDc sp (extG sp ext g) g = FDg sp ext g := by
  unfold FDc FDg; simp only [cg_q]

theorem cgq_succ (t : Nat) :
    (cgR sp ext g (t + 1)).q = cfStep sp (cgR sp ext g t).q (extG sp ext g t) (g t) := rfl

/-- THE CLOSED MODEL FEEDS ITS FORS AS `FFeed` SAYS. -/
theorem ded_ffeed_G :
    FFeed (WD sp (extF sp (extG sp ext g) g)) (dE (extF sp (extG sp ext g) g) g) (xfG sp ext g)
      (FDc sp (extG sp ext g) g) (GDc sp ext g) (xDf sp (extG sp ext g) g) := by
  rw [fdc_eq]
  have hst := stG sp ext g
  have hq := cg_q sp ext g
  have hW := ded_seqOK sp (extF sp (extG sp ext g) g)
  have hsg : ∀ t, ((WD sp (extF sp (extG sp ext g) g)).cSOk t || (WD sp (extF sp (extG sp ext g) g)).cSNo t) =
      (cSOkD (cgR sp ext g t).q.m (mixF (setFd (ext t) (cgR sp ext g t)) (cgR sp ext g t).q) ||
       cSNoD (cgR sp ext g t).q.m (mixF (setFd (ext t) (cgR sp ext g t)) (cgR sp ext g t).q)) := fun t => by
    show (cSOkD (dR sp (extF sp (extG sp ext g) g) t) (extF sp (extG sp ext g) g t) ||
      cSNoD (dR sp (extF sp (extG sp ext g) g) t) (extF sp (extG sp ext g) g t)) = _
    rw [dR_extF, ← hq]; rfl
  have hdr : ∀ t, Sparkle.IP.PQC.Proof.Bpre8.DR (xDf sp (extG sp ext g) g) t = (cgR sp ext g t).q.d := fun t => by
    show DigestModel.R _ t = _; rw [dg_runF, hq]
  have hse : ∀ t, (WD sp (extF sp (extG sp ext g) g)).se t = seF (cgR sp ext g t).q := fun t => by
    show seF (cfR sp (extG sp ext g) g t) = _; rw [hq]
  have hchg : ∀ t, chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st =
      !((WD sp (extF sp (extG sp ext g) g)).st (t + 1) == (WD sp (extF sp (extG sp ext g) g)).st t) := fun t => by
    rw [hst, hst]; rfl
  refine ⟨fun t => ?_, fun t => ?_, fun t => rfl, fun t => ?_, fun t => ?_, fun t => rfl, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t h6 => ?_, fun t h9 => ?_, fun t h5 h6 => ?_, fun t h6 h6' => ?_, fun t h8 h9 => ?_,
    fun t h9 h9' => ?_, fun t h6 hpre => ?_⟩
  · show ((cgR sp ext g t).q.m.st == 6#5) = _; rw [hst]
  · show ((cgR sp ext g t).q.m.st == 9#5) = _; rw [hst]
  · show 0#39 ++ dTreeS (cgR sp ext g t).q.d = _; rw [hdr]
  · show 0#27 ++ dLeafS (cgR sp ext g t).q.d = _; rw [hdr]
  · show (if (cSOkD _ _ || cSNoD _ _) then (g t).nT else _) = _; rw [hsg]; rfl
  · show (if (cSOkD _ _ || cSNoD _ _) then (g t).h else _) = _; rw [hsg]; rfl
  · have hdf : (WD sp (extF sp (extG sp ext g) g)).df t = dFo (cgR sp ext g t).q.d := by
      show dFo (cfR sp (extG sp ext g) g t).d = _; rw [hq]
    rw [hst, hdr, hdf]; rfl
  · rw [hst] at h6
    rw [hse]; unfold seF; rw [h6, bStep_6, segLV_6, lastSeg_6, Bool.true_and]; rfl
  · rw [hst] at h9
    rw [hse]; unfold seF; rw [h9, bStep_9, segLV_9, lastSeg_9, Bool.true_and]
    exact lvI_and _ _
  · -- the entry `LD_D -> LD_F`
    have hse5 : (WD sp (extF sp (extG sp ext g) g)).se t = true := by
      have := w_st5 hW t h5
      rw [h6] at this
      cases c : (WD sp (extF sp (extG sp ext g) g)).se t
      · rw [c] at this; exact absurd this (by decide)
      · rfl
    have hch := hchg t
    rw [h5, h6] at hch
    rw [hst] at h5 h6
    rw [hse] at hse5
    unfold seF at hse5
    rw [h5, segLV_5, lastSeg_5] at hse5
    simp only [Bool.and_eq_true, beq_iff_eq] at hse5
    have hs3 := hse5.2
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = true := by rw [hch]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold segN; rw [hch']; rfl
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold ccN; rw [hch']; rfl
    · show (cgR sp ext g (t + 1)).q.pP = (cgR sp ext g t).q.pP
      show (if pInc (cgR sp ext g t).q then _ else _) = _
      unfold pInc; rw [h5, hs3]; rfl
    · show (if ((_ && (ext t).loadEn) || _) || _ then _ else _) = _
      rw [h5]; rfl
    · show (if bWE (cgR sp ext g t).q then _ else _) = (cgR sp ext g t).q.bM
      unfold bWE; rw [h5, hs3]; rfl
    · show (if (_ && (ext t).loadEn) then _ else _) = _
      rw [h5]; rfl
  · -- one step inside `LD_F`
    have hch := hchg t
    rw [h6, h6'] at hch
    rw [hst] at h6 h6'
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = false := by rw [hch]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold ccN; rw [hch', h6, bStep_6, segLV_6]; rfl
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold segN; rw [hch', h6, bStep_6, segLV_6]; rfl
    · show (if pInc (cgR sp ext g t).q then _ else _) = _
      unfold pInc; rw [h6]; simp [FDg]
    · show (if ((_ && (ext t).loadEn) || _) || _ then _ else _) = _
      rw [h6]; simp [GDc, FDg]
    · show (if bWE (cgR sp ext g t).q then _ else _) = (cgR sp ext g t).q.bM
      unfold bWE; rw [h6]; rfl
    · show (if (_ && (ext t).loadEn) then _ else _) = _
      rw [h6]; rfl
  · -- the entry `D_W -> LD_I`
    have hch := hchg t
    rw [h8, h9] at hch
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = true := by rw [hch]; decide
    refine ⟨?_, ?_⟩
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold segN; rw [hch']; rfl
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _; unfold ccN; rw [hch']; rfl
  · -- one step inside `LD_I`
    have hch := hchg t
    rw [h9, h9'] at hch
    rw [hst] at h9 h9'
    have hch' : chg (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = false := by rw [hch]; decide
    refine ⟨?_, ?_⟩
    · show ccN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold ccN; rw [hch', h9, bStep_9, segLV_9]; rfl
    · show segN (cgR sp ext g t).q (cgR sp ext g (t + 1)).q.m.st = _
      unfold segN; rw [hch', h9, bStep_9, segLV_9]; rfl
  · -- the loaded byte
    rfl

end Feed

end Sparkle.IP.PQC.Proof.ForsClosed

#print axioms Sparkle.IP.PQC.Proof.ForsClosed.cg_q
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.dE_extG
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.fR_G
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.ded_fOK_G
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.ded_fwired_G
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.ded_fRunOK_G
#print axioms Sparkle.IP.PQC.Proof.ForsClosed.ded_ffeed_G
