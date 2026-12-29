/-
  IP.PQC.Proof.FeedClosed — THE CLOSED DEDICATED MODEL WITH ITS OWN FEEDER: the model (DedModel), the top's `lyR`
  line (as `LyCount.extC`), a dedicated digest unit on its own sponge (as `DigClosed.extD`) AND the digest's feeder
  with its own message memory `mM` / pointer `mP`, key buffer `bM` / pointers `fP`, `pP`, `tP`, segment / byte
  counters `seg`, `cc`, the `RD` byte phase `kph`, the sweep counter `sw` and the latched sign settings `bd`, `cap`,
  all stepped from the SAME sequencer state (notes/pqc/shared-sponge.md, section 15.24).

  THE REGISTER LINES are the generated top's (TopFdView `fd_seg` / `fd_ptr` / `fd_mem` / `fd_next`, TopMemView
  `mv_next`), as value-level functions of the closed state: `seg` / `cc` restart on a state change and step on
  `byteStep` (`LD_D`, `LD_F`, `LD_I`, `CP_R`, `LD_L`, and `RD` at `kph = 3`) with the generated segment-end table
  `segLV`; `kph` restarts on a change and counts in `RD` / `CP_F` / `CP_L` (the `OUT` branch, which reads the output
  handshake, is not modelled: `kph` holds there); `sw` restarts on a change and counts in `SWP`; the pointer
  increments `fInc` / `pInc` / `tInc` / `mInc` (`mInc`: a message byte offered at `IDLE`, or `LD_D` segment 3); `bM`
  written at `SWP` (cleared at `sw[6:0]`), at `RD` with `kph = 3` (the model's own `kdR`, i.e. keygen's kept word, at
  `pP + 32` / `tP + 64` / `fP` by segment) and at `LD_D` segment 0 (cleared at `fP`); `mM` written at `IDLE` with an
  offered message byte (at `mP`) and at `SWP` (cleared); `bd` / `cap` latched at the accepted sign command. The
  registered memory read (`Signal.memory`: the contents before the previous cycle's write) is modelled by keeping the
  previous contents `pb` / `pm`; the byte the digest loads is `byteOf` of the current pointers on them.

  THE MODEL'S INPUTS DRIVEN FROM THAT STATE (`mixF`): the flag `ly2` and the digest outcome `df` / `dfl` (as `extD`),
  the sweep end `sw = (sw == 8191)`, the step end `se` = the generated `stEnd` (`byteStep && segLast && lastSeg`, in
  EVERY state), keygen's read address in `RD` (`rdL` / `rdI` / `rdB` = level 12 / 14 / 13 by segment, index 0, byte
  `cc[4:0]`). The digest's data (`loadData`, `bIn`, `attemptCap`) are the feeder's. The message bytes and the sign
  settings come from the external `g : MIn` (as in `dE`). Still free in `ext`: the commands and seed loads (`clr`,
  `kgStart`, `signStart`, `loadEn`, `loadData`, `bIn`), FORS's `fd`, the copy end `cp`, the output `dlIn`, and the
  layer's data inputs (`lLd` .. `lRd`).

  PROVED for ANY sponge definition `sp`, ANY `ext` and ANY `g`: `dfeed_F` (`DFeed`), `mfeed_F` (`MFeed`), and the
  model conditions `ded_lyOK_F`, `ded_digOK_F`, `ded_dwired_F` (as DigClosed). The live forms are in FeedLive.
-/
import IP.PQC.Proof.KeyHist
import IP.PQC.Proof.DigClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.FeedClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.LyCount (lyc LyOK lyStepD ofNat2_succ ofNat2_beq sgn cpl)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK)
open Sparkle.IP.PQC.Proof.DigRun (dFo dFa)
open Sparkle.IP.PQC.Proof.DigClosed (spDin)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed lvD byteOf wr inc20 inc40 w_st4)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed lvR lvlR addrRD)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.Stutter (run)

variable {σ : Type}

/-! ## 1. The generated segment bookkeeping as value-level functions -/

/-- The generated `segLastV` (TopFdView `fd_seg`). -/
def segLV (st : BitVec 5) (s : BitVec 3) : BitVec 8 :=
  if (st == 4#5 && s == 0#3) then 19#8 else if (st == 4#5 && s == 1#3) then 19#8 else
  if (st == 4#5 && s == 2#3) then 31#8 else if (st == 5#5 && s == 0#3) then 31#8 else
  if (st == 5#5 && s == 1#3) then 19#8 else if (st == 5#5 && s == 2#3) then 19#8 else
  if (st == 5#5 && s == 3#3) then 39#8 else if (st == 6#5 && s == 0#3) then 19#8 else
  if (st == 6#5 && s == 1#3) then 31#8 else if (st == 9#5 && s == 0#3) then 16#8 else
  if (st == 12#5 && s == 0#3) then 19#8 else if (st == 14#5 && s == 0#3) then 19#8 else
  if (st == 14#5 && s == 1#3) then 31#8 else if (st == 14#5 && s == 2#3) then 19#8 else 0#8

/-- The generated `byteStep`. -/
def bStep (st : BitVec 5) (k : BitVec 2) : Bool :=
  (((((st == 5#5) || st == 6#5) || st == 9#5) || st == 12#5) || st == 14#5) || (st == 4#5 && k == 3#2)

/-- The generated `lastSeg`. -/
def lastSeg (st : BitVec 5) (s : BitVec 3) : Bool :=
  (((((st == 4#5 && s == 2#3) || (st == 5#5 && s == 3#3)) || (st == 6#5 && s == 1#3)) || (st == 9#5 && s == 0#3)) ||
    (st == 12#5 && s == 0#3)) || (st == 14#5 && s == 2#3)

theorem segLV_4 : ∀ s : BitVec 3, segLV 4#5 s = lvR s := by decide +kernel
theorem segLV_5 : ∀ s : BitVec 3, segLV 5#5 s = lvD s := by decide +kernel
theorem lastSeg_4 : ∀ s : BitVec 3, lastSeg 4#5 s = (s == 2#3) := by decide +kernel
theorem lastSeg_5 : ∀ s : BitVec 3, lastSeg 5#5 s = (s == 3#3) := by decide +kernel
theorem bStep_4 : ∀ k : BitVec 2, bStep 4#5 k = (k == 3#2) := by decide +kernel
theorem bStep_5 : ∀ k : BitVec 2, bStep 5#5 k = true := by decide +kernel

/-! ## 2. The closed state, its inputs and its step -/

/-- The closed state: model, `lyR` counter, digest, its sponge, its edge register, and the feeder. -/
structure CF (σ : Type) where
  m : DSt σ
  c : BitVec 2
  d : DigestModel.DSt
  sd : σ
  p : Bool
  seg : BitVec 3
  cc : BitVec 8
  kph : BitVec 2
  sw : BitVec 13
  fP : BitVec 5
  pP : BitVec 5
  tP : BitVec 5
  mP : BitVec 6
  bM : BitVec 7 → BitVec 8
  mM : BitVec 7 → BitVec 8
  pb : BitVec 7 → BitVec 8
  pm : BitVec 7 → BitVec 8
  bd : BitVec 5
  cap : BitVec 33

/-- The generated `stEnd` from the feeder's counters. -/
def seF (q : CF σ) : Bool := (bStep q.m.st q.kph && q.cc == segLV q.m.st q.seg) && lastSeg q.m.st q.seg

/-- The model's inputs with the flag, the digest outcome, the sweep end, the step end and keygen's `RD` read address
    driven from the closed state. -/
def mixF (e : DIn) (q : CF σ) : DIn :=
  { e with ly2 := (q.c == 2#2), df := dFo q.d, dfl := dFa q.d, sw := (q.sw == 8191#13), se := seF q,
           rdL := lvlR q.seg, rdI := 0#10, rdB := q.cc.extractLsb' 0 5 }

/-- The digest's inputs: `start` = `D_S`, `loadEn` = `LD_D`, the feeder's byte and settings, its sponge's outputs. -/
def dgInF (sp : Sponge σ) (q : CF σ) : DigestModel.DInV :=
  ⟨q.m.st == 7#5, q.m.st == 5#5, byteOf q.seg q.fP q.pP q.tP q.mP q.pb q.pm, q.bd, q.cap, (sp.out q.sd).rdy,
   (sp.out q.sd).ov, (sp.out q.sd).ob, (sp.out q.sd).dn⟩

/-- The feeder's register lines (`n` = the model's next state). -/
def chg (q : CF σ) (n : BitVec 5) : Bool := !(n == q.m.st)
def segN (q : CF σ) (n : BitVec 5) : BitVec 3 :=
  if chg q n then 0#3 else if (bStep q.m.st q.kph && q.cc == segLV q.m.st q.seg) then q.seg + 1#3 else q.seg
def ccN (q : CF σ) (n : BitVec 5) : BitVec 8 :=
  if chg q n then 0#8 else if bStep q.m.st q.kph then (if q.cc == segLV q.m.st q.seg then 0#8 else q.cc + 1#8)
  else q.cc
def kphN (q : CF σ) (n : BitVec 5) : BitVec 2 :=
  if chg q n then 0#2 else if ((q.m.st == 4#5 || q.m.st == 13#5) || q.m.st == 17#5) then q.kph + 1#2 else q.kph
def swN (q : CF σ) (n : BitVec 5) : BitVec 13 :=
  if chg q n then 0#13 else if q.m.st == 0#5 then q.sw + 1#13 else q.sw
def fInc (q : CF σ) : Bool := ((q.m.st == 4#5 && q.kph == 3#2) && q.seg == 2#3) || (q.m.st == 5#5 && q.seg == 0#3)
def pInc (q : CF σ) : Bool :=
  ((((q.m.st == 4#5 && q.kph == 3#2) && q.seg == 0#3) || (q.m.st == 5#5 && q.seg == 1#3)) ||
    (q.m.st == 6#5 && q.seg == 0#3)) || (q.m.st == 14#5 && q.seg == 0#3)
def tInc (q : CF σ) : Bool := ((q.m.st == 4#5 && q.kph == 3#2) && q.seg == 1#3) || (q.m.st == 5#5 && q.seg == 2#3)
def mInc (q : CF σ) (g : MIn) : Bool := (q.m.st == 1#5 && g.mLd) || (q.m.st == 5#5 && q.seg == 3#3)
def bWE (q : CF σ) : Bool := ((q.m.st == 0#5) || (q.m.st == 4#5 && q.kph == 3#2)) || (q.m.st == 5#5 && q.seg == 0#3)
def bWA (q : CF σ) : BitVec 7 :=
  if q.m.st == 0#5 then q.sw.extractLsb' 0 7 else
  if q.m.st == 4#5 then addrRD q.seg q.fP q.pP q.tP else 0#2 ++ q.fP
def bWD (q : CF σ) : BitVec 8 := if (q.m.st == 0#5 || q.m.st == 5#5) then 0#8 else q.m.kd
def mWE (q : CF σ) (g : MIn) : Bool := (q.m.st == 1#5 && g.mLd) || q.m.st == 0#5
def mWA (q : CF σ) : BitVec 7 := if q.m.st == 0#5 then q.sw.extractLsb' 0 7 else 0#1 ++ q.mP
def mWD (q : CF σ) (g : MIn) : BitVec 8 := if q.m.st == 0#5 then 0#8 else g.mB

/-- ONE CYCLE OF THE CLOSED MODEL WITH ITS FEEDER. -/
def cfStep (sp : Sponge σ) (q : CF σ) (e : DIn) (g : MIn) : CF σ :=
  let i := mixF e q
  let m' := dStep sp q.m i
  ⟨m', lyStepD q.m i q.c, DigestModel.dPhi q.d (dgInF sp q), sp.step q.sd (spDin q.d q.p), DigestModel.dReq q.d,
   segN q m'.st, ccN q m'.st, kphN q m'.st, swN q m'.st,
   (if fInc q then q.fP + 1#5 else q.fP), (if pInc q then inc20 q.pP else q.pP),
   (if tInc q then inc20 q.tP else q.tP), (if mInc q g then inc40 q.mP else q.mP),
   (if bWE q then wr q.bM (bWA q) (bWD q) else q.bM), (if mWE q g then wr q.mM (mWA q) (mWD q g) else q.mM),
   q.bM, q.mM,
   (if (cSOkD q.m i || cSNoD q.m i) then g.bD else q.bd), (if (cSOkD q.m i || cSNoD q.m i) then g.cap else q.cap)⟩

/-- Reset: the model's, the digest's and the sponge's reset states; the feeder registers and memories 0. -/
def cf0 (sp : Sponge σ) : CF σ :=
  ⟨dS0 sp, 0#2, DigestModel.dS0, sp.s0, false, 0#3, 0#8, 0#2, 0#13, 0#5, 0#5, 0#5, 0#6, fun _ => 0#8, fun _ => 0#8,
   fun _ => 0#8, fun _ => 0#8, 0#5, 0#33⟩

/-- THE CLOSED RUN. -/
def cfR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → CF σ
  | 0 => cf0 sp
  | t + 1 => cfStep sp (cfR sp ext g t) (ext t) (g t)

/-- The model's inputs in the closed run. -/
def extF (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : DIn := mixF (ext t) (cfR sp ext g t)
/-- The dedicated digest's input stream. -/
def xDf (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : DigestModel.DInV := dgInF sp (cfR sp ext g t)
/-- The dedicated digest's sponge request stream and its sponge. -/
def inpF (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : SpIn :=
  spDin (cfR sp ext g t).d (cfR sp ext g t).p
def svcF (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) : SpArbiter.Svc dom := svcOf dom sp F (inpF sp ext g)
/-- The feeder signals. -/
def FDc (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : FdS :=
  ⟨fun t => (cfR sp ext g t).seg, fun t => (cfR sp ext g t).cc, fun t => (cfR sp ext g t).fP,
   fun t => (cfR sp ext g t).pP, fun t => (cfR sp ext g t).tP, fun t => (cfR sp ext g t).mP,
   fun t => (cfR sp ext g t).bM, fun t => (cfR sp ext g t).mM, fun t => (cfR sp ext g t).bd,
   fun t => (cfR sp ext g t).cap⟩
/-- The memory-side signals. -/
def MDc (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : MS :=
  ⟨fun t => (cfR sp ext g t).kph, fun t => (cfR sp ext g t).m.kd, fun t => (cfR sp ext g t).sw⟩

/-! ## 3. The closed run's components -/

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

theorem dR_extF : ∀ t, dR sp (extF sp ext g) t = (cfR sp ext g t).m
  | 0 => rfl
  | t + 1 => by rw [dR_succ, dR_extF t]; rfl

theorem stF (t : Nat) : (WD sp (extF sp ext g)).st t = (cfR sp ext g t).m.st := by
  show (dR sp (extF sp ext g) t).st = _; rw [dR_extF]

/-- `dE` reads only the unchanged fields: the closed model has the same external offers as `ext`. -/
theorem dE_extF : dE (extF sp ext g) g = dE ext g := rfl

theorem dg_runF : ∀ t, DigestModel.R (xDf sp ext g) t = (cfR sp ext g t).d
  | 0 => rfl
  | t + 1 => by
    show DigestModel.dPhi (DigestModel.R (xDf sp ext g) t) (xDf sp ext g t) = _
    rw [dg_runF t]; rfl

theorem sd_runF : ∀ t, (cfR sp ext g t).sd = run sp.step sp.s0 (inpF sp ext g) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (cfR sp ext g t).sd (inpF sp ext g t) = sp.step (run sp.step sp.s0 (inpF sp ext g) t) _
    rw [sd_runF t]

theorem lyc_extF : ∀ t, BitVec.ofNat 2 (lyc (WD sp (extF sp ext g)) t) = (cfR sp ext g t).c
  | 0 => rfl
  | t + 1 => by
    have hs : sgn (WD sp (extF sp ext g)) t = cSignD (cfR sp ext g t).m (extF sp ext g t) := by
      show (cSOkD (dR sp (extF sp ext g) t) (extF sp ext g t) || cSNoD (dR sp (extF sp ext g) t) (extF sp ext g t))
        = _
      rw [dR_extF]
      simp only [cSOkD, cSNoD]
      cases cSignD (cfR sp ext g t).m (extF sp ext g t) <;> cases (cfR sp ext g t).m.kv <;>
        cases (extF sp ext g t).loadEn <;> rfl
    have hc : cpl (WD sp (extF sp ext g)) t = ((cfR sp ext g t).m.st == 17#5 && (extF sp ext g t).cp) := by
      show ((dR sp (extF sp ext g) t).st == 17#5 && (extF sp ext g t).cp) = _
      rw [dR_extF]
    show BitVec.ofNat 2 (if sgn (WD sp (extF sp ext g)) t then 0 else if cpl (WD sp (extF sp ext g)) t then
      lyc (WD sp (extF sp ext g)) t + 1 else lyc (WD sp (extF sp ext g)) t) =
      lyStepD (cfR sp ext g t).m (extF sp ext g t) (cfR sp ext g t).c
    rw [hs, hc, ← lyc_extF t]
    unfold lyStepD
    cases cSignD (cfR sp ext g t).m (extF sp ext g t)
    · cases ((cfR sp ext g t).m.st == 17#5 && (extF sp ext g t).cp)
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat2_succ _
    · rfl

/-- THE CLOSED MODEL'S FLAG SATISFIES `LyOK`. -/
theorem ded_lyOK_F : LyOK (WD sp (extF sp ext g)) := fun t _ _ => by
  show ((cfR sp ext g t).c == 2#2) = _
  rw [← lyc_extF, ofNat2_beq]

/-- THE CLOSED MODEL READS ITS OWN DIGEST (`DigOK`). -/
theorem ded_digOK_F : DigOK (WD sp (extF sp ext g)) (xDf sp ext g) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · show ((cfR sp ext g t).m.st == 7#5) = ((dR sp (extF sp ext g) t).st == 7#5)
    rw [dR_extF]
  · show dFo (cfR sp ext g t).d = _
    rw [Bpre8.DR, dg_runF]
  · show dFa (cfR sp ext g t).d = _
    rw [Bpre8.DR, dg_runF]

/-- THE CLOSED MODEL'S DIGEST IS ON ITS OWN SPONGE (`DedWired`). -/
theorem ded_dwired_F (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    DigestModel.DedWired (xDf sp ext g) (svcF dom sp F ext g) := by
  have hg := dg_runF sp ext g
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · show (DigestModel.dReq (cfR sp ext g t).d && !(cfR sp ext g t).p) = DigestModel.reqEdge (xDf sp ext g) t
    cases t with
    | zero => show (DigestModel.dReq DigestModel.dS0 && !false) = DigestModel.dReq (DigestModel.R (xDf sp ext g) 0)
              rw [hg]; simp; rfl
    | succ t =>
      show _ = (DigestModel.dReq (DigestModel.R (xDf sp ext g) (t + 1)) &&
        !DigestModel.dReq (DigestModel.R (xDf sp ext g) t))
      rw [hg, hg]; rfl
  · show DigestModel.dsOf (cfR sp ext g t).d = _; rw [hg]
  · show DigestModel.lenOf (cfR sp ext g t).d = _; rw [hg]
  · show DigestModel.dInV (cfR sp ext g t).d = DigestModel.dInV (DigestModel.R (xDf sp ext g) t); rw [hg]
  · show (DigestModel.dOffer (cfR sp ext g t).d).1 = (DigestModel.dOffer (DigestModel.R (xDf sp ext g) t)).1
    rw [hg]
  · show (DigestModel.dOffer (cfR sp ext g t).d).2 = (DigestModel.dOffer (DigestModel.R (xDf sp ext g) t)).2
    rw [hg]
  · show (sp.out (cfR sp ext g t).sd).rdy = _; rw [sd_runF]; rfl
  · show (sp.out (cfR sp ext g t).sd).ov = _; rw [sd_runF]; rfl
  · show (sp.out (cfR sp ext g t).sd).ob = _; rw [sd_runF]; rfl
  · show (sp.out (cfR sp ext g t).sd).dn = _; rw [sd_runF]; rfl

/-- The closed model's dedicated digest configuration (`DigCfg`), given the sponge definition's `SpongeOK`. -/
theorem ded_digCfg_F (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hsp : SpongeOK dom sp F) :
    BpreD.DigCfg F (WD sp (extF sp ext g)) (xDf sp ext g) (svcF dom sp F ext g) :=
  ⟨(hsp _).1, (hsp _).2, ded_dwired_F sp ext g dom F, rfl, ded_digOK_F sp ext g⟩

end Facts

/-! ## 4. The feeder conditions hold by construction -/

section Feed
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

theorem cf_succ (t : Nat) : cfR sp ext g (t + 1) = cfStep sp (cfR sp ext g t) (ext t) (g t) := rfl

theorem m_succ (t : Nat) :
    (cfR sp ext g (t + 1)).m = dStep sp (cfR sp ext g t).m (extF sp ext g t) := rfl

theorem chg_eq (t : Nat) :
    chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = !((cfR sp ext g (t + 1)).m.st == (cfR sp ext g t).m.st) := rfl

/-- THE CLOSED MODEL'S FEEDER SATISFIES `DFeed`. -/
theorem dfeed_F : DFeed (WD sp (extF sp ext g)) (dE (extF sp ext g) g) (xDf sp ext g) (FDc sp ext g) := by
  have hst := stF sp ext g
  have hW := ded_seqOK sp (extF sp ext g)
  refine ⟨fun t => ?_, fun t => rfl, fun t => rfl, fun t => ?_, fun t => ?_, fun t h5 => ?_, fun t h4 h5 => ?_,
    fun t h5 h5' => ?_, fun t _ _ => rfl⟩
  · show ((cfR sp ext g t).m.st == 5#5) = _; rw [hst]
  · show (if (cSOkD (cfR sp ext g t).m (extF sp ext g t) || cSNoD (cfR sp ext g t).m (extF sp ext g t)) then
      (g t).bD else (cfR sp ext g t).bd) = (if (cSOkD (dR sp (extF sp ext g) t) (extF sp ext g t) ||
      cSNoD (dR sp (extF sp ext g) t) (extF sp ext g t)) then (g t).bD else (cfR sp ext g t).bd)
    rw [dR_extF]
  · show (if (cSOkD (cfR sp ext g t).m (extF sp ext g t) || cSNoD (cfR sp ext g t).m (extF sp ext g t)) then
      (g t).cap else (cfR sp ext g t).cap) = (if (cSOkD (dR sp (extF sp ext g) t) (extF sp ext g t) ||
      cSNoD (dR sp (extF sp ext g) t) (extF sp ext g t)) then (g t).cap else (cfR sp ext g t).cap)
    rw [dR_extF]
  · rw [hst] at h5
    show seF (cfR sp ext g t) = _
    unfold seF; rw [h5, bStep_5, segLV_5, lastSeg_5, Bool.true_and]; rfl
  · -- the entry `RD -> LD_D`
    have hse : (WD sp (extF sp ext g)).se t = true := by
      have := w_st4 hW t h4
      rw [h5] at this
      cases c : (WD sp (extF sp ext g)).se t
      · rw [c] at this; exact absurd this (by decide)
      · rfl
    rw [hst] at h4 h5
    change seF (cfR sp ext g t) = true at hse
    unfold seF at hse
    rw [h4, bStep_4, segLV_4, lastSeg_4] at hse
    simp only [Bool.and_eq_true, beq_iff_eq] at hse
    obtain ⟨⟨hk, -⟩, hs2⟩ := hse
    have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = true := by rw [chg_eq, h4, h5]; decide
    refine ⟨?_, ?_, ?_, fun a ha => ?_⟩
    · show segN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _; unfold segN; rw [hch]; rfl
    · show ccN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _; unfold ccN; rw [hch]; rfl
    · show (if fInc (cfR sp ext g t) then _ else _) = _
      unfold fInc; rw [h4, hk, hs2]; rfl
    · show (if bWE (cfR sp ext g t) then wr _ (bWA (cfR sp ext g t)) _ else _) a = _
      have hwa : bWA (cfR sp ext g t) = 0#2 ++ (cfR sp ext g t).fP := by
        unfold bWA addrRD; rw [h4, hs2]; rfl
      rw [hwa]
      have ha' : a ≠ 0#2 ++ (cfR sp ext g t).fP := ha
      split
      · simp only [wr]; rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) ha')]; rfl
      · rfl
  · -- one step inside `LD_D`
    rw [hst] at h5 h5'
    have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = false := by rw [chg_eq, h5, h5']; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ccN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
      unfold ccN; rw [hch, h5, bStep_5, segLV_5]; rfl
    · show segN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
      unfold segN; rw [hch, h5, bStep_5, segLV_5]; rfl
    · show (if fInc (cfR sp ext g t) then _ else _) = _
      unfold fInc; rw [h5]; simp [FDc]
    · show (if pInc (cfR sp ext g t) then _ else _) = _
      unfold pInc; rw [h5]; simp [FDc]
    · show (if tInc (cfR sp ext g t) then _ else _) = _
      unfold tInc; rw [h5]; simp [FDc]
    · show (if mInc (cfR sp ext g t) (g t) then _ else _) = _
      unfold mInc; rw [h5]; simp [FDc]
    · show (if bWE (cfR sp ext g t) then wr _ (bWA (cfR sp ext g t)) (bWD (cfR sp ext g t)) else _) = _
      unfold bWE bWA bWD; rw [h5]; simp [FDc]
    · show (if mWE (cfR sp ext g t) (g t) then _ else _) = _
      unfold mWE; rw [h5]; simp [FDc]

/-- THE CLOSED MODEL'S MEMORIES SATISFY `MFeed`. -/
theorem mfeed_F : MFeed (WD sp (extF sp ext g)) (dE (extF sp ext g) g) (kxD sp (extF sp ext g)) (FDc sp ext g)
    (MDc sp ext g) := by
  have hst := stF sp ext g
  refine ⟨rfl, rfl, rfl, fun t => ?_, fun t => ?_, fun t h1 h2 => ?_, fun t h4 => ?_, fun t h4 h4' => ?_,
    fun t h4 => ?_, fun t h4 => ?_, fun t => ?_, fun t h1 => ?_, fun t h0 => ?_, fun t h0 h1 => ?_, rfl,
    fun t => rfl, fun t h0 => ?_⟩
  · by_cases h : pInc (cfR sp ext g t)
    · right; show (if pInc (cfR sp ext g t) then _ else _) = _; simp only [h, ↓reduceIte]; rfl
    · left; show (if pInc (cfR sp ext g t) then _ else _) = _; simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases h : tInc (cfR sp ext g t)
    · right; show (if tInc (cfR sp ext g t) then _ else _) = _; simp only [h, ↓reduceIte]; rfl
    · left; show (if tInc (cfR sp ext g t) then _ else _) = _; simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl
  · rw [hst] at h1 h2
    have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = true := by
      rw [chg_eq, h2, beq_eq_false_iff_ne.mpr (Ne.symm h1)]; rfl
    refine ⟨?_, ?_, ?_⟩
    · show segN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _; unfold segN; rw [hch]; rfl
    · show ccN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _; unfold ccN; rw [hch]; rfl
    · show kphN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _; unfold kphN; rw [hch]; rfl
  · rw [hst] at h4
    show seF (cfR sp ext g t) = _
    unfold seF; rw [h4, bStep_4, segLV_4, lastSeg_4]; rfl
  · rw [hst] at h4 h4'
    have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = false := by rw [chg_eq, h4, h4']; decide
    refine ⟨?_, ?_, ?_⟩
    · show kphN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
      unfold kphN; rw [hch, h4]; rfl
    · show ccN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
      unfold ccN; rw [hch, h4, bStep_4, segLV_4]; rfl
    · show segN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
      unfold segN; rw [hch, h4, bStep_4, segLV_4]
      show _ = (if (cfR sp ext g t).kph == 3#2 then (if (cfR sp ext g t).cc == lvR (cfR sp ext g t).seg then
        (cfR sp ext g t).seg + 1#3 else (cfR sp ext g t).seg) else (cfR sp ext g t).seg)
      cases ((cfR sp ext g t).kph == 3#2) <;> cases ((cfR sp ext g t).cc == lvR (cfR sp ext g t).seg) <;> rfl
  · rw [hst] at h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (if pInc (cfR sp ext g t) then _ else _) = _
      unfold pInc; rw [h4]; simp [FDc, MDc]
    · show (if tInc (cfR sp ext g t) then _ else _) = _
      unfold tInc; rw [h4]; simp [FDc, MDc]
    · show (if fInc (cfR sp ext g t) then _ else _) = _
      unfold fInc; rw [h4]; simp [FDc, MDc]
    · show (if bWE (cfR sp ext g t) then wr _ (bWA (cfR sp ext g t)) (bWD (cfR sp ext g t)) else _) = _
      unfold bWE bWA bWD; rw [h4]; simp [FDc, MDc]
  · rw [hst] at h4
    show (kinD sp (dR sp (extF sp ext g) t) (extF sp ext g t)).rdLevel = _ ∧
      (kinD sp (dR sp (extF sp ext g) t) (extF sp ext g t)).rdIdx = _ ∧
      (kinD sp (dR sp (extF sp ext g) t) (extF sp ext g t)).rdByte = _
    rw [dR_extF]
    simp only [kinD, h4, beq_self_eq_true, ite_true]
    exact ⟨rfl, rfl, rfl⟩
  · show (cfR sp ext g (t + 1)).m.kd = kl_memByte2 (KR (kxD sp (extF sp ext g)) t)
    rw [kR_ded, dR_extF]; rfl
  · rw [hst] at h1
    refine ⟨?_, ?_⟩
    · show (if mInc (cfR sp ext g t) (g t) then _ else _) = _
      unfold mInc; rw [h1]; simp; rfl
    · show (if mWE (cfR sp ext g t) (g t) then wr _ (mWA (cfR sp ext g t)) (mWD (cfR sp ext g t) (g t)) else _) = _
      unfold mWE mWA mWD; rw [h1]; simp; rfl
  · rw [hst] at h0
    refine ⟨?_, ?_⟩
    · show (if mInc (cfR sp ext g t) (g t) then _ else _) = _
      unfold mInc; rw [h0]; simp [FDc]
    · show (if mWE (cfR sp ext g t) (g t) then wr _ (mWA (cfR sp ext g t)) (mWD (cfR sp ext g t) (g t)) else _) = _
      unfold mWE mWA mWD; rw [h0]; simp; rfl
  · rw [hst] at h0 h1
    have e0 : ((cfR sp ext g t).m.st == 0#5) = false := by simpa using h0
    have e1 : ((cfR sp ext g t).m.st == 1#5) = false := by simpa using h1
    refine ⟨?_, ?_⟩
    · show (if mWE (cfR sp ext g t) (g t) then _ else _) = _
      unfold mWE; rw [e0, e1]; simp [FDc]
    · show (if mInc (cfR sp ext g t) (g t) then _ else _) = _
      unfold mInc; rw [e1]; simp [FDc, hst]
  · simp only [hst] at h0 ⊢
    show swN (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = _
    unfold swN
    by_cases e : (cfR sp ext g t).m.st = 0#5
    · have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = false := by rw [chg_eq, h0, e]; decide
      rw [hch, e]; simp [MDc]
    · have hch : chg (cfR sp ext g t) (cfR sp ext g (t + 1)).m.st = true := by
        rw [chg_eq, h0, beq_eq_false_iff_ne.mpr (Ne.symm e)]; rfl
      rw [hch]; simp [e]

end Feed

end Sparkle.IP.PQC.Proof.FeedClosed

#print axioms Sparkle.IP.PQC.Proof.FeedClosed.segLV_4
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.segLV_5
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.dR_extF
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.dE_extF
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.dg_runF
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.sd_runF
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.lyc_extF
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.ded_lyOK_F
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.ded_digOK_F
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.ded_dwired_F
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.ded_digCfg_F
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.dfeed_F
#print axioms Sparkle.IP.PQC.Proof.FeedClosed.mfeed_F
