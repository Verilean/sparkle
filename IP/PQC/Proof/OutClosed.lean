/-
  IP.PQC.Proof.OutClosed — THE CLOSED MODEL'S OUTPUT FEEDER by construction: the `R` register, the write pointer, the
  signature buffer, the output registers and the `OUT` branch of `kph`, with `outReady` an external input
  (notes/pqc/shared-sponge.md, section 15.31, item 2).

  THE MODEL (`coR sp ext g r`, state `CO`): CopyLay's `cxR` plus the generated top's output lines, stepped from the
  model's own state (`r` is the external `outReady` stream):
  * `rR` (160 bits): 0 in `SWP`, the model's own digest `R` outputs (`dRS` of its digest state) at `D_W` with `found`,
    rotated left by one byte in `CP_R`, else held (the top's `rR` line);
  * `dR` (write pointer, 13 bits): 0 at a sign command (`cSignD`), + 1 at a buffer write outside `SWP`;
  * the signature buffer `Mb` (8192 bytes), written as the top's: enable `SWP | CP_R | (CP_F | CP_L) & kph3`, address
    `SWP ? sw : dR` (`sw` the model's sweep counter), data `SWP ? 0 : CP_R ? rR[159:152] : CP_F ? FORS rdData :
    layer rdData` (FORS's and the layer's `rdData` from the model's own units, the reads CopyClosed / CopyLay connect);
    its registered read `rd` at `oa` (read before write, `Signal.memory`);
  * `oa` (0 on a state change, + 1 on `outAcc`), `tot` (`dR + 1` at the last-layer copy end `CP_L & cpEnd & lyR == 2`),
    `ov` (`outValidR`: in `OUT`, low on `outAcc`, else set by `ov | kph3`), and `kph` with the top's full line
    (0 on a state change, + 1 in `RD` / `CP_F` / `CP_L`, the `OUT` handshake in `OUT`, else held);
  * the sequencer's `dl` is the model's own `doneLast = outAcc & outLastV` (`setO` overrides the external `dlIn`;
    `dlIn` is no longer an input).
  `co_x`: the model's closed component IS `cxR` on the input stream `extO` (the external input with `dlIn :=` the
  model's `doneLast`); so every CopyLay / CopyLAgree / CopyLExit / CopyLNext / OutPhase theorem applies with
  `ext := extO` (the offers are unchanged, `dE_extO`). `kph_eq`: outside `OUT` the model's `kph` is the closed
  component's (`c.q.kph`), so the copy writes are CopyLay's (`wO_cpf`, `wO_cpl`).
  Feeder conditions by construction: `co_outF` (OutGen's `OutF`, the output registers), `co_rrfeed` (`RRFeed`),
  `co_drfeed` (`DRFeed`), `co_tot` (the `tot` line), `co_mem` (the buffer's write port), `co_cpr` (the `CP_R` writes).
-/
import IP.PQC.Proof.OutGen

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.DigRun (dFo)
open Sparkle.IP.PQC.Proof.TopRView (dRS)
open Sparkle.IP.PQC.Proof.LayerResult (lRdData)
open Sparkle.IP.PQC.Proof.OutGen

variable {σ : Type}

/-! ## 1. The model -/

/-- The model with the output feeder. -/
structure CO (σ : Type) where
  x : CC σ
  rR : BitVec 160
  dR : BitVec 13
  Mb : BitVec 13 → BitVec 8
  rd : BitVec 8
  oa : BitVec 13
  tot : BitVec 13
  ov : Bool
  kph : BitVec 2

/-- The sequencer state of the model. -/
def stO (s : CO σ) : BitVec 5 := s.x.c.q.m.st
/-- `outAcc`, `outLastV`, `doneLast` (the generated lets). -/
def accO (s : CO σ) (r : Bool) : Bool := ((stO s == 18#5) && s.ov) && r
def lastO (s : CO σ) : Bool := s.ov && (s.oa + 1#13 == s.tot)
def dlO (s : CO σ) (r : Bool) : Bool := accO s r && lastO s
/-- The buffer's write port (the top's `wEn`, `wAddr`, `wData`). -/
def wEnO (s : CO σ) : Bool := ((stO s == 0#5) || (stO s == 12#5)) || ((stO s == 13#5 || stO s == 17#5) && s.kph == 3#2)
def wAddrO (s : CO σ) : BitVec 13 := if stO s == 0#5 then s.x.c.q.sw else s.dR
def wDataO (s : CO σ) : BitVec 8 :=
  if stO s == 0#5 then 0#8 else if stO s == 12#5 then s.rR.extractLsb' 152 8 else
  if stO s == 13#5 then fRd { s.x.c.f with Dsig := s.x.dsig } else lRdData s.x.c.q.m.l

/-- The external input with the model's `doneLast` as `dlIn`. -/
def setO (e : DIn) (s : CO σ) (r : Bool) : DIn := { e with dlIn := dlO s r }

/-- ONE CYCLE: CopyLay's step on `setO`, and the output feeder's registers. -/
def coStep (sp : Sponge σ) (s : CO σ) (e : DIn) (g : MIn) (r : Bool) : CO σ :=
  let n := cxStep sp s.x (setO e s r) g
  let st := stO s
  let chg := !(n.c.q.m.st == st)
  ⟨n,
   (if st == 0#5 then 0#160 else if (st == 8#5 && dFo s.x.c.q.d) then dRS s.x.c.q.d else
    if st == 12#5 then rotB s.rR else s.rR),
   (if cSignD s.x.c.q.m e then 0#13 else if (wEnO s && !(st == 0#5)) then s.dR + 1#13 else s.dR),
   (fun a => if (wEnO s && a == wAddrO s) then wDataO s else s.Mb a),
   s.Mb s.oa,
   (if chg then 0#13 else if accO s r then s.oa + 1#13 else s.oa),
   (if ((st == 17#5 && cpEndC s.x) && s.x.c.q.c == 2#2) then s.dR + 1#13 else s.tot),
   (if st == 18#5 then (if accO s r then false else (s.ov || s.kph == 3#2)) else false),
   (if chg then 0#2 else if ((st == 4#5 || st == 13#5) || st == 17#5) then s.kph + 1#2 else
    if st == 18#5 then (if accO s r then 0#2 else if s.kph == 3#2 then s.kph else s.kph + 1#2) else s.kph)⟩

def co0 (sp : Sponge σ) : CO σ := ⟨cc0 sp, 0#160, 0#13, fun _ => 0#8, 0#8, 0#13, 0#13, false, 0#2⟩

/-- THE CLOSED RUN WITH THE OUTPUT FEEDER (`r` = the external `outReady`). -/
def coR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → CO σ
  | 0 => co0 sp
  | t + 1 => coStep sp (coR sp ext g r t) (ext t) (g t) (r t)

/-- The model's input stream for CopyLay's `cxR`. -/
def extO (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (t : Nat) : DIn :=
  setO (ext t) (coR sp ext g r t) (r t)

/-- The model's sequencer and digest input stream. -/
abbrev WO (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : SeqW := WX sp (extO sp ext g r) g
abbrev xDO (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) : Nat → DigestModel.DInV :=
  xDf sp (extG sp (extC sp (extX sp (extO sp ext g r) g) g) g) g

/-! ## 2. The model is `cxR` on `extO` -/

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool)

/-- THE CLOSED COMPONENT IS COPYLAY's RUN on `extO`. -/
theorem co_x : ∀ t, (coR sp ext g r t).x = cxR sp (extO sp ext g r) g t
  | 0 => rfl
  | t + 1 => by
    show cxStep sp (coR sp ext g r t).x (extO sp ext g r t) (g t) = cxStep sp (cxR sp (extO sp ext g r) g t) _ _
    rw [co_x t]

/-- The external offers are unchanged. -/
theorem dE_extO : dE (extO sp ext g r) g = dE ext g := rfl

/-- The sequencer's state. -/
theorem stWO (t : Nat) : (WO sp ext g r).st t = stO (coR sp ext g r t) := by
  rw [stX]; unfold stO stx; rw [co_x]

/-- THE SEQUENCER's `dl` IS THE MODEL's `doneLast`. -/
theorem dlWO (t : Nat) : (WO sp ext g r).dl t = dlO (coR sp ext g r t) (r t) := by
  rw [Sparkle.IP.PQC.Proof.OutPhase.wx_dl, stWO]
  show ((stO (coR sp ext g r t) == 18#5) && dlO (coR sp ext g r t) (r t)) = _
  unfold dlO accO
  cases (stO (coR sp ext g r t) == 18#5) <;> simp

/-- The register lines along the run. -/
theorem co_succ (t : Nat) : coR sp ext g r (t + 1) = coStep sp (coR sp ext g r t) (ext t) (g t) (r t) := rfl

/-- The model's `kph` line. -/
theorem kph_line (t : Nat) : (coR sp ext g r (t + 1)).kph =
    (if !(stO (coR sp ext g r (t + 1)) == stO (coR sp ext g r t)) then 0#2 else
     if ((stO (coR sp ext g r t) == 4#5 || stO (coR sp ext g r t) == 13#5) || stO (coR sp ext g r t) == 17#5) then
       (coR sp ext g r t).kph + 1#2 else
     if stO (coR sp ext g r t) == 18#5 then (if accO (coR sp ext g r t) (r t) then 0#2 else
       if (coR sp ext g r t).kph == 3#2 then (coR sp ext g r t).kph else (coR sp ext g r t).kph + 1#2)
     else (coR sp ext g r t).kph) := rfl

/-- The closed component's `kph` line (FeedClosed's `kphN`). -/
theorem ckph_line (t : Nat) : (coR sp ext g r (t + 1)).x.c.q.kph =
    (if !(stO (coR sp ext g r (t + 1)) == stO (coR sp ext g r t)) then 0#2 else
     if ((stO (coR sp ext g r t) == 4#5 || stO (coR sp ext g r t) == 13#5) || stO (coR sp ext g r t) == 17#5) then
       (coR sp ext g r t).x.c.q.kph + 1#2 else (coR sp ext g r t).x.c.q.kph) := by
  unfold stO
  rw [co_x, co_x, ← (cx_cc sp (extO sp ext g r) g (t + 1)).1, ← (cx_cc sp (extO sp ext g r) g t).1]
  exact kphC sp (extX sp (extO sp ext g r) g) g t

/-- OUTSIDE `OUT` THE MODEL's `kph` IS THE CLOSED COMPONENT'S. -/
theorem kph_eq : ∀ t, stO (coR sp ext g r t) ≠ 18#5 → (coR sp ext g r t).kph = (coR sp ext g r t).x.c.q.kph
  | 0, _ => rfl
  | t + 1, h => by
    rw [kph_line, ckph_line]
    by_cases hc : stO (coR sp ext g r (t + 1)) = stO (coR sp ext g r t)
    · have h' : stO (coR sp ext g r t) ≠ 18#5 := by rw [← hc]; exact h
      have h18 : (stO (coR sp ext g r t) == 18#5) = false := by simpa using h'
      rw [hc, kph_eq t h', h18]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
    · have : (stO (coR sp ext g r (t + 1)) == stO (coR sp ext g r t)) = false := by simpa using hc
      simp [this]

end Facts

/-! ## 3. The feeder conditions by construction -/

theorem csign_or (m : DSt σ) (i : DIn) : (cSOkD m i || cSNoD m i) = cSignD m i := by
  unfold cSNoD cSOkD; cases cSignD m i <;> cases m.kv <;> cases i.loadEn <;> rfl

section Feed
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool)

/-- The model's digest state is the digest run of its input stream. -/
theorem dO (t : Nat) : Bpre8.DR (xDO sp ext g r) t = (coR sp ext g r t).x.c.q.d := by
  rw [Bpre8.DR, dg_runF, ← cg_q, ← cc_c, (cx_cc sp (extO sp ext g r) g t).1, co_x]

/-- The model's sequencer model state. -/
theorem mO (t : Nat) : dR sp (eX sp (extO sp ext g r) g) t = (coR sp ext g r t).x.c.q.m := by
  rw [dR_extF, ← cg_q, ← cc_c, (cx_cc sp (extO sp ext g r) g t).1, co_x]

theorem ly2O (t : Nat) : (WO sp ext g r).ly2 t = ((coR sp ext g r t).x.c.q.c == 2#2) := by
  show ((cfR sp (extG sp (extC sp (extX sp (extO sp ext g r) g) g) g) g t).c == 2#2) = _
  rw [← cg_q, ← cc_c, (cx_cc sp (extO sp ext g r) g t).1, co_x]

/-- THE OUTPUT REGISTERS (`OutF`). -/
theorem co_outF : OutF (WO sp ext g r) (fun t => (coR sp ext g r t).ov) (fun t => (coR sp ext g r t).oa)
    (fun t => (coR sp ext g r t).tot) (fun t => (coR sp ext g r t).kph) (fun t => (coR sp ext g r t).Mb)
    (fun t => (coR sp ext g r t).rd) r := by
  have hacc : ∀ t, oacc (WO sp ext g r) (fun t => (coR sp ext g r t).ov) r t = accO (coR sp ext g r t) (r t) := by
    intro t; unfold oacc accO; rw [stWO]
  refine ⟨fun t => rfl, fun t h => ?_, fun t => ?_, fun t => ?_, fun t h h' => ?_, fun t h => ?_, fun t h => ?_,
    fun t => ?_⟩
  · rw [stWO] at h
    funext a
    show (if (wEnO (coR sp ext g r t) && a == wAddrO (coR sp ext g r t)) then _ else _) = _
    have : wEnO (coR sp ext g r t) = false := by unfold wEnO; rw [h]; rfl
    rw [this]; rfl
  · rw [hacc, stWO]; rfl
  · rw [hacc, stWO, stWO]; rfl
  · rw [stWO] at h h'
    rw [kph_line, h, h', hacc]; rfl
  · rw [stWO, stWO] at h
    rw [kph_line]
    have : (stO (coR sp ext g r (t + 1)) == stO (coR sp ext g r t)) = false := by simpa using h
    rw [this]; rfl
  · rw [stWO] at h
    show (if ((stO (coR sp ext g r t) == 17#5 && cpEndC (coR sp ext g r t).x) && (coR sp ext g r t).x.c.q.c == 2#2)
      then _ else _) = _
    rw [h]; rfl
  · rw [dlWO, hacc]; rfl

/-- THE `R` REGISTER (`RRFeed`). -/
theorem co_rrfeed : RRFeed (WO sp ext g r) (xDO sp ext g r) (fun t => (coR sp ext g r t).rR) := by
  refine ⟨fun t => ?_⟩
  have hdf : (WO sp ext g r).df t = dFo (coR sp ext g r t).x.c.q.d := by
    rw [(ded_digOK_F sp (extG sp (extC sp (extX sp (extO sp ext g r) g) g) g) g).fo, dO]
  rw [stWO, hdf, dO]; rfl

theorem cs_WO (t : Nat) :
    ((WO sp ext g r).cSOk t || (WO sp ext g r).cSNo t) = cSignD (coR sp ext g r t).x.c.q.m (ext t) := by
  have e : ((WO sp ext g r).cSOk t || (WO sp ext g r).cSNo t) =
      cSignD (dR sp (eX sp (extO sp ext g r) g) t) (eX sp (extO sp ext g r) g t) := csign_or _ _
  rw [e, mO]
  have h1 : (eX sp (extO sp ext g r) g t).clr = (ext t).clr := by
    simp only [eX, extF, mixF, extG, setFd, extC, setCp, extX, setX, extO, setO]
  have h2 : (eX sp (extO sp ext g r) g t).kgStart = (ext t).kgStart := by
    simp only [eX, extF, mixF, extG, setFd, extC, setCp, extX, setX, extO, setO]
  have h3 : (eX sp (extO sp ext g r) g t).signStart = (ext t).signStart := by
    simp only [eX, extF, mixF, extG, setFd, extC, setCp, extX, setX, extO, setO]
  unfold cSignD cKgAnyD cClrD
  rw [h1, h2, h3]

/-- THE WRITE POINTER (`DRFeed`). -/
theorem co_drfeed : DRFeed (WO sp ext g r) (fun t => wEnO (coR sp ext g r t)) (fun t => (coR sp ext g r t).dR) := by
  refine ⟨fun t => ?_, fun t h => ?_⟩
  · rw [cs_WO, stWO]; rfl
  · rw [stWO]
    simp only [wEnO, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | ⟨h | h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- THE BUFFER's WRITE PORT. -/
theorem co_mem (t : Nat) (a : BitVec 13) : (coR sp ext g r (t + 1)).Mb a =
    (if (wEnO (coR sp ext g r t) && a == wAddrO (coR sp ext g r t)) then wDataO (coR sp ext g r t)
     else (coR sp ext g r t).Mb a) := rfl

/-- THE `CP_R` WRITES: enabled, data `rR[159:152]`, at `dR`. -/
theorem co_cpr (t : Nat) (h : (WO sp ext g r).st t = 12#5) :
    wEnO (coR sp ext g r t) = true ∧ wDataO (coR sp ext g r t) = (coR sp ext g r t).rR.extractLsb' 152 8 ∧
    wAddrO (coR sp ext g r t) = (coR sp ext g r t).dR := by
  rw [stWO] at h
  unfold wEnO wDataO wAddrO; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- The write address outside `SWP` is `dR`. -/
theorem co_addr (t : Nat) (h : (WO sp ext g r).st t ≠ 0#5) : wAddrO (coR sp ext g r t) = (coR sp ext g r t).dR := by
  rw [stWO] at h
  unfold wAddrO; have : (stO (coR sp ext g r t) == 0#5) = false := by simpa using h
  rw [this]; rfl

/-- THE `tot` LINE: `dR + 1` at a copy end in `CP_L` with the last-layer flag. -/
theorem co_tot (t : Nat) : (coR sp ext g r (t + 1)).tot =
    (if (((WO sp ext g r).st t == 17#5 && (WO sp ext g r).cp t) && (WO sp ext g r).ly2 t) then
      (coR sp ext g r t).dR + 1#13 else (coR sp ext g r t).tot) := by
  rw [ly2O, stWO]
  show (if ((stO (coR sp ext g r t) == 17#5 && cpEndC (coR sp ext g r t).x) && (coR sp ext g r t).x.c.q.c == 2#2)
    then _ else _) = _
  by_cases h : stO (coR sp ext g r t) = 17#5
  · have hc : (WO sp ext g r).cp t = cpEndC (coR sp ext g r t).x := by
      rw [cpX17, co_x]; unfold stx; rw [← co_x]; exact h
    rw [hc, h]
  · have : (stO (coR sp ext g r t) == 17#5) = false := by simpa using h
    rw [this]; rfl

/-- In `CP_F` the writes are CopyLay's (`wEnX` / `wDataX` on `extO`). -/
theorem wO_cpf (t : Nat) (h : (WO sp ext g r).st t = 13#5) :
    wEnO (coR sp ext g r t) = wEnX sp (extO sp ext g r) g t ∧ wDataO (coR sp ext g r t) = wDataX sp (extO sp ext g r) g t := by
  rw [stWO] at h
  have hk := kph_eq sp ext g r t (by rw [h]; decide)
  have hst : stx sp (extO sp ext g r) g t = 13#5 := by unfold stx; rw [← co_x]; exact h
  refine ⟨?_, ?_⟩
  · unfold wEnO wEnX wEnC
    rw [(cx_cc sp (extO sp ext g r) g t).1, ← co_x, hk]
    unfold stO at h ⊢; rw [h]; rfl
  · unfold wDataO wDataX
    rw [hst, h]
    show _ = fRd { (ccR sp (extX sp (extO sp ext g r) g) g t).c.f with Dsig := (ccR sp (extX sp (extO sp ext g r) g) g t).dsig }
    rw [(cx_cc sp (extO sp ext g r) g t).1, (cx_cc sp (extO sp ext g r) g t).2.2.1, ← co_x]; rfl

/-- In `CP_L` the writes are CopyLay's. -/
theorem wO_cpl (t : Nat) (h : (WO sp ext g r).st t = 17#5) :
    wEnO (coR sp ext g r t) = wEnX sp (extO sp ext g r) g t ∧ wDataO (coR sp ext g r t) = wDataX sp (extO sp ext g r) g t := by
  rw [stWO] at h
  have hk := kph_eq sp ext g r t (by rw [h]; decide)
  have hst : stx sp (extO sp ext g r) g t = 17#5 := by unfold stx; rw [← co_x]; exact h
  refine ⟨?_, ?_⟩
  · unfold wEnO wEnX wEnC
    rw [(cx_cc sp (extO sp ext g r) g t).1, ← co_x, hk]
    unfold stO at h ⊢; rw [h]; rfl
  · unfold wDataO wDataX
    rw [hst, h]
    show _ = lRdData (cxR sp (extO sp ext g r) g t).c.q.m.l
    rw [← co_x]; rfl

/-- No write in `LD_L`, `L_S`, `L_W`, `OUT` (states 14, 15, 16, 18). -/
theorem wO_off (t : Nat) (h : (WO sp ext g r).st t = 14#5 ∨ (WO sp ext g r).st t = 15#5 ∨
    (WO sp ext g r).st t = 16#5 ∨ (WO sp ext g r).st t = 18#5) : wEnO (coR sp ext g r t) = false := by
  rw [stWO] at h
  unfold wEnO; rcases h with h | h | h | h <;> rw [h] <;> rfl

end Feed

end Sparkle.IP.PQC.Proof.OutClosed

#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_x
#print axioms Sparkle.IP.PQC.Proof.OutClosed.stWO
#print axioms Sparkle.IP.PQC.Proof.OutClosed.dlWO
#print axioms Sparkle.IP.PQC.Proof.OutClosed.kph_eq
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_outF
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_rrfeed
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_drfeed
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_mem
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_cpr
#print axioms Sparkle.IP.PQC.Proof.OutClosed.co_tot
#print axioms Sparkle.IP.PQC.Proof.OutClosed.wO_cpf
#print axioms Sparkle.IP.PQC.Proof.OutClosed.wO_cpl
#print axioms Sparkle.IP.PQC.Proof.OutClosed.wO_off
