/-
  IP.PQC.Proof.DigClosed — THE CLOSED DEDICATED MODEL with its own digest unit: the model (DedModel) run side by side
  with the top's `lyR` line (as `LyCount.extC`) AND a dedicated digest unit `dPhi` on a sixth instance of the sponge
  definition, whose `found` / `fail` registers are fed back as the model's `df` / `dfl` (notes/pqc/shared-sponge.md,
  section 15.20, item 3).

  The digest unit is driven as in the top (TopDigView): `start` = (`st` == 7, `D_S`), `loadEn` = (`st` == 5, `LD_D`);
  its data (`loadData`, `bIn`, `attemptCap`) are the separate free stream `gD` (the dedicated message / digest data
  path is not modelled); its port is wired to its own sponge (request = rising edge of its `req` register, `ds` /
  `len`, the offered pair; responses from the sponge's outputs).
  PROVED, for ANY sponge definition `sp`, ANY model input `ext` and ANY digest data `gD`:
  * `dR_extD`, `dg_run`, `sd_run`: the model on `extD`, the digest on `xDc` and the sponge on `inpD` ARE the closed
    run's components;
  * `ded_lyOK_D`: `LyOK` of the model's sequencer (its flag is its own count, as `ded_lyOK`);
  * `ded_digOK_D`: `DigOK (WD sp (extD ..)) (xDc ..)` (the model's `df` / `dfl` are its dedicated digest's
    `found` / `fail`, the digest started exactly at `D_S`);
  * `ded_dwired_D`: `DedWired (xDc ..) (svcD ..)` (the digest on its own sponge); with `SpongeOK` the sponge has
    `Svc.OK` / `SvcOrdered` and the same `F`.
  `top_layer_chain_eclosed_d`: the closed model on the live sponge vs the top's HT layer: NO outcome hypothesis and
  no model condition left; what remains is `EPre`, `LCmdPre` (up to the completions) and `DCmdPre` (the dedicated
  digest's idle commands vs the top's, up to the bounds). The model definition itself is unchanged: the closed model
  is the same model on a particular input stream.
-/
import IP.PQC.Proof.BpreD

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel
open Sparkle.IP.PQC.Proof.LyCount (lyc LyOK lyStepD ofNat2_succ ofNat2_beq sgn cpl)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK)
open Sparkle.IP.PQC.Proof.DigRun (dFo dFa)
open Sparkle.IP.PQC.Proof.Stutter (run)

variable {σ : Type}

/-- The dedicated digest's data (free: the dedicated data path is not modelled). -/
structure DgD where
  ld : BitVec 8
  b : BitVec 5
  cap : BitVec 33

/-- The digest's inputs: `start` = `D_S`, `loadEn` = `LD_D`, data from `gD`, port from its sponge's outputs. -/
def dgIn (sp : Sponge σ) (s : DSt σ) (sd : σ) (d : DgD) : DigestModel.DInV :=
  ⟨s.st == 7#5, s.st == 5#5, d.ld, d.b, d.cap, (sp.out sd).rdy, (sp.out sd).ov, (sp.out sd).ob, (sp.out sd).dn⟩

/-- The digest's sponge request side: rising edge of its `req`, latched `ds` / `len`, the offered pair. -/
def spDin (s : DigestModel.DSt) (p : Bool) : SpIn :=
  ⟨DigestModel.dReq s && !p, DigestModel.dsOf s, DigestModel.lenOf s, DigestModel.dInV s, (DigestModel.dOffer s).1,
   (DigestModel.dOffer s).2⟩

/-- The model's inputs with the flag and the digest outcome fed back. -/
def mixD (e : DIn) (c : BitVec 2) (s : DigestModel.DSt) : DIn := { e with ly2 := (c == 2#2), df := dFo s, dfl := dFa s }

/-- The closed state: model, `lyR` counter, digest, its sponge, its edge register. -/
structure CD (σ : Type) where
  m : DSt σ
  c : BitVec 2
  d : DigestModel.DSt
  sd : σ
  p : Bool

/-- THE CLOSED RUN. -/
def cdR (sp : Sponge σ) (ext : Nat → DIn) (gD : Nat → DgD) : Nat → CD σ
  | 0 => ⟨dS0 sp, 0#2, DigestModel.dS0, sp.s0, false⟩
  | t + 1 =>
    let q := cdR sp ext gD t
    let i := mixD (ext t) q.c q.d
    ⟨dStep sp q.m i, lyStepD q.m i q.c, DigestModel.dPhi q.d (dgIn sp q.m q.sd (gD t)), sp.step q.sd (spDin q.d q.p),
     DigestModel.dReq q.d⟩

/-- The model's external inputs in the closed run. -/
def extD (sp : Sponge σ) (ext : Nat → DIn) (gD : Nat → DgD) (t : Nat) : DIn :=
  mixD (ext t) (cdR sp ext gD t).c (cdR sp ext gD t).d
/-- The dedicated digest's input stream. -/
def xDc (sp : Sponge σ) (ext : Nat → DIn) (gD : Nat → DgD) (t : Nat) : DigestModel.DInV :=
  dgIn sp (cdR sp ext gD t).m (cdR sp ext gD t).sd (gD t)
/-- The dedicated digest's sponge request stream. -/
def inpD (sp : Sponge σ) (ext : Nat → DIn) (gD : Nat → DgD) (t : Nat) : SpIn :=
  spDin (cdR sp ext gD t).d (cdR sp ext gD t).p
/-- The dedicated digest's sponge. -/
def svcD (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (gD : Nat → DgD) : SpArbiter.Svc dom := svcOf dom sp F (inpD sp ext gD)

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (gD : Nat → DgD)

theorem dR_extD : ∀ t, dR sp (extD sp ext gD) t = (cdR sp ext gD t).m
  | 0 => rfl
  | t + 1 => by rw [dR_succ, dR_extD t]; rfl

theorem dg_run : ∀ t, DigestModel.R (xDc sp ext gD) t = (cdR sp ext gD t).d
  | 0 => rfl
  | t + 1 => by
    show DigestModel.dPhi (DigestModel.R (xDc sp ext gD) t) (xDc sp ext gD t) = _
    rw [dg_run t]; rfl

theorem sd_run : ∀ t, (cdR sp ext gD t).sd = run sp.step sp.s0 (inpD sp ext gD) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (cdR sp ext gD t).sd (inpD sp ext gD t) = sp.step (run sp.step sp.s0 (inpD sp ext gD) t) _
    rw [sd_run t]

theorem lyc_extD : ∀ t, BitVec.ofNat 2 (lyc (WD sp (extD sp ext gD)) t) = (cdR sp ext gD t).c
  | 0 => rfl
  | t + 1 => by
    have hs : sgn (WD sp (extD sp ext gD)) t = cSignD (cdR sp ext gD t).m (extD sp ext gD t) := by
      show (cSOkD (dR sp (extD sp ext gD) t) (extD sp ext gD t) || cSNoD (dR sp (extD sp ext gD) t) (extD sp ext gD t))
        = _
      rw [dR_extD]
      simp only [cSOkD, cSNoD]
      cases cSignD (cdR sp ext gD t).m (extD sp ext gD t) <;> cases (cdR sp ext gD t).m.kv <;>
        cases (extD sp ext gD t).loadEn <;> rfl
    have hc : cpl (WD sp (extD sp ext gD)) t = ((cdR sp ext gD t).m.st == 17#5 && (extD sp ext gD t).cp) := by
      show ((dR sp (extD sp ext gD) t).st == 17#5 && (extD sp ext gD t).cp) = _
      rw [dR_extD]
    show BitVec.ofNat 2 (if sgn (WD sp (extD sp ext gD)) t then 0 else if cpl (WD sp (extD sp ext gD)) t then
      lyc (WD sp (extD sp ext gD)) t + 1 else lyc (WD sp (extD sp ext gD)) t) =
      lyStepD (cdR sp ext gD t).m (extD sp ext gD t) (cdR sp ext gD t).c
    rw [hs, hc, ← lyc_extD t]
    unfold lyStepD
    cases cSignD (cdR sp ext gD t).m (extD sp ext gD t)
    · cases ((cdR sp ext gD t).m.st == 17#5 && (extD sp ext gD t).cp)
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat2_succ _
    · rfl

/-- THE CLOSED MODEL'S FLAG SATISFIES `LyOK`. -/
theorem ded_lyOK_D : LyOK (WD sp (extD sp ext gD)) := fun t _ _ => by
  show ((cdR sp ext gD t).c == 2#2) = _
  rw [← lyc_extD, ofNat2_beq]

/-- THE CLOSED MODEL READS ITS OWN DIGEST (`DigOK`). -/
theorem ded_digOK_D : DigOK (WD sp (extD sp ext gD)) (xDc sp ext gD) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · show ((cdR sp ext gD t).m.st == 7#5) = ((dR sp (extD sp ext gD) t).st == 7#5)
    rw [dR_extD]
  · show dFo (cdR sp ext gD t).d = _
    rw [Bpre8.DR, dg_run]
  · show dFa (cdR sp ext gD t).d = _
    rw [Bpre8.DR, dg_run]

/-- THE CLOSED MODEL'S DIGEST IS ON ITS OWN SPONGE (`DedWired`). -/
theorem ded_dwired_D (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    DigestModel.DedWired (xDc sp ext gD) (svcD dom sp F ext gD) := by
  have hg := dg_run sp ext gD
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · show (DigestModel.dReq (cdR sp ext gD t).d && !(cdR sp ext gD t).p) = DigestModel.reqEdge (xDc sp ext gD) t
    cases t with
    | zero => show (DigestModel.dReq DigestModel.dS0 && !false) = DigestModel.dReq (DigestModel.R (xDc sp ext gD) 0)
              rw [hg]; simp; rfl
    | succ t =>
      show _ = (DigestModel.dReq (DigestModel.R (xDc sp ext gD) (t + 1)) &&
        !DigestModel.dReq (DigestModel.R (xDc sp ext gD) t))
      rw [hg, hg]; rfl
  · show DigestModel.dsOf (cdR sp ext gD t).d = _; rw [hg]
  · show DigestModel.lenOf (cdR sp ext gD t).d = _; rw [hg]
  · show DigestModel.dInV (cdR sp ext gD t).d = DigestModel.dInV (DigestModel.R (xDc sp ext gD) t); rw [hg]
  · show (DigestModel.dOffer (cdR sp ext gD t).d).1 = (DigestModel.dOffer (DigestModel.R (xDc sp ext gD) t)).1
    rw [hg]
  · show (DigestModel.dOffer (cdR sp ext gD t).d).2 = (DigestModel.dOffer (DigestModel.R (xDc sp ext gD) t)).2
    rw [hg]
  · show (sp.out (cdR sp ext gD t).sd).rdy = _; rw [sd_run]; rfl
  · show (sp.out (cdR sp ext gD t).sd).ov = _; rw [sd_run]; rfl
  · show (sp.out (cdR sp ext gD t).sd).ob = _; rw [sd_run]; rfl
  · show (sp.out (cdR sp ext gD t).sd).dn = _; rw [sd_run]; rfl

/-- The closed model's dedicated digest configuration (`DigCfg`), given the sponge definition's `SpongeOK`. -/
theorem ded_digCfg_D (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hsp : SpongeOK dom sp F) :
    BpreD.DigCfg F (WD sp (extD sp ext gD)) (xDc sp ext gD) (svcD dom sp F ext gD) :=
  ⟨(hsp _).1, (hsp _).2, ded_dwired_D sp ext gD dom F, rfl, ded_digOK_D sp ext gD⟩

end Facts

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim
open Sparkle.IP.PQC.Proof.LayerLink (lState lInAt LInV)
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.TopLayerChain Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.LCmdExt
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
variable {dom : DomainConfig}

/-- THE CLOSED MODEL (flag from its own count, digest outcome from its own dedicated digest unit) on the live sponge
    vs the top's HT layer: NO outcome hypothesis and no model condition; what remains is `EPre`, `LCmdPre` up to the
    completions and `DCmdPre` (the dedicated digest's idle commands vs the top's) up to the bounds. -/
theorem top_layer_chain_eclosed_d (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (gD : Nat → DgD) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) (extD (liveSponge F) ext gD)) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) (extD (liveSponge F) ext gD) d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) (extD (liveSponge F) ext gD)) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) (extD (liveSponge F) ext gD)) (dE (extD (liveSponge F) ext gD) g) (topW x)
      (topE x) d1 d2)
    (hdc : DCmdPre (xDc (liveSponge F) ext gD) (DigestStutter.inAt (iD x)) d1 d2) :
    LSim (R (lxD (liveSponge F) (extD (liveSponge F) ext gD)) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) (extD (liveSponge F) ext gD) d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) (extD (liveSponge F) ext gD)) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) (extD (liveSponge F) ext gD)) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  BpreD.top_layer_chain_elive_d x busy F hS hO (extD (liveSponge F) ext gD) g (ded_lyOK_D (liveSponge F) ext gD)
    (xDc (liveSponge F) ext gD) (svcD dom (liveSponge F) F ext gD)
    (ded_digCfg_D (liveSponge F) ext gD dom F (liveSponge_ok dom F)) d1 d2 hext hd1 hd2 hn hep hdc

end Top

end Sparkle.IP.PQC.Proof.DigClosed

#print axioms Sparkle.IP.PQC.Proof.DigClosed.dR_extD
#print axioms Sparkle.IP.PQC.Proof.DigClosed.dg_run
#print axioms Sparkle.IP.PQC.Proof.DigClosed.sd_run
#print axioms Sparkle.IP.PQC.Proof.DigClosed.lyc_extD
#print axioms Sparkle.IP.PQC.Proof.DigClosed.ded_lyOK_D
#print axioms Sparkle.IP.PQC.Proof.DigClosed.ded_digOK_D
#print axioms Sparkle.IP.PQC.Proof.DigClosed.ded_dwired_D
#print axioms Sparkle.IP.PQC.Proof.DigClosed.ded_digCfg_D
#print axioms Sparkle.IP.PQC.Proof.DigClosed.top_layer_chain_eclosed_d
