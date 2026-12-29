/-
  IP.PQC.Proof.DedModel — a CONCRETE (executable) DEDICATED CONFIGURATION of keygen and the HT layer: the signer
  sequencer with each unit on its OWN sponge, built from the SAME unit step functions (notes/pqc/shared-sponge.md,
  section 15.13, item 2).

  What it is. One closed-loop state machine `dStep` (value level, no Signal library): the sequencer registers of the
  generated top that drive keygen and the layer (`stR`, `keyValidR`, `seedCntR`, `bkR`, `kdR`), keygen's state `KSt`
  stepped by `kP` (the step function linked by kernel `rfl` to `keygenHWKept3PortMem`), the layer's state `LSt` stepped
  by `lP` (linked to `htLayerHWPortMem`), and FIVE INSTANCES OF ONE SPONGE DEFINITION `sp : Sponge σ` (a Moore machine:
  its outputs depend on its state only), one per sponge port (keygen; the layer's encoder, sign unit, public-key unit,
  node hash), each with its own state and its own rising-edge register for `start`. The sequencer's command lets and
  next state are the generated ones (the same transcription `stNext` checked against the generated text by kernel
  `rfl` in TopSeqView; `cmdClr` / `cmdKgAny` / `cmdKg` / `cmdKgNo` / `cmdSign` / `cmdSignOk` / `cmdSignNo` as in
  `sq_comb`; `keyValidR`, `seedCntR`, `bkR`, `kdR` as the generated register lines).
  What is NOT modelled (free external inputs `DIn`): the digest, FORS, the copy and output phases and the RD-phase
  address (the sequencer's `sweepEnd`, `stEnd`, `dig.found` / `fail`, `fors.done`, `cpEnd`, `lyR == 2`, the `doneLast`
  condition, keygen's read address in `RD`), and the layer's data inputs (`loadEn`, `loadData`, `mLoadEn`, layer,
  tree, leaf, height, attempt cap, `rdAddr`). The sponge is abstract (`SpongeOK`: every input stream gives a `Svc` with
  `Svc.OK` and `SvcOrdered`, the contract every theorem here assumes of a sponge).

  Proved: for ANY external input stream `ext`, ANY sponge definition `sp` and ANY `F`, the extracted signals satisfy
  * `ded_seqOK`: `SeqOK` (the sequencer wiring, SeqGen.lean);
  * `ded_seqDOK`: `SeqDOK` (the command data wiring, CmdHist.lean);
  * `ded_kwired`: `KDedWired` (keygen on its own sponge `svcK`);
  * `ded_lwired`: `LDedWired` (the layer on its own four sponges);
  * `ded_svcOK`: with `SpongeOK sp F`, the five sponges satisfy `Svc.OK` and `SvcOrdered` with the same `F`;
  so the hypotheses of `top_layer_chain_hist` / `top_layer_result_hist` on the dedicated side are satisfiable by a
  configuration built from the same unit definitions (`ded_hyps`).
  THIS IS NOT THE OLD `SignerTopHW` (whose units `keygenHW` / `htLayerHW` are other circuits with private sponges) and
  NOT A GENERATED CIRCUIT: no equivalence with any Verilog or with `SignerTopHW` is claimed.
-/
import IP.PQC.Proof.CmdHist

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DedModel

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV lS0)
open Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.TopLayerChain (LDedWired DedPort redge)

/-! ## A sponge definition (Moore machine) and the `Svc` of a run -/

/-- The request side a sponge sees at one cycle. -/
structure SpIn where
  start : Bool
  ds : BitVec 8
  len : BitVec 16
  inV : Bool
  inB : BitVec 8
  inL : Bool

/-- The response side (a function of the sponge's state). -/
structure SpOut where
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- A sponge DEFINITION: a Moore machine (outputs and `busy` read from the state). -/
structure Sponge (σ : Type) where
  s0 : σ
  step : σ → SpIn → σ
  out : σ → SpOut
  busy : σ → Bool

/-- The `Svc` of a sponge instance run on the request stream `inp`. -/
def svcOf {σ : Type} (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (inp : Nat → SpIn) : Svc dom :=
  ⟨⟨fun t => (inp t).start⟩, ⟨fun t => (inp t).ds⟩, ⟨fun t => (inp t).len⟩, ⟨fun t => (inp t).inV⟩,
   ⟨fun t => (inp t).inB⟩, ⟨fun t => (inp t).inL⟩, ⟨fun t => (sp.out (run sp.step sp.s0 inp t)).rdy⟩,
   ⟨fun t => (sp.out (run sp.step sp.s0 inp t)).ov⟩, ⟨fun t => (sp.out (run sp.step sp.s0 inp t)).ob⟩,
   ⟨fun t => (sp.out (run sp.step sp.s0 inp t)).dn⟩, fun t => sp.busy (run sp.step sp.s0 inp t), F⟩

/-- THE SPONGE CONTRACT of a sponge definition: on every request stream its `Svc` satisfies `Svc.OK` and
    `SvcOrdered` (the hypothesis every dedicated-configuration theorem makes of its sponge; nothing about Keccak). -/
def SpongeOK {σ : Type} (dom : DomainConfig) (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : Prop :=
  ∀ inp : Nat → SpIn, (svcOf dom sp F inp).OK ∧ SvcOrdered (svcOf dom sp F inp)

/-! ## The closed loop -/

/-- The external inputs of the model (the top's command inputs and everything not modelled). -/
structure DIn where
  clr : Bool
  kgStart : Bool
  signStart : Bool
  loadEn : Bool
  loadData : BitVec 8
  bIn : BitVec 4
  sw : Bool
  se : Bool
  df : Bool
  dfl : Bool
  fd : Bool
  cp : Bool
  ly2 : Bool
  dlIn : Bool
  rdL : BitVec 5
  rdI : BitVec 10
  rdB : BitVec 5
  lLd : Bool
  lByte : BitVec 8
  lMLd : Bool
  lLayer : BitVec 8
  lTree : BitVec 64
  lLeaf : BitVec 32
  lH : BitVec 5
  lCap : BitVec 33
  lRd : BitVec 11

/-- The model's state: sequencer registers, the two units, five sponge instances with their edge registers. -/
structure DSt (σ : Type) where
  st : BitVec 5
  kv : Bool
  sc : BitVec 6
  bk : BitVec 4
  kd : BitVec 8
  k : KSt
  l : LSt
  pK : Bool
  pE : Bool
  pG : Bool
  pP : Bool
  pN : Bool
  sK : σ
  sE : σ
  sG : σ
  sP : σ
  sN : σ

variable {σ : Type}

/-- The command lets (as `sq_comb`). -/
def idleD (s : DSt σ) : Bool := s.st == 1#5
def cClrD (s : DSt σ) (i : DIn) : Bool := idleD s && i.clr
def cKgAnyD (s : DSt σ) (i : DIn) : Bool := (idleD s && !cClrD s i) && i.kgStart
def seedFullD (s : DSt σ) : Bool := s.sc == 32#6
def cKgD (s : DSt σ) (i : DIn) : Bool := (cKgAnyD s i && seedFullD s) && !i.loadEn
def cKNoD (s : DSt σ) (i : DIn) : Bool := cKgAnyD s i && !cKgD s i
def cSignD (s : DSt σ) (i : DIn) : Bool := ((idleD s && !cClrD s i) && !cKgAnyD s i) && i.signStart
def cSOkD (s : DSt σ) (i : DIn) : Bool := (cSignD s i && s.kv) && !i.loadEn
def cSNoD (s : DSt σ) (i : DIn) : Bool := cSignD s i && !cSOkD s i
def ldD (s : DSt σ) (i : DIn) : Bool := idleD s && i.loadEn
def dlD (s : DSt σ) (i : DIn) : Bool := (s.st == 18#5) && i.dlIn

/-- Keygen's inputs: `start` = `KG_S`, `bIn` = `bkR`, `loadEn` = the seed load, read inputs muxed by `RD`, its port =
    its own sponge's outputs. -/
def kinD (sp : Sponge σ) (s : DSt σ) (i : DIn) : KInV :=
  ⟨s.st == 2#5, s.bk, ldD s i, i.loadData, (if s.st == 4#5 then i.rdL else lr_kLvR s.l),
   (if s.st == 4#5 then i.rdI else lr_kIxR s.l), (if s.st == 4#5 then i.rdB else lr_kBR s.l),
   (sp.out s.sK).rdy, (sp.out s.sK).ov, (sp.out s.sK).ob, (sp.out s.sK).dn⟩

/-- The layer's inputs: `start` = `L_S`, `kRdData` = `kdR`, its four ports = its four sponges' outputs. -/
def linD (sp : Sponge σ) (s : DSt σ) (i : DIn) : LInV :=
  ⟨s.st == 15#5, i.lLd, i.lByte, i.lMLd, i.lLayer, i.lTree, i.lLeaf, i.lH, i.lCap, i.lRd, s.kd,
   (sp.out s.sE).rdy, (sp.out s.sE).ov, (sp.out s.sE).ob, (sp.out s.sE).dn,
   (sp.out s.sG).rdy, (sp.out s.sG).ov, (sp.out s.sG).ob, (sp.out s.sG).dn,
   (sp.out s.sP).rdy, (sp.out s.sP).ov, (sp.out s.sP).ob, (sp.out s.sP).dn,
   (sp.out s.sN).rdy, (sp.out s.sN).ov, (sp.out s.sN).ob, (sp.out s.sN).dn⟩

/-- The five sponges' request sides: rising edge of the client's request register, its latched `ds` / `len`, its
    offered pair. -/
def spKin (s : DSt σ) : SpIn :=
  ⟨kReq s.k && !s.pK, kDs s.k, kLen s.k, kl_inValidS s.k, kl_theByte s.k, kl_inLastS s.k⟩
def spEin (s : DSt σ) : SpIn :=
  ⟨Sparkle.IP.PQC.Proof.LayerInv.eReq s.l.E && !s.pE, Sparkle.IP.PQC.Proof.LayerChain.cDs s.l.E.C,
   Sparkle.IP.PQC.Proof.LayerChain.cLen s.l.E.C, Sparkle.IP.PQC.Proof.WencWin.weEngine.inV s.l.E,
   (Sparkle.IP.PQC.Proof.WencWin.weEngine.offer s.l.E).1, (Sparkle.IP.PQC.Proof.WencWin.weEngine.offer s.l.E).2⟩
def spGin (s : DSt σ) : SpIn :=
  ⟨Sparkle.IP.PQC.Proof.LayerInv.gReq s.l.G && !s.pG, Sparkle.IP.PQC.Proof.LayerChain.cDs s.l.G.C,
   Sparkle.IP.PQC.Proof.LayerChain.cLen s.l.G.C, Sparkle.IP.PQC.Proof.WsgnWin.gEngine.inV s.l.G,
   (Sparkle.IP.PQC.Proof.WsgnWin.gEngine.offer s.l.G).1, (Sparkle.IP.PQC.Proof.WsgnWin.gEngine.offer s.l.G).2⟩
def spPin (s : DSt σ) : SpIn :=
  ⟨Sparkle.IP.PQC.Proof.LayerInv.kReq s.l.K && !s.pP, Sparkle.IP.PQC.Proof.LayerChain.cDs s.l.K.C,
   Sparkle.IP.PQC.Proof.LayerChain.cLen s.l.K.C, Sparkle.IP.PQC.Proof.WpkWin.pEngine.inV s.l.K,
   (Sparkle.IP.PQC.Proof.WpkWin.pEngine.offer s.l.K).1, (Sparkle.IP.PQC.Proof.WpkWin.pEngine.offer s.l.K).2⟩
def spNin (s : DSt σ) : SpIn :=
  ⟨Sparkle.IP.PQC.Proof.LayerInv.lReq s.l && !s.pN, Sparkle.IP.PQC.Proof.LayerChain.cDs s.l.C,
   Sparkle.IP.PQC.Proof.LayerChain.cLen s.l.C, Sparkle.IP.PQC.Proof.LayerNodeWin.ndEngine.inV s.l,
   (Sparkle.IP.PQC.Proof.LayerNodeWin.ndEngine.offer s.l).1, (Sparkle.IP.PQC.Proof.LayerNodeWin.ndEngine.offer s.l).2⟩

/-- ONE CYCLE OF THE DEDICATED MODEL. -/
def dStep (sp : Sponge σ) (s : DSt σ) (i : DIn) : DSt σ :=
  ⟨stNext s.st i.sw (cClrD s i) (cKgD s i) (cSOkD s i) (cSNoD s i) (cKNoD s i) (kr_doneR s.k) i.se i.df i.dfl i.fd
     i.cp (lr_doneR s.l) (lr_failR s.l) i.ly2 (dlD s i),
   (if cClrD s i then false else if ldD s i then false else if cKgD s i then false else
    if (s.st == 3#5 && kr_doneR s.k) then true else s.kv),
   (if (cClrD s i || cKgAnyD s i) then 0#6 else if (ldD s i && !seedFullD s) then s.sc + 1#6 else s.sc),
   (if cKgD s i then i.bIn else s.bk),
   kl_memByte2 s.k,
   kP s.k (kinD sp s i), lP s.l (linD sp s i),
   kReq s.k, Sparkle.IP.PQC.Proof.LayerInv.eReq s.l.E, Sparkle.IP.PQC.Proof.LayerInv.gReq s.l.G,
   Sparkle.IP.PQC.Proof.LayerInv.kReq s.l.K, Sparkle.IP.PQC.Proof.LayerInv.lReq s.l,
   sp.step s.sK (spKin s), sp.step s.sE (spEin s), sp.step s.sG (spGin s), sp.step s.sP (spPin s),
   sp.step s.sN (spNin s)⟩

/-- Reset: the generated reset values (`stR = 0`, `keyValidR = false`, ...), the units' reset states, the sponges'. -/
def dS0 (sp : Sponge σ) : DSt σ :=
  ⟨0#5, false, 0#6, 0#4, 0#8, kS0, lS0, false, false, false, false, false, sp.s0, sp.s0, sp.s0, sp.s0, sp.s0⟩

/-- The model's run on the external inputs `ext`. -/
def dR (sp : Sponge σ) (ext : Nat → DIn) (t : Nat) : DSt σ := run (dStep sp) (dS0 sp) ext t

/-! ## The extracted signals -/

/-- Keygen's / the layer's input streams in the model. -/
def kxD (sp : Sponge σ) (ext : Nat → DIn) (t : Nat) : KInV := kinD sp (dR sp ext t) (ext t)
def lxD (sp : Sponge σ) (ext : Nat → DIn) (t : Nat) : LInV := linD sp (dR sp ext t) (ext t)

/-- The sequencer's signals in the model. -/
def WD (sp : Sponge σ) (ext : Nat → DIn) : SeqW :=
  ⟨fun t => (dR sp ext t).st, fun t => (dR sp ext t).kv, fun t => ldD (dR sp ext t) (ext t),
   fun t => (ext t).sw, fun t => cClrD (dR sp ext t) (ext t), fun t => cKgD (dR sp ext t) (ext t),
   fun t => cSOkD (dR sp ext t) (ext t), fun t => cSNoD (dR sp ext t) (ext t), fun t => cKNoD (dR sp ext t) (ext t),
   fun t => (ext t).se, fun t => (ext t).df, fun t => (ext t).dfl, fun t => (ext t).fd, fun t => (ext t).cp,
   fun t => (ext t).ly2, fun t => dlD (dR sp ext t) (ext t)⟩

/-- The command data in the model. -/
def DD (sp : Sponge σ) (ext : Nat → DIn) : SeqD :=
  ⟨fun t => (ext t).loadData, fun t => (ext t).bIn, fun t => (dR sp ext t).bk⟩

/-- The five sponges as `Svc`s (each run on its own request stream). -/
def svcK (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) : Svc dom := svcOf dom sp F (fun t => spKin (dR sp ext t))
def svcE (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) : Svc dom := svcOf dom sp F (fun t => spEin (dR sp ext t))
def svcG (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) : Svc dom := svcOf dom sp F (fun t => spGin (dR sp ext t))
def svcP (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) : Svc dom := svcOf dom sp F (fun t => spPin (dR sp ext t))
def svcN (dom : DomainConfig) (sp : Sponge σ) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) : Svc dom := svcOf dom sp F (fun t => spNin (dR sp ext t))

section Facts

variable (sp : Sponge σ) (ext : Nat → DIn)

theorem dR_succ (t : Nat) : dR sp ext (t + 1) = dStep sp (dR sp ext t) (ext t) := rfl

/-- The model's keygen state IS keygen's run on the extracted inputs. -/
theorem kR_ded : ∀ t, KR (kxD sp ext) t = (dR sp ext t).k
  | 0 => rfl
  | t + 1 => by
    show kP (KR (kxD sp ext) t) (kxD sp ext t) = _
    rw [kR_ded t]; rfl

/-- The model's layer state IS the layer's run on the extracted inputs. -/
theorem lR_ded : ∀ t, LR (lxD sp ext) t = (dR sp ext t).l
  | 0 => rfl
  | t + 1 => by
    show lP (LR (lxD sp ext) t) (lxD sp ext t) = _
    rw [lR_ded t]; rfl

/-- Each sponge instance's state IS the sponge definition's run on its request stream. -/
theorem sK_run : ∀ t, (dR sp ext t).sK = run sp.step sp.s0 (fun t => spKin (dR sp ext t)) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (dR sp ext t).sK (spKin (dR sp ext t)) = sp.step (run sp.step sp.s0 (fun t => spKin (dR sp ext t)) t) (spKin (dR sp ext t))
    rw [sK_run t]
theorem sE_run : ∀ t, (dR sp ext t).sE = run sp.step sp.s0 (fun t => spEin (dR sp ext t)) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (dR sp ext t).sE (spEin (dR sp ext t)) = sp.step (run sp.step sp.s0 (fun t => spEin (dR sp ext t)) t) (spEin (dR sp ext t))
    rw [sE_run t]
theorem sG_run : ∀ t, (dR sp ext t).sG = run sp.step sp.s0 (fun t => spGin (dR sp ext t)) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (dR sp ext t).sG (spGin (dR sp ext t)) = sp.step (run sp.step sp.s0 (fun t => spGin (dR sp ext t)) t) (spGin (dR sp ext t))
    rw [sG_run t]
theorem sP_run : ∀ t, (dR sp ext t).sP = run sp.step sp.s0 (fun t => spPin (dR sp ext t)) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (dR sp ext t).sP (spPin (dR sp ext t)) = sp.step (run sp.step sp.s0 (fun t => spPin (dR sp ext t)) t) (spPin (dR sp ext t))
    rw [sP_run t]
theorem sN_run : ∀ t, (dR sp ext t).sN = run sp.step sp.s0 (fun t => spNin (dR sp ext t)) t
  | 0 => rfl
  | t + 1 => by
    show sp.step (dR sp ext t).sN (spNin (dR sp ext t)) = sp.step (run sp.step sp.s0 (fun t => spNin (dR sp ext t)) t) (spNin (dR sp ext t))
    rw [sN_run t]

theorem kR_ded' (t : Nat) : R (kxD sp ext) t = (dR sp ext t).k := kR_ded sp ext t

/-- The edge registers hold the previous request. -/
theorem pK_eq (t : Nat) : (dR sp ext (t + 1)).pK = kReq (dR sp ext t).k := rfl

end Facts

/-! ## The wiring hypotheses hold for the model -/

/-- THE MODEL SATISFIES THE SEQUENCER WIRING `SeqOK`. -/
theorem ded_seqOK (sp : Sponge σ) (ext : Nat → DIn) : SeqOK (WD sp ext) (kxD sp ext) (lxD sp ext) := by
  refine ⟨rfl, rfl, fun t => ?_, fun t => ?_, fun t h1 => ?_, fun t h => ?_, fun t h => ?_, fun t => rfl,
    fun t => rfl, fun t => rfl, fun t h4 => ?_, fun t => ?_⟩
  · show (dR sp ext (t + 1)).st = _
    rw [dR_succ, kR_ded, lR_ded]; rfl
  · show (dR sp ext (t + 1)).kv = _
    rw [dR_succ, kR_ded]; rfl
  · change (dR sp ext t).st ≠ 1#5 at h1
    have hi : idleD (dR sp ext t) = false := by
      show ((dR sp ext t).st == 1#5) = false; simpa using h1
    simp [WD, cClrD, cKgD, cKgAnyD, cSOkD, cSignD, cSNoD, cKNoD, ldD, hi]
  · change (dR sp ext t).st ≠ 18#5 at h
    have hi : ((dR sp ext t).st == 18#5) = false := by simpa using h
    simp [WD, dlD, hi]
  · simp only [WD, cSOkD, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.2, ?_⟩
    show (idleD (dR sp ext t) && (ext t).loadEn) = false
    rw [h.2]; simp
  · change (dR sp ext t).st ≠ 4#5 at h4
    have h4' : ((dR sp ext t).st == 4#5) = false := by simpa using h4
    rw [lR_ded]
    simp [kxD, kinD, h4']
  · show (dR sp ext (t + 1)).kd = _
    rw [kR_ded]; rfl

/-- THE MODEL SATISFIES THE COMMAND DATA WIRING `SeqDOK`. -/
theorem ded_seqDOK (sp : Sponge σ) (ext : Nat → DIn) : SeqDOK (WD sp ext) (DD sp ext) (kxD sp ext) := by
  refine ⟨fun t hk => ?_, fun t => rfl, fun t => rfl, fun t => rfl⟩
  simp only [WD, cKgD, cKgAnyD, Bool.and_eq_true, Bool.not_eq_true'] at hk
  refine ⟨by simpa [WD] using hk.1.1.1.2, ?_⟩
  show (idleD (dR sp ext t) && (ext t).loadEn) = false
  rw [hk.2]; simp

/-- THE MODEL'S KEYGEN IS ON ITS OWN SPONGE (`KDedWired`). -/
theorem ded_kwired (dom : DomainConfig) (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ext : Nat → DIn) :
    KDedWired (kxD sp ext) (svcK dom sp F ext) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · show (kReq (dR sp ext t).k && !(dR sp ext t).pK) = kreqEdge (kxD sp ext) t
    cases t with
    | zero => show (kReq kS0 && !false) = kReq (KR (kxD sp ext) 0); simp; rfl
    | succ t => show _ = (kReq (KR (kxD sp ext) (t + 1)) && !kReq (KR (kxD sp ext) t)); rw [kR_ded, kR_ded]; rfl
  · show kDs (dR sp ext t).k = _; rw [kR_ded']
  · show kLen (dR sp ext t).k = _; rw [kR_ded']
  · show kl_inValidS (dR sp ext t).k = kl_inValidS (R (kxD sp ext) t); rw [kR_ded']
  · show kl_theByte (dR sp ext t).k = kl_theByte (R (kxD sp ext) t); rw [kR_ded']
  · show kl_inLastS (dR sp ext t).k = kl_inLastS (R (kxD sp ext) t); rw [kR_ded']
  · show (sp.out (dR sp ext t).sK).rdy = _; rw [sK_run]; rfl
  · show (sp.out (dR sp ext t).sK).ov = _; rw [sK_run]; rfl
  · show (sp.out (dR sp ext t).sK).ob = _; rw [sK_run]; rfl
  · show (sp.out (dR sp ext t).sK).dn = _; rw [sK_run]; rfl

theorem redge_of (r : Nat → Bool) (p : Nat → Bool) (h0 : p 0 = false) (hs : ∀ t, p (t + 1) = r t) :
    ∀ t, (r t && !p t) = redge r t
  | 0 => by rw [h0]; simp [redge]
  | t + 1 => by rw [hs]; rfl

/-- THE MODEL'S LAYER IS ON ITS OWN FOUR SPONGES (`LDedWired`). -/
theorem ded_lwired (dom : DomainConfig) (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ext : Nat → DIn) :
    LDedWired (lxD sp ext) (svcE dom sp F ext) (svcG dom sp F ext) (svcP dom sp F ext) (svcN dom sp F ext) := by
  have hl := lR_ded sp ext
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩, ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩,
    ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩, ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩⟩
  -- encoder
  · show (Sparkle.IP.PQC.Proof.LayerInv.eReq (dR sp ext t).l.E && !(dR sp ext t).pE) = _
    rw [redge_of (fun t => Sparkle.IP.PQC.Proof.LayerInv.eReq (dR sp ext t).l.E) (fun t => (dR sp ext t).pE) rfl
      (fun t => rfl) t]
    simp only [hl]
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cDs (LR (lxD sp ext) t).E.C; rw [hl]; rfl
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cLen (LR (lxD sp ext) t).E.C; rw [hl]; rfl
  · simp only [Sparkle.IP.PQC.Proof.LayerWin.ePort, Sparkle.IP.PQC.Proof.ReqWindow.Engine.port, hl]
    congr 1 <;> funext t
    · show _ = (sp.out (run sp.step sp.s0 _ t)).rdy; rw [← sE_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ov; rw [← sE_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ob; rw [← sE_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).dn; rw [← sE_run]; rfl
  -- sign unit
  · show (Sparkle.IP.PQC.Proof.LayerInv.gReq (dR sp ext t).l.G && !(dR sp ext t).pG) = _
    rw [redge_of (fun t => Sparkle.IP.PQC.Proof.LayerInv.gReq (dR sp ext t).l.G) (fun t => (dR sp ext t).pG) rfl
      (fun t => rfl) t]
    simp only [hl]
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cDs (LR (lxD sp ext) t).G.C; rw [hl]; rfl
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cLen (LR (lxD sp ext) t).G.C; rw [hl]; rfl
  · simp only [Sparkle.IP.PQC.Proof.LayerWin.gPort, Sparkle.IP.PQC.Proof.ReqWindow.Engine.port, hl]
    congr 1 <;> funext t
    · show _ = (sp.out (run sp.step sp.s0 _ t)).rdy; rw [← sG_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ov; rw [← sG_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ob; rw [← sG_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).dn; rw [← sG_run]; rfl
  -- public-key unit
  · show (Sparkle.IP.PQC.Proof.LayerInv.kReq (dR sp ext t).l.K && !(dR sp ext t).pP) = _
    rw [redge_of (fun t => Sparkle.IP.PQC.Proof.LayerInv.kReq (dR sp ext t).l.K) (fun t => (dR sp ext t).pP) rfl
      (fun t => rfl) t]
    simp only [hl]
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cDs (LR (lxD sp ext) t).K.C; rw [hl]; rfl
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cLen (LR (lxD sp ext) t).K.C; rw [hl]; rfl
  · simp only [Sparkle.IP.PQC.Proof.LayerWin.kPort, Sparkle.IP.PQC.Proof.ReqWindow.Engine.port, hl]
    congr 1 <;> funext t
    · show _ = (sp.out (run sp.step sp.s0 _ t)).rdy; rw [← sP_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ov; rw [← sP_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ob; rw [← sP_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).dn; rw [← sP_run]; rfl
  -- node hash
  · show (Sparkle.IP.PQC.Proof.LayerInv.lReq (dR sp ext t).l && !(dR sp ext t).pN) = _
    rw [redge_of (fun t => Sparkle.IP.PQC.Proof.LayerInv.lReq (dR sp ext t).l) (fun t => (dR sp ext t).pN) rfl
      (fun t => rfl) t]
    simp only [hl]
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cDs (LR (lxD sp ext) t).C; rw [hl]; rfl
  · show _ = Sparkle.IP.PQC.Proof.LayerChain.cLen (LR (lxD sp ext) t).C; rw [hl]; rfl
  · simp only [Sparkle.IP.PQC.Proof.LayerWin.nPort, Sparkle.IP.PQC.Proof.ReqWindow.Engine.port, hl]
    congr 1 <;> funext t
    · show _ = (sp.out (run sp.step sp.s0 _ t)).rdy; rw [← sN_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ov; rw [← sN_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).ob; rw [← sN_run]; rfl
    · show _ = (sp.out (run sp.step sp.s0 _ t)).dn; rw [← sN_run]; rfl

/-- The five sponges satisfy the sponge contract (given the definition's `SpongeOK`), with the same `F`. -/
theorem ded_svcOK (dom : DomainConfig) (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (hsp : SpongeOK dom sp F)
    (ext : Nat → DIn) :
    ((svcK dom sp F ext).OK ∧ SvcOrdered (svcK dom sp F ext)) ∧ ((svcE dom sp F ext).OK ∧ SvcOrdered (svcE dom sp F ext)) ∧
    ((svcG dom sp F ext).OK ∧ SvcOrdered (svcG dom sp F ext)) ∧ ((svcP dom sp F ext).OK ∧ SvcOrdered (svcP dom sp F ext)) ∧
    ((svcN dom sp F ext).OK ∧ SvcOrdered (svcN dom sp F ext)) ∧
    (svcK dom sp F ext).F = F ∧ (svcE dom sp F ext).F = F ∧ (svcG dom sp F ext).F = F ∧ (svcP dom sp F ext).F = F ∧
    (svcN dom sp F ext).F = F :=
  ⟨hsp _, hsp _, hsp _, hsp _, hsp _, rfl, rfl, rfl, rfl, rfl⟩

/-- THE DEDICATED-SIDE HYPOTHESES OF `top_layer_chain_hist` ARE SATISFIED BY THE MODEL: sponge contracts (from
    `SpongeOK`), `LDedWired`, `KDedWired`, `SeqOK`, `SeqDOK`, and the layer's `LInv2` along its run. -/
theorem ded_hyps (dom : DomainConfig) (sp : Sponge σ)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (hsp : SpongeOK dom sp F)
    (ext : Nat → DIn) :
    LDedWired (lxD sp ext) (svcE dom sp F ext) (svcG dom sp F ext) (svcP dom sp F ext) (svcN dom sp F ext) ∧
    KDedWired (kxD sp ext) (svcK dom sp F ext) ∧ SeqOK (WD sp ext) (kxD sp ext) (lxD sp ext) ∧
    SeqDOK (WD sp ext) (DD sp ext) (kxD sp ext) ∧
    (∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lxD sp ext) t)) := by
  obtain ⟨-, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, -⟩ := ded_svcOK dom sp F hsp ext
  have hW := ded_lwired dom sp F ext
  have hok := Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK (lxD sp ext) _ _ _ _ hE hG hP hN oE oG oP oN hW rfl rfl rfl
  exact ⟨hW, ded_kwired dom sp F ext, ded_seqOK sp ext, ded_seqDOK sp ext,
    fun t => (Sparkle.IP.PQC.Proof.LayerChain.run_inv (lxD sp ext) _ hok t).2⟩

/-! ## The top's layer against the model -/

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (lState lInAt)
open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain

/-- The model's keygen inputs as a signal record. -/
def kInD (dom : DomainConfig) (sp : Sponge σ) (ext : Nat → DIn) : KIn dom :=
  ⟨⟨fun t => (kxD sp ext t).start⟩, ⟨fun t => (kxD sp ext t).bIn⟩, ⟨fun t => (kxD sp ext t).loadEn⟩,
   ⟨fun t => (kxD sp ext t).loadData⟩, ⟨fun t => (kxD sp ext t).rdLevel⟩, ⟨fun t => (kxD sp ext t).rdIdx⟩,
   ⟨fun t => (kxD sp ext t).rdByte⟩, ⟨fun t => (kxD sp ext t).rdy⟩, ⟨fun t => (kxD sp ext t).ov⟩,
   ⟨fun t => (kxD sp ext t).ob⟩, ⟨fun t => (kxD sp ext t).dn⟩⟩

theorem kInAt_D (dom : DomainConfig) (sp : Sponge σ) (ext : Nat → DIn) : kInAt (kInD dom sp ext) = kxD sp ext := rfl

/-- THE TOP'S HT LAYER vs THE CONCRETE DEDICATED MODEL: `top_layer_chain_hist` with every dedicated-side wiring
    hypothesis discharged by the model (`ded_hyps`). Left: the shared sponge's contracts, the sponge definition's
    `SpongeOK`, the layer's command prefix up to the completions (`LCmdPre`), the matched completions, the common
    accepted history up to them (`HistPre`) and `SignPair`. -/
theorem top_layer_chain_model {dom : DomainConfig} (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (sp : Sponge σ) (hsp : SpongeOK dom sp F) (ext : Nat → DIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD sp ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD sp ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD sp ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hp : HistPre (WD sp ext) (DD sp ext) (Sparkle.IP.PQC.Proof.SeqGen.topW x) (topD x) d1 d2)
    (hsg : SignPair x (WD sp ext) (DD sp ext) (kInD dom sp ext) (lxD sp ext) d1 d2) :
    LSim (R (lxD sp ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (lxD sp ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD sp ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD sp ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ := ded_svcOK dom sp F hsp ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps dom sp F hsp ext
  exact top_layer_chain_hist x busy F hS hO (lxD sp ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom sp ext) _ hK oK hWk fK (WD sp ext) (DD sp ext) hW hD d1 d2 hext hd1 hd2 hn hp hsg

end Top

/-! ## `SpongeOK` is not contradictory -/

/-- A sponge definition that accepts `start` and then never takes input nor answers (busy forever). -/
def deadSponge : Sponge Bool := ⟨false, fun b i => b || i.start, fun _ => ⟨false, false, 0#8, false⟩, fun b => b⟩

/-- `SpongeOK` HAS A MODEL (consistency of the hypothesis only: this sponge never answers, so a configuration on it
    never completes a request; no live sponge satisfying `SpongeOK` is constructed here). -/
theorem deadSponge_ok (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    SpongeOK dom deadSponge F := by
  intro inp
  refine ⟨⟨rfl, fun t => ?_, fun t h => ?_, fun t h => ?_, fun t h => ?_, fun t0 d _ _ _ h _ => ?_,
    fun t0 d _ _ _ h _ _ => ?_⟩, ⟨fun t0 u _ _ _ _ h => ?_, fun t h => ?_, fun t0 v u _ _ _ _ _ _ => ?_⟩⟩
  · show (run deadSponge.step false inp t || (inp t).start) = _
    split
    · next hb => simp only [svcOf, deadSponge] at hb ⊢; rw [hb]; rfl
    · next hb => simp only [svcOf, deadSponge, Bool.not_eq_true] at hb ⊢; rw [hb]; rfl
  all_goals first
    | (simp [svcOf, deadSponge] at h)
    | (simp [svcOf, deadSponge])

end Sparkle.IP.PQC.Proof.DedModel

#print axioms Sparkle.IP.PQC.Proof.DedModel.kR_ded
#print axioms Sparkle.IP.PQC.Proof.DedModel.lR_ded
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_seqOK
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_seqDOK
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_kwired
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_lwired
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_svcOK
#print axioms Sparkle.IP.PQC.Proof.DedModel.ded_hyps
#print axioms Sparkle.IP.PQC.Proof.DedModel.kInAt_D
#print axioms Sparkle.IP.PQC.Proof.DedModel.top_layer_chain_model
#print axioms Sparkle.IP.PQC.Proof.DedModel.deadSponge_ok
