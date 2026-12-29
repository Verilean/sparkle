/-
  IP.PQC.Proof.ExtChain — the external wiring of the two configurations (the generated top, the concrete dedicated
  model) and the top's HT layer against the dedicated configuration from EXTERNAL inputs
  (notes/pqc/shared-sponge.md, section 15.15).

  * `topE`, `top_seqE`: the top's external inputs (`clr`, `kgStart`, `signStart`, `loadEn` / `loadData`, `bIn`,
    `mLoadEn` with `loadData`, `bDig`, `hIn`, `nTIn`, `attemptCap`) drive its command lets and seed counter as `SeqE`
    says (`sq_comb` and TopExtView's kernel-`rfl` facts).
  * `dE`, `ded_seqE`: the dedicated model's command inputs ARE its `DIn` fields (the message load and the settings,
    which the model does not consume, come with them as `MIn`).
  * `signpair_of_ext`: `SignPair` from `SHistPre` (so from `EPre` + `BPre`) and `RunPair`.
  * `top_layer_chain_ext`, `top_layer_result_ext`: `top_layer_chain_hist` / `top_layer_result_hist` with `HistPre` and
    `SignPair` replaced by `EPre` + `BPre` + `RunPair` (+ the external wiring of the dedicated side).
  * `layer_outcome_ext`: the STAGE of a layer run: with the history only up to the result cycles (which, by
    `l16_hold`, does not contain the run's outcome: both sequencers are still in `L_W` there), the result theorem
    gives the same `done` / `fail` and so the SAME TRANSITION out of `L_W` in both configurations.
  * `top_layer_chain_elive`: the top's layer against the concrete model on the live sponge, the model driven by its
    external inputs: left the shared sponge's contracts, `LCmdPre`, the matched completions, `EPre`, `BPre`,
    `RunPair`.
-/
import IP.PQC.Proof.ExtHist

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ExtChain

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

/-! ## The dedicated model's external inputs -/

section Ded
open Sparkle.IP.PQC.Proof.DedModel

/-- The message load and the sign settings presented with the model's inputs (the model has no message path and
    does not consume them; they are part of the common external input). -/
structure MIn where
  mLd : Bool
  mB : BitVec 8
  bD : BitVec 5
  h : BitVec 5
  nT : BitVec 5
  cap : BitVec 33

/-- The model's external inputs. NOTE: the message load and the sign settings come from the SEPARATE argument
    `g : MIn`, while the model's layer inputs (`DedModel.lxD sp ext`) read ONLY `ext`: the model's layer commands are
    not connected to `g`, i.e. the connection to a dedicated message / digest data path is NOT done (15.16). -/
def dE (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : EIn :=
  ⟨(ext t).clr, (ext t).kgStart, (ext t).signStart, (ext t).loadEn, (ext t).loadData, (ext t).bIn, (g t).mLd,
   (g t).mB, (g t).bD, (g t).h, (g t).nT, (g t).cap⟩

/-- THE MODEL'S COMMAND LETS AND SEED COUNTER ARE DRIVEN BY ITS EXTERNAL INPUTS. -/
theorem ded_seqE {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) :
    SeqE (WD sp ext) (DD sp ext) (dE ext g) (fun t => (dR sp ext t).sc) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
   fun _ => rfl, fun _ => rfl⟩

end Ded

/-! ## The top's external inputs -/

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq sq_comb lI0)
open Sparkle.IP.PQC.Proof.TopExtView (eV tEv ev_same ev_run)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (lState lInAt)
open Sparkle.IP.PQC.Proof.TopSeqInv (TopKey)
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- The top's external inputs. -/
noncomputable def topE (x : TIn dom) (t : Nat) : EIn :=
  ⟨x.clr.val t, x.kgStart.val t, x.signStart.val t, x.loadEn.val t, x.loadData.val t, x.bIn.val t, x.mLoadEn.val t,
   x.loadData.val t, x.bDig.val t, x.hIn.val t, x.nTIn.val t, x.attemptCap.val t⟩

/-- The top's seed counter. -/
noncomputable def topSc (x : TIn dom) (t : Nat) : BitVec 6 := (tEv x).seedCntR.val t

/-- THE TOP'S COMMAND LETS AND SEED COUNTER ARE DRIVEN BY ITS EXTERNAL INPUTS. -/
theorem top_seqE (x : TIn dom) : SeqE (topW x) (topD x) (topE x) (topSc x) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := ev_same x (Signal.loop (nextOf (tI x) (tB x)))
  have hsf : ∀ t, (tSeq x).seedFull.val t = (topSc x t == 32#6) := fun t => by
    have := (ev_run x t).2.1
    rw [show (tEv x).seedFull = (tSeq x).seedFull from e3] at this
    exact this
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, (ev_run x 0).1,
    fun t => ?_, fun t => rfl, fun t => rfl⟩
  · obtain ⟨hi, -, -, -, -, hc, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show (tSeq x).cmdClr.val t = _
    rw [hc, hi]; rfl
  · obtain ⟨hi, -, -, -, -, hc, ha, hk, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show (tSeq x).cmdKg.val t = _
    rw [hk, ha, hc, hi, hsf]; rfl
  · obtain ⟨hi, -, -, -, -, hc, ha, hk, hn, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show (tSeq x).cmdKgNo.val t = _
    rw [hn, hk, ha, hc, hi, hsf]; rfl
  · obtain ⟨hi, -, -, -, -, hc, ha, -, -, hs, ho, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show (tSeq x).cmdSignOk.val t = _
    rw [ho, hs, ha, hc, hi]; rfl
  · obtain ⟨hi, -, -, -, -, hc, ha, -, -, hs, ho, hno, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show (tSeq x).cmdSignNo.val t = _
    rw [hno, ho, hs, ha, hc, hi]; rfl
  · obtain ⟨hi, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    show ((tSeq x).idle.val t && x.loadEn.val t) = _
    rw [hi]; rfl
  · obtain ⟨hi, -, -, -, -, hc, ha, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    have hr := (ev_run x t).2.2
    rw [show (tEv x).cmdClr = (tSeq x).cmdClr from e4, show (tEv x).cmdKgAny = (tSeq x).cmdKgAny from e5,
      show (tEv x).idle = (tSeq x).idle from e2, show (tEv x).seedFull = (tSeq x).seedFull from e3] at hr
    show (tEv x).seedCntR.val (t + 1) = _
    rw [hr, ha, hc, hi, hsf]; rfl

/-- PAIRED CAPTURES LIE IN LAYER RUNS WITH THE SAME INDEX (the number of `L_S -> L_W` transitions before them): a
    statement about the layer's captures per run (unit level), not about the sequencer. -/
def RunPair (x : TIn dom) (W : SeqW) (D : SeqD) (E : Nat → EIn) (x1 : Nat → LInV) (D1 D2 : Nat) : Prop :=
  ∀ t1 t2, t1 < D1 → t2 < D2 →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR x1 t1) = true →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t2) = true →
    Sparkle.IP.PQC.Proof.LayerChain.lncap x1 t1 = Sparkle.IP.PQC.Proof.LayerChain.lncap (lInAt (lI0 x)) t2 →
    Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR x1 t1) = Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2) →
    nrun W D E t1 = nrun (topW x) (topD x) (topE x) t2

theorem lcap_top (x : TIn dom) (t : Nat)
    (c : Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t) = true) :
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR (lInAt (lI0 x)) t) = true := by
  rw [lR_top]; exact c

/-- `SignPair` FROM THE SEQUENCER HISTORY: if the dedicated configuration (`SeqOK`, external wiring, keygen quiet,
    layer `LInv2`) and the top have prefix-compatible sequencer histories up to `D1` / `D2` (`SHistPre`, by
    `shist_pre` from `EPre` + `BPre`) and paired captures lie in layer runs with the same index (`RunPair`), the paired
    captures belong to sign starts with the same number of earlier accepted sign commands. -/
theorem signpair_of_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (i1 : KIn dom) (x1 : Nat → LInV)
    (hW : SeqOK W (kInAt i1) x1) (hE : SeqE W D E sc)
    (hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false)
    (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t)) (D1 D2 : Nat)
    (hp : SHistPre W D E (topW x) (topD x) (topE x) D1 D2) (hr : RunPair x W D E x1 D1 D2) :
    SignPair x W D i1 x1 D1 D2 := by
  intro t1 t2 s0 d s0' d' h1 h2 c1 c2 hn ha htk hk'
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  have st1 : W.st t1 = 16#5 := by
    have := ((g_cap_phase hW hq1 hl1 t1 c1).2 0 (by omega)).1; rwa [Nat.sub_zero] at this
  have st2 : (topW x).st t2 = 16#5 := by
    have := ((g_cap_phase (top_seqOK x) hq2 (top_linv2 x) t2 (lcap_top x t2 c2)).2 0 (by omega)).1
    rwa [Nat.sub_zero] at this
  exact nsign_of_run hW hE (top_seqOK x) (top_seqE x) hp t1 t2 s0' s0 d' d h1 h2 st1 st2
    (hr t1 t2 h1 h2 c1 c2 hn ha) hk' (Sparkle.IP.PQC.Proof.DedKeys.gkey_of_signkey x htk.1)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE DEDICATED CONFIGURATION FROM EXTERNAL INPUTS: `top_layer_chain_hist` with `HistPre` and
    `SignPair` replaced by the agreement of the external offers (`EPre`) and of the branch outcomes before the
    completions (`BPre`), and `RunPair`. -/
theorem top_layer_chain_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre W E (topW x) (topE x) d1 d2) (hbp : BPre W (topW x) d1 d2) (hr : RunPair x W D E x1 d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hsp := shist_pre hW hX (top_seqOK x) (top_seqE x) hep hbp
  exact top_layer_chain_hist x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW'
    hF W D hW hD d1 d2 hext hd1 hd2 hn (histpre_of_ext hW hX (top_seqOK x) (top_seqE x) hep hbp)
    (signpair_of_ext x busy F hS hO W D E sc i1 x1 hW hX hq1 hl1 d1 d2 hsp hr)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerSplit in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION FROM EXTERNAL INPUTS (`top_layer_result_hist` with
    `HistPre` + `SignPair` replaced by `EPre` + `BPre` + `RunPair` up to the result cycles). -/
theorem top_layer_result_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1)))
    (hr : RunPair x W D E x1 e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hsp := shist_pre hW hX (top_seqOK x) (top_seqE x) hep hbp
  exact top_layer_result_hist x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D hW hD d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast
    (histpre_of_ext hW hX (top_seqOK x) (top_seqE x) hep hbp)
    (signpair_of_ext x busy F hS hO W D E sc i1 x1 hW hX hq1 hl1 _ _ hsp hr)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerSplit in
/-- THE STAGE OF A LAYER RUN (result before transition): under the hypotheses of `top_layer_result_ext` — external
    offers, branch outcomes and `RunPair` only up to the result cycles `e1` / `e2 = d2 + (e1 - d1)` —
    (1) both sequencers are in `L_W` over `d1 + 1 .. e1` / `d2 + 1 .. e2`, so those hypotheses do not contain the
    run's outcome (the transitions before `e1` / `e2` stay in `L_W`); (2) the result theorem gives the same layer
    `done` / `fail` at `e1` / `e2`; (3) so the SAME TRANSITION out of `L_W` follows (`W.st (e1 + 1) = st (e2 + 1)`),
    which can then be appended to the history (`stage_append`). -/
theorem layer_outcome_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1)))
    (hr : RunPair x W D E x1 e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) := by
  obtain ⟨hlt, -, hout, -, htop⟩ := top_layer_result_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl
    fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW hD hX d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep hbp hr
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  have a1 := l16_hold hW hq1 hl1 d1 e1 hlt hfirst
  have a2 := l16_hold (top_seqOK x) hq2 (top_linv2 x) d2 (d2 + (e1 - d1)) (by omega)
    (fun u h1 h2 => by rw [lR_top]; exact (htop u h1 h2).1)
  have hdn : lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) := congrArg (fun p => p.2.1) hout
  have hfl : lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) := congrArg (fun p => p.2.2.1) hout
  refine ⟨a1, a2, hdn, hfl, ?_⟩
  rw [l16_out hW e1 (a1 e1 (by omega) (Nat.le_refl _)),
    l16_out (top_seqOK x) _ (a2 _ (by omega) (Nat.le_refl _)), lR_top]
  rw [hdn, hfl]

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE CONCRETE DEDICATED MODEL ON THE LIVE SPONGE, THE MODEL DRIVEN BY ITS EXTERNAL INPUTS
    (`ext`, with the message load and settings `g`): left the shared sponge's contracts, the layer's command data
    (`LCmdPre`), the matched completions, the external offer agreement (`EPre`), the branch outcomes before the
    completions (`BPre`) and `RunPair`. -/
theorem top_layer_chain_elive (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (hbp : BPre (WD (liveSponge F) ext) (topW x) d1 d2)
    (hr : RunPair x (WD (liveSponge F) ext) (DD (liveSponge F) ext) (dE ext g) (lxD (liveSponge F) ext) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_ext x busy F hS hO (lxD (liveSponge F) ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom (liveSponge F) ext) _ hK oK hWk fK (WD (liveSponge F) ext) (DD (liveSponge F) ext) (dE ext g)
    (fun t => (dR (liveSponge F) ext t).sc) hW hD (ded_seqE (liveSponge F) ext g) d1 d2 hext hd1 hd2 hn hep hbp hr

end Top

end Sparkle.IP.PQC.Proof.ExtChain

#print axioms Sparkle.IP.PQC.Proof.ExtChain.ded_seqE
#print axioms Sparkle.IP.PQC.Proof.ExtChain.top_seqE
#print axioms Sparkle.IP.PQC.Proof.ExtChain.signpair_of_ext
#print axioms Sparkle.IP.PQC.Proof.ExtChain.top_layer_chain_ext
#print axioms Sparkle.IP.PQC.Proof.ExtChain.top_layer_result_ext
#print axioms Sparkle.IP.PQC.Proof.ExtChain.layer_outcome_ext
#print axioms Sparkle.IP.PQC.Proof.ExtChain.top_layer_chain_elive
