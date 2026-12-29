/-
  IP.PQC.Proof.WinFeed — the forms of 15.21 with `WinPre` replaced by DERIVED facts (notes/pqc/shared-sponge.md,
  section 15.22): the top against a dedicated configuration whose sequencer has the signer wiring (`SeqOK`, `SeqE`),
  whose digest is fed by a feeder of the top's shape (`DFeed`) and whose memories are wired as the top's (`MFeed`),
  with its own keygen `i1` on its own sponge.

  * `KeyPairD`: the key-pairing condition at the load phases, of the same form as DedKeys' `KeyPair` (which is stated
    at paired layer captures): for the load phases with the same index, the two keygens had the same number of port
    `done`s before the two sign starts, and keygen's idle commands are prefix-compatible up to them.
  * `keyeq_ded`: `KeyEq` from `KeyPairD` (DedKeys' `same_key`: the same key generation, keygen states equal up to
    `nrm`). `winpre_ded`: `WinPre W FD (topW x) (topF x) B1 B2` from `EPre` and `KeyPairD` (MemWin's `winpre_of`
    with `top_mfeed`, `top_dfeed`).
  * `dcmdpre_m`, `bpre_ext_m`, `top_layer_chain_m`, `layer_outcome_m`: `dcmdpre_top`, `bpre_ext_f`,
    `top_layer_chain_f`, `layer_outcome_f` with `WinPre` replaced by `MFeed W E (kInAt i1) FD MD` and `KeyPairD` at
    the same bounds as `EPre`. Remaining hypotheses: `EPre`, the dedicated side's `DFeed` / `MFeed` (feeder and memory
    wiring), the key pairing, and those the 15.21 forms already had (`LCmdPre` for the layer forms, `LyOK`, `DigCfg`,
    the sponge contracts and the dedicated wiring).
-/
import IP.PQC.Proof.TopMemFeed
import IP.PQC.Proof.DcmdFeed
import IP.PQC.Proof.DedKeys

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.WinFeed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerRun Sparkle.IP.PQC.Proof.RunHist
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LCmdExt Sparkle.IP.PQC.Proof.LyCount
open Sparkle.IP.PQC.Proof.Bpre8 Sparkle.IP.PQC.Proof.BpreD
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 kI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (SignKey top_kq)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt kState)
open Sparkle.IP.PQC.Proof.KeygenLoc (KCmdPre)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed WinPre)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed KeyEq winpre_of)
open Sparkle.IP.PQC.Proof.TopMemFeed (top_mfeed signkey_of_gkey)
open Sparkle.IP.PQC.Proof.DcmdFeed (dcmdpre_top bpre_ext_f top_layer_chain_f layer_outcome_f)

variable {dom : DomainConfig}

/-- THE KEY PAIRING AT THE LOAD PHASES (the form of DedKeys' `KeyPair`, at the load phases with the same index): the
    two keygens had the same number of port `done`s before the two sign starts, and keygen's idle commands are
    prefix-compatible up to them. -/
def KeyPairD (x : TIn dom) (W : SeqW) (i1 : KIn dom) (B1 B2 : Nat) : Prop :=
  ∀ (k u1 u2 s0' d' s0 d : Nat), (Sparkle.IP.PQC.Proof.DigFeed.ent W B1)[k]? = some u1 →
    (Sparkle.IP.PQC.Proof.DigFeed.ent (topW x) B2)[k]? = some u2 →
    GKey W (kInAt i1) (u1 + 1) s0' d' → SignKey x (u2 + 1) s0 d →
    kndone (kInAt i1) s0' = kndone (kInAt (kI0 x)) s0 ∧ KCmdPre (kInAt i1) (kInAt (kI0 x)) s0' s0

/-- `KeyEq` FROM THE KEY PAIRING: the keys at the load phases with the same index come from the same key generation
    (`same_key`), so they are equal up to `nrm`. -/
theorem keyeq_ded (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (hW : SeqOK W (kInAt i1) x1) (B1 B2 : Nat) (hp : KeyPairD x W i1 B1 B2) :
    KeyEq W (kInAt i1) (topW x) (kInAt (kI0 x)) B1 B2 := by
  intro k u1 u2 s1 d1 s2 d2 h1 h2 g1 g2
  have g2' := signkey_of_gkey x g2
  obtain ⟨hn, hext⟩ := hp k u1 u2 s1 d1 s2 d2 h1 h2 g1 g2'
  rw [kR_top]
  exact Sparkle.IP.PQC.Proof.DedKeys.same_key x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW (u1 + 1) (u2 + 1) s2 d2
    s1 d1 g2' g1 hn hext

/-- `WINPRE` DERIVED for the top vs the dedicated configuration: from `EPre` and the key pairing, with the feeder and
    memory-wiring conditions on the dedicated side (the top's are `top_dfeed`, `top_mfeed`). -/
theorem winpre_ded (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hX : SeqE W D E sc) (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (FD : FdS) (hf : DFeed W E xD FD)
    (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (B1 B2 : Nat) (hep : EPre W E (topW x) (topE x) B1 B2)
    (hkp : KeyPairD x W i1 B1 B2) : WinPre W FD (topW x) (topF x) B1 B2 := by
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  exact winpre_of hW (top_seqOK x) hX (top_seqE x) hf (top_dfeed x) hm (top_mfeed x)
    (fun t h => (hok1.quiet t h).2) (top_kq x busy F hS hO) B1 B2 hep
    (keyeq_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW B1 B2 hkp)

/-- `DCMDPRE` for the top vs the dedicated configuration from `EPre` and the key pairing. -/
theorem dcmdpre_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hX : SeqE W D E sc) (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (hd : DigOK W xD) (FD : FdS)
    (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (B1 B2 : Nat)
    (hep : EPre W E (topW x) (topE x) B1 B2) (hkp : KeyPairD x W i1 B1 B2) :
    DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2 :=
  dcmdpre_top x W (kInAt i1) x1 D E sc hW hX xD hd FD hf B1 B2 hep
    (winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm B1 B2 hep hkp)

/-- `BPre` up to the bounds with `WinPre` derived (`bpre_ext_f`). -/
theorem bpre_ext_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (hkp : KeyPairD x W i1 B1 B2) : BPre W (topW x) B1 B2 :=
  bpre_ext_f x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
    hD hX hly xD SD hdg FD hf B1 B2 hext hep
    (winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm B1 B2 hep hkp)

/-- THE CHAIN with `WinPre` derived (`top_layer_chain_f`). -/
theorem top_layer_chain_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (d1 d2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre W E (topW x) (topE x) d1 d2) (hkp : KeyPairD x W i1 d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_f x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX hly xD SD hdg FD hf d1 d2 hext hd1 hd2 hn hep
    (winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm d1 d2 hep hkp)

/-- THE STAGE OF A LAYER RUN with `WinPre` derived (`layer_outcome_f`). -/
theorem layer_outcome_m (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (hly : LyOK W)
    (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (SD : Svc dom) (hdg : DigCfg F W xD SD)
    (FD : FdS) (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1)))
    (hkp : KeyPairD x W i1 e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_f x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
    sc hW hD hX hly xD SD hdg FD hf d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep
    (winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm e1 (d2 + (e1 - d1)) hep hkp)

end Sparkle.IP.PQC.Proof.WinFeed

#print axioms Sparkle.IP.PQC.Proof.WinFeed.keyeq_ded
#print axioms Sparkle.IP.PQC.Proof.WinFeed.winpre_ded
#print axioms Sparkle.IP.PQC.Proof.WinFeed.dcmdpre_m
#print axioms Sparkle.IP.PQC.Proof.WinFeed.bpre_ext_m
#print axioms Sparkle.IP.PQC.Proof.WinFeed.top_layer_chain_m
#print axioms Sparkle.IP.PQC.Proof.WinFeed.layer_outcome_m
