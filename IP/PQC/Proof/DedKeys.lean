/-
  IP.PQC.Proof.DedKeys — `OtherKeys` DISCHARGED for a dedicated configuration with the signer sequencer's wiring
  (notes/pqc/shared-sponge.md, section 15.12; 15.11's remaining per-capture keygen read obligation).

  `OtherKeys x x1 D1 D2` (TopSeqInv) concludes that each capture of the other configuration's layer `x1`, paired with a
  capture of the top's layer (same rank, same address), returns the kept word of the TOP's key for it. Here the other
  configuration is the dedicated one of SeqGen.lean: a dedicated keygen circuit `i1` on its own sponge (`KDedWired`),
  the layer run `x1` (on its own sponges), and a sequencer `W` with the top's wiring (`SeqOK W (kInAt i1) x1`).
  The derivation (no generation correspondence is assumed from the capture rank):
  1. the dedicated side's own kept word (`g_cap_key`): its capture at `t1` reads `kWord` of ITS keygen's state at `d'`,
     the last keygen completion before ITS sign start `s0'` (read wiring, latency `kdR`, non-conflict, keygen held);
  2. the top's capture at `t2` reads `kWord` of the top keygen's state at `d` (`TopKey x t2 s0 d`; `top_cap_key`);
  3. each completion is three cycles after a keygen port `done` (`g_key_port`: `d = p + 3`, `d' = p' + 3`) and the
     number of keygen port `done`s before each sign start is the number before `p` / `p'` plus one;
  4. hypothesis `KeyPair` (about the two sign starts and the keygen histories before them): the two configurations had
     the same number of keygen port `done`s before the paired sign starts `s0'` / `s0`, and keygen's idle commands are
     prefix-compatible up to them (`KCmdPre`, localized: nothing after the sign starts is compared);
  5. so `p'` / `p` are keygen port `done`s of the same rank, and `k_result_loc` (stretch `k = 2`, from `g_key_port`)
     gives the two keygen states at `d'` / `d` equal up to `nrm`: the same key generation, the same kept banks and `bR`,
     hence the same `kWord` at the common address.
  `ded_otherkeys`: `OtherKeys` from `SeqOK` + `KeyPair`. `top_layer_chain_ded`, `top_layer_result_ded`: the top's layer
  against the dedicated configuration with `OtherKeys` replaced by those.
-/
import IP.PQC.Proof.SeqGen

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DedKeys

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.TopSeqView Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (st kg_done TopKey SignKey OtherKeys kWord kWord_nrm top_kq top_layer_chain_seq
  top_layer_result_seq)
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt LSt LInV)
open Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.KeygenLoc (KCmdPre k_result_loc)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter

variable {dom : DomainConfig}

noncomputable section

/-- The top's key history in the abstract form. -/
theorem gkey_of_signkey (x : TIn dom) {u s0 d : Nat} (h : SignKey x u s0 d) :
    GKey (topW x) (kInAt (kI0 x)) u s0 d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, by rw [kR_top, ← kg_done]; exact a7, by rw [kR_top]; exact a8, a9⟩

/-- THE HYPOTHESIS ON THE SIGN STARTS AND THE KEYGEN HISTORIES BEFORE THEM: for every capture `t1 < D1` of the
    dedicated layer paired with a capture `t2 < D2` of the top's layer (same rank, same address), with the top's key
    history `TopKey x t2 s0 d` and the dedicated one `GKey W (kInAt i1) t1 s0' d'`, the two keygens had the same number
    of port `done`s before the two sign starts, and their idle commands are prefix-compatible up to the sign starts. -/
def KeyPair (x : TIn dom) (W : SeqW) (i1 : KIn dom) (x1 : Nat → LInV) (D1 D2 : Nat) : Prop :=
  ∀ t1 t2 s0 d s0' d', t1 < D1 → t2 < D2 →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR x1 t1) = true →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t2) = true →
    Sparkle.IP.PQC.Proof.LayerChain.lncap x1 t1 = Sparkle.IP.PQC.Proof.LayerChain.lncap (lInAt (lI0 x)) t2 →
    Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR x1 t1) = Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2) →
    TopKey x t2 s0 d → GKey W (kInAt i1) t1 s0' d' →
    kndone (kInAt i1) s0' = kndone (kInAt (kI0 x)) s0 ∧ KCmdPre (kInAt i1) (kInAt (kI0 x)) s0' s0

theorem keypair_mono (x : TIn dom) (W : SeqW) (i1 : KIn dom) (x1 : Nat → LInV) (D1 D2 D1' D2' : Nat)
    (h1 : D1' ≤ D1) (h2 : D2' ≤ D2) (h : KeyPair x W i1 x1 D1 D2) : KeyPair x W i1 x1 D1' D2' :=
  fun t1 t2 s0 d s0' d' a b => h t1 t2 s0 d s0' d' (by omega) (by omega)

/-- THE SAME KEY GENERATION (step 5 of the header): two key histories whose sign starts are preceded by the same
    number of keygen port `done`s, with keygen commands prefix-compatible up to the sign starts, end at keygen states
    equal up to `nrm` (kept banks, `bR`, idle). -/
theorem same_key (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (hW : SeqOK W (kInAt i1) x1)
    (t1 t2 s0 d s0' d' : Nat) (hk : SignKey x t2 s0 d) (hk' : GKey W (kInAt i1) t1 s0' d')
    (hn : kndone (kInAt i1) s0' = kndone (kInAt (kI0 x)) s0) (hext : KCmdPre (kInAt i1) (kInAt (kI0 x)) s0' s0) :
    nrm (KR (kInAt i1) d') = nrm (kState (kI0 x) d) := by
  obtain ⟨hkg, -, hp, -⟩ := seq_units x
  have hok2 := Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK_of x busy F hS hO (kI0 x) hkg hp
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (KR (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false := top_kq x busy F hS hO
  obtain ⟨p, hdp, hpd, -, hc⟩ := g_key_port (top_seqOK x) hq2 t2 s0 d (gkey_of_signkey x hk)
  obtain ⟨p', hdp', hpd', hstr', hc'⟩ := g_key_port hW hq1 t1 s0' d' hk'
  have hnp : kndone (kInAt i1) p' = kndone (kInAt (kI0 x)) p := by omega
  have H := k_result_loc (kI0 x) F hok2 i1 S' hS' hO' hW' hF s0' s0 hext p' p (by have := hk'.1; omega)
    (by have := hk.1; omega) hpd' hpd hnp 2 (fun j hj => by rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact hstr' j hj)
  have e := H.1.1
  rw [show p' + 1 + 2 = d' by omega, show p + 1 + 2 = d by omega] at e
  rw [kR_dedR]; exact e
where
  kR_dedR : KR (kInAt i1) d' = kState i1 d' := Sparkle.IP.PQC.Proof.TopKeygenChain.k_R _ _

/-- `OtherKeys` DISCHARGED: for the dedicated configuration (`SeqOK` wiring, dedicated keygen `i1` on its own sponge,
    layer run `x1` with `LInv2`), every capture paired with a top capture returns the kept word of the top's key for
    it, given `KeyPair` (the same number of keygen port `done`s before the paired sign starts and keygen commands
    prefix-compatible up to them). -/
theorem ded_otherkeys (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (hW : SeqOK W (kInAt i1) x1)
    (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t)) (D1 D2 : Nat) (hp : KeyPair x W i1 x1 D1 D2) :
    OtherKeys x x1 D1 D2 := by
  intro t1 t2 s0 d h1 h2 c1 c2 hn ha htk
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  obtain ⟨s0', d', hk', -, hw', -⟩ := g_cap_key hW hq1 hl1 t1 c1
  obtain ⟨hnd, hext⟩ := hp t1 t2 s0 d s0' d' h1 h2 c1 c2 hn ha htk hk'
  have e := same_key x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW t1 t2 s0 d s0' d' htk.1 hk' hnd hext
  rw [hw', ← kWord_nrm, e, kWord_nrm]
  exact congrArg _ ha

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE DEDICATED CONFIGURATION, with the per-capture keygen reads discharged on BOTH sides:
    `top_layer_chain_seq` with `OtherKeys` derived (`ded_otherkeys`). Left as hypotheses: the sponge contracts, the
    dedicated wiring (`LDedWired`, `KDedWired`, `SeqOK`), the layer's command prefix up to the completions
    (`LCmdPre`), and `KeyPair` (sign starts and keygen histories). -/
theorem top_layer_chain_ded (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ (W : SeqW), SeqOK W (kInAt i1) x1 →
      ∀ d1 d2, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      KeyPair x W i1 x1 d1 d2 →
        LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
        lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W hW d1 d2 hext hd1 hd2 hn hp
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact top_layer_chain_seq x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN d1 d2 hext hd1 hd2
    hn (ded_otherkeys x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW hl1 d1 d2 hp)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION (as `top_layer_chain_ded`, for `top_layer_result_seq`). -/
theorem top_layer_result_ded (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ (W : SeqW), SeqOK W (kInAt i1) x1 →
      ∀ d1 d2 e1, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      d1 < e1 → lr_stR (R x1 e1) = 0#5 → (∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5) →
      (∀ u, d1 < u → u < e1 → lDn (x1 u) = false) → KeyPair x W i1 x1 e1 (d2 + (e1 - d1)) →
        d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
        (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W hW d1 d2 e1 hext hd1 hd2 hn hde
    hidle hfirst hlast hp
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact top_layer_result_seq x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN d1 d2 e1 hext hd1
    hd2 hn hde hidle hfirst hlast (ded_otherkeys x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW hl1 e1 (d2 + (e1 - d1)) hp)

end

end Sparkle.IP.PQC.Proof.DedKeys

#print axioms Sparkle.IP.PQC.Proof.DedKeys.gkey_of_signkey
#print axioms Sparkle.IP.PQC.Proof.DedKeys.same_key
#print axioms Sparkle.IP.PQC.Proof.DedKeys.ded_otherkeys
#print axioms Sparkle.IP.PQC.Proof.DedKeys.top_layer_chain_ded
#print axioms Sparkle.IP.PQC.Proof.DedKeys.top_layer_result_ded
