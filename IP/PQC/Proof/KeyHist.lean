/-
  IP.PQC.Proof.KeyHist — the key pairing at the load phases (`KeyPairD`, WinFeed) DERIVED from the external offers
  (notes/pqc/shared-sponge.md, section 15.23), without the capture-oriented `KeyPair`, without `BPre` and without
  `LCmdPre`.

  1. THE ACCEPTED COMMAND HISTORY AS A FUNCTION OF THE OFFERS (`hL`, `hist_eoff`). `hist W D T` (CmdHist) is a fold
     over the external offer history `eoff W E T` (ExtHist) carrying the idle machine `sgS` (DigFeed: `keyValidR`
     normalized to the next `IDLE`, `seedCntR`): each offer contributes the command the generated lets accept at
     `IDLE` from it (`aAcc` / `aCmd` of ExtHist at state 1, exactly `accepted` / `cmdAt`: the simultaneous seed load
     and command, data masked by its own enable), and nothing if none is accepted (a message-only offer, a refused
     offer). Proof: `nu_eoff` (the machine state at each `IDLE` is `(keyValidR, seedCntR)`), `SeqE` (the lets), and
     outside `IDLE` nothing is accepted (`SeqOK.off`) and nothing is offered.
  2. AT CORRESPONDING LOAD PHASES (`hist_entry`, `histpre_entry`). MemWin's `eoff_entry` + `eq_of_last`: the offer
     histories up to the `k`-th `LD_D` entries are EQUAL under `EPre`; so the accepted histories there are equal
     (`hist_eoff`), and `HistPre` holds up to the entries.
  3. AT THE SIGN STARTS (`hist_sign`, `hist_eq_sign`). From `GKey`'s sign start `s0` (the top's `SignKey`): over
     `s0 + 1 .. u` the sequencer is in sign states, never `IDLE`, so no further command (in particular no sign) is
     accepted and the history at the entry is the history at `s0` followed by the sign-OK command at `s0`. Equal
     histories at the entries therefore give EQUAL histories at the two sign starts, hence the same number of earlier
     accepted signs (`nsign`) and `HistPre` up to `s0 + 1`.
  4. `keypair_gen`: for two `SeqOK` / `SeqDOK` / `SeqE` / `DFeed` configurations with keygen run contracts, `EPre` gives
     at every pair of `k`-th load phases the same number of keygen port `done`s before the two sign starts
     (CmdHist's `kndone_at_sign`) and `KCmdPre` up to them (`kcmdpre_of_hist`). `keypaird_ext`: `KeyPairD` for the top
     vs the dedicated configuration.
  5. THE FORMS: `winpre_k`, `dcmdpre_k`, `top_layer_chain_k`, `layer_outcome_k`: WinFeed's `winpre_ded`, `dcmdpre_m`,
     `top_layer_chain_m`, `layer_outcome_m` with `KeyPairD` removed (the dedicated data wiring `SeqDOK` and, for the
     forms without the layer wiring, `LInv2` of the dedicated layer added as explicit model conditions).
-/
import IP.PQC.Proof.WinFeed

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.KeyHist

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
open Sparkle.IP.PQC.Proof.TopSeqInv (SignKey top_kq inSign_ne)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt kState)
open Sparkle.IP.PQC.Proof.KeygenLoc (KCmdPre kcmdpre_mono)
open Sparkle.IP.PQC.Proof.SpArbiter (Svc acc)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed WinPre ent sgS nuOf nu_eoff eoff_step acc_le compat_of_pre)
open Sparkle.IP.PQC.Proof.TopDigFeed (topF top_dfeed)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed eoff_entry eq_of_last eoff_const)
open Sparkle.IP.PQC.Proof.WinFeed (KeyPairD winpre_ded dcmdpre_m top_layer_chain_m layer_outcome_m)
open Sparkle.IP.PQC.Proof.DedKeys (gkey_of_signkey)

/-! ## 1. The accepted command history as a function of the offers -/

/-- The command accepted at `IDLE` from the offer `e`, in the idle machine state `s` (`keyValidR`, `seedCntR`). -/
def hOut (s : Bool × BitVec 6) (e : EIn) : List Cmd :=
  if aAcc ⟨1#5, s.1, s.2⟩ e then [aCmd ⟨1#5, s.1, s.2⟩ e] else []

/-- The accepted commands of an offer list (a fold carrying `sgS`). -/
def hL : Bool × BitVec 6 → List EIn → List Cmd
  | _, [] => []
  | s, e :: L => hOut s e ++ hL (sgS s e) L

theorem hL_append : ∀ (s : Bool × BitVec 6) (L M : List EIn), hL s (L ++ M) = hL s L ++ hL (L.foldl sgS s) M
  | s, [], M => rfl
  | s, e :: L, M => by
    show hOut s e ++ hL (sgS s e) (L ++ M) = (hOut s e ++ hL (sgS s e) L) ++ _
    rw [hL_append (sgS s e) L M, List.append_assoc]; rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

/-- THE ACCEPTED COMMAND HISTORY IS A FUNCTION OF THE EXTERNAL OFFERS. -/
theorem hist_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) : ∀ T, hist W D T = hL (false, 0#6) (eoff W E T)
  | 0 => rfl
  | T + 1 => by
    rw [hist_succ, eoff_step, hL_append, ← hist_eoff hW he T]
    congr 1
    by_cases h1 : W.st T = 1#5
    · have hn := nu_eoff hW he T
      simp only [nuOf, h1] at hn
      simp only [aIdle, h1, beq_self_eq_true, Bool.true_and]
      cases hp : presented (E T)
      · obtain ⟨c1, c2, c3, c4, -⟩ := not_presented hp
        have ha : accepted W T = false := by
          simp [accepted, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, h1, aClr, aLd, aKg, aKgAny, aSOk, aSNo, aSign,
            aKNo, aIdle, c1, c2, c3, c4]
        simp [ha, hL]
      · simp only [ite_true, ← hn]
        show _ = hOut (W.kv T, sc T) (mask (E T)) ++ []
        have hacc : accepted W T = aAcc ⟨1#5, W.kv T, sc T⟩ (mask (E T)) := by
          simp only [accepted, aAcc, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, h1]; rfl
        have hcmd : cmdAt W D T = aCmd ⟨1#5, W.kv T, sc T⟩ (mask (E T)) := by
          rw [cmd_mask]
          simp only [cmdAt, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, he.dld, he.dbi, h1]
        simp only [hOut, List.append_nil, hacc, hcmd]
    · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hW.off T h1
      have ha : accepted W T = false := by simp [accepted, o1, o2, o3, o4, o5, o6]
      have hi : aIdle (W.st T) = false := by simp [aIdle, h1]
      simp [ha, hi, hL]

/-- The history over a stretch without `IDLE` is constant. -/
theorem hist_const (hW : SeqOK W kx lx) (he : SeqE W D E sc) (a n : Nat)
    (h : ∀ v, a ≤ v → v < a + n → W.st v ≠ 1#5) : hist W D (a + n) = hist W D a := by
  rw [hist_eoff hW he, hist_eoff hW he, eoff_const W E a n h]

end G

/-- Equal histories at `a` / `b` give `HistPre` up to `a` / `b`. -/
theorem histpre_of_eq (W1 : SeqW) (D1 : SeqD) (W2 : SeqW) (D2 : SeqD) (a b : Nat)
    (h : hist W1 D1 a = hist W2 D2 b) : HistPre W1 D1 W2 D2 a b := by
  intro T1 T2 h1 h2
  have p1 : hist W1 D1 T1 <+: hist W1 D1 a := acc_le _ _ h1
  have p2 : hist W2 D2 T2 <+: hist W2 D2 b := acc_le _ _ h2
  exact compat_of_pre p1 p2 (Or.inl (h ▸ List.prefix_refl _))

/-! ## 2. Two configurations: at corresponding load phases and sign starts -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6} {xd1 xd2 : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV} {F1 F2 : FdS}

/-- AT THE `k`-TH LOAD PHASES THE ACCEPTED HISTORIES ARE EQUAL (`EPre` up to the bounds). -/
theorem hist_entry (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (f1 : DFeed W1 E1 xd1 F1) (f2 : DFeed W2 E2 xd2 F2) (B1 B2 : Nat)
    (hep : EPre W1 E1 W2 E2 B1 B2) (k u1 u2 : Nat) (hu1 : (ent W1 B1)[k]? = some u1)
    (hu2 : (ent W2 B2)[k]? = some u2) : hist W1 D1 (u1 + 1) = hist W2 D2 (u2 + 1) := by
  obtain ⟨-, -, aB, P1, c1, hP1, ha1, hb1⟩ := eoff_entry h1 e1 f1 B1 k u1 hu1
  obtain ⟨-, -, bB, P2, c2, hP2, ha2, hb2⟩ := eoff_entry h2 e2 f2 B2 k u2 hu2
  have hL' := eq_of_last (false, 0#6) _ _ P1 P2 c1 c2 k (hep (u1 + 1) (u2 + 1) (by omega) (by omega)) hP1 hP2
    ha1 hb1 ha2 hb2
  rw [hist_eoff h1 e1, hist_eoff h2 e2, hL']

/-- `HistPre` up to the `k`-th load-phase entries. -/
theorem histpre_entry (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (f1 : DFeed W1 E1 xd1 F1) (f2 : DFeed W2 E2 xd2 F2) (B1 B2 : Nat)
    (hep : EPre W1 E1 W2 E2 B1 B2) (k u1 u2 : Nat) (hu1 : (ent W1 B1)[k]? = some u1)
    (hu2 : (ent W2 B2)[k]? = some u2) : HistPre W1 D1 W2 D2 (u1 + 1) (u2 + 1) :=
  histpre_of_eq _ _ _ _ _ _ (hist_entry h1 h2 e1 e2 f1 f2 B1 B2 hep k u1 u2 hu1 hu2)

end Two

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

/-- FROM THE SIGN START TO THE ENTRY no further command is accepted: the history at `u` is the history at the sign
    start `s0` followed by the sign-OK command at `s0`. -/
theorem hist_sign (hW : SeqOK W kx lx) (he : SeqE W D E sc) {kx' : Nat → KInV} {u s0 d : Nat}
    (g : GKey W kx' u s0 d) : hist W D u = hist W D (s0 + 1) ∧ hist W D (s0 + 1) = hist W D s0 ++ [cmdAt W D s0] := by
  obtain ⟨-, hsu, -, hok, hrange, -⟩ := g
  refine ⟨?_, ?_⟩
  · rw [show u = s0 + 1 + (u - (s0 + 1)) by omega]
    exact hist_const hW he (s0 + 1) (u - (s0 + 1)) (fun v a b => (inSign_ne (hrange v (by omega) (by omega))).1)
  · rw [hist_succ]; simp [accepted, hok]

end G

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6}

/-- EQUAL HISTORIES AT THE TWO SIGN STARTS from equal histories at the entries. -/
theorem hist_eq_sign (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) {ka kb : Nat → KInV} {u1 u2 s1 s2 d1 d2 : Nat} (g1 : GKey W1 ka u1 s1 d1)
    (g2 : GKey W2 kb u2 s2 d2) (h : hist W1 D1 u1 = hist W2 D2 u2) :
    hist W1 D1 s1 = hist W2 D2 s2 ∧ hist W1 D1 (s1 + 1) = hist W2 D2 (s2 + 1) := by
  obtain ⟨a1, b1⟩ := hist_sign h1 e1 (D := D1) g1
  obtain ⟨a2, b2⟩ := hist_sign h2 e2 (D := D2) g2
  have hs : hist W1 D1 (s1 + 1) = hist W2 D2 (s2 + 1) := by rw [← a1, ← a2, h]
  refine ⟨?_, hs⟩
  rw [b1, b2] at hs
  exact (List.append_inj' hs rfl).1

/-- THE KEY PAIRING AT THE LOAD PHASES, GENERIC: at the `k`-th load phases (entries `u1 + 1` / `u2 + 1`, key
    histories `GKey`), the same number of keygen port `done`s before the two sign starts and `KCmdPre` up to them,
    from `EPre` alone (plus the wiring of both sides). -/
theorem keypair_gen (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK kx1 F) (ok2 : KRunOK kx2 F)
    (h1 : SeqOK W1 kx1 lx1) (hd1 : SeqDOK W1 D1 kx1) (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx1 t))
    (h2 : SeqOK W2 kx2 lx2) (hd2 : SeqDOK W2 D2 kx2) (hl2 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx2 t))
    (e1 : SeqE W1 D1 E1 sc1) (e2 : SeqE W2 D2 E2 sc2) {xd1 xd2 : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV}
    {F1 F2 : FdS} (f1 : DFeed W1 E1 xd1 F1) (f2 : DFeed W2 E2 xd2 F2) (B1 B2 : Nat)
    (hep : EPre W1 E1 W2 E2 B1 B2) (k u1 u2 s1 d1 s2 d2 : Nat) (hu1 : (ent W1 B1)[k]? = some u1)
    (hu2 : (ent W2 B2)[k]? = some u2) (g1 : GKey W1 kx1 (u1 + 1) s1 d1) (g2 : GKey W2 kx2 (u2 + 1) s2 d2) :
    kndone kx1 s1 = kndone kx2 s2 ∧ KCmdPre kx1 kx2 s1 s2 := by
  have hq1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false := fun t h => (ok2.quiet t h).2
  have he := hist_entry (D1 := D1) (D2 := D2) h1 h2 e1 e2 f1 f2 B1 B2 hep k u1 u2 hu1 hu2
  obtain ⟨hs, hs'⟩ := hist_eq_sign h1 h2 e1 e2 g1 g2 he
  have hn : nsign W1 D1 s1 = nsign W2 D2 s2 := by unfold nsign; rw [hs]
  refine ⟨kndone_at_sign F ok1 ok2 h1 hd1 hl1 h2 hd2 hl2 (s1 + 1) (s2 + 1) (histpre_of_eq _ _ _ _ _ _ hs') s1 s2
    (by omega) (by omega) g1.2.2.2.1 g2.2.2.2.1 hn, ?_⟩
  exact kcmdpre_of_hist h1 hd1 hq1 hl1 h2 hd2 hq2 hl2 s1 s2 (histpre_of_eq _ _ _ _ _ _ hs)

end Two

/-! ## 3. The top vs the dedicated configuration -/

variable {dom : DomainConfig}

/-- `KEYPAIRD` DERIVED for the top vs the dedicated configuration (own keygen `i1` on its own sponge, `SeqOK`,
    `SeqDOK`, `SeqE`, `DFeed`, layer `x1` with `LInv2`) from `EPre` alone: no `KeyPair`, no `BPre`, no `LCmdPre`. -/
theorem keypaird_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t))
    (hX : SeqE W D E sc) (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (FD : FdS) (hf : DFeed W E xD FD)
    (B1 B2 : Nat) (hep : EPre W E (topW x) (topE x) B1 B2) : KeyPairD x W i1 B1 B2 := by
  intro k u1 u2 s0' d' s0 d hu1 hu2 g1 g2
  obtain ⟨hkg, -, hpo, -⟩ := Sparkle.IP.PQC.Proof.TopSeqView.seq_units x
  have ok2 := Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK_of x busy F hS hO (kI0 x) hkg hpo
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  exact keypair_gen F ok1 ok2 hW hD hl1 (top_seqOK x) (top_seqDOK x) (top_linv2 x) hX (top_seqE x) hf (top_dfeed x)
    B1 B2 hep k u1 u2 s0' d' s0 d hu1 hu2 g1 (gkey_of_signkey x g2)

/-- `WINPRE` for the top vs the dedicated configuration from `EPre` alone (`winpre_ded` with `KeyPairD` derived). -/
theorem winpre_k (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t))
    (hX : SeqE W D E sc) (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (FD : FdS) (hf : DFeed W E xD FD)
    (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (B1 B2 : Nat) (hep : EPre W E (topW x) (topE x) B1 B2) :
    WinPre W FD (topW x) (topF x) B1 B2 :=
  winpre_ded x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD FD hf MD hm B1 B2 hep
    (keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf B1 B2 hep)

/-- `DCMDPRE` for the top vs the dedicated configuration from `EPre` alone (`dcmdpre_m` with `KeyPairD` derived). -/
theorem dcmdpre_k (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (x1 : Nat → LInV) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t))
    (hX : SeqE W D E sc) (xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV) (hd : DigOK W xD) (FD : FdS)
    (hf : DFeed W E xD FD) (MD : MS) (hm : MFeed W E (kInAt i1) FD MD) (B1 B2 : Nat)
    (hep : EPre W E (topW x) (topE x) B1 B2) :
    DCmdPre xD (Sparkle.IP.PQC.Proof.DigestStutter.inAt (iD x)) B1 B2 :=
  dcmdpre_m x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hX xD hd FD hf MD hm B1 B2 hep
    (keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf B1 B2 hep)

/-- THE CHAIN with `KeyPairD` derived (`top_layer_chain_m`). Remaining: `EPre`, `LCmdPre` up to the completions, the
    dedicated `DFeed` / `MFeed`, `LyOK`, `DigCfg`, the sponge contracts and the dedicated wiring. -/
theorem top_layer_chain_k (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact top_layer_chain_m x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W
    D E sc hW hD hX hly xD SD hdg FD hf MD hm d1 d2 hext hd1 hd2 hn hep
    (keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf d1 d2 hep)

/-- THE STAGE OF A LAYER RUN with `KeyPairD` derived (`layer_outcome_m`). -/
theorem layer_outcome_k (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact layer_outcome_m x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W
    D E sc hW hD hX hly xD SD hdg FD hf MD hm d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hep
    (keypaird_ext x busy F hS hO i1 S' hS' hO' hW' hF W x1 D E sc hW hD hl1 hX xD FD hf e1 (d2 + (e1 - d1)) hep)

end Sparkle.IP.PQC.Proof.KeyHist

#print axioms Sparkle.IP.PQC.Proof.KeyHist.hist_eoff
#print axioms Sparkle.IP.PQC.Proof.KeyHist.hist_const
#print axioms Sparkle.IP.PQC.Proof.KeyHist.histpre_of_eq
#print axioms Sparkle.IP.PQC.Proof.KeyHist.hist_entry
#print axioms Sparkle.IP.PQC.Proof.KeyHist.histpre_entry
#print axioms Sparkle.IP.PQC.Proof.KeyHist.hist_sign
#print axioms Sparkle.IP.PQC.Proof.KeyHist.hist_eq_sign
#print axioms Sparkle.IP.PQC.Proof.KeyHist.keypair_gen
#print axioms Sparkle.IP.PQC.Proof.KeyHist.keypaird_ext
#print axioms Sparkle.IP.PQC.Proof.KeyHist.winpre_k
#print axioms Sparkle.IP.PQC.Proof.KeyHist.dcmdpre_k
#print axioms Sparkle.IP.PQC.Proof.KeyHist.top_layer_chain_k
#print axioms Sparkle.IP.PQC.Proof.KeyHist.layer_outcome_k
