/-
  IP.PQC.Proof.SignHist — an EXTENDED EVENT HISTORY of a configuration (accepted commands with their data, the sign
  inputs and settings, the layer's commands, the sequencer's branch outcomes, the layer's captures), and `SignPair`,
  `HistPre` and the layer's `LCmdPre` derived from the agreement of two such histories
  (notes/pqc/shared-sponge.md, section 15.14, item 2).

  `CmdHist.hist` records only the commands the sequencer accepts at `IDLE` (with the seed byte and `bIn`); it does not
  contain the message, the sign settings, the layer's command data or what happened during a sign, so `HistPre`
  alone cannot give `SignPair` (which signature a capture belongs to) nor the layer's command agreement. Here
  `xhist W D G lx T` is the list, over the cycles before `T` at which something happens, of the event `XEv`:
  * `cmd`  : the accepted command with its data (`cmdAt`, as in `hist`);
  * `msg`  : a message byte load (`idle && mLoadEn` in the top) with its byte;
  * `set`  : at an accepted sign command (`cmdSignOk` or `cmdSignNo`) the settings latched by the top at `cmdSign`
             (`bDig`, `hIn`, `nTIn`, `attemptCap`);
  * `lcmd` : the layer's idle command as the layer reads it (`lxn`: start, loads, layer, tree, leaf, height, attempt
             cap) — the layer's command data from the sign's data path;
  * `tr`   : a change of the sequencer's state (from, to): every branch taken, including the digest's fail
             (`8 -> 19`), the layer's fail (`16 -> 19`), the copy loop back to the next layer (`17 -> 14`), the
             abort / reject paths (`-> 19`, `19 -> 0`) — so retries and failures are part of the record;
  * `cap`  : a capture of the layer (a keygen word read for a WOTS chain / node).
  `XHistPre` asks the two histories to be prefix-compatible up to the bounds. Derived:
  * `histpre_of_xhist`: `HistPre` (the accepted commands are the `cmd` part, `hist_of_xhist`);
  * `lcmdpre_of_xhist`: `LCmdPre` (the layer's idle commands are the `lcmd` part, `lcmds_of_xhist`);
  * `signpair_of_xhist`: `SignPair`: two paired captures (same rank) are the events closing two EQUAL histories
    (`eq_of_pre_last'`: prefix-compatible lists ending in a capture with the same number of earlier captures), so the
    numbers of accepted sign commands up to them are equal; the sign start of a capture's key is the last accepted
    sign command before it (no command is accepted in the sign states, `nsign_key`), so the sign starts have the same
    rank. Sign commands with no capture (a digest fail, a layer fail, a rejected sign) are counted like the others.
  * `top_layer_chain_xhist` / `top_layer_result_xhist`: the top's layer against the dedicated configuration with
    `LCmdPre`, `HistPre` and `SignPair` replaced by the single hypothesis `XHistPre`; `top_layer_chain_xlive`: the
    same for the concrete dedicated model on the live sponge (DedLive).
  NOT derived: FORS's / the digest's command agreement (`FCmdPre`, `DCmdPre`): the abstract configuration has no FORS
  or digest; `XHistPre` itself (a statement about the environment driving both configurations and about their
  outcomes).
-/
import IP.PQC.Proof.DedLive

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SignHist

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.LayerChain (lIsCmd lcmds lncap lncap_succ LCmdPre)
open Sparkle.IP.PQC.Proof.LayerSim (lxn)
open Sparkle.IP.PQC.Proof.LayerKRead (lCap)

/-- The sign inputs and settings of a configuration: the accepted message byte loads and the settings presented with
    a sign command. -/
structure SgD where
  mLd : Nat → Bool
  mB : Nat → BitVec 8
  bD : Nat → BitVec 5
  h : Nat → BitVec 5
  nT : Nat → BitVec 5
  cap : Nat → BitVec 33

/-- One event of the extended history (see the header). -/
structure XEv where
  cmd : Option Cmd
  msg : Option (BitVec 8)
  set : Option (BitVec 5 × BitVec 5 × BitVec 5 × BitVec 33)
  lcmd : Option LInV
  tr : Option (BitVec 5 × BitVec 5)
  cap : Bool

/-- Something happens at `t`. -/
def xact (W : SeqW) (G : SgD) (lx : Nat → LInV) (t : Nat) : Bool :=
  accepted W t || G.mLd t || lIsCmd (LR lx t) (lx t) || (W.st (t + 1) != W.st t) || lCap (LR lx t)

/-- The event at `t`. -/
def xev (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) (t : Nat) : XEv :=
  ⟨if accepted W t then some (cmdAt W D t) else none,
   if G.mLd t then some (G.mB t) else none,
   if (W.cSOk t || W.cSNo t) then some (G.bD t, G.h t, G.nT t, G.cap t) else none,
   if lIsCmd (LR lx t) (lx t) then some (lxn (LR lx t) (lx t)) else none,
   if (W.st (t + 1) != W.st t) then some (W.st t, W.st (t + 1)) else none,
   lCap (LR lx t)⟩

/-- THE EXTENDED HISTORY before `T`. -/
def xhist (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) (T : Nat) : List XEv := acc (xact W G lx) (xev W D G lx) 0 T

/-- The two extended histories are prefix-compatible up to the bounds. -/
def XHistPre (W1 : SeqW) (D1 : SeqD) (G1 : SgD) (lx1 : Nat → LInV) (W2 : SeqW) (D2 : SeqD) (G2 : SgD)
    (lx2 : Nat → LInV) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → xhist W1 D1 G1 lx1 T1 <+: xhist W2 D2 G2 lx2 T2 ∨
    xhist W2 D2 G2 lx2 T2 <+: xhist W1 D1 G1 lx1 T1

theorem xhistpre_mono {W1 W2 : SeqW} {D1 D2 : SeqD} {G1 G2 : SgD} {lx1 lx2 : Nat → LInV} {B1 B2 C1 C2 : Nat}
    (h : XHistPre W1 D1 G1 lx1 W2 D2 G2 lx2 B1 B2) (h1 : C1 ≤ B1) (h2 : C2 ≤ B2) :
    XHistPre W1 D1 G1 lx1 W2 D2 G2 lx2 C1 C2 :=
  fun T1 T2 a b => h T1 T2 (by omega) (by omega)

/-! ## Projections -/

theorem filterMap_acc {α β : Type} (p q : Nat → Bool) (v : Nat → α) (w : Nat → β) (g : α → Option β) (a : Nat)
    (hq : ∀ t, q t = true → p t = true) (hg : ∀ t, p t = true → g (v t) = if q t then some (w t) else none) :
    ∀ n, (acc p v a n).filterMap g = acc q w a n
  | 0 => rfl
  | n + 1 => by
    rw [acc_succ, acc_succ, List.filterMap_append, filterMap_acc p q v w g a hq hg n]
    congr 1
    cases hp : p (a + n)
    · have : q (a + n) = false := by cases c : q (a + n); rfl; rw [hq _ c] at hp; exact absurd hp (by decide)
      simp [this]
    · have e := hg _ hp
      cases c : q (a + n) <;> simp [c] at e ⊢ <;> simp [e]

theorem prefix_filterMap {α β : Type} (g : α → Option β) {L1 L2 : List α} (h : L1 <+: L2) :
    L1.filterMap g <+: L2.filterMap g := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.filterMap g, by rw [List.filterMap_append]⟩

/-- The accepted command history is the `cmd` part of the extended history. -/
theorem hist_of_xhist (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) (T : Nat) :
    hist W D T = (xhist W D G lx T).filterMap XEv.cmd := by
  unfold hist xhist
  refine (filterMap_acc (xact W G lx) (accepted W) (xev W D G lx) (cmdAt W D) XEv.cmd 0 (fun t h => ?_)
    (fun t _ => rfl) T).symm
  simp [xact, h]

/-- The layer's idle commands are the `lcmd` part of the extended history. -/
theorem lcmds_of_xhist (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) (T : Nat) :
    lcmds lx T = (xhist W D G lx T).filterMap XEv.lcmd := by
  unfold lcmds xhist
  refine (filterMap_acc (xact W G lx) (fun t => lIsCmd (LR lx t) (lx t)) (xev W D G lx)
    (fun t => lxn (LR lx t) (lx t)) XEv.lcmd 0 (fun t h => ?_) (fun t _ => rfl) T).symm
  simp [xact, h]

/-- `XHistPre` GIVES `HistPre` (same bounds). -/
theorem histpre_of_xhist {W1 W2 : SeqW} {D1 D2 : SeqD} {G1 G2 : SgD} {lx1 lx2 : Nat → LInV} {B1 B2 : Nat}
    (h : XHistPre W1 D1 G1 lx1 W2 D2 G2 lx2 B1 B2) : HistPre W1 D1 W2 D2 B1 B2 := by
  intro T1 T2 a b
  rw [hist_of_xhist W1 D1 G1 lx1, hist_of_xhist W2 D2 G2 lx2]
  rcases h T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

/-- `XHistPre` GIVES THE LAYER'S COMMAND AGREEMENT `LCmdPre` (same bounds). -/
theorem lcmdpre_of_xhist {W1 W2 : SeqW} {D1 D2 : SeqD} {G1 G2 : SgD} {lx1 lx2 : Nat → LInV} {B1 B2 : Nat}
    (h : XHistPre W1 D1 G1 lx1 W2 D2 G2 lx2 B1 B2) : LCmdPre lx1 lx2 B1 B2 := by
  intro T1 T2 a b
  rw [lcmds_of_xhist W1 D1 G1 lx1, lcmds_of_xhist W2 D2 G2 lx2]
  rcases h T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

/-! ## Counting -/

theorem xhist_succ (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) (T : Nat) :
    xhist W D G lx (T + 1) = xhist W D G lx T ++ (if xact W G lx T then [xev W D G lx T] else []) := by
  unfold xhist; rw [acc_succ, Nat.zero_add]

/-- The number of capture events is the number of captures. -/
theorem ncap_xhist (W : SeqW) (D : SeqD) (G : SgD) (lx : Nat → LInV) :
    ∀ T, ((xhist W D G lx T).filter (·.cap)).length = lncap lx T
  | 0 => rfl
  | T + 1 => by
    rw [xhist_succ, lncap_succ, List.filter_append, List.length_append, ncap_xhist W D G lx T]
    congr 1
    cases hc : lCap (LR lx T)
    · cases xact W G lx T <;> simp [xev, hc]
    · have : xact W G lx T = true := by simp [xact, hc]
      simp [this, xev, hc]

theorem nsign_succ (W : SeqW) (D : SeqD) (T : Nat) :
    nsign W D (T + 1) = nsign W D T + (if W.cSOk T then 1 else 0) := by
  unfold nsign
  rw [hist_succ, List.filter_append, List.length_append]
  congr 1
  cases hs : W.cSOk T
  · cases accepted W T <;> simp [cmdAt, hs]
  · have : accepted W T = true := by simp [accepted, hs]
    simp [this, cmdAt, hs]

theorem nsign_const (W : SeqW) (D : SeqD) (a : Nat) (h : ∀ v, a ≤ v → W.cSOk v = false) :
    ∀ k, nsign W D (a + k) = nsign W D a
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, nsign_succ, nsign_const W D a h k, h _ (by omega)]; rfl

/-- THE SIGN START OF A CAPTURE'S KEY IS THE LAST ACCEPTED SIGN COMMAND BEFORE IT: for a key history `GKey` of `u`,
    the number of accepted sign commands up to `u` (inclusive) is the number before `s0`, plus one. -/
theorem nsign_key {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (hW : SeqOK W kx lx) (D : SeqD) {u s0 d : Nat}
    (hk : GKey W kx u s0 d) : nsign W D (u + 1) = nsign W D s0 + 1 := by
  obtain ⟨-, hsu, -, hok, hin, -⟩ := hk
  have h1 : nsign W D (s0 + 1) = nsign W D s0 + 1 := by rw [nsign_succ, hok]; rfl
  have hoff : ∀ v, s0 + 1 ≤ v → v < u + 1 → W.cSOk v = false := fun v a b => by
    have hi := hin v (by omega) (by omega)
    have : W.st v ≠ 1#5 := fun e => by
      rw [e] at hi; exact absurd hi.1 (by decide)
    exact (hW.off v this).2.2.1
  have key : ∀ k, s0 + 1 + k ≤ u + 1 → nsign W D (s0 + 1 + k) = nsign W D (s0 + 1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      rw [← Nat.add_assoc, nsign_succ, ih (by omega), hoff _ (by omega) (by omega)]; rfl
  have := key (u - s0) (by omega)
  rw [show s0 + 1 + (u - s0) = u + 1 by omega] at this
  rw [this, h1]

/-- Prefix-compatible lists, each closed by an event with the property `P`, with the same number of earlier `P`
    events, are equal. -/
theorem eq_of_pre_last' {α : Type} (P : α → Bool) (L1 L2 : List α) (a b : α) (ha : P a = true)
    (hn : (L1.filter P).length = (L2.filter P).length) (h : L1 ++ [a] <+: L2 ++ [b]) : L1 ++ [a] = L2 ++ [b] := by
  have hle := h.length_le
  simp only [List.length_append, List.length_singleton] at hle
  rcases Nat.lt_or_ge L1.length L2.length with hlt | hge
  · exfalso
    have e := List.prefix_iff_eq_take.mp h
    rw [List.take_append_of_le_length (by simp; omega)] at e
    have hp : L1 ++ [a] <+: L2 := e ▸ List.take_prefix _ _
    have := (hp.filter P).length_le
    simp [List.filter_append, ha] at this
    omega
  · exact h.eq_of_length (by simp; omega)

/-! ## `SignPair` -/

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 tSeq)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (lState lInAt)
open Sparkle.IP.PQC.Proof.TopSeqInv (TopKey)
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- The top's sign inputs and settings: the message load `idle && mLoadEn` with `loadData`; `bDig`, `hIn`, `nTIn`,
    `attemptCap` (latched by the top at `cmdSign`). -/
noncomputable def topG (x : TIn dom) : SgD :=
  ⟨fun t => (tSeq x).idle.val t && x.mLoadEn.val t, fun t => x.loadData.val t, fun t => x.bDig.val t,
   fun t => x.hIn.val t, fun t => x.nTIn.val t, fun t => x.attemptCap.val t⟩

/-- `SignPair` FROM THE EXTENDED HISTORY: if the dedicated configuration (`SeqOK`) and the top have prefix-compatible
    extended histories up to `D1` / `D2`, the paired captures belong to sign starts with the same number of earlier
    accepted sign commands. -/
theorem signpair_of_xhist (x : TIn dom) (W : SeqW) (D : SeqD) (G : SgD) (i1 : KIn dom) (x1 : Nat → LInV)
    (hW : SeqOK W (kInAt i1) x1) (D1 D2 : Nat)
    (hx : XHistPre W D G x1 (topW x) (topD x) (topG x) (lInAt (lI0 x)) D1 D2) :
    SignPair x W D i1 x1 D1 D2 := by
  intro t1 t2 s0 d s0' d' h1 h2 c1 c2 hn ha htk hk'
  have c2' : lCap (LR (lInAt (lI0 x)) t2) = true := by
    show lCap (Sparkle.IP.PQC.Proof.LayerChain.R (lInAt (lI0 x)) t2) = true
    rw [show Sparkle.IP.PQC.Proof.LayerChain.R (lInAt (lI0 x)) t2 = lState (lI0 x) t2 from
      Sparkle.IP.PQC.Proof.TopLayerInv.l_R _ t2]
    exact c2
  have a1 : xact W G x1 t1 = true := by simp [xact, c1]
  have a2 : xact (topW x) (topG x) (lInAt (lI0 x)) t2 = true := by simp [xact, c2']
  have e1 := xhist_succ W D G x1 t1
  have e2 := xhist_succ (topW x) (topD x) (topG x) (lInAt (lI0 x)) t2
  simp only [a1, ↓reduceIte] at e1
  simp only [a2, ↓reduceIte] at e2
  have p1 : (xev W D G x1 t1).cap = true := c1
  have p2 : (xev (topW x) (topD x) (topG x) (lInAt (lI0 x)) t2).cap = true := c2'
  have hc : ((xhist W D G x1 t1).filter (·.cap)).length =
      ((xhist (topW x) (topD x) (topG x) (lInAt (lI0 x)) t2).filter (·.cap)).length := by
    rw [ncap_xhist, ncap_xhist]; exact hn
  have heq : xhist W D G x1 (t1 + 1) = xhist (topW x) (topD x) (topG x) (lInAt (lI0 x)) (t2 + 1) := by
    rcases hx (t1 + 1) (t2 + 1) h1 h2 with e | e
    · rw [e1, e2] at e ⊢; exact eq_of_pre_last' _ _ _ _ _ p1 hc e
    · rw [e1, e2] at e ⊢; exact (eq_of_pre_last' _ _ _ _ _ p2 hc.symm e).symm
  have hs : nsign W D (t1 + 1) = nsign (topW x) (topD x) (t2 + 1) := by
    unfold nsign; rw [hist_of_xhist W D G x1, hist_of_xhist (topW x) (topD x) (topG x) (lInAt (lI0 x)), heq]
  have k1 := nsign_key hW D hk'
  have k2 := nsign_key (top_seqOK x) (topD x) (Sparkle.IP.PQC.Proof.DedKeys.gkey_of_signkey x htk.1)
  omega

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE DEDICATED CONFIGURATION, every comparison hypothesis from ONE extended history:
    `top_layer_chain_hist` with `LCmdPre`, `HistPre` and `SignPair` replaced by `XHistPre` up to the cycles after the
    completions. -/
theorem top_layer_chain_xhist (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (G : SgD) (hW : SeqOK W (kInAt i1) x1) (hD : SeqDOK W D (kInAt i1)) (d1 d2 : Nat)
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hx : XHistPre W D G x1 (topW x) (topD x) (topG x) (lInAt (lI0 x)) (d1 + 1) (d2 + 1)) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  have hx' := xhistpre_mono hx (Nat.le_succ d1) (Nat.le_succ d2)
  exact top_layer_chain_hist x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW'
    hF W D hW hD d1 d2 (lcmdpre_of_xhist hx) hd1 hd2 hn (histpre_of_xhist hx')
    (signpair_of_xhist x W D G i1 x1 hW d1 d2 hx')

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerSplit in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION from one extended history (`top_layer_result_hist`
    with `LCmdPre`, `HistPre`, `SignPair` replaced by `XHistPre` up to the result cycles). -/
theorem top_layer_result_xhist (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (G : SgD) (hW : SeqOK W (kInAt i1) x1) (hD : SeqDOK W D (kInAt i1)) (d1 d2 e1 : Nat)
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hx : XHistPre W D G x1 (topW x) (topD x) (topG x) (lInAt (lI0 x)) e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) := by
  have hpre := xhistpre_mono (C1 := d1 + 1) (C2 := d2 + 1) hx (by omega) (by omega)
  exact top_layer_result_hist x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO'
    hW' hF W D hW hD d1 d2 e1 (lcmdpre_of_xhist hpre) hd1 hd2 hn hde hidle hfirst hlast (histpre_of_xhist hx)
    (signpair_of_xhist x W D G i1 x1 hW _ _ hx)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE CONCRETE DEDICATED MODEL ON THE LIVE SPONGE, from one extended history: left only the
    shared sponge's contracts, the matched completions and `XHistPre` (the model's sign inputs `G` are free: the
    model does not model the message path). -/
theorem top_layer_chain_xlive (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (G : SgD) (d1 d2 : Nat)
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hx : XHistPre (WD (liveSponge F) ext) (DD (liveSponge F) ext) G (lxD (liveSponge F) ext) (topW x) (topD x)
      (topG x) (lInAt (lI0 x)) (d1 + 1) (d2 + 1)) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_xhist x busy F hS hO (lxD (liveSponge F) ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom (liveSponge F) ext) _ hK oK hWk fK (WD (liveSponge F) ext) (DD (liveSponge F) ext) G hW hD d1 d2 hd1 hd2
    hn hx

end Top

end Sparkle.IP.PQC.Proof.SignHist

#print axioms Sparkle.IP.PQC.Proof.SignHist.filterMap_acc
#print axioms Sparkle.IP.PQC.Proof.SignHist.hist_of_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.lcmds_of_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.histpre_of_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.lcmdpre_of_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.ncap_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.nsign_key
#print axioms Sparkle.IP.PQC.Proof.SignHist.eq_of_pre_last'
#print axioms Sparkle.IP.PQC.Proof.SignHist.signpair_of_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.top_layer_chain_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.top_layer_result_xhist
#print axioms Sparkle.IP.PQC.Proof.SignHist.top_layer_chain_xlive
