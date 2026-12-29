/-
  IP.PQC.Proof.RunHist — the sequencer histories EQUAL at every layer-run boundary, by an induction over the layer
  runs; the layer's done / fail part of `BPre` discharged (notes/pqc/shared-sponge.md, section 15.18).

  For the dedicated configuration (layer `x1`, keygen `i1`, sequencer `W`) and the top, with `LCmdPre`, `EPre` and
  the two remaining parts of the branch outcomes, `BPre8` (the digest's found / fail at `D_W`) and `BPre17` (the
  last-layer flag at `CP_L`), up to the bounds `B1` / `B2`:
  1. THE SHAPE OF A LAYER RUN IN THE SEQUENCER (`run_shape`, any configuration with `SeqOK`): the `k`-th transition
     out of `L_W` at `c` has an entry `u < c` (`L_S -> L_W`) with the sequencer in `L_W` over `u + 1 .. c`; the
     layer is idle at `u` and takes `start` there, is busy over `u + 1 .. c - 1` (an idle cycle inside would show
     `done` / `fail`, `first_idle_out`, and the sequencer would leave `L_W` earlier) and is idle at `c`.
     `idle_gap`: between the previous transition out of `L_W` (or reset) and the next entry the layer stays idle
     (the sequencer passes `L_S` only on the way into `L_W`), so no completion: the completion counts `lnd` at the
     run entries are those at the previous exits.
  2. THE INDUCTION OVER THE RUNS (`runs_align`, strong induction on the run index `k`): at the `k`-th transitions out
     of `L_W` (`c1 < B1`, `c2 < B2`):
     - the outcome lists `boutS 16` before them are equal (induction hypothesis), so `BPre16` holds up to `c1` /
       `c2` (`bpreS_of_exits`), so with `BPre8` / `BPre17` the histories are compatible up to `c1` / `c2`
       (`shist_pre3`), so `BPre` up to there, so `LKAgree` up to there (`lka_ext`: `RunPair`, `SignPair`, `KeyPair`,
       `OtherKeys`, `top_lkagree`);
     - the completion counts at the run entries are equal (previous exits + `idle_gap`, or reset);
     - `LayerRun.l_run_out`: the same layer `done` / `fail` (all of `lOutR`) at `c1` / `c2` and equal `lnd`;
     - so the same transition out of `L_W` (`l16_out`), appended: equal `boutS 16` just after the transition.
     Failed runs and runs without captures are included.
  3. `bpre16_ext`: `BPre16` up to the bounds; `bpre_ext`: `BPre` up to the bounds from `BPre8` + `BPre17`.
     `shist_runs`: at every pair of corresponding runs (`k`-th transitions out of `L_W` below the bounds): the
     histories are EQUAL at the run entries `u1` / `u2` and just after them, stay unchanged while waiting in `L_W`,
     are equal just before the exits `c1` / `c2`, the layer's `done` / `fail` agree there, the transition is the
     same, and the histories are equal at the next boundary `c1 + 1` / `c2 + 1`; equal `nrun` and `lnd`.
  4. The chain / outcome / live-model theorems with `BPre` replaced by `BPre8` + `BPre17`.
  NOT DONE here (still open): `BPre8` (the model leaves the digest free), `BPre17` (`lyR == 2` in the top, the free
  `ly2` in the model), `LCmdPre` (the layer's command data), `FCmdPre` / `DCmdPre`, the dedicated `CopySeq` / `RD`,
  the dedicated data path, a concrete layer request, liveness, `F`.
-/
import IP.PQC.Proof.LCmdExt
import IP.PQC.Proof.BoutSplit
import IP.PQC.Proof.LayerRun

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.RunHist

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.LayerResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.BoutSplit Sparkle.IP.PQC.Proof.LayerRun Sparkle.IP.PQC.Proof.RunAlign
open Sparkle.IP.PQC.Proof.LCmdExt

/-! ## 1. The shape of a layer run in the sequencer -/

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem out16_ne {d f : Bool} (h : out16 d f ≠ 16#5) : d = true ∨ f = true := by
  cases d <;> cases f <;> simp_all [out16]

theorem out16_of {d f : Bool} (h : d = true ∨ f = true) : out16 d f ≠ 16#5 := by
  revert h; cases d <;> cases f <;> decide

theorem isOut16 {c : Nat} (hc : isOutS 16#5 W c = true) : W.st c = 16#5 ∧ W.st (c + 1) ≠ 16#5 := by
  simp only [isOutS, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  exact ⟨hc.1, fun e => hc.2 (e.trans hc.1.symm)⟩

/-- The layer is idle at a transition out of `L_W` (`done` or `fail` is set). -/
theorem exit_idle (h : SeqOK W kx lx) (hl : ∀ t, LInv2 (LR lx t)) {c : Nat} (hc : isOutS 16#5 W c = true) :
    lr_stR (LR lx c) = 0#5 := by
  obtain ⟨a, b⟩ := isOut16 hc
  rw [l16_out h c a] at b
  rcases out16_ne b with d | f
  · exact (hl c).lD d
  · exact Sparkle.IP.PQC.Proof.TopSeqInv.l_fail_run lx c f

/-- THE SHAPE OF A LAYER RUN: the entry `u` of the run that ends with the transition out of `L_W` at `c`; the layer
    is idle and takes `start` at `u`, is busy over `u + 1 .. c - 1` and idle at `c`. -/
theorem run_shape (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, LInv2 (LR lx t)) {c : Nat} (hc : isOutS 16#5 W c = true) :
    ∃ u, u < c ∧ W.st u = 15#5 ∧ (∀ v, u < v → v ≤ c → W.st v = 16#5) ∧ lr_stR (LR lx u) = 0#5 ∧
      (lx u).start = true ∧ (∀ t, u < t → t < c → lr_stR (LR lx t) ≠ 0#5) ∧ lr_stR (LR lx c) = 0#5 := by
  obtain ⟨h16, hne⟩ := isOut16 hc
  obtain ⟨u, hu, a, b, r⟩ := enter16 h c h16
  have i0 : lr_stR (LR lx u) = 0#5 := Classical.byContradiction fun c' => by
    have := (g_inv h hq hl u).2 c'; rw [a] at this; exact absurd this (by decide)
  have hs : (lx u).start = true := by rw [h.lst u, a]; rfl
  refine ⟨u, hu, a, r, i0, hs, ?_, exit_idle h hl hc⟩
  have key : ∀ k, u + 1 + k < c → lr_stR (LR lx (u + 1 + k)) ≠ 0#5 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : lr_stR (LR lx (u + 1)) = 1#5 := st_start _ _ i0 hs
      rw [show u + 1 + 0 = u + 1 by rfl, this]; decide
    | succ k ih =>
      intro hk h0
      have ih' := ih (by omega)
      have h0' : lr_stR (lP (LR lx (u + 1 + k)) (lx (u + 1 + k))) = 0#5 := h0
      have hdf := first_idle_out _ _ ih' h0'
      have h16' := r (u + 1 + k + 1) (by omega) (by omega)
      have := l16_out h (u + 1 + k + 1) h16'
      rw [r (u + 1 + k + 1 + 1) (by omega) (by omega)] at this
      exact out16_of hdf this.symm
  intro t h1 h2
  have := key (t - (u + 1)) (by omega)
  rwa [show u + 1 + (t - (u + 1)) = t by omega] at this

theorem exit_between (h : SeqOK W kx lx) (a : Nat) (ha : W.st a = 16#5) :
    ∀ n, W.st (a + n) ≠ 16#5 → ∃ z, a ≤ z ∧ z < a + n ∧ isOutS 16#5 W z = true := by
  intro n
  induction n with
  | zero => intro h0; exact absurd ha h0
  | succ n ih =>
    intro hn
    by_cases hm : W.st (a + n) = 16#5
    · refine ⟨a + n, by omega, by omega, ?_⟩
      simp only [isOutS, hm, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]
      rw [← Nat.add_assoc] at hn; exact hn
    · obtain ⟨z, p, q, s⟩ := ih hm; exact ⟨z, p, by omega, s⟩

/-- BETWEEN RUNS THE LAYER IS IDLE: from an idle cycle `a` (a transition out of `L_W`, or reset) to the next entry
    `u` (`L_S`), with no transition out of `L_W` in between, there is no completion. -/
theorem idle_gap (h : SeqOK W kx lx) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK lx F) (a u : Nat) (hau : a ≤ u) (ia : lr_stR (LR lx a) = 0#5) (sa : W.st a ≠ 15#5)
    (hu : W.st u = 15#5) (hno : ∀ z, a < z → z < u → isOutS 16#5 W z = false) : lnd lx u = lnd lx a := by
  have n15 : ∀ t, a ≤ t → t < u → W.st t ≠ 15#5 := by
    intro t h1 h2 h15
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact sa h15
    · have hn : W.st (t + 1) = 16#5 := by
        rw [g_st_step h t (by rw [h15]; decide) (by rw [h15]; decide), h15]
        exact Sparkle.IP.PQC.Proof.TopSeqInv.nx15 _ _ _ _ _ _ _ _ _ _
      have hlt : t + 1 < u := by
        rcases Nat.lt_or_ge (t + 1) u with q | q
        · exact q
        · have : t + 1 = u := by omega
          rw [this, hu] at hn; exact absurd hn (by decide)
      obtain ⟨z, p, q, s⟩ := exit_between h (t + 1) hn (u - (t + 1)) (by
        rw [show t + 1 + (u - (t + 1)) = u by omega, hu]; decide)
      rw [hno z (by omega) (by omega)] at s; exact absurd s (by decide)
  have idle : ∀ k, a + k ≤ u → lr_stR (LR lx (a + k)) = 0#5 := by
    intro k
    induction k with
    | zero => intro _; exact ia
    | succ k ih =>
      intro hk
      have hs : (lx (a + k)).start = false := by
        rw [h.lst]; simp [n15 (a + k) (by omega) (by omega)]
      exact lst_idle _ _ (ih (by omega)) hs
  exact lnd_const' lx hau (fun t h1 h2 => idle_nodn lx F ok t (by
    have := idle (t - a) (by omega); rwa [Nat.add_sub_cancel' h1] at this))

/-- Outside `IDLE` an event carries only its transition. -/
theorem sev_nidle (h : SeqOK W kx lx) (D : SeqD) (E : Nat → EIn) (t : Nat) (h1 : W.st t ≠ 1#5) :
    sev W D E t = ⟨none, none, if (W.st (t + 1) != W.st t) then some (W.st t, W.st (t + 1)) else none⟩ := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.off t h1
  have i : aIdle (W.st t) = false := by simp [aIdle, h1]
  simp [sev, i, accepted, o1, o2, o3, o4, o5, o6]

/-- THE HISTORY IS UNCHANGED WHILE WAITING IN `L_W`. -/
theorem shist_hold (D : SeqD) (E : Nat → EIn) (u c : Nat) (huc : u < c)
    (h16 : ∀ v, u < v → v ≤ c → W.st v = 16#5) : ∀ v, u < v → v ≤ c → shist W D E v = shist W D E (u + 1) := by
  have key : ∀ k, u + 1 + k ≤ c → shist W D E (u + 1 + k) = shist W D E (u + 1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, shist_succ, ih (by omega)]
      have a1 := h16 (u + 1 + k) (by omega) (by omega)
      have a2 := h16 (u + 1 + k + 1) (by omega) (by omega)
      have : sact W E (u + 1 + k) = false := by simp [sact, aIdle, a1, a2]
      simp [this]
  intro v h1 h2
  have := key (v - (u + 1)) (by omega)
  rwa [show u + 1 + (v - (u + 1)) = v by omega] at this

end G

theorem filter_isSome_length {α β : Type} (g : α → Option β) :
    ∀ L : List α, (L.filter (fun a => (g a).isSome)).length = (L.filterMap g).length
  | [] => rfl
  | a :: L => by
    cases h : g a with
    | none => simp [List.filter_cons, List.filterMap_cons, h, filter_isSome_length g L]
    | some b => simp [List.filter_cons, List.filterMap_cons, h, filter_isSome_length g L]

/-! ## 2. The induction over the runs (dedicated configuration vs top) -/

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

variable {dom : DomainConfig}

/-- THE KEYGEN READS AGREE UP TO THE BOUNDS (`LKAgree`) from `LCmdPre` + `EPre` + `BPre` up to them: `RunPair`
    (`runpair_ext`), `SignPair`, `KeyPair`, `OtherKeys`, `top_lkagree`. -/
theorem lka_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (D1 D2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) D1 D2) (hep : EPre W E (topW x) (topE x) D1 D2)
    (hbp : BPre W (topW x) D1 D2) : LKAgree x1 (lInAt (lI0 x)) D1 D2 := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  have hrp := runpair_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF
    W D E sc hW hD hX D1 D2 hext hep hbp
  have hsp := shist_pre hW hX (top_seqOK x) (top_seqE x) hep hbp
  have hsg := signpair_of_ext x busy F hS hO W D E sc i1 x1 hW hX hq1 hl1 D1 D2 hsp hrp
  have hkp := keypair_of_hist x busy F hS hO i1 S' hS' hO' hW' hF W D x1 hW hD hl1 D1 D2
    (histpre_of_ext hW hX (top_seqOK x) (top_seqE x) hep hbp) hsg
  exact Sparkle.IP.PQC.Proof.TopSeqInv.top_lkagree x hq2 x1 D1 D2
    (Sparkle.IP.PQC.Proof.DedKeys.ded_otherkeys x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW hl1 D1 D2 hkp)

set_option maxHeartbeats 1000000 in
/-- THE INDUCTION OVER THE LAYER RUNS: at the `k`-th transitions out of `L_W` of the two configurations (below the
    bounds), the lists of the layer outcomes up to and including them are EQUAL, and the layer's register outputs
    (`done`, `fail`, ...) and completion counts agree there. Only `LCmdPre`, `EPre`, `BPre8`, `BPre17` (and the
    contracts / wiring) are assumed. -/
theorem runs_align (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) (h17 : BPre17 W (topW x) B1 B2) :
    ∀ k c1 c2, c1 < B1 → c2 < B2 → isOutS 16#5 W c1 = true → isOutS 16#5 (topW x) c2 = true →
      (boutS 16#5 W c1).length = k → (boutS 16#5 (topW x) c2).length = k →
      boutS 16#5 W (c1 + 1) = boutS 16#5 (topW x) (c2 + 1) ∧ lnd x1 c1 = lnd (lInAt (lI0 x)) c2 ∧
      lOutR (R x1 c1) = lOutR (lState (lI0 x) c2) := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have hok1 : LRunOK x1 F := fE ▸ hok
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  have hW2 := top_seqOK x
  have hl2 := top_linv2 x
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro c1 c2 hb1 hb2 o1 o2 n1 n2
  -- the layer outcomes before the pair agree (induction hypothesis), so `BPre16` up to the pair
  have b16 : BPre16 W (topW x) c1 c2 := bpreS_of_exits 16#5 W (topW x) c1 c2 (fun j y1 y2 p1 p2 q1 q2 r1 r2 => by
    have hj : j < k := by
      have := boutS_len_le 16#5 W (show y1 + 1 ≤ c1 by omega)
      rw [boutS_len_succ, q1] at this; simp at this; omega
    exact (ih j hj y1 y2 (by omega) (by omega) q1 q2 r1 r2).1)
  -- so the histories, `BPre`, and the keygen reads up to the pair
  have hsp := shist_pre3 hW hX hW2 (top_seqE x) (epre_mono hep (by omega) (by omega))
    (bpreS_mono h8 (by omega) (by omega)) b16 (bpreS_mono h17 (by omega) (by omega))
  have hbp : BPre W (topW x) c1 c2 := bpre_of_shist hsp
  have hka := lka_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E
    sc hW hD hX c1 c2 (lcmdpre_mono hext (by omega) (by omega)) (epre_mono hep (by omega) (by omega)) hbp
  -- the two runs
  obtain ⟨u1, hu1, a1, r1, i1', s1, busy1, id1⟩ := run_shape hW hq1 hl1 o1
  obtain ⟨u2, hu2, a2, r2, i2', s2, busy2, id2⟩ := run_shape hW2 hq2 hl2 o2
  -- equal completion counts at the entries, equal outcome lists before the pair
  have hpre : lnd x1 u1 = lnd (lInAt (lI0 x)) u2 ∧ boutS 16#5 W c1 = boutS 16#5 (topW x) c2 := by
    cases k with
    | zero =>
      have e1 := idle_gap hW F hok1 0 u1 (by omega) (lR_zero x1) (by rw [hW.st0]; decide) a1
        (fun z _ hz => boutS_none 16#5 W (a := 0) (b := c1) (by rw [n1]; rfl) (by omega) (by omega))
      have e2 := idle_gap hW2 F hok2 0 u2 (by omega) (lR_zero _) (by rw [hW2.st0]; decide) a2
        (fun z _ hz => boutS_none 16#5 (topW x) (a := 0) (b := c2) (by rw [n2]; rfl) (by omega) (by omega))
      refine ⟨by rw [e1, e2]; rfl, ?_⟩
      rw [List.length_eq_zero_iff.mp n1, List.length_eq_zero_iff.mp n2]
    | succ j =>
      obtain ⟨y1, p1, q1, r1', e1⟩ := boutS_last 16#5 W c1 j n1
      obtain ⟨y2, p2, q2, r2', e2⟩ := boutS_last 16#5 (topW x) c2 j n2
      obtain ⟨IH1, IH2, -⟩ := ih j (by omega) y1 y2 (by omega) (by omega) q1 q2 r1' r2'
      have yu1 : y1 < u1 := by
        rcases Nat.lt_or_ge y1 u1 with h | h
        · exact h
        · exfalso; exact (isOut16 q1).2 (r1 (y1 + 1) (by omega) (by omega))
      have yu2 : y2 < u2 := by
        rcases Nat.lt_or_ge y2 u2 with h | h
        · exact h
        · exfalso; exact (isOut16 q2).2 (r2 (y2 + 1) (by omega) (by omega))
      have g1 := idle_gap hW F hok1 y1 u1 (by omega) (exit_idle hW hl1 q1)
        (by rw [(isOut16 q1).1]; decide) a1
        (fun z h h' => boutS_none 16#5 W (a := y1 + 1) (b := c1) (by rw [e1]) (by omega) (by omega))
      have g2 := idle_gap hW2 F hok2 y2 u2 (by omega) (exit_idle hW2 hl2 q2)
        (by rw [(isOut16 q2).1]; decide) a2
        (fun z h h' => boutS_none 16#5 (topW x) (a := y2 + 1) (b := c2) (by rw [e2]) (by omega) (by omega))
      exact ⟨by rw [g1, g2, IH2], by rw [e1, e2, IH1]⟩
  -- the run's result
  obtain ⟨hout, hlnd⟩ := l_run_out x1 (lInAt (lI0 x)) F hok1 hok2 c1 c2 (lcmdpre_mono hext (by omega) (by omega)) hka
    u1 c1 u2 c2 (Nat.le_refl _) (Nat.le_refl _) hu1 i1' s1 busy1 id1 hu2 i2' s2 busy2 id2 hpre.1
  have hdn : lr_doneR (R x1 c1) = lr_doneR (R (lInAt (lI0 x)) c2) := congrArg (fun p => p.2.1) hout
  have hfl : lr_failR (R x1 c1) = lr_failR (R (lInAt (lI0 x)) c2) := congrArg (fun p => p.2.2.1) hout
  have hnx : W.st (c1 + 1) = (topW x).st (c2 + 1) := by
    rw [l16_out hW c1 (isOut16 o1).1, l16_out hW2 c2 (isOut16 o2).1, hdn, hfl]
  refine ⟨?_, hlnd, by rw [← lR_top]; exact hout⟩
  rw [boutS_succ, boutS_succ, o1, o2, hpre.2, (isOut16 o1).1, (isOut16 o2).1, hnx]

/-- `BPre16` (THE LAYER'S DONE / FAIL) DISCHARGED up to the bounds, from `LCmdPre` + `EPre` + `BPre8` + `BPre17`. -/
theorem bpre16_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) (h17 : BPre17 W (topW x) B1 B2) : BPre16 W (topW x) B1 B2 :=
  bpreS_of_exits 16#5 W (topW x) B1 B2 (fun j c1 c2 a b p q r s =>
    (runs_align x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX B1 B2 hext hep h8 h17 j c1 c2 a b p q r s).1)

/-- `BPre` REDUCED TO `BPre8` (digest found / fail) AND `BPre17` (last-layer flag). -/
theorem bpre_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) (h17 : BPre17 W (topW x) B1 B2) : BPre W (topW x) B1 B2 :=
  bpre_of_shist (D1 := D) (E1 := E) (D2 := topD x) (E2 := topE x)
    (shist_pre3 hW hX (top_seqOK x) (top_seqE x) hep h8
      (bpre16_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
        hW hD hX B1 B2 hext hep h8 h17) h17)

set_option maxHeartbeats 1000000 in
/-- THE HISTORIES AT EVERY LAYER-RUN BOUNDARY: for the `k`-th transitions out of `L_W` at `c1 < B1` / `c2 < B2`
    (any `k`; failed runs and runs without captures included), with the run entries `u1` / `u2`: the sequencer
    histories are EQUAL at the entries and just after them, unchanged while waiting in `L_W`, EQUAL just before the
    exits, the layer's `done` / `fail` agree at `c1` / `c2`, the transition out of `L_W` is the same, and the
    histories are EQUAL at the next boundary; the run counts `nrun` and completion counts `lnd` agree. -/
theorem shist_runs (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (B1 B2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) B1 B2) (hep : EPre W E (topW x) (topE x) B1 B2)
    (h8 : BPre8 W (topW x) B1 B2) (h17 : BPre17 W (topW x) B1 B2) (k c1 c2 : Nat) (hb1 : c1 < B1) (hb2 : c2 < B2)
    (o1 : isOutS 16#5 W c1 = true) (o2 : isOutS 16#5 (topW x) c2 = true)
    (n1 : (boutS 16#5 W c1).length = k) (n2 : (boutS 16#5 (topW x) c2).length = k) :
    ∃ u1 u2, u1 < c1 ∧ u2 < c2 ∧ W.st u1 = 15#5 ∧ (topW x).st u2 = 15#5 ∧
      (∀ v, u1 < v → v ≤ c1 → W.st v = 16#5) ∧ (∀ v, u2 < v → v ≤ c2 → (topW x).st v = 16#5) ∧
      shist W D E u1 = shist (topW x) (topD x) (topE x) u2 ∧
      shist W D E (u1 + 1) = shist (topW x) (topD x) (topE x) (u2 + 1) ∧
      (∀ v, u1 < v → v ≤ c1 → shist W D E v = shist W D E (u1 + 1)) ∧
      (∀ v, u2 < v → v ≤ c2 → shist (topW x) (topD x) (topE x) v = shist (topW x) (topD x) (topE x) (u2 + 1)) ∧
      shist W D E c1 = shist (topW x) (topD x) (topE x) c2 ∧
      lr_doneR (R x1 c1) = lr_doneR (lState (lI0 x) c2) ∧ lr_failR (R x1 c1) = lr_failR (lState (lI0 x) c2) ∧
      W.st (c1 + 1) = (topW x).st (c2 + 1) ∧
      shist W D E (c1 + 1) = shist (topW x) (topD x) (topE x) (c2 + 1) ∧
      nrun W D E (c1 + 1) = nrun (topW x) (topD x) (topE x) (c2 + 1) ∧ lnd x1 c1 = lnd (lInAt (lI0 x)) c2 := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  have hW2 := top_seqOK x
  obtain ⟨hbe, hlnd, hout⟩ := runs_align x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S'
    hS' hO' hW' hF W D E sc hW hD hX B1 B2 hext hep h8 h17 k c1 c2 hb1 hb2 o1 o2 n1 n2
  have hdn : lr_doneR (R x1 c1) = lr_doneR (lState (lI0 x) c2) := congrArg (fun p => p.2.1) hout
  have hfl : lr_failR (R x1 c1) = lr_failR (lState (lI0 x) c2) := congrArg (fun p => p.2.2.1) hout
  have hnx : W.st (c1 + 1) = (topW x).st (c2 + 1) := by
    rw [l16_out hW c1 (isOut16 o1).1, l16_out hW2 c2 (isOut16 o2).1, ← lR_top] at *
    rw [hdn, hfl]
  have hsp := shist_pre3 hW hX hW2 (top_seqE x) hep h8
    (bpre16_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX B1 B2 hext hep h8 h17) h17
  obtain ⟨u1, hu1, a1, r1, -⟩ := run_shape hW hq1 hl1 o1
  obtain ⟨u2, hu2, a2, r2, -⟩ := run_shape hW2 hq2 (top_linv2 x) o2
  -- the events at the exits and at the entries
  have s1 : W.st c1 ≠ 1#5 := by rw [(isOut16 o1).1]; decide
  have s2 : (topW x).st c2 ≠ 1#5 := by rw [(isOut16 o2).1]; decide
  have ch1 : (W.st (c1 + 1) != W.st c1) = true := by
    have := (isOut16 o1); simp only [bne_iff_ne, ne_eq]; rw [this.1]; exact this.2
  have ch2 : ((topW x).st (c2 + 1) != (topW x).st c2) = true := by
    have := (isOut16 o2); simp only [bne_iff_ne, ne_eq]; rw [this.1]; exact this.2
  have ex1 : shist W D E (c1 + 1) = shist W D E c1 ++ [sev W D E c1] := by rw [shist_succ]; simp [sact, ch1]
  have ex2 : shist (topW x) (topD x) (topE x) (c2 + 1) =
      shist (topW x) (topD x) (topE x) c2 ++ [sev (topW x) (topD x) (topE x) c2] := by rw [shist_succ]; simp [sact, ch2]
  have ev : sev W D E c1 = sev (topW x) (topD x) (topE x) c2 := by
    rw [sev_nidle hW D E c1 s1, sev_nidle hW2 (topD x) (topE x) c2 s2, (isOut16 o1).1, (isOut16 o2).1, hnx]
  let P : SEv → Bool := fun a => (outOfS 16#5 a).isSome
  have hP : P (sev W D E c1) = true := by
    have ch1' := ch1
    rw [(isOut16 o1).1] at ch1'
    simp only [P, sev_nidle hW D E c1 s1, (isOut16 o1).1, ch1', ↓reduceIte, outOfS, beq_self_eq_true]; rfl
  have hcnt : ((shist W D E c1).filter P).length = ((shist (topW x) (topD x) (topE x) c2).filter P).length := by
    simp only [P]
    rw [filter_isSome_length, filter_isSome_length, boutS_of_shist, boutS_of_shist, n1, n2]
  have hc : shist W D E (c1 + 1) = shist (topW x) (topD x) (topE x) (c2 + 1) := by
    rw [ex1, ex2]
    rcases hsp (c1 + 1) (c2 + 1) (by omega) (by omega) with e | e
    · rw [ex1, ex2] at e; exact Sparkle.IP.PQC.Proof.SignHist.eq_of_pre_last' P _ _ _ _ hP hcnt e
    · rw [ex1, ex2] at e; exact (Sparkle.IP.PQC.Proof.SignHist.eq_of_pre_last' P _ _ _ _ (ev ▸ hP) hcnt.symm e).symm
  have hcc : shist W D E c1 = shist (topW x) (topD x) (topE x) c2 := by
    rw [ex1, ex2, ev] at hc; exact List.append_cancel_right hc
  have hold1 := shist_hold D E u1 c1 hu1 r1
  have hold2 := shist_hold (topD x) (topE x) u2 c2 hu2 r2
  have he1 : shist W D E (u1 + 1) = shist (topW x) (topD x) (topE x) (u2 + 1) := by
    rw [← hold1 c1 hu1 (Nat.le_refl _), ← hold2 c2 hu2 (Nat.le_refl _)]; exact hcc
  have hen1 : shist W D E (u1 + 1) = shist W D E u1 ++ [sev W D E u1] := by
    rw [shist_succ]; simp [sact, a1, r1 (u1 + 1) (by omega) (by omega)]
  have hen2 : shist (topW x) (topD x) (topE x) (u2 + 1) =
      shist (topW x) (topD x) (topE x) u2 ++ [sev (topW x) (topD x) (topE x) u2] := by
    rw [shist_succ]; simp [sact, a2, r2 (u2 + 1) (by omega) (by omega)]
  have evu : sev W D E u1 = sev (topW x) (topD x) (topE x) u2 := by
    rw [sev_nidle hW D E u1 (by rw [a1]; decide), sev_nidle hW2 (topD x) (topE x) u2 (by rw [a2]; decide), a1, a2,
      r1 (u1 + 1) (by omega) (by omega), r2 (u2 + 1) (by omega) (by omega)]
  have hu : shist W D E u1 = shist (topW x) (topD x) (topE x) u2 := by
    have := he1; rw [hen1, hen2, evu] at this; exact List.append_cancel_right this
  refine ⟨u1, u2, hu1, hu2, a1, a2, r1, r2, hu, he1, hold1, hold2, hcc, hdn, hfl, hnx, hc, ?_, hlnd⟩
  unfold nrun; rw [hc]

/-! ## 3. The chain / outcome / live-model theorems with `BPre` replaced by `BPre8` + `BPre17` -/

open Sparkle.IP.PQC.Proof.LayerSim in
/-- `top_layer_chain_ra` with `BPre` replaced by `BPre8` + `BPre17`. -/
theorem top_layer_chain_b (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) d1 d2) (h8 : BPre8 W (topW x) d1 d2) (h17 : BPre17 W (topW x) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_ra x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 hext hd1 hd2 hn hep
    (bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
      hD hX d1 d2 (lcmdpre_mono hext (by omega) (by omega)) hep h8 h17)

/-- `layer_outcome_ra'` with `BPre` replaced by `BPre8` + `BPre17` (the layer's commands compared up to the result
    cycles, which `bpre_ext` needs there). -/
theorem layer_outcome_b (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (d1 d2 e1 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) e1 (d2 + (e1 - d1)))
    (hd1 : lDn (x1 d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true) (hn : lnd x1 d1 = lnd (lInAt (lI0 x)) d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false)
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (h8 : BPre8 W (topW x) e1 (d2 + (e1 - d1)))
    (h17 : BPre17 W (topW x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_ra' x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1 (lcmdpre_mono hext (by omega) (by omega)) hd1 hd2 hn hde hidle hfirst hlast hep
    (bpre_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc hW
      hD hX e1 (d2 + (e1 - d1)) hext hep h8 h17)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.LayerSim in
/-- `top_layer_chain_elive_ra` (the concrete model on the live sponge, driven by its external inputs) with `BPre`
    replaced by `BPre8` (the model's free digest outcome) + `BPre17` (the model's free `ly2`). -/
theorem top_layer_chain_elive_b (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (h8 : BPre8 (WD (liveSponge F) ext) (topW x) d1 d2) (h17 : BPre17 (WD (liveSponge F) ext) (topW x) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_elive_ra x busy F hS hO ext g d1 d2 hext hd1 hd2 hn hep
    (bpre_ext x busy F hS hO (lxD (liveSponge F) ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
      (kInD dom (liveSponge F) ext) _ hK oK hWk fK (WD (liveSponge F) ext) (DD (liveSponge F) ext) (dE ext g)
      (fun t => (dR (liveSponge F) ext t).sc) hW hD (ded_seqE (liveSponge F) ext g) d1 d2
      (lcmdpre_mono hext (by omega) (by omega)) hep h8 h17)

end Top

end Sparkle.IP.PQC.Proof.RunHist

#print axioms Sparkle.IP.PQC.Proof.RunHist.run_shape
#print axioms Sparkle.IP.PQC.Proof.RunHist.idle_gap
#print axioms Sparkle.IP.PQC.Proof.RunHist.shist_hold
#print axioms Sparkle.IP.PQC.Proof.RunHist.lka_ext
#print axioms Sparkle.IP.PQC.Proof.RunHist.runs_align
#print axioms Sparkle.IP.PQC.Proof.RunHist.bpre16_ext
#print axioms Sparkle.IP.PQC.Proof.RunHist.bpre_ext
#print axioms Sparkle.IP.PQC.Proof.RunHist.shist_runs
#print axioms Sparkle.IP.PQC.Proof.RunHist.top_layer_chain_b
#print axioms Sparkle.IP.PQC.Proof.RunHist.layer_outcome_b
#print axioms Sparkle.IP.PQC.Proof.RunHist.top_layer_chain_elive_b
