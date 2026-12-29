/-
  IP.PQC.Proof.LayInd — `hbase` AND `hlnd` TOGETHER FROM ONE `F_W` EXIT TO THE NEXT, and over all signs
  (notes/pqc/shared-sponge.md, section 15.36).

  1. `sign_cl3` (the stages of one sign, by induction over the stages): LayNextCl's stage invariant `SInv` plus EQUAL
     completion counts `lnd` at the `LD_L` entries, up to the next `F_W` exits `E1` / `E2` (no exit in between,
     `EPre` up to them). At each stage the NEXT `F_W` EXIT IS THE UPPER BOUND for the waits: the `L_S` cycle is
     before `E` (the states since the first entry are `CP_R` .. `CP_L`, `E` is `F_W`), and at `E` the sequencer is
     not in `L_W`, so LayRunPair's `first_exit` gives each side's FIRST `L_W` exit `c` (no liveness assumption on the
     runs of this or earlier signs: the exit is forced by the given next `F_W` exit). LayRunM's `runm_cl` then builds
     `RunM` and gives equal `lnd` just after the exits; LayNextCl's `stage_cl` gives the lists and the common step out
     of `L_W`. On failure (19) and after `OUT` (18) neither side reaches `CP_R` .. `CP_L` before its next exit
     (`quiet_after` / `no_lay_after`), so neither the command list nor `lnd` (the layer is idle outside `L_W`, no
     completion: `nodn_cl16` / `nodn_top16`) changes until `E`; on a successful run both copy (`CP_L`, layer idle)
     and enter the next stage with the invariant and equal `lnd`.
  2. `next_exit_inv`: at the `k`-th exits `d1` / `d2` with `hbase` and `hlnd`, and the next exits `E1` / `E2` (`EPre`
     up to them, no exit in between): `hbase` and `hlnd` at `E1` / `E2`. (The first `LD_L` entry `u` is before `E`:
     `CP_R` / `CP_F` fill `(d, u)`.)
  3. `hbase_all`: for EVERY `k`, at the `k`-th `F_W` exits of the two sides (`EPre` up to them, the exit rank equal):
     `hbase` and `hlnd`. Induction over `k` (base: LayFirstE's `lcmds_first`, LaySig2's `lnd_first`; step: the
     previous exits `p` (`prev_true`), `next_exit_inv`).
  4. `sig_out_agree_cl3`: LaySig2's `sig_out_agree_cl2` for ANY sign, `hbase` / `hlnd` discharged.
  Still assumed in `sig_out_agree_cl3`: the existence of the `L_W` exits of the CURRENT sign's three runs and `done`
  there (`hdn`, `hord0`, `hnext`, `ht`), `outReady` agreement (`hr`), the sponge contracts.
-/
import IP.PQC.Proof.LaySig2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayInd

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.LayerLink (LInV lInAt)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_stR lr_doneR lr_failR)
open Sparkle.IP.PQC.Proof.LayerChain (lcmds LCmdPre lDn lnd R)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (stNext tSeq lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL cpl_next_x)
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.LayFeed
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.TopLayFeed (mcT top_lfeed)
open Sparkle.IP.PQC.Proof.LayBase (cl_busy top_busy)
open Sparkle.IP.PQC.Proof.LayFirstE (in1217)
open Sparkle.IP.PQC.Proof.LayNextCl
open Sparkle.IP.PQC.Proof.LayRunPair (first_exit)
open Sparkle.IP.PQC.Proof.LayRunM
open Sparkle.IP.PQC.Proof.LaySig2 (sXt tLe SigOutC)

variable {dom : DomainConfig}

/-- The last `true` before `d` of a count `k + 1`. -/
theorem prev_true (f : Nat → Bool) (k : Nat) : ∀ d, ForsFin.cnt f d = k + 1 →
    ∃ p, p < d ∧ f p = true ∧ ForsFin.cnt f p = k ∧ ∀ t, p < t → t < d → f t = false := by
  intro d
  induction d with
  | zero => intro h; simp [ForsFin.cnt, SpArbiter.acc] at h
  | succ d ih =>
    intro h
    rw [ForsFin.cnt_succ] at h
    cases hf : f d with
    | true =>
      rw [hf] at h
      exact ⟨d, by omega, hf, by simpa using h, fun t a b => by omega⟩
    | false =>
      rw [hf] at h
      obtain ⟨p, hp, hfp, hc, hn⟩ := ih (by simpa using h)
      exact ⟨p, by omega, hfp, hc, fun t a b => by
        by_cases c : t = d
        · rw [c]; exact hf
        · exact hn t a (by omega)⟩

theorem n16 : ∀ s : BitVec 5, in1217 s = false → s ≠ 16#5 := by decide +kernel

/-- No completion of the closed model's layer over a stretch outside `CP_R` .. `CP_L`. -/
theorem lnd_quiet_cl (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (a E : Nat) (hae : a ≤ E)
    (hq : ∀ s, a ≤ s → s ≤ E → in1217 ((WL (liveSponge F) ext g r).st s) = false) :
    lnd (lxL (liveSponge F) ext g r) E = lnd (lxL (liveSponge F) ext g r) a :=
  Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ hae
    (fun t p q => nodn_cl16 dom F ext g r t (n16 _ (hq t p (by omega))))

/-- No completion of the top's layer over a stretch outside `CP_R` .. `CP_L`. -/
theorem lnd_quiet_top (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) (a E : Nat) (hae : a ≤ E)
    (hq : ∀ s, a ≤ s → s ≤ E → in1217 ((topW x).st s) = false) :
    lnd (lInAt (lI0 x)) E = lnd (lInAt (lI0 x)) a :=
  Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ hae
    (fun t p q => nodn_top16 x busy F hS hO t (n16 _ (hq t p (by omega))))

set_option maxHeartbeats 8000000 in
/-- THE STAGES OF ONE SIGN WITH `lnd` CARRIED, the next `F_W` exits as the upper bound of the waits (see the header,
    item 1). -/
theorem sign_cl3 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (u1 u2 E1 E2 : Nat)
    (hE1 : isExit (WL (liveSponge F) ext g r) E1 = true) (hE2 : isExit (topW x) E2 = true) (hu1 : u1 ≤ E1) (hu2 : u2 ≤ E2)
    (hnx1 : ∀ t, u1 ≤ t → t < E1 → isExit (WL (liveSponge F) ext g r) t = false)
    (hnx2 : ∀ t, u2 ≤ t → t < E2 → isExit (topW x) t = false)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) E1 E2) :
    ∀ m j t1 t2, j + m = 2 → SInv x F ext g r u1 u2 j t1 t2 →
      lnd (lxL (liveSponge F) ext g r) (t1 + 1) = lnd (lInAt (lI0 x)) (t2 + 1) →
      lcmds (lxL (liveSponge F) ext g r) (E1 + 1) = lcmds (lInAt (lI0 x)) (E2 + 1) ∧
      lnd (lxL (liveSponge F) ext g r) E1 = lnd (lInAt (lI0 x)) E2 := by
  have hW1 := ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r)
  have hW2 := top_seqOK x
  have hl1 := cl_lfeed (liveSponge F) ext g r
  have hl2 := top_lfeed x
  have hb1 := cl_busy dom F ext g r
  have hb2 := top_busy x busy F hS hO
  have hs1 := Sparkle.IP.PQC.Proof.SeedClosed.ded_sfeed_G (liveSponge F) (E0L (liveSponge F) ext g r) g
  have hs2 := Sparkle.IP.PQC.Proof.TopSeedFeed.top_sfeed x
  have k11 : in1217 11#5 = false := by decide
  have k14 : in1217 14#5 = true := by decide
  have k15 : in1217 15#5 = true := by decide
  have k16 : in1217 16#5 = true := by decide
  have k17 : in1217 17#5 = true := by decide
  have k18 : in1217 18#5 = false := by decide
  have k19 : in1217 19#5 = false := by decide
  have hE1' := hE1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hE1'
  have hE2' := hE2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hE2'
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro j t1 t2 hjm I hnd
  -- the phase of this stage
  obtain ⟨Hc, h72c⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW1 hs1 t1 I.n1 I.l1
  obtain ⟨Ht, h72t⟩ := Sparkle.IP.PQC.Proof.SeedWin.ll_run hW2 hs2 t2 I.n2 I.l2
  have hSE : t1 + 1 + 72 < E1 := by
    apply Classical.byContradiction; intro c
    have : in1217 ((WL (liveSponge F) ext g r).st E1) = true := by
      by_cases a : E1 ≤ t1 + 1
      · exact I.r1 E1 hu1 a
      · by_cases b : E1 ≤ t1 + 1 + 71
        · rw [show E1 = t1 + 1 + (E1 - (t1 + 1)) by omega, (Hc _ (by omega)).st]; exact k14
        · rw [show E1 = t1 + 1 + 72 by omega, h72c]; exact k15
    rw [hE1'.1, k11] at this; exact absurd this (by decide)
  have hSE2 : t2 + 1 + 72 < E2 := by
    apply Classical.byContradiction; intro c
    have : in1217 ((topW x).st E2) = true := by
      by_cases a : E2 ≤ t2 + 1
      · exact I.r2 E2 hu2 a
      · by_cases b : E2 ≤ t2 + 1 + 71
        · rw [show E2 = t2 + 1 + (E2 - (t2 + 1)) by omega, (Ht _ (by omega)).st]; exact k14
        · rw [show E2 = t2 + 1 + 72 by omega, h72t]; exact k15
    rw [hE2'.1, k11] at this; exact absurd this (by decide)
  -- the first `L_W` exits: the next `F_W` exit is a later cycle outside `L_W`
  obtain ⟨c1, hc1, hw1, hx1⟩ := first_exit hW1 (t1 + 1 + 72) h72c ⟨E1, hSE, by rw [hE1'.1]; decide⟩
  obtain ⟨c2, hc2, hw2, hx2⟩ := first_exit hW2 (t2 + 1 + 72) h72t ⟨E2, hSE2, by rw [hE2'.1]; decide⟩
  have hepu : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) (t1 + 1) (t2 + 1) :=
    fun T1 T2 a b => hep T1 T2 (by omega) (by omega)
  -- the matched completions and the stage
  obtain ⟨d1, d2, H, hsd, htm, hlndn, -⟩ := runm_cl x busy F hS hO ext g r t1 t2 I.n1 I.n2 I.l1 I.l2 I.lc I.pe I.mc
    (by rw [I.c1, I.c2]) hnd hepu c1 c2 hc1 hw1 hx1 hc2 hw2 hx2
  have hde := H.hde
  obtain ⟨hA, hpre, hd2s, hwc, hwt, hnx, h1719, hle, hsucc⟩ := stage_cl x busy F hS hO ext g r t1 t2 I.n1 I.n2
    I.l1 I.l2 I.lc I.pe I.mc (by rw [I.c1, I.c2]) d1 d2 c1 H hsd (fun v a b => hw1 v a (by omega))
  have hlnd' : lnd (lxL (liveSponge F) ext g r) (c1 + 1) = lnd (lInAt (lI0 x)) ((d2 + (c1 - d1)) + 1) := by
    rw [htm]; exact hlndn
  have hu1t := I.u1t
  have hu2t := I.u2t
  -- the states since the first entries
  have r1' : ∀ w, u1 ≤ w → w ≤ c1 → in1217 ((WL (liveSponge F) ext g r).st w) = true := by
    intro w a b
    by_cases c : w ≤ t1 + 1
    · exact I.r1 w a c
    · by_cases c2 : w ≤ t1 + 1 + 71
      · rw [show w = t1 + 1 + (w - (t1 + 1)) by omega, (Hc _ (by omega)).st]; exact k14
      · by_cases c3 : w = t1 + 1 + 72
        · rw [c3, h72c]; exact k15
        · rw [hwc w (by omega) b]; exact k16
  have r2' : ∀ w, u2 ≤ w → w ≤ (d2 + (c1 - d1)) → in1217 ((topW x).st w) = true := by
    intro w a b
    by_cases c : w ≤ t2 + 1
    · exact I.r2 w a c
    · by_cases c2 : w ≤ t2 + 1 + 71
      · rw [show w = t2 + 1 + (w - (t2 + 1)) by omega, (Ht _ (by omega)).st]; exact k14
      · by_cases c3 : w = t2 + 1 + 72
        · rw [c3, h72t]; exact k15
        · rw [hwt w (by omega) b]; exact k16
  rcases h1719 with h17 | h19
  · -- a successful run
    obtain ⟨HH, s1, s2, hx⟩ := hsucc h17
    have hL1 : 1 ≤ (4 * tL x d1 d2 c1) := by
      have := (cpl_next_x x busy F hS hO (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 c1 HH).2.1
      omega
    have r1'' : ∀ w, u1 ≤ w → w < c1 + 1 + (4 * tL x d1 d2 c1) → in1217 ((WL (liveSponge F) ext g r).st w) = true := by
      intro w a b
      by_cases c : w ≤ c1
      · exact r1' w a c
      · have := s1 (w - (c1 + 1)) (by omega); rw [show c1 + 1 + (w - (c1 + 1)) = w by omega] at this
        rw [this]; exact k17
    have r2'' : ∀ w, u2 ≤ w → w < (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) → in1217 ((topW x).st w) = true := by
      intro w a b
      by_cases c : w ≤ (d2 + (c1 - d1))
      · exact r2' w a c
      · have := s2 (w - ((d2 + (c1 - d1)) + 1)) (by omega)
        rw [show (d2 + (c1 - d1)) + 1 + (w - ((d2 + (c1 - d1)) + 1)) = w by omega] at this
        rw [this]; exact k17
    -- `lnd` over the copy (layer idle)
    have hm1 : lnd (lxL (liveSponge F) ext g r) (c1 + 1 + 4 * tL x d1 d2 c1) =
        lnd (lxL (liveSponge F) ext g r) (c1 + 1) :=
      Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_cl16 dom F ext g r t (by
        have := s1 (t - (c1 + 1)) (by omega)
        rw [show c1 + 1 + (t - (c1 + 1)) = t by omega] at this; rw [this]; decide))
    have hm2 : lnd (lInAt (lI0 x)) ((d2 + (c1 - d1)) + 1 + 4 * tL x d1 d2 c1) =
        lnd (lInAt (lI0 x)) ((d2 + (c1 - d1)) + 1) :=
      Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_top16 x busy F hS hO t (by
        have := s2 (t - ((d2 + (c1 - d1)) + 1)) (by omega)
        rw [show (d2 + (c1 - d1)) + 1 + (t - ((d2 + (c1 - d1)) + 1)) = t by omega] at this; rw [this]; decide))
    rcases hx with ⟨o1, o2, -, hlv⟩ | ⟨v1, v2, o3, hlv, pe2, mc2, c1', c2'⟩
    · -- `OUT`: no further stage
      obtain ⟨a1E, q1, z1⟩ := quiet_after hW1 hl1 hb1 u1 (c1 + 1 + (4 * tL x d1 d2 c1)) E1 hE1 hnx1 (by omega) hu1
        r1'' (by rw [o1]; exact k18)
      obtain ⟨a2E, q2, z2⟩ := quiet_after hW2 hl2 hb2 u2 ((d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1)) E2 hE2 hnx2
        (by omega) hu2 r2'' (by rw [o2]; exact k18)
      refine ⟨by rw [q1, q2, hlv], ?_⟩
      rw [lnd_quiet_cl dom F ext g r _ E1 a1E z1, lnd_quiet_top x busy F hS hO _ E2 a2E z2, hm1, hm2]
      exact hlnd'
    · -- the next `LD_L` stage
      have hj : j ≠ 2 := fun e => o3 (by rw [I.c2, e])
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e1v : c1 + 1 + (4 * tL x d1 d2 c1) - 1 + 1 = c1 + 1 + (4 * tL x d1 d2 c1) := by omega
      have e2v : (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) - 1 + 1 = (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) := by
        omega
      have I' : SInv x F ext g r u1 u2 (j + 1) (c1 + 1 + (4 * tL x d1 d2 c1) - 1)
          ((d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) - 1) := by
        refine ⟨?_, ?_, by rw [e1v]; exact v1, by rw [e2v]; exact v2, by rw [e1v, e2v]; exact hlv,
          by rw [e1v, e2v]; exact pe2, by rw [e1v, e2v]; exact mc2, by rw [e1v, c1', I.c1],
          by rw [e2v, c2', I.c2], by omega, by omega, ?_, ?_⟩
        · have := s1 ((4 * tL x d1 d2 c1) - 1) (by omega)
          rw [show c1 + 1 + ((4 * tL x d1 d2 c1) - 1) = c1 + 1 + (4 * tL x d1 d2 c1) - 1 by omega] at this
          rw [this]; decide
        · have := s2 ((4 * tL x d1 d2 c1) - 1) (by omega)
          rw [show (d2 + (c1 - d1)) + 1 + ((4 * tL x d1 d2 c1) - 1) =
            (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) - 1 by omega] at this
          rw [this]; decide
        · intro w a b
          rw [e1v] at b
          by_cases c : w < c1 + 1 + (4 * tL x d1 d2 c1)
          · exact r1'' w a c
          · rw [show w = c1 + 1 + (4 * tL x d1 d2 c1) by omega, v1]; exact k14
        · intro w a b
          rw [e2v] at b
          by_cases c : w < (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1)
          · exact r2'' w a c
          · rw [show w = (d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) by omega, v2]; exact k14
      have hnd' : lnd (lxL (liveSponge F) ext g r) (c1 + 1 + (4 * tL x d1 d2 c1) - 1 + 1) =
          lnd (lInAt (lI0 x)) ((d2 + (c1 - d1)) + 1 + (4 * tL x d1 d2 c1) - 1 + 1) := by
        rw [e1v, e2v, hm1, hm2]; exact hlnd'
      exact ih m' (by omega) (j + 1) _ _ (by omega) I' hnd'
  · -- a failed run (state 19): no further stage
    have h19t : (topW x).st ((d2 + (c1 - d1)) + 1) = 19#5 := by rw [← hnx]; exact h19
    obtain ⟨a1E, q1, z1⟩ := quiet_after hW1 hl1 hb1 u1 (c1 + 1) E1 hE1 hnx1 (by omega) hu1
      (fun w a b => r1' w a (by omega)) (by rw [h19]; exact k19)
    obtain ⟨a2E, q2, z2⟩ := quiet_after hW2 hl2 hb2 u2 ((d2 + (c1 - d1)) + 1) E2 hE2 hnx2 (by omega) hu2
      (fun w a b => r2' w a (by omega)) (by rw [h19t]; exact k19)
    refine ⟨by rw [q1, q2, hle], ?_⟩
    rw [lnd_quiet_cl dom F ext g r _ E1 a1E z1, lnd_quiet_top x busy F hS hO _ E2 a2E z2]
    exact hlnd'

set_option maxHeartbeats 8000000 in
/-- `hbase` AND `hlnd` FROM ONE `F_W` EXIT TO THE NEXT (see the header, item 2). -/
theorem next_exit_inv (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 E1 E2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) E1 E2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (hbase : lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1))
    (hlnd : lnd (lxL (liveSponge F) ext g r) d1 = lnd (lInAt (lI0 x)) d2)
    (hy1 : isExit (WL (liveSponge F) ext g r) E1 = true) (hy2 : isExit (topW x) E2 = true)
    (hd1 : d1 < E1) (hd2 : d2 < E2)
    (hnx1 : ∀ t, d1 < t → t < E1 → isExit (WL (liveSponge F) ext g r) t = false)
    (hnx2 : ∀ t, d2 < t → t < E2 → isExit (topW x) t = false) :
    lcmds (lxL (liveSponge F) ext g r) (E1 + 1) = lcmds (lInAt (lI0 x)) (E2 + 1) ∧
    lnd (lxL (liveSponge F) ext g r) E1 = lnd (lInAt (lI0 x)) E2 := by
  have hepd : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2 :=
    fun T1 T2 a b => hep T1 T2 (by omega) (by omega)
  -- the states from the exits to the first entries
  have hsx : ∀ t, (WL (liveSponge F) ext g r).st t =
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g t :=
    stX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g
  have hep' : EPre (WX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g)
      (dE (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (topW x) (topE x) d1 d2 := by
    rw [dE_extO, dE_extL]; exact hepd
  obtain ⟨p1, -, p2, -, f1, f2, -⟩ :=
    Sparkle.IP.PQC.Proof.CopyLAgree.cpf_copy_agree_x x busy F hS hO hn17
      (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g d1 d2 hep' hx1 hx2 hn
  have pre1 : ∀ w, d1 < w → w < d1 + 21 + 4 * 3740 → (WL (liveSponge F) ext g r).st w = 12#5 ∨
      (WL (liveSponge F) ext g r).st w = 13#5 := by
    intro w a b
    by_cases c : w < d1 + 21
    · left; rw [hsx, show w = d1 + 1 + (w - d1 - 1) by omega]; exact p1 (w - d1 - 1) (by omega)
    · right; rw [hsx, show w = d1 + 21 + (w - d1 - 21) by omega]; exact f1 (w - d1 - 21) (by omega)
  have pre2 : ∀ w, d2 < w → w < d2 + 21 + 4 * 3740 → (topW x).st w = 12#5 ∨ (topW x).st w = 13#5 := by
    intro w a b
    by_cases c : w < d2 + 21
    · left; rw [show w = d2 + 1 + (w - d2 - 1) by omega]; exact p2 (w - d2 - 1) (by omega)
    · right; rw [show w = d2 + 21 + (w - d2 - 21) by omega]; exact f2 (w - d2 - 21) (by omega)
  have hx1' := hx1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1'
  have hx2' := hx2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2'
  have hy1' := hy1
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hy1'
  have hy2' := hy2
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hy2'
  -- the first entries are before the next exits
  have hu1 : d1 + 21 + 4 * 3740 ≤ E1 := by
    apply Classical.byContradiction; intro c
    rcases pre1 E1 hd1 (by omega) with h | h <;> rw [hy1'.1] at h <;> exact absurd h (by decide)
  have hu2 : d2 + 21 + 4 * 3740 ≤ E2 := by
    apply Classical.byContradiction; intro c
    rcases pre2 E2 hd2 (by omega) with h | h <;> rw [hy2'.1] at h <;> exact absurd h (by decide)
  -- `lnd` up to the first entries (layer idle)
  have hl1 : lnd (lxL (liveSponge F) ext g r) (d1 + 21 + 4 * 3740) = lnd (lxL (liveSponge F) ext g r) d1 :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_cl16 dom F ext g r t (by
      by_cases c : t = d1
      · rw [c, hx1'.1]; decide
      · rcases pre1 t (by omega) b with h | h <;> rw [h] <;> decide))
  have hl2 : lnd (lInAt (lI0 x)) (d2 + 21 + 4 * 3740) = lnd (lInAt (lI0 x)) d2 :=
    Sparkle.IP.PQC.Proof.LayerRun.lnd_const' _ (by omega) (fun t a b => nodn_top16 x busy F hS hO t (by
      by_cases c : t = d2
      · rw [c, hx2'.1]; decide
      · rcases pre2 t (by omega) b with h | h <;> rw [h] <;> decide))
  -- the invariant at the first entries
  obtain ⟨q1, q2, e1, e2, hlc, hpe, hmc, c1, c2⟩ :=
    first_inv_cl x busy F hS hO hn17 ext g r d1 d2 (d1 + 21 + 4 * 3740) (d2 + 21 + 4 * 3740) rfl rfl hepd hx1 hx2 hn hbase
  have eu1 : d1 + 21 + 4 * 3740 - 1 + 1 = d1 + 21 + 4 * 3740 := by omega
  have eu2 : d2 + 21 + 4 * 3740 - 1 + 1 = d2 + 21 + 4 * 3740 := by omega
  have I : SInv x F ext g r (d1 + 21 + 4 * 3740) (d2 + 21 + 4 * 3740) 0 (d1 + 21 + 4 * 3740 - 1)
      (d2 + 21 + 4 * 3740 - 1) := by
    refine ⟨by rw [q1]; decide, by rw [q2]; decide, by rw [eu1]; exact e1, by rw [eu2]; exact e2,
      by rw [eu1, eu2]; exact hlc, by rw [eu1, eu2]; exact hpe, by rw [eu1, eu2]; exact hmc, by rw [eu1]; exact c1,
      by rw [eu2]; exact c2, by omega, by omega, fun w a b => ?_, fun w a b => ?_⟩
    · rw [show w = d1 + 21 + 4 * 3740 by omega, e1]; decide
    · rw [show w = d2 + 21 + 4 * 3740 by omega, e2]; decide
  exact sign_cl3 x busy F hS hO ext g r (d1 + 21 + 4 * 3740) (d2 + 21 + 4 * 3740) E1 E2 hy1 hy2 hu1 hu2
    (fun t a b => hnx1 t (by omega) b) (fun t a b => hnx2 t (by omega) b) hep 2 0 _ _ rfl I
    (by rw [eu1, eu2, hl1, hl2]; exact hlnd)

set_option maxHeartbeats 4000000 in
/-- `hbase` AND `hlnd` AT EVERY SIGN (see the header, item 3): at the `k`-th `F_W` exits of the two sides, from
    `EPre` up to them only. -/
theorem hbase_all (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) :
    ∀ k d1 d2, nexit (WL (liveSponge F) ext g r) d1 = k → nexit (topW x) d2 = k →
      isExit (WL (liveSponge F) ext g r) d1 = true → isExit (topW x) d2 = true →
      EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2 →
      lcmds (lxL (liveSponge F) ext g r) (d1 + 1) = lcmds (lInAt (lI0 x)) (d2 + 1) ∧
      lnd (lxL (liveSponge F) ext g r) d1 = lnd (lInAt (lI0 x)) d2 := by
  intro k
  induction k with
  | zero =>
    intro d1 d2 h1 h2 hx1 hx2 hep
    refine ⟨?_, Sparkle.IP.PQC.Proof.LaySig2.lnd_first x busy F hS hO ext g r d1 d2 h1 h2⟩
    rw [Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (ded_seqOK (liveSponge F) (eLL (liveSponge F) ext g r))
        (cl_lfeed (liveSponge F) ext g r) (cl_busy dom F ext g r) d1 h1 hx1,
      Sparkle.IP.PQC.Proof.LayFirstE.lcmds_first (top_seqOK x) (top_lfeed x) (top_busy x busy F hS hO) d2 h2 hx2]
  | succ k ih =>
    intro d1 d2 h1 h2 hx1 hx2 hep
    obtain ⟨p1, hp1, hq1, hc1, hn1⟩ := prev_true (isExit (WL (liveSponge F) ext g r)) k d1 h1
    obtain ⟨p2, hp2, hq2, hc2, hn2⟩ := prev_true (isExit (topW x)) k d2 h2
    obtain ⟨hb, hl⟩ := ih p1 p2 hc1 hc2 hq1 hq2 (fun T1 T2 a b => hep T1 T2 (by omega) (by omega))
    exact next_exit_inv x busy F hS hO hn17 ext g r p1 p2 d1 d2 hep hq1 hq2
      (show ForsFin.cnt _ p1 = ForsFin.cnt _ p2 by rw [hc1, hc2]) hb hl hx1 hx2 hp1 hp2 hn1 hn2

set_option maxHeartbeats 4000000 in
/-- `sig_out_agree` FOR THE CLOSED MODEL WITH THE LAYER FEEDER AT ANY SIGN: LaySig2's `sig_out_agree_cl2` with
    `hbase` / `hlnd` discharged by `hbase_all`. -/
theorem sig_out_agree_cl3 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (E1 E2 : Nat → Nat)
    (hdn : ∀ j, j ≤ 2 → lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (ht : ∀ j, j ≤ 2 → sXt x d2 E2 j < E2 j ∧ (∀ v, sXt x d2 E2 j < v → v ≤ E2 j → (topW x).st v = 16#5) ∧
      (topW x).st (E2 j + 1) ≠ 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tLe x (E2 2) + 1 + m) = x.outReady.val (E2 2 + 4 * tLe x (E2 2) + 1 + m)) :
    ∃ D1 D2 : Nat → Nat,
      (∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) ∧
        D2 j + (E1 j - D1 j) = E2 j) ∧
      SigOutC x F ext g r d2 D1 D2 E1 := by
  obtain ⟨hb, hl⟩ := hbase_all x busy F hS hO hn17 ext g r _ d1 d2 rfl hn.symm hx1 hx2 hep
  exact Sparkle.IP.PQC.Proof.LaySig2.sig_out_agree_cl2 x busy F hS hO hn17 ext g r d1 d2 hep hx1 hx2 hn hb hl
    E1 E2 hdn hord0 hnext ht hr

end Sparkle.IP.PQC.Proof.LayInd

#print axioms Sparkle.IP.PQC.Proof.LayInd.prev_true
#print axioms Sparkle.IP.PQC.Proof.LayInd.lnd_quiet_cl
#print axioms Sparkle.IP.PQC.Proof.LayInd.lnd_quiet_top
#print axioms Sparkle.IP.PQC.Proof.LayInd.sign_cl3
#print axioms Sparkle.IP.PQC.Proof.LayInd.next_exit_inv
#print axioms Sparkle.IP.PQC.Proof.LayInd.hbase_all
#print axioms Sparkle.IP.PQC.Proof.LayInd.sig_out_agree_cl3
