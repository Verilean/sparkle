/-
  IP.PQC.Proof.KeygenLoc — keygen's chain / result / idle theorems with the command prefix-compatibility LOCALIZED to
  finite bounds (notes/pqc/shared-sponge.md, section 15.12), and the PHASE OF A KEYGEN COMPLETION.

  `k_chain` / `k_result_core` / `k_idle_core` (KeygenChain.lean, KeygenResult.lean; not edited) take `kcmds x1 T1`,
  `kcmds x2 T2` prefix-compatible for ALL `T1`, `T2`. A command presented after the result (e.g. the next key
  generation, chosen after this one completed) is then constrained too. Here (`KCmdPre x1 x2 B1 B2`) only the commands
  presented before the bounds are compared, with `B1 > d1`, `B2 > d2` for the target `done`s `d1` / `d2`:
  * `k_chain_loc`: `k_chain` under `KCmdPre`, by `k_chain` applied to the two inputs TRUNCATED at the bounds (`ktr`:
    from the bound on no command and no response; its run equals the original one up to the bound, it satisfies the
    run contract, and its command list is the original one cut at the bound; CmdTrunc.lean);
  * `k_result_loc`, `k_idle_loc`: `k_result_core` / `k_idle_core` under `KCmdPre` (the same proofs with `k_chain_loc`;
    the stretch after the `done` and the idle hold read no command).
  * `k_done_phase`: a completion pulse `doneR` at `d` (what the top's sequencer sees as keygen's `done`) comes exactly
    three cycles after a port `done` at `p = d - 3` (the fold's hash: `FO_W` -> `FO_D` -> `FE` -> `IDLE`); over
    `p + 1 .. d - 1` keygen is busy, launches nothing and gets no `done` (`kn_stR` case analysis and `run_kind28`: the
    kind in `FO_W` is the fold, a hash, so `FO_W` is left only on the port's `done`).
  Hypotheses: the run contract `KRunOK` of both runs (as in the all-lengths theorems).
-/
import IP.PQC.Proof.KeygenResult
import IP.PQC.Proof.CmdTrunc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenLoc

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.TopKeygenChain (k_R top_keygen_runOK)
open Sparkle.IP.PQC.Proof.KeygenResult
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.SpArbiter (acc Svc)
open Sparkle.IP.PQC.Proof.CmdTrunc
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 1. Truncation -/

/-- The input `x` truncated at `B`: from `B` on, no command (`start`, `loadEn`) and no response (`ov`, `dn`). -/
def ktr (x : Nat → KInV) (B : Nat) (t : Nat) : KInV :=
  if t < B then x t else { x t with start := false, loadEn := false, ov := false, dn := false }

theorem ktr_lt (x : Nat → KInV) (B t : Nat) (h : t < B) : ktr x B t = x t := by simp [ktr, h]
theorem ktr_ge (x : Nat → KInV) (B t : Nat) (h : B ≤ t) :
    (ktr x B t).start = false ∧ (ktr x B t).loadEn = false ∧ (ktr x B t).ov = false ∧ (ktr x B t).dn = false := by
  simp [ktr, show ¬ t < B by omega]

theorem ktr_R (x : Nat → KInV) (B t : Nat) (h : t ≤ B) : R (ktr x B) t = R x t :=
  run_congr kP kS0 x (ktr x B) B (fun t ht => ktr_lt x B t ht) t h

/-- The truncated input satisfies the run contract. -/
theorem ktr_ok (x : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : KRunOK x F) (B : Nat) : KRunOK (ktr x B) F := by
  refine ⟨fun t h => ?_, fun L d hL hLd hd hf => ?_⟩
  · by_cases ht : t < B
    · rw [ktr_R x B t (by omega)] at h; rw [ktr_lt x B t ht]; exact ok.quiet t h
    · exact ⟨(ktr_ge x B t (by omega)).2.2.1, (ktr_ge x B t (by omega)).2.2.2⟩
  · have hdB : d < B := by
      apply Classical.byContradiction; intro c
      rw [(ktr_ge x B d (by omega)).2.2.2] at hd; exact absurd hd (by decide)
    rw [ktr_R x B L (by omega)] at hL
    rw [ktr_lt x B d hdB] at hd
    have hc := ok.win L d hL hLd hd (fun u a b => by rw [← ktr_lt x B u (by omega)]; exact hf u a b)
    rw [ktr_R x B (L + 1) (by omega)]
    refine clientOK_congr _ _ F _ _ _ _ (fun t a b => ?_) hc
    have e1 := ktr_R x B t (by omega)
    have e2 := ktr_lt x B t (by omega)
    simp [kPort, e1, e2]

theorem ktr_cmds (x : Nat → KInV) (B T : Nat) : kcmds (ktr x B) T = kcmds x (min T B) := by
  unfold kcmds
  apply acc_trunc
  · intro t ht
    simp [kIsCmd, ktr_R x B t (by omega), ktr_lt x B t ht]
  · intro t ht
    obtain ⟨a, b, -, -⟩ := ktr_ge x B t ht
    simp [kIsCmd, a, b]

theorem ktr_ndone (x : Nat → KInV) (B T : Nat) (h : T ≤ B) : kndone (ktr x B) T = kndone x T := by
  unfold kndone
  rw [acc_congr_on _ (fun t => (x t).dn) _ (fun _ => ()) 0 T (fun t a b => ⟨by rw [ktr_lt x B t (by omega)], rfl⟩)]

theorem ktr_reqs (x : Nat → KInV) (B T : Nat) (h : T ≤ B) : kreqs (ktr x B) T = kreqs x T := by
  unfold kreqs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [ktr_R x B t (by omega), ktr_R x B (t + 1) (by omega)])

theorem ktr_ins (x : Nat → KInV) (B T : Nat) (h : T ≤ B) : (kPort (ktr x B)).ins 0 T = (kPort x).ins 0 T := by
  unfold Port.ins
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by
    simp [kPort, ktr_R x B t (by omega), ktr_lt x B t (by omega)])

theorem ktr_outs (x : Nat → KInV) (B T : Nat) (h : T ≤ B) : (kPort (ktr x B)).outs 0 T = (kPort x).outs 0 T := by
  unfold Port.outs
  exact acc_congr_on _ _ _ _ 0 T (fun t a b => by simp [kPort, ktr_lt x B t (by omega)])

/-! ## 2. The localized chain, result and idle theorems -/

/-- The idle-command sequences of the two runs are prefix-compatible UP TO the bounds `B1` / `B2`. -/
def KCmdPre (x1 x2 : Nat → KInV) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1

theorem kcmdpre_mono (x1 x2 : Nat → KInV) (B1 B2 B1' B2' : Nat) (h1 : B1' ≤ B1) (h2 : B2' ≤ B2)
    (h : KCmdPre x1 x2 B1 B2) : KCmdPre x1 x2 B1' B2' :=
  fun T1 T2 a b => h T1 T2 (by omega) (by omega)

/-- The all-lengths form implies the localized one for any bounds. -/
theorem kcmdpre_of_all (x1 x2 : Nat → KInV) (B1 B2 : Nat)
    (h : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) : KCmdPre x1 x2 B1 B2 :=
  fun T1 T2 _ _ => h T1 T2

/-- KEYGEN, HASH REQUEST AFTER HASH REQUEST, LOCALIZED: `k_chain` with the idle commands compared only before the bounds
    `B1 > d1`, `B2 > d2` (`B = d + 1` suffices). -/
theorem k_chain_loc (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F) (B1 B2 : Nat) (hext : KCmdPre x1 x2 B1 B2) :
    ∀ d1 d2, d1 < B1 → d2 < B2 → (x1 d1).dn = true → (x2 d2).dn = true → kndone x1 d1 = kndone x2 d2 →
      KSim (R x1 (d1 + 1)) (R x2 (d2 + 1)) ∧ kReq (R x1 (d1 + 1)) = false ∧
      kreqs x1 (d1 + 1) = kreqs x2 (d2 + 1) ∧
      (kPort x1).ins 0 (d1 + 1) = (kPort x2).ins 0 (d2 + 1) ∧
      (kPort x1).outs 0 (d1 + 1) = (kPort x2).outs 0 (d2 + 1) := by
  intro d1 d2 hb1 hb2 hd1 hd2 hn
  have H := k_chain (ktr x1 B1) (ktr x2 B2) F (ktr_ok x1 F ok1 B1) (ktr_ok x2 F ok2 B2)
    (pre_all _ _ _ _ B1 B2 (ktr_cmds x1 B1) (ktr_cmds x2 B2) hext) d1 d2
    (by rw [ktr_lt x1 B1 d1 hb1]; exact hd1) (by rw [ktr_lt x2 B2 d2 hb2]; exact hd2)
    (by rw [ktr_ndone x1 B1 d1 (by omega), ktr_ndone x2 B2 d2 (by omega)]; exact hn)
  rw [ktr_R x1 B1 _ (by omega), ktr_R x2 B2 _ (by omega), ktr_reqs x1 B1 _ (by omega), ktr_reqs x2 B2 _ (by omega),
    ktr_ins x1 B1 _ (by omega), ktr_ins x2 B2 _ (by omega), ktr_outs x1 B1 _ (by omega),
    ktr_outs x2 B2 _ (by omega)] at H
  exact H

variable {dom : DomainConfig}

/-- KEYGEN'S RESULTS, LOCALIZED (`k_result_core` with `KCmdPre` up to `B1 > d1`, `B2 > d2`): after their `n`-th port
    `done`s, a dedicated keygen `i1` and any keygen run `i` with the run contract are `KSim`, show the same nine outputs
    and hold the same kept banks over the stretch up to the next hash launch or the first idle cycle. -/
theorem k_result_loc (i : KIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : KRunOK (kInAt i) F) :
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ B1 B2, KCmdPre (kInAt i1) (kInAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (kInAt i1 d1).dn = true → (kInAt i d2).dn = true →
        kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        KSim (kState i1 (d1 + 1 + k)) (kState i (d2 + 1 + k)) ∧
        kOuts (kU i1) (d1 + 1 + k) = kOuts (kU i) (d2 + 1 + k) ∧
        (kState i1 (d1 + 1 + k)).Mk0 = (kState i (d2 + 1 + k)).Mk0 ∧
        (kState i1 (d1 + 1 + k)).Mk1 = (kState i (d2 + 1 + k)).Mk1 ∧
        (kState i1 (d1 + 1 + k)).Mk2 = (kState i (d2 + 1 + k)).Mk2 := by
  intro i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  obtain ⟨hsim, hrq, -, -, -⟩ := k_chain_loc (kInAt i1) (kInAt i) F hok1 hok2 B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn
  have hdn0 : ∀ (j : KIn dom) (d : Nat), KRunOK (kInAt j) F → (kInAt j d).dn = true →
      kr_doneR (R (kInAt j) (d + 1)) = false := by
    intro j d ok hd
    have hq : ∀ t, kReq (R (kInAt j) t) = false → (kInAt j t).dn = false := fun t h => (ok.quiet t h).2
    have hr : kReq (R (kInAt j) d) = true := by
      cases h : kReq (R (kInAt j) d)
      · rw [hq d h] at hd; exact absurd hd (by decide)
      · rfl
    have hop : kr_opRunR (R (kInAt j) d) = true := by
      have h1 := (run_invK _ hq d).req; rw [hr] at h1
      have h2 := h1.symm
      simp only [Bool.and_eq_true] at h2; exact h2.1
    exact (w_step _ (kInAt j d) ((run_invK _ hq d).op hop).1).2.2.1
  have hk' : ∀ j, j < k → kr_stR (R (kInAt i1) (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (R (kInAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [k_R]; exact hk j hj
  obtain ⟨e, ed, er⟩ := k_after (kInAt i1) (kInAt i) F hok1 hok2 (d1 + 1) (d2 + 1) hsim.1
    (by rw [hdn0 i1 d1 hok1 hd1, hdn0 i d2 hok2 hd2]) hrq k hk'
  have er2 : kReq (R (kInAt i) (d2 + 1 + k)) = false := by
    have := congrArg kReq e; simp only [kReq, nrm_C] at this; simp only [kReq]; rw [← this]; exact er
  have hS1 : KSim (kState i1 (d1 + 1 + k)) (kState i (d2 + 1 + k)) := by
    rw [← k_R, ← k_R]
    exact ksim_of_lat e (run_invK _ hq1 _) (run_lat _ hq1 _) (run_lat _ hq2 _)
      (latK_noreq _ (run_invK _ hq1 _) er) (latK_noreq _ (run_invK _ hq2 _) er2)
  rw [k_R, k_R] at e ed
  refine ⟨hS1, ?_, ?_, ?_, ?_⟩
  · rw [(k_outs i1 _).1, (k_outs i _).1]
    have hst : kr_stR (kState i1 (d1 + 1 + k)) = kr_stR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_stR e; exact this
    have hcur : kr_curR (kState i1 (d1 + 1 + k)) = kr_curR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_curR e; exact this
    have hp : kr_pR (kState i1 (d1 + 1 + k)) = kr_pR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_pR e; exact this
    simp only [kOutsS, kl_isIDLE, hst, hcur, hp, ed]
  · have := congrArg KSt.Mk0 e; exact this
  · have := congrArg KSt.Mk1 e; exact this
  · have := congrArg KSt.Mk2 e; exact this

/-- KEYGEN IDLE AFTER ITS RESULT, LOCALIZED (`k_idle_core` with `KCmdPre` up to `B1 > d1`, `B2 > d2`): from the first
    idle cycle, while neither side gets a command, the states stay equal up to `nrm`. Commands after the bounds (which
    may depend on this result) are not compared. -/
theorem k_idle_loc (i : KIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : KRunOK (kInAt i) F) :
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ B1 B2, KCmdPre (kInAt i1) (kInAt i) B1 B2 →
      ∀ d1 d2, d1 < B1 → d2 < B2 → (kInAt i1 d1).dn = true → (kInAt i d2).dn = true →
        kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        kr_stR (kState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → kNoCmd (kInAt i1 (d1 + 1 + k + j)) ∧ kNoCmd (kInAt i (d2 + 1 + k + j))) →
        nrm (kState i1 (d1 + 1 + k + m)) = nrm (kState i (d2 + 1 + k + m)) ∧
        kr_stR (kState i1 (d1 + 1 + k + m)) = 0#6 := by
  have H := k_result_loc i F hok2
  intro i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk h0 m hm
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  have e0 := (H i1 S' hS' hO' hW hF B1 B2 hext d1 d2 hb1 hb2 hd1 hd2 hn k hk).1.1
  have h0' : kr_stR (kState i (d2 + 1 + k)) = 0#6 := by
    have := congrArg kr_stR e0; rw [← h0]; exact this.symm
  have e1 := k_idle_run (kInAt i1) hq1 (d1 + 1 + k) (by rw [k_R]; exact h0) m (fun j hj => (hm j hj).1)
  have e2 := k_idle_run (kInAt i) hq2 (d2 + 1 + k) (by rw [k_R]; exact h0') m (fun j hj => (hm j hj).2)
  rw [k_R, k_R] at e1 e2
  refine ⟨by rw [e1, e2, e0], ?_⟩
  have := congrArg kr_stR e1; rw [← h0]; exact this

/-! ## 3. The phase of a keygen completion -/

theorem ite_cases2 {α : Type} {c : Prop} [Decidable c] {a b v : α} (h : (if c then a else b) = v) :
    (c ∧ a = v) ∨ (¬ c ∧ b = v) := by
  by_cases hc : c
  · left; simp only [hc, ite_true] at h; exact ⟨hc, h⟩
  · right; simp only [hc, ite_false] at h; exact ⟨hc, h⟩

set_option hygiene false in
/-- Case analysis along the conditions of keygen's next-state mux `kn_stR` (hypothesis `e : kn_stR s x = r`). -/
macro "kst_split" : tactic => `(tactic| (
  unfold kn_stR at e
  simp only [vmux, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W,
    kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF,
    kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE,
    band_def] at e
  repeat (any_goals (first | (have hh := ite_cases2 e; clear e; rcases hh with ⟨hc, e⟩ | ⟨hn, e⟩)))))

set_option maxHeartbeats 4000000 in
/-- `FE` (30) is entered only from `FO_D` (29). -/
theorem kn_st30 (s : KSt) (x : KInV) (e : kn_stR s x = 30#6) : kr_stR s = 29#6 := by
  kst_split
  all_goals first | exact absurd e (by decide) | simp_all

set_option maxHeartbeats 4000000 in
/-- `FO_D` (29) is entered only from `FO_W` (28) on the operation's `opDone`. -/
theorem kn_st29 (s : KSt) (x : KInV) (e : kn_stR s x = 29#6) : kr_stR s = 28#6 ∧ kl_opDone s x = true := by
  kst_split
  all_goals first | exact absurd e (by decide) | simp_all

set_option maxHeartbeats 4000000 in
/-- `FO_W` (28) is entered only from `FO_L` (27), or kept without `opDone`. -/
theorem kn_st28 (s : KSt) (x : KInV) (e : kn_stR s x = 28#6) :
    kr_stR s = 27#6 ∨ (kr_stR s = 28#6 ∧ kl_opDone s x = false) := by
  kst_split
  all_goals first | exact absurd e (by decide) | (left; simp_all; done) | (right; simp_all; done) |
    (right; constructor <;> simp_all)

theorem kind_fol (s : KSt) (x : KInV) (h : kr_stR s = 27#6) : kn_kindR s x = 8#4 := by
  simp [kn_kindR, kl_isKY_L, kl_isSEC_L, kl_isCC_L, kl_isCW_L, kl_isPK_L, kl_isND_L, kl_isSU_L, kl_isFO_L, kl_isCH_C,
    vmux, h]

theorem kR_succ (x : Nat → KInV) (t : Nat) : R x (t + 1) = kP (R x t) (x t) := rfl
theorem k0_st (x : Nat → KInV) : kr_stR (R x 0) = 0#6 := rfl
theorem k0_done (x : Nat → KInV) : kr_doneR (R x 0) = false := rfl

/-- In `FO_W` the operation is the fold (kind 8), a hash. -/
theorem run_kind28 (x : Nat → KInV) : ∀ t, kr_stR (R x t) = 28#6 → kr_kindR (R x t) = 8#4
  | 0 => fun h => by rw [k0_st] at h; exact absurd h (by decide)
  | t + 1 => fun h => by
    rw [kR_succ, kr_stR_kP] at h
    rw [kR_succ, kr_kindR_kP]
    rcases kn_st28 _ _ h with h27 | ⟨h28, -⟩
    · exact kind_fol _ _ h27
    · have hW : kIsW (R x t) := by unfold kIsW; simp [h28]
      rw [(w_step _ _ hW).1]; exact run_kind28 x t h28

theorem launch_28 (s : KSt) (x : KInV) (h : kr_stR s = 28#6) : kn_launchR s x = false := by
  simp [kn_launchR, kl_isKY_L, kl_isSEC_L, kl_isCC_L, kl_isCW_L, kl_isPK_L, kl_isND_L, kl_isSU_L, kl_isFO_L, kl_isCH_C,
    band_def, bor_def, h]
theorem launch_29 (s : KSt) (x : KInV) (h : kr_stR s = 29#6) : kn_launchR s x = false := by
  simp [kn_launchR, kl_isKY_L, kl_isSEC_L, kl_isCC_L, kl_isCW_L, kl_isPK_L, kl_isND_L, kl_isSU_L, kl_isFO_L, kl_isCH_C,
    band_def, bor_def, h]

/-- No request runs in a state that is not a W state (`InvK`). -/
theorem noreq_notW (s : KSt) (hI : InvK s) (h : ¬ kIsW s) : kReq s = false := by
  rw [hI.req]
  cases hx : kr_opRunR s
  · rfl
  · exact absurd (hI.op hx).1 h

/-- THE PHASE OF A KEYGEN COMPLETION: if `doneR` (keygen's `done` output) is high at `d`, then `d = p + 3` where `p`
    is a port `done` (the fold's hash in `FO_W`), and over `p + 1`, `p + 2` (`FO_D`, `FE`) keygen is busy, launches no
    hash and gets no port `done`. So `d` is the first idle cycle after the port `done` at `p`, reached after the stretch
    `k = 2` of `k_result_loc`. -/
theorem k_done_phase (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (d : Nat)
    (h : kr_doneR (R x d) = true) :
    ∃ p, d = p + 3 ∧ (x p).dn = true ∧
      (∀ j, j < 2 → kr_stR (R x (p + 1 + j)) ≠ 0#6 ∧ kLaunchH (R x (p + 1 + j)) = false) ∧
      kr_stR (R x d) = 0#6 ∧ (x (p + 1)).dn = false ∧ (x (p + 2)).dn = false := by
  have hd0 : kr_stR (R x d) = 0#6 := (run_invK x hq d).dn h
  match d, h, hd0 with
  | 0, h, _ => rw [k0_done] at h; exact absurd h (by decide)
  | 1, h, _ =>
    rw [kR_succ, kr_doneR_kP] at h
    have h30 : kr_stR (R x 0) = 30#6 := by simpa [kn_doneR, kl_isFE] using h
    rw [k0_st] at h30; exact absurd h30 (by decide)
  | 2, h, _ =>
    rw [kR_succ, kr_doneR_kP] at h
    have h30 : kr_stR (R x 1) = 30#6 := by simpa [kn_doneR, kl_isFE] using h
    rw [kR_succ, kr_stR_kP] at h30
    have := kn_st30 _ _ h30
    rw [k0_st] at this; exact absurd this (by decide)
  | g + 3, h, hd0 =>
    rw [show g + 3 = (g + 2) + 1 by omega, kR_succ, kr_doneR_kP] at h
    have h30 : kr_stR (R x (g + 2)) = 30#6 := by simpa [kn_doneR, kl_isFE] using h
    have h30' := h30
    rw [show g + 2 = (g + 1) + 1 by omega, kR_succ, kr_stR_kP] at h30'
    have h29 := kn_st30 _ _ h30'
    have h29' := h29
    rw [kR_succ, kr_stR_kP] at h29'
    obtain ⟨h28, hod⟩ := kn_st29 _ _ h29'
    have hk8 := run_kind28 x g h28
    have hhash : kl_isHash (R x g) = true := by
      simp [kl_isHash, kl_kCOPY, kl_kWR, hk8, bnot_def, band_def]
    have hdn : (x g).dn = true := by
      simpa [kl_opDone, vmux, hhash] using hod
    have nW29 : ¬ kIsW (R x (g + 1)) := by unfold kIsW; rw [h29]; decide
    have nW30 : ¬ kIsW (R x (g + 2)) := by unfold kIsW; rw [h30]; decide
    refine ⟨g, rfl, hdn, fun j hj => ?_, hd0, hq _ (noreq_notW _ (run_invK x hq _) nW29),
      hq _ (noreq_notW _ (run_invK x hq _) nW30)⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · refine ⟨by rw [show g + 1 + 0 = g + 1 by omega, h29]; decide, ?_⟩
      have l1 : kr_launchR (R x (g + 1)) = false := by rw [kR_succ, kr_launchR_kP]; exact launch_28 _ _ h28
      rw [show g + 1 + 0 = g + 1 by omega]
      simp only [kLaunchH, l1, Bool.false_and]
    · refine ⟨by rw [show g + 1 + 1 = g + 2 by omega, h30]; decide, ?_⟩
      have l2 : kr_launchR (R x (g + 2)) = false := by
        rw [show g + 2 = (g + 1) + 1 from rfl, kR_succ, kr_launchR_kP]; exact launch_29 _ _ h29
      rw [show g + 1 + 1 = g + 2 by omega]
      simp only [kLaunchH, l2, Bool.false_and]

end Sparkle.IP.PQC.Proof.KeygenLoc

#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.ktr_ok
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.ktr_cmds
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.k_chain_loc
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.k_result_loc
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.k_idle_loc
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.kn_st30
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.kn_st29
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.kn_st28
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.run_kind28
#print axioms Sparkle.IP.PQC.Proof.KeygenLoc.k_done_phase
