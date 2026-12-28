/-
  IP.PQC.Proof.KeygenChain — keygen's whole run, hash request after hash request (notes/pqc/shared-sponge.md, section
  15.9), the analogue of IP/PQC/Proof/ForsChain.lean.

  Two runs of keygen from reset (inputs `x1`, `x2`), each with a port that satisfies the run contract `KRunOK` (quiet
  while the adapter's `req` is low — phrased on `req`, not on `opRunR`: the copy and write operations run with `opRunR`
  but make no sponge request; every hash request window from the cycle after the launch to its first `done` is a
  `ClientOK` window, same `F`), and the same command sequence (`kcmds`: `start` / `loadEn` with their data, presented
  while idle). Then for every `n`: after the `n`-th `done` of each run the two states are `KSim`, and up to there the
  two made the same requests (`kreqs`: the `ds` / `len` latched at each hash launch), had the same pairs accepted and
  received the same bytes (`k_chain`). Scope: `kndone` counts the port's `done`s, so completions of the same rank are
  compared; the command sequences need only be prefix-compatible; no liveness is claimed.
-/
import IP.PQC.Proof.KeygenPhases
import IP.PQC.Proof.DigestChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestModel (acc_step prefix_last acc_split3)

/-- A hash launch (the adapter's `start`). -/
abbrev kLaunchH (s : KSt) : Bool := kr_launchR s && kl_isHash s

/-- The run contract of keygen's port (the common contract of both environments, per run). -/
structure KRunOK (x : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : Prop where
  quiet : ∀ t, kReq (R x t) = false → (x t).ov = false ∧ (x t).dn = false
  win : ∀ L d, kLaunchH (R x L) = true → L + 1 ≤ d → (x d).dn = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).dn = false) →
    ClientOK (kPort x) F (kDs (R x (L + 1))) (kLen (R x (L + 1))) (L + 1) d

/-- An idle cycle with a command. -/
def kIsCmd (x : Nat → KInV) (t : Nat) : Bool :=
  (kr_stR (R x t) == 0#6) && ((x t).start || (x t).loadEn)
/-- The commands presented while idle, with their data, up to cycle `T`. -/
def kcmds (x : Nat → KInV) (T : Nat) : List KInV := acc (kIsCmd x) (fun t => cmdX (x t)) 0 T
/-- The hash requests made up to cycle `T`: the `ds` / `len` latched at each hash launch. -/
def kreqs (x : Nat → KInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => kLaunchH (R x t)) (fun t => (kDs (R x (t + 1)), kLen (R x (t + 1)))) 0 T
/-- The number of port `done`s before cycle `T`. -/
def kndone (x : Nat → KInV) (T : Nat) : Nat := (acc (fun t => (x t).dn) (fun _ => ()) 0 T).length

theorem run_sw (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) :
    ∀ t, kr_stR (R x t) = 0#6 → kr_sWenR (R x t) = false
  | 0 => fun _ => rfl
  | t + 1 => fun h => by
    cases hx : kr_sWenR (R x (t + 1))
    · rfl
    · exact absurd h (sw_noidle _ _ (run_invK x hq t) hx)

theorem run_sw2 (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) :
    ∀ t, kr_stR (R x t) = 0#6 → kr_sWen2R (R x t) = false
  | 0 => fun _ => rfl
  | t + 1 => fun h => by
    cases hx : kr_sWen2R (R x (t + 1))
    · rfl
    · exact absurd h (sw2_noidle _ _ (run_invK x hq t) hx)

/-- Reachable states equal up to `nrm` step to states equal up to `nrm` (`k_congr`; the copy's scratch latch agrees by
    `Lat`). -/
theorem congr_run {s s' : KSt} (hI : InvK s) (hL : Lat s) (hL' : Lat s') (h : nrm s = nrm s') (y : KInV) :
    nrm (kP s y) = nrm (kP s' y) := by
  refine k_congr s s' y h (fun h0 => ?_) (fun hc => ?_)
  · have hla : kr_launchR s = false := by
      cases hx : kr_launchR s
      · rfl
      · have := (hI.la hx).1; unfold kIsW at this; rw [h0] at this
        rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
    have hop : kr_opRunR s = false := by
      cases hx : kr_opRunR s
      · rfl
      · have := (hI.op hx).1; unfold kIsW at this; rw [h0] at this
        rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
    exact ⟨hla, hop⟩
  · simp only [kl_copyCur, kl_accept, kl_kCOPY, kl_isHash, kl_kWR, vmux, band_def, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hk, hc⟩ := hc
    simp [hk] at hc
    obtain ⟨ho, hf⟩ := hc
    have hs0 := (hI.src ho).2.2.2.1 hk
    have hfr : kr_freshR s = true := by
      simp [kl_freshEff, kl_srcMem, hs0] at hf; exact hf
    have hW := hI.op ho
    have hc0 : clrA s = false := by simp [clrA, w_notidle s hW.1, hW.2, w_lnext hW.1]
    have hc0' : clrA s' = false := by rw [← clrA_nrm s', ← h, clrA_nrm]; exact hc0
    have had : kr_addrR s = kr_addrR s' := by have := congrArg kr_addrR h; simpa [hc0, hc0'] using this
    have hst : kr_stR s = kr_stR s' := by have := congrArg kr_stR h; exact this
    have hop' : kr_opRunR s' = true := by have := congrArg kr_opRunR h; simp only [kr_opRunR_nrm] at this; rw [← this]; exact ho
    have hs0' : kr_srcR s' = 0#3 := by have := congrArg kr_srcR h; simp only [kr_srcR_nrm] at this; rw [← this]; exact hs0
    have hfr' : kr_freshR s' = true := by
      have := congrArg kr_freshR h
      have hi : kl_isIDLE s = false := w_notidle s hW.1
      have hi' : kl_isIDLE s' = false := by rw [← kl_isIDLE_nrm s', ← h, kl_isIDLE_nrm]; exact hi
      simp only [kr_freshR_nrm, hi, hi', Bool.false_eq_true, ite_false] at this; rw [← this]; exact hfr
    have hm : s.Mscr = s'.Mscr := by have := congrArg KSt.Mscr h; exact this
    rw [hL.scr ho hfr hs0, hL'.scr hop' hfr' hs0', had, hm]

/-- The relation kept between the two runs at the boundaries (no request running). -/
structure KRel (x1 x2 : Nat → KInV) (t1 t2 : Nat) : Prop where
  sim : nrm (R x1 t1) = nrm (R x2 t2)
  idle : kReq (R x1 t1) = false
  cmds : kcmds x1 t1 = kcmds x2 t2
  ins : (kPort x1).ins 0 t1 = (kPort x2).ins 0 t2
  outs : (kPort x1).outs 0 t1 = (kPort x2).outs 0 t2
  reqs : kreqs x1 t1 = kreqs x2 t2
  nd : kndone x1 t1 = kndone x2 t2

theorem krel_init (x1 x2 : Nat → KInV) : KRel x1 x2 0 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem inV_noreq (s : KSt) (hI : InvK s) (h : kReq s = false) : kl_inValidS s = false := by
  have hr := hI.req; rw [h] at hr
  simp only [kl_inValidS, band_def]; rw [← hr]; rfl

/-- A cycle with no accepted pair, no output, no done, no hash launch and no command keeps the lists. -/
theorem klists_quiet (x : Nat → KInV) (t : Nat) (hv : kl_inValidS (R x t) = false) (hov : (x t).ov = false)
    (hdn : (x t).dn = false) (hla : kLaunchH (R x t) = false) (hc : kIsCmd x t = false) :
    kcmds x (t + 1) = kcmds x t ∧ (kPort x).ins 0 (t + 1) = (kPort x).ins 0 t ∧
    (kPort x).outs 0 (t + 1) = (kPort x).outs 0 t ∧ kreqs x (t + 1) = kreqs x t ∧ kndone x (t + 1) = kndone x t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold kcmds; rw [acc_step, hc]; simp
  · unfold Port.ins; rw [acc_step]; simp [kPort, hv]
  · unfold Port.outs; rw [acc_step]; simp [kPort, hov]
  · unfold kreqs; rw [acc_step]; simp only [hla]; simp
  · unfold kndone; rw [acc_step]; simp [hdn]

theorem klists_quiet4 (x : Nat → KInV) (t : Nat) (hv : kl_inValidS (R x t) = false) (hov : (x t).ov = false)
    (hdn : (x t).dn = false) (hla : kLaunchH (R x t) = false) :
    (kPort x).ins 0 (t + 1) = (kPort x).ins 0 t ∧
    (kPort x).outs 0 (t + 1) = (kPort x).outs 0 t ∧ kreqs x (t + 1) = kreqs x t ∧ kndone x (t + 1) = kndone x t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Port.ins; rw [acc_step]; simp [kPort, hv]
  · unfold Port.outs; rw [acc_step]; simp [kPort, hov]
  · unfold kreqs; rw [acc_step]; simp only [hla]; simp
  · unfold kndone; rw [acc_step]; simp [hdn]

/-- Inside a hash request window (from the cycle after the launch to the first `done`), keygen waits. -/
theorem win_wait (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (L d : Nat)
    (hla : kLaunchH (R x L) = true) (hfirst : ∀ u, L + 1 ≤ u → u < d → (x u).dn = false) (hdL : (x L).dn = false) :
    ∀ k, L + 1 + k ≤ d → kWait (R x (L + 1 + k)) := by
  have hI := run_invK x hq
  simp only [kLaunchH, Bool.and_eq_true] at hla
  intro k
  induction k with
  | zero => intro _; exact (launch_step _ _ (hI L) hla.1 hla.2 hdL).1
  | succ k ih =>
    intro hk
    rw [show L + 1 + (k + 1) = (L + 1 + k) + 1 by omega]
    exact wait_step _ _ (ih (by omega)) (hfirst _ (by omega) (by omega))

/-- The lists over a hash request window (launch at `t`, first `done` at `d`). -/
theorem kwindow_lists (x : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : KRunOK x F) (t d : Nat) (hl : kLaunchH (R x t) = true) (ht : t < d) (hd : (x d).dn = true)
    (hf : ∀ u, t ≤ u → u < d → (x u).dn = false) :
    kcmds x (d + 1) = kcmds x t ∧ kreqs x (d + 1) = kreqs x t ++ [(kDs (R x (t + 1)), kLen (R x (t + 1)))] ∧
    kndone x (d + 1) = kndone x t + 1 ∧
    (kPort x).ins 0 (d + 1) = (kPort x).ins 0 t ++ (kPort x).ins (t + 1) (d + 1 - (t + 1)) ∧
    (kPort x).outs 0 (d + 1) = (kPort x).outs 0 t ++ (kPort x).outs (t + 1) (d + 1 - (t + 1)) := by
  have hq : ∀ t, kReq (R x t) = false → (x t).dn = false := fun t h => (ok.quiet t h).2
  have inv := run_invK x hq
  have hla' := hl
  simp only [kLaunchH, Bool.and_eq_true] at hla'
  obtain ⟨hW, hop_t⟩ := (inv t).la hla'.1
  have hreq_t : kReq (R x t) = false := by rw [(inv t).req, hop_t]; rfl
  have hov_t : (x t).ov = false := (ok.quiet t hreq_t).1
  have hdn_t : (x t).dn = false := (ok.quiet t hreq_t).2
  have hwait := win_wait x hq t d hl (fun u a b => hf u (by omega) b) hdn_t
  have hwait' : ∀ u, t + 1 ≤ u → u ≤ d → kWait (R x u) := fun u a b => by
    have := hwait (u - (t + 1)) (by omega); rwa [show t + 1 + (u - (t + 1)) = u by omega] at this
  have hst_t : kr_stR (R x t) ≠ 0#6 := by
    unfold kIsW at hW; rcases hW with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  have hd' : d + 1 - (t + 1) = d - t := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold kcmds
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), acc_nil (kIsCmd x) (fun t => cmdX (x t)) (t + 1) (d - t) (fun k hk => by
      have : kr_stR (R x (t + 1 + k)) ≠ 0#6 := wait_noidle (hwait' (t + 1 + k) (by omega) (by omega))
      simp [kIsCmd, this])]
    simp [kIsCmd, hst_t]
  · unfold kreqs
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), acc_nil (fun t => kLaunchH (R x t)) _ (t + 1) (d - t)
      (fun k hk => by simp [kLaunchH, (hwait' (t + 1 + k) (by omega) (by omega)).2.2.1])]
    simp [hl]
  · unfold kndone
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), show d - t = (d - t - 1) + 1 by omega, acc_succ,
      acc_nil (fun t => (x t).dn) _ (t + 1) (d - t - 1) (fun k hk => hf (t + 1 + k) (by omega) (by omega)),
      show t + 1 + (d - t - 1) = d by omega]
    simp [hdn_t, hd]
  · unfold Port.ins
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), hd']
    simp [kPort, inV_noreq _ (inv t) hreq_t]
  · unfold Port.outs
    rw [acc_split3 _ _ t d (Nat.le_of_lt ht), hd']
    simp [kPort, hov_t]

set_option maxHeartbeats 4000000 in
/-- ONE MORE REQUEST: from related boundaries, up to the next `done` of each run. -/
theorem knext_req (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) :
    ∀ m t1 t2 d1 d2, (d1 - t1) + (d2 - t2) = m → KRel x1 x2 t1 t2 → t1 ≤ d1 → t2 ≤ d2 →
      (x1 d1).dn = true → (∀ u, t1 ≤ u → u < d1 → (x1 u).dn = false) →
      (x2 d2).dn = true → (∀ u, t2 ≤ u → u < d2 → (x2 u).dn = false) →
      KRel x1 x2 (d1 + 1) (d2 + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 d1 d2 hm hR h1 h2 hd1 hf1 hd2 hf2
  have hq1 : ∀ t, kReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  have inv1 := run_invK x1 hq1
  have inv2 := run_invK x2 hq2
  have lat1 := run_lat x1 hq1
  have lat2 := run_lat x2 hq2
  have hst : kr_stR (R x1 t1) = kr_stR (R x2 t2) := by have := congrArg kr_stR hR.sim; exact this
  have hla : kr_launchR (R x1 t1) = kr_launchR (R x2 t2) := by have := congrArg kr_launchR hR.sim; exact this
  have hhs : kl_isHash (R x1 t1) = kl_isHash (R x2 t2) := by have := congrArg kl_isHash hR.sim; exact this
  have hrq : kReq (R x1 t1) = kReq (R x2 t2) := by have := congrArg kReq hR.sim; exact this
  have hrq1 := hR.idle
  have hrq2 : kReq (R x2 t2) = false := hrq ▸ hrq1
  obtain ⟨hov1, hdn1⟩ := ok1.quiet t1 hrq1
  obtain ⟨hov2, hdn2⟩ := ok2.quiet t2 hrq2
  have hlt1 : t1 < d1 := by
    rcases Nat.lt_or_ge t1 d1 with h | h
    · exact h
    · have : t1 = d1 := by omega
      subst this; rw [hd1] at hdn1; exact absurd hdn1 (by simp)
  have hlt2 : t2 < d2 := by
    rcases Nat.lt_or_ge t2 d2 with h | h
    · exact h
    · have : t2 = d2 := by omega
      subst this; rw [hd2] at hdn2; exact absurd hdn2 (by simp)
  have hv1 : kl_inValidS (R x1 t1) = false := inV_noreq _ (inv1 t1) hrq1
  have hv2 : kl_inValidS (R x2 t2) = false := inV_noreq _ (inv2 t2) hrq2
  have hstep1 : R x1 (t1 + 1) = kP (R x1 t1) (x1 t1) := rfl
  have hstep2 : R x2 (t2 + 1) = kP (R x2 t2) (x2 t2) := rfl
  have hreqn1 : kLaunchH (R x1 t1) = false → kReq (R x1 (t1 + 1)) = false := fun h => by
    rw [hstep1, req_step]; simp only [kLaunchH] at h; rw [h, hrq1]; simp
  have hreqn2 : kLaunchH (R x2 t2) = false → kReq (R x2 (t2 + 1)) = false := fun h => by
    rw [hstep2, req_step]; simp only [kLaunchH] at h; rw [h, hrq2]; simp
  -- the opRun/hash facts at a boundary
  have hrh1 : (kr_opRunR (R x1 t1) && kl_isHash (R x1 t1)) = false := by rw [← (inv1 t1).req]; exact hrq1
  have hrh2 : (kr_opRunR (R x2 t2) && kl_isHash (R x2 t2)) = false := by rw [← (inv2 t2).req]; exact hrq2
  by_cases hL : kLaunchH (R x1 t1) = true
  · -- a hash launch: the request window
    have hL2 : kLaunchH (R x2 t2) = true := by simp only [kLaunchH] at hL ⊢; rw [← hla, ← hhs]; exact hL
    have hLL := hL
    simp only [kLaunchH, Bool.and_eq_true] at hLL
    obtain ⟨hW, -⟩ := (inv1 t1).la hLL.1
    have hst0 : kr_stR (R x1 t1) ≠ 0#6 := by
      unfold kIsW at hW; rcases hW with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
      rw [hstep1, hstep2, k_det _ _ hst0 hrh1 hdn1, congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim noX,
        ← k_det _ _ (hst ▸ hst0) hrh2 hdn2]
    have hLL2 := hL2
    simp only [kLaunchH, Bool.and_eq_true] at hLL2
    obtain ⟨hw1, hs1, hs1', hK1, -⟩ := launch_step _ (x1 t1) (inv1 t1) hLL.1 hLL.2 hdn1
    obtain ⟨hw2, hs2, hs2', hK2, -⟩ := launch_step _ (x2 t2) (inv2 t2) hLL2.1 hLL2.2 hdn2
    have ok1w := ok1.win t1 d1 hL (by omega) hd1 (fun u a b => hf1 u (by omega) b)
    have ok2w := ok2.win t2 d2 hL2 (by omega) hd2 (fun u a b => hf2 u (by omega) b)
    have hds : kDs (R x2 (t2 + 1)) = kDs (R x1 (t1 + 1)) := by have := congrArg kDs heq; exact this.symm
    have hlen : kLen (R x2 (t2 + 1)) = kLen (R x1 (t1 + 1)) := by have := congrArg kLen heq; exact this.symm
    rw [hds, hlen] at ok2w
    obtain ⟨hins, houts, -, hpost⟩ := k_request2 x1 x2 hq1 hq2 (t1 + 1) d1 (t2 + 1) d2 F _ _ ok1w ok2w
      hw1 hw2 hs1 hs2 hs1' hs2' hK1 hK2 heq
    obtain ⟨c1, r1, n1, i1, o1⟩ := kwindow_lists x1 F ok1 t1 d1 hL hlt1 hd1 hf1
    obtain ⟨c2, r2, n2, i2, o2⟩ := kwindow_lists x2 F ok2 t2 d2 hL2 hlt2 hd2 hf2
    -- after the done no request is running
    have hwd := win_wait x1 hq1 t1 d1 hL (fun u a b => hf1 u (by omega) b) hdn1 (d1 - (t1 + 1)) (by omega)
    rw [show t1 + 1 + (d1 - (t1 + 1)) = d1 by omega] at hwd
    have hreqd : kReq (R x1 (d1 + 1)) = false := by
      show kReq (kP (R x1 d1) (x1 d1)) = false
      rw [req_step, hwd.2.2.1, hd1]; simp
    refine ⟨hpost, hreqd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c1, c2]; exact hR.cmds
    · rw [i1, i2, hR.ins, hins]
    · rw [o1, o2, hR.outs, houts]
    · rw [r1, r2, hR.reqs, ← hds, ← hlen]
    · rw [n1, n2, hR.nd]
  · have hL' : kLaunchH (R x1 t1) = false := by simpa using hL
    have hL2' : kLaunchH (R x2 t2) = false := by simp only [kLaunchH] at hL' ⊢; rw [← hla, ← hhs]; exact hL'
    by_cases hS : kr_stR (R x1 t1) = 0#6
    · -- idle
      have hS2 : kr_stR (R x2 t2) = 0#6 := hst ▸ hS
      have hidle : ∀ (x : Nat → KInV) (t : Nat), InvK (R x t) → kr_stR (R x t) = 0#6 →
          kr_launchR (R x t) = false ∧ kr_opRunR (R x t) = false := by
        intro x t hI h0
        refine ⟨?_, ?_⟩
        · cases hx : kr_launchR (R x t)
          · rfl
          · have := (hI.la hx).1; unfold kIsW at this; rw [h0] at this
            rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
        · cases hx : kr_opRunR (R x t)
          · rfl
          · have := (hI.op hx).1; unfold kIsW at this; rw [h0] at this
            rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
      obtain ⟨hla1, hop1⟩ := hidle x1 t1 (inv1 t1) hS
      obtain ⟨hla2, hop2⟩ := hidle x2 t2 (inv2 t2) hS2
      by_cases hc1 : kIsCmd x1 t1 = true
      · by_cases hc2 : kIsCmd x2 t2 = true
        · -- both present a command: the same one
          have hcm : cmdX (x1 t1) = cmdX (x2 t2) := by
            have e1 : kcmds x1 (t1 + 1) = kcmds x1 t1 ++ [cmdX (x1 t1)] := by unfold kcmds; rw [acc_step, hc1]; rfl
            have e2 : kcmds x2 (t2 + 1) = kcmds x2 t2 ++ [cmdX (x2 t2)] := by unfold kcmds; rw [acc_step, hc2]; rfl
            have := hext (t1 + 1) (t2 + 1)
            rw [e1, e2, ← hR.cmds] at this
            exact prefix_last _ _ _ this
          have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
            rw [hstep1, hstep2, k_idle_det _ _ hS hla1 hop1 hdn1, hcm,
              congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim, ← k_idle_det _ _ hS2 hla2 hop2 hdn2]
          obtain ⟨i, o, r, n⟩ := klists_quiet4 x1 t1 hv1 hov1 hdn1 hL'
          obtain ⟨i', o', r', n'⟩ := klists_quiet4 x2 t2 hv2 hov2 hdn2 hL2'
          have hR' : KRel x1 x2 (t1 + 1) (t2 + 1) := by
            refine ⟨heq, hreqn1 hL', ?_, by rw [i, i']; exact hR.ins,
              by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
            have e1 : kcmds x1 (t1 + 1) = kcmds x1 t1 ++ [cmdX (x1 t1)] := by unfold kcmds; rw [acc_step, hc1]; rfl
            have e2 : kcmds x2 (t2 + 1) = kcmds x2 t2 ++ [cmdX (x2 t2)] := by unfold kcmds; rw [acc_step, hc2]; rfl
            rw [e1, e2, hcm, hR.cmds]
          exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 rfl hR' (by omega) (by omega) hd1
            (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b)
        · -- only the first run has a command now: the second holds
          have hc2' : kIsCmd x2 t2 = false := by simpa using hc2
          have hcmd2 : (x2 t2).start = false ∧ (x2 t2).loadEn = false := by
            simp [kIsCmd, hS2] at hc2'; exact hc2'
          have hhold := k_idle_hold _ (x2 t2) hS2 hla2 hop2 (run_sw x2 hq2 t2 hS2) (run_sw2 x2 hq2 t2 hS2)
            (inv2 t2).kwb hrq2 hcmd2.1 hcmd2.2 hdn2
          obtain ⟨c, i, o, r, n⟩ := klists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2'
          have hR' : KRel x1 x2 t1 (t2 + 1) :=
            ⟨hR.sim.trans (hstep2 ▸ hhold).symm, hrq1, by rw [c]; exact hR.cmds, by rw [i]; exact hR.ins,
             by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
          exact ih _ (by omega) t1 (t2 + 1) d1 d2 rfl hR' h1 (by omega) hd1 hf1 hd2
            (fun u a b => hf2 u (by omega) b)
      · -- the first run holds
        have hc1' : kIsCmd x1 t1 = false := by simpa using hc1
        have hcmd1 : (x1 t1).start = false ∧ (x1 t1).loadEn = false := by
          simp [kIsCmd, hS] at hc1'; exact hc1'
        have hhold := k_idle_hold _ (x1 t1) hS hla1 hop1 (run_sw x1 hq1 t1 hS) (run_sw2 x1 hq1 t1 hS)
          (inv1 t1).kwb hrq1 hcmd1.1 hcmd1.2 hdn1
        obtain ⟨c, i, o, r, n⟩ := klists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1'
        have hR' : KRel x1 x2 (t1 + 1) t2 :=
          ⟨(hstep1 ▸ hhold).trans hR.sim, hreqn1 hL', by rw [c]; exact hR.cmds,
           by rw [i]; exact hR.ins, by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
        exact ih _ (by omega) (t1 + 1) t2 d1 d2 rfl hR' (by omega) h2 hd1
          (fun u a b => hf1 u (by omega) b) hd2 hf2
    · -- busy without a hash request running: the step reads nothing
      have hS2 : kr_stR (R x2 t2) ≠ 0#6 := hst ▸ hS
      have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
        rw [hstep1, hstep2, k_det _ _ hS hrh1 hdn1, congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim noX,
          ← k_det _ _ hS2 hrh2 hdn2]
      have hc1 : kIsCmd x1 t1 = false := by simp [kIsCmd, hS]
      have hc2 : kIsCmd x2 t2 = false := by simp [kIsCmd, hS2]
      obtain ⟨c, i, o, r, n⟩ := klists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1
      obtain ⟨c', i', o', r', n'⟩ := klists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2
      have hR' : KRel x1 x2 (t1 + 1) (t2 + 1) :=
        ⟨heq, hreqn1 hL', by rw [c, c']; exact hR.cmds, by rw [i, i']; exact hR.ins,
         by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
      exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 rfl hR' (by omega) (by omega) hd1
        (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b)

theorem kndone_zero (x : Nat → KInV) : ∀ d, kndone x d = 0 → ∀ u, u < d → (x u).dn = false := by
  intro d
  induction d with
  | zero => intro _ u h; omega
  | succ d ih =>
    intro h u hu
    unfold kndone at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    have h1 : kndone x d = 0 := by unfold kndone; omega
    by_cases hud : u < d
    · exact ih h1 u hud
    · have : u = d := by omega
      subst this
      cases hx : (x u).dn
      · rfl
      · rw [hx] at h; simp at h

theorem kndone_last (x : Nat → KInV) : ∀ d j, kndone x d = j + 1 →
    ∃ p, p < d ∧ (x p).dn = true ∧ kndone x p = j ∧ ∀ u, p < u → u < d → (x u).dn = false := by
  intro d
  induction d with
  | zero => intro j h; simp [kndone, acc] at h
  | succ d ih =>
    intro j h
    unfold kndone at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    by_cases hx : (x d).dn = true
    · rw [if_pos hx] at h
      refine ⟨d, by omega, hx, by unfold kndone; simp at h; omega, fun u a b => by omega⟩
    · rw [if_neg hx] at h
      simp only [List.length_nil, Nat.add_zero] at h
      obtain ⟨p, hp, hpd, hpn, hpf⟩ := ih j h
      refine ⟨p, by omega, hpd, hpn, fun u a b => ?_⟩
      by_cases hud : u < d
      · exact hpf u a hud
      · have : u = d := by omega
        subst this; simpa using hx

/-- KEYGEN, HASH REQUEST AFTER HASH REQUEST (see the header): for every `n`, after the `n`-th `done` of each run the two
    states are `KSim`, and up to there the two made the same requests, had the same pairs accepted and received the
    same bytes. -/
theorem k_chain (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F)
    (hext : ∀ T1 T2, kcmds x1 T1 <+: kcmds x2 T2 ∨ kcmds x2 T2 <+: kcmds x1 T1) :
    ∀ d1 d2, (x1 d1).dn = true → (x2 d2).dn = true → kndone x1 d1 = kndone x2 d2 →
      KSim (R x1 (d1 + 1)) (R x2 (d2 + 1)) ∧ kReq (R x1 (d1 + 1)) = false ∧
      kreqs x1 (d1 + 1) = kreqs x2 (d2 + 1) ∧
      (kPort x1).ins 0 (d1 + 1) = (kPort x2).ins 0 (d2 + 1) ∧
      (kPort x1).outs 0 (d1 + 1) = (kPort x2).outs 0 (d2 + 1) := by
  have key : ∀ d1 d2, (x1 d1).dn = true → (x2 d2).dn = true → kndone x1 d1 = kndone x2 d2 →
      KRel x1 x2 (d1 + 1) (d2 + 1) := by
    intro d1
    induction d1 using Nat.strongRecOn with
    | _ d1 ih =>
    intro d2 hd1 hd2 hn
    cases hk : kndone x1 d1 with
    | zero =>
      have z1 := kndone_zero x1 d1 hk
      have z2 := kndone_zero x2 d2 (hn ▸ hk)
      exact knext_req x1 x2 F ok1 ok2 hext _ 0 0 d1 d2 rfl (krel_init x1 x2) (Nat.zero_le _) (Nat.zero_le _)
        hd1 (fun u _ b => z1 u b) hd2 (fun u _ b => z2 u b)
    | succ j =>
      obtain ⟨p1, hp1, hpd1, hpn1, hpf1⟩ := kndone_last x1 d1 j hk
      obtain ⟨p2, hp2, hpd2, hpn2, hpf2⟩ := kndone_last x2 d2 j (hn ▸ hk)
      have hR := ih p1 hp1 p2 hpd1 hpd2 (by rw [hpn1, hpn2])
      exact knext_req x1 x2 F ok1 ok2 hext _ (p1 + 1) (p2 + 1) d1 d2 rfl hR (by omega) (by omega)
        hd1 (fun u a b => hpf1 u (by omega) b) hd2 (fun u a b => hpf2 u (by omega) b)
  intro d1 d2 hd1 hd2 hn
  have hR := key d1 d2 hd1 hd2 hn
  have hq1 : ∀ t, kReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  have hidle2 : kReq (R x2 (d2 + 1)) = false := by
    have := congrArg kReq hR.sim; simp only [kReq, nrm_C] at this; simp only [kReq]; rw [← this]; exact hR.idle
  exact ⟨ksim_of_lat hR.sim (run_invK x1 hq1 _) (run_lat x1 hq1 _) (run_lat x2 hq2 _)
    (latK_noreq _ (run_invK x1 hq1 _) hR.idle) (latK_noreq _ (run_invK x2 hq2 _) hidle2), hR.idle, hR.reqs, hR.ins,
    hR.outs⟩

end Sparkle.IP.PQC.Proof.KeygenSplit

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.knext_req
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_chain
