/-
  IP.PQC.Proof.ForsEv — the event walk behind ForsFin (notes/pqc/shared-sponge.md, section 15.27): counting (`cnt`,
  `cnt_last`, `cnt_rank`), FORS's events (a port `done` or an `FE` cycle: `fev`, `nev`, `nfe`, `nev_split`) and
  `fnext_ev`: from `FRel` at `t1` / `t2` to the next events `e1` / `e2` of each run, `FRel` after them and the same
  kind (an `FE` cycle on one side is one on the other; the hash request case is `fnext_req`).
-/
import IP.PQC.Proof.ForsLoc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsFin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.ForsSplit
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.DigestModel (acc_step prefix_last)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.ForsResult (fOutsS idle_ctl)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre ftr ftr_lt ftr_R ftr_ok ftr_cmds ftr_ndone ftr_reqs ftr_ins ftr_outs)
open Sparkle.IP.PQC.Proof.CmdTrunc (pre_all acc_congr_on)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 1. Counting -/

/-- The number of cycles below `T` where `p` holds. -/
def cnt (p : Nat → Bool) (T : Nat) : Nat := (acc p (fun _ => ()) 0 T).length

theorem cnt_succ (p : Nat → Bool) (T : Nat) : cnt p (T + 1) = cnt p T + (if p T then 1 else 0) := by
  unfold cnt; rw [acc_step]; cases p T <;> simp

theorem cnt_mono (p : Nat → Bool) (a : Nat) : ∀ n, cnt p a ≤ cnt p (a + n)
  | 0 => Nat.le_refl _
  | n + 1 => by rw [← Nat.add_assoc, cnt_succ]; have := cnt_mono p a n; omega

theorem cnt_le (p : Nat → Bool) (a b : Nat) (h : a ≤ b) : cnt p a ≤ cnt p b := by
  have := cnt_mono p a (b - a); rwa [show a + (b - a) = b by omega] at this

theorem cnt_zero (p : Nat → Bool) : ∀ d, cnt p d = 0 → ∀ u, u < d → p u = false := by
  intro d
  induction d with
  | zero => intro _ u h; omega
  | succ d ih =>
    intro h u hu
    rw [cnt_succ] at h
    by_cases hud : u < d
    · exact ih (by omega) u hud
    · rw [show u = d by omega]
      cases hx : p d
      · rfl
      · rw [hx] at h; simp at h

theorem cnt_last (p : Nat → Bool) : ∀ d j, cnt p d = j + 1 →
    ∃ q, q < d ∧ p q = true ∧ cnt p q = j ∧ ∀ u, q < u → u < d → p u = false := by
  intro d
  induction d with
  | zero => intro j h; simp [cnt, acc] at h
  | succ d ih =>
    intro j h
    rw [cnt_succ] at h
    by_cases hx : p d = true
    · simp only [hx, ite_true] at h
      exact ⟨d, by omega, hx, by omega, fun u a b => by omega⟩
    · simp only [Bool.not_eq_true] at hx
      simp only [hx, Bool.false_eq_true, ite_false] at h
      obtain ⟨q, hq, hqp, hqn, hqf⟩ := ih j (by omega)
      refine ⟨q, by omega, hqp, hqn, fun u a b => ?_⟩
      by_cases hud : u < d
      · exact hqf u a hud
      · rw [show u = d by omega]; simpa using hx

theorem cnt_rank (p : Nat → Bool) : ∀ T a, a < cnt p T → ∃ g, g < T ∧ p g = true ∧ cnt p g = a := by
  intro T
  induction T with
  | zero => intro a h; simp [cnt, acc] at h
  | succ T ih =>
    intro a h
    rw [cnt_succ] at h
    by_cases ha : a < cnt p T
    · obtain ⟨g, hg, hp, hc⟩ := ih a ha
      exact ⟨g, by omega, hp, hc⟩
    · cases hx : p T
      · rw [hx] at h; simp at h; omega
      · rw [hx] at h; simp at h
        exact ⟨T, by omega, hx, by omega⟩

theorem cnt_congr (p q : Nat → Bool) (T : Nat) (h : ∀ t, t < T → p t = q t) : cnt p T = cnt q T := by
  unfold cnt
  rw [acc_congr_on p q (fun _ => ()) (fun _ => ()) 0 T (fun t _ b => ⟨h t (by omega), rfl⟩)]

/-! ## 2. Events: port `done`s and `FE` cycles -/

/-- An `FE` cycle (FORS's last state before idle; the next cycle carries `doneR`). -/
abbrev fFE (s : FSt) : Bool := fl_isFE s

/-- The completions (`FE` cycles) before `T`. -/
def nfe (x : Nat → FInV) (T : Nat) : Nat := cnt (fun t => fFE (R x t)) T

/-- An event: a port `done` or an `FE` cycle. -/
def fev (x : Nat → FInV) (t : Nat) : Bool := (x t).dn || fFE (R x t)

/-- The events before `T`. -/
def nev (x : Nat → FInV) (T : Nat) : Nat := cnt (fev x) T

theorem fndone_cnt (x : Nat → FInV) (T : Nat) : fndone x T = cnt (fun t => (x t).dn) T := rfl

theorem fe_notW (s : FSt) (h : fIsW s) : fFE s = false := by
  unfold fIsW at h
  rcases h with h|h|h|h|h|h|h|h|h <;> simp [fFE, fl_isFE, h]

theorem fe_ne0 (s : FSt) (h : fFE s = true) : fr_stR s ≠ 0#6 := by
  simp only [fFE, fl_isFE, beq_iff_eq] at h; rw [h]; decide

theorem fe_nolaunch (s : FSt) (hI : InvF s) (h : fFE s = true) : fLaunchH s = false := by
  cases hx : fr_launchR s
  · simp [fLaunchH, hx]
  · rw [fe_notW s (hI.la hx).1] at h; exact absurd h (by decide)

/-- A cycle with a request running is not an `FE` cycle. -/
theorem req_notFE (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h : fReq (R x t) = true) : fFE (R x t) = false := by
  have hI := run_invF x hq t
  have hr := hI.req; rw [h] at hr
  have hop : fr_opRunR (R x t) = true := by
    have h2 := hr.symm; simp only [Bool.and_eq_true] at h2; exact h2.1
  exact fe_notW _ (hI.op hop).1

/-- A port `done` is not an `FE` cycle (the port gives `done` only under a request). -/
theorem dn_notFE (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h : (x t).dn = true) : fFE (R x t) = false := by
  apply req_notFE x hq t
  cases hr : fReq (R x t)
  · rw [hq t hr] at h; exact absurd h (by decide)
  · rfl

/-- The events are the port `done`s plus the `FE` cycles. -/
theorem nev_split (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) :
    ∀ T, nev x T = fndone x T + nfe x T
  | 0 => rfl
  | T + 1 => by
    unfold nev nfe
    rw [fndone_cnt, cnt_succ, cnt_succ, cnt_succ, ← fndone_cnt]
    have ih := nev_split x hq T
    unfold nev nfe at ih
    rw [ih]
    cases hd : (x T).dn
    · simp [fev, hd]; omega
    · have := dn_notFE x hq T hd
      simp [fev, hd, this]; omega

/-! ## 3. From one event to the next -/

/-- FROM `FRel` TO THE NEXT EVENTS: if `FRel` holds at `t1` / `t2` and `e1` / `e2` are the first events at or after
    them, then `FRel` holds after them and they are of the same kind. -/
theorem fnext_ev (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F)
    (hext : ∀ T1 T2, fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1) :
    ∀ m t1 t2 e1 e2, (e1 - t1) + (e2 - t2) = m → FRel x1 x2 t1 t2 → t1 ≤ e1 → t2 ≤ e2 →
      fev x1 e1 = true → (∀ u, t1 ≤ u → u < e1 → fev x1 u = false) →
      fev x2 e2 = true → (∀ u, t2 ≤ u → u < e2 → fev x2 u = false) →
      FRel x1 x2 (e1 + 1) (e2 + 1) ∧ fFE (R x1 e1) = fFE (R x2 e2) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 e1 e2 hm hR h1 h2 he1 hf1 he2 hf2
  have hq1 : ∀ t, fReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  have inv1 := run_invF x1 hq1
  have inv2 := run_invF x2 hq2
  have lat1 := run_lat x1 hq1
  have lat2 := run_lat x2 hq2
  have hst : fr_stR (R x1 t1) = fr_stR (R x2 t2) := by have := congrArg fr_stR hR.sim; exact this
  have hla : fr_launchR (R x1 t1) = fr_launchR (R x2 t2) := by have := congrArg fr_launchR hR.sim; exact this
  have hhs : fl_isHash (R x1 t1) = fl_isHash (R x2 t2) := by have := congrArg fl_isHash hR.sim; exact this
  have hrq : fReq (R x1 t1) = fReq (R x2 t2) := by have := congrArg fReq hR.sim; exact this
  have hfe : fFE (R x1 t1) = fFE (R x2 t2) := by
    simp only [fFE, fl_isFE]; rw [hst]
  have hrq1 := hR.idle
  have hrq2 : fReq (R x2 t2) = false := hrq ▸ hrq1
  obtain ⟨hov1, hdn1⟩ := ok1.quiet t1 hrq1
  obtain ⟨hov2, hdn2⟩ := ok2.quiet t2 hrq2
  have hv1 : fl_inValidS (R x1 t1) = false := inV_noreq _ (inv1 t1) hrq1
  have hv2 : fl_inValidS (R x2 t2) = false := inV_noreq _ (inv2 t2) hrq2
  have hstep1 : R x1 (t1 + 1) = fP (R x1 t1) (x1 t1) := rfl
  have hstep2 : R x2 (t2 + 1) = fP (R x2 t2) (x2 t2) := rfl
  have hreqn1 : fLaunchH (R x1 t1) = false → fReq (R x1 (t1 + 1)) = false := fun h => by
    rw [hstep1, req_step]; simp only [fLaunchH] at h; rw [h, hrq1]; simp
  have hrh1 : (fr_opRunR (R x1 t1) && fl_isHash (R x1 t1)) = false := by rw [← (inv1 t1).req]; exact hrq1
  have hrh2 : (fr_opRunR (R x2 t2) && fl_isHash (R x2 t2)) = false := by rw [← (inv2 t2).req]; exact hrq2
  -- a busy step without a hash request running: both sides step, reading nothing
  have busyStep : fLaunchH (R x1 t1) = false → fr_stR (R x1 t1) ≠ 0#6 → FRel x1 x2 (t1 + 1) (t2 + 1) := by
    intro hL' hS
    have hL2' : fLaunchH (R x2 t2) = false := by simp only [fLaunchH] at hL' ⊢; rw [← hla, ← hhs]; exact hL'
    have hS2 : fr_stR (R x2 t2) ≠ 0#6 := hst ▸ hS
    have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
      rw [hstep1, hstep2, f_det _ _ hS hrh1 hdn1, congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim noX,
        ← f_det _ _ hS2 hrh2 hdn2]
    have hc1 : fIsCmd x1 t1 = false := by simp [fIsCmd, hS]
    have hc2 : fIsCmd x2 t2 = false := by simp [fIsCmd, hS2]
    obtain ⟨c, i, o, r, n⟩ := flists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1
    obtain ⟨c', i', o', r', n'⟩ := flists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2
    exact ⟨heq, hreqn1 hL', by rw [c, c']; exact hR.cmds, by rw [i, i']; exact hR.ins,
      by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
  by_cases c1 : t1 = e1
  · -- the event at `t1` is an `FE` cycle (no request runs, so no port `done`)
    subst c1
    have hF1 : fFE (R x1 t1) = true := by simpa [fev, hdn1] using he1
    have hF2 : fFE (R x2 t2) = true := hfe ▸ hF1
    have c2 : t2 = e2 := by
      apply Classical.byContradiction; intro c
      have := hf2 t2 (Nat.le_refl _) (by omega)
      simp [fev, hF2] at this
    subst c2
    exact ⟨busyStep (fe_nolaunch _ (inv1 t1) hF1) (fe_ne0 _ hF1), hfe⟩
  by_cases c2 : t2 = e2
  · subst c2
    have hF2 : fFE (R x2 t2) = true := by simpa [fev, hdn2] using he2
    have hF1 : fFE (R x1 t1) = true := hfe ▸ hF2
    have := hf1 t1 (Nat.le_refl _) (by omega)
    simp [fev, hF1] at this
  have lt1 : t1 < e1 := by omega
  have lt2 : t2 < e2 := by omega
  have nd1 : ∀ u, t1 ≤ u → u < e1 → (x1 u).dn = false := fun u a b => by
    have := hf1 u a b; simp only [fev, Bool.or_eq_false_iff] at this; exact this.1
  have nd2 : ∀ u, t2 ≤ u → u < e2 → (x2 u).dn = false := fun u a b => by
    have := hf2 u a b; simp only [fev, Bool.or_eq_false_iff] at this; exact this.1
  by_cases hL : fLaunchH (R x1 t1) = true
  · -- a hash launch: the next events are the port `done`s of the request (`fnext_req`)
    have hL2 : fLaunchH (R x2 t2) = true := by simp only [fLaunchH] at hL ⊢; rw [← hla, ← hhs]; exact hL
    have hw1 := win_wait x1 hq1 t1 e1 hL (fun u a b => nd1 u (by omega) b) hdn1 (e1 - (t1 + 1)) (by omega)
    have hw2 := win_wait x2 hq2 t2 e2 hL2 (fun u a b => nd2 u (by omega) b) hdn2 (e2 - (t2 + 1)) (by omega)
    rw [show t1 + 1 + (e1 - (t1 + 1)) = e1 by omega] at hw1
    rw [show t2 + 1 + (e2 - (t2 + 1)) = e2 by omega] at hw2
    have nF1 := fe_notW _ hw1.1
    have nF2 := fe_notW _ hw2.1
    have hd1 : (x1 e1).dn = true := by simpa [fev, nF1] using he1
    have hd2 : (x2 e2).dn = true := by simpa [fev, nF2] using he2
    exact ⟨fnext_req x1 x2 F ok1 ok2 hext _ t1 t2 e1 e2 rfl hR h1 h2 hd1 nd1 hd2 nd2, by rw [nF1, nF2]⟩
  · have hL' : fLaunchH (R x1 t1) = false := by simpa using hL
    have hL2' : fLaunchH (R x2 t2) = false := by simp only [fLaunchH] at hL' ⊢; rw [← hla, ← hhs]; exact hL'
    by_cases hS : fr_stR (R x1 t1) = 0#6
    · -- idle
      have hS2 : fr_stR (R x2 t2) = 0#6 := hst ▸ hS
      obtain ⟨hla1, hop1, -⟩ := idle_ctl _ (inv1 t1) hS
      obtain ⟨hla2, hop2, -⟩ := idle_ctl _ (inv2 t2) hS2
      by_cases hc1 : fIsCmd x1 t1 = true
      · by_cases hc2 : fIsCmd x2 t2 = true
        · -- both present a command: the same one
          have e1' : fcmds x1 (t1 + 1) = fcmds x1 t1 ++ [cmdX (x1 t1)] := by unfold fcmds; rw [acc_step, hc1]; rfl
          have e2' : fcmds x2 (t2 + 1) = fcmds x2 t2 ++ [cmdX (x2 t2)] := by unfold fcmds; rw [acc_step, hc2]; rfl
          have hcm : cmdX (x1 t1) = cmdX (x2 t2) := by
            have := hext (t1 + 1) (t2 + 1)
            rw [e1', e2', ← hR.cmds] at this
            exact prefix_last _ _ _ this
          have heq : nrm (R x1 (t1 + 1)) = nrm (R x2 (t2 + 1)) := by
            rw [hstep1, hstep2, f_idle_det _ _ hS hla1 hop1 hdn1, hcm,
              congr_run (inv1 t1) (lat1 t1) (lat2 t2) hR.sim, ← f_idle_det _ _ hS2 hla2 hop2 hdn2]
          obtain ⟨i, o, r, n⟩ := flists_quiet4 x1 t1 hv1 hov1 hdn1 hL'
          obtain ⟨i', o', r', n'⟩ := flists_quiet4 x2 t2 hv2 hov2 hdn2 hL2'
          have hR' : FRel x1 x2 (t1 + 1) (t2 + 1) :=
            ⟨heq, hreqn1 hL', by rw [e1', e2', hcm, hR.cmds], by rw [i, i']; exact hR.ins,
              by rw [o, o']; exact hR.outs, by rw [r, r']; exact hR.reqs, by rw [n, n']; exact hR.nd⟩
          exact ih _ (by omega) (t1 + 1) (t2 + 1) e1 e2 rfl hR' (by omega) (by omega) he1
            (fun u a b => hf1 u (by omega) b) he2 (fun u a b => hf2 u (by omega) b)
        · -- only the first run has a command now: the second holds
          have hc2' : fIsCmd x2 t2 = false := by simpa using hc2
          have hcmd2 : (x2 t2).start = false ∧ (x2 t2).loadEn = false ∧ (x2 t2).loadIdxEn = false := by
            simp [fIsCmd, hS2] at hc2'; exact ⟨hc2'.1.1, hc2'.1.2, hc2'.2⟩
          have hhold := f_idle_hold _ (x2 t2) hS2 hla2 hop2 (run_sw x2 hq2 t2 hS2) hrq2 hcmd2.1 hcmd2.2.1
            hcmd2.2.2 hdn2
          obtain ⟨c, i, o, r, n⟩ := flists_quiet x2 t2 hv2 hov2 hdn2 hL2' hc2'
          have hR' : FRel x1 x2 t1 (t2 + 1) :=
            ⟨hR.sim.trans (hstep2 ▸ hhold).symm, hrq1, by rw [c]; exact hR.cmds, by rw [i]; exact hR.ins,
             by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
          exact ih _ (by omega) t1 (t2 + 1) e1 e2 rfl hR' h1 (by omega) he1 hf1 he2
            (fun u a b => hf2 u (by omega) b)
      · -- the first run holds
        have hc1' : fIsCmd x1 t1 = false := by simpa using hc1
        have hcmd1 : (x1 t1).start = false ∧ (x1 t1).loadEn = false ∧ (x1 t1).loadIdxEn = false := by
          simp [fIsCmd, hS] at hc1'; exact ⟨hc1'.1.1, hc1'.1.2, hc1'.2⟩
        have hhold := f_idle_hold _ (x1 t1) hS hla1 hop1 (run_sw x1 hq1 t1 hS) hrq1 hcmd1.1 hcmd1.2.1
          hcmd1.2.2 hdn1
        obtain ⟨c, i, o, r, n⟩ := flists_quiet x1 t1 hv1 hov1 hdn1 hL' hc1'
        have hR' : FRel x1 x2 (t1 + 1) t2 :=
          ⟨(hstep1 ▸ hhold).trans hR.sim, hreqn1 hL', by rw [c]; exact hR.cmds,
           by rw [i]; exact hR.ins, by rw [o]; exact hR.outs, by rw [r]; exact hR.reqs, by rw [n]; exact hR.nd⟩
        exact ih _ (by omega) (t1 + 1) t2 e1 e2 rfl hR' (by omega) h2 he1
          (fun u a b => hf1 u (by omega) b) he2 hf2
    · -- busy without a hash request running
      exact ih _ (by omega) (t1 + 1) (t2 + 1) e1 e2 rfl (busyStep hL' hS) (by omega) (by omega) he1
        (fun u a b => hf1 u (by omega) b) he2 (fun u a b => hf2 u (by omega) b)

end Sparkle.IP.PQC.Proof.ForsFin

#print axioms Sparkle.IP.PQC.Proof.ForsFin.cnt_rank
#print axioms Sparkle.IP.PQC.Proof.ForsFin.nev_split
#print axioms Sparkle.IP.PQC.Proof.ForsFin.fnext_ev
