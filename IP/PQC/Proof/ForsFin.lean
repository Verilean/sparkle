/-
  IP.PQC.Proof.ForsFin — FORS's RESULT AT ITS COMPLETIONS (the `FE` step, the `doneR` pulse), aligned by the RANK of the
  completion, for any two FORS runs with the run contract and prefix-compatible idle commands
  (notes/pqc/shared-sponge.md, section 15.27).

  `f_chain` compares the two runs at port `done`s of the same rank. A FORS completion (the cycle `f` in state `FE`, the
  next cycle `f + 1` idle with `doneR`) is not a port `done`: it follows the last port `done` of the run after some
  non-hash steps. This module walks both runs from one EVENT to the next, an event being a port `done` or an `FE` cycle
  (`fev`), keeping `FRel` (equal states up to `nrm`, no request running, equal command / port / request lists, equal
  port-done count) at the cycle after each event:
  * `fnext_ev`: from `FRel` at `t1` / `t2` to the next events `e1` / `e2` of each run: `FRel` after them and the same
    kind (an `FE` on one side is an `FE` on the other); the hash request case is `fnext_req`;
  * `fev_key`: at events of the same rank (`nev`), `FRel` after them and the same kind;
  * `f_fin`: at `FE` cycles of the same rank among the `FE` cycles (`nfe`, the number of earlier completions), `FRel`
    after them; the ranks among all events then agree because the event count is the port-done count plus the `FE`
    count (`nev_split`) and `FRel` carries the port-done count;
  * `f_fin_loc`: the same with the idle commands compared only up to bounds `B1 > f1`, `B2 > f2` (`FCmdPre`,
    truncation `ftr` as in `f_chain_loc`);
  * `f_fin_res`: at the cycle after the `FE` cycles (the `doneR` pulse): `doneR` on both sides, the seven register
    outputs `fOutsS` (in particular the public key `pkLo` / `pkMid` / `pkHi` and `rdOk = okR`), the signature memory
    `Msig`, `okR`, the latched tree count `nTR` and the number of port `done`s so far (`fndone`) agree, as do the
    requests, the accepted pairs and the received bytes.
  Value-level: stated on the runs `R x` of FORS's register function, for the top (`fInAt (fI0 x)`) and the closed
  model (`xfG`) alike.
-/
import IP.PQC.Proof.ForsEv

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

/-- AT EVENTS OF THE SAME RANK: `FRel` after them, same kind. -/
theorem fev_key (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F)
    (hext : ∀ T1 T2, fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1) :
    ∀ e1 e2, fev x1 e1 = true → fev x2 e2 = true → nev x1 e1 = nev x2 e2 →
      FRel x1 x2 (e1 + 1) (e2 + 1) ∧ fFE (R x1 e1) = fFE (R x2 e2) := by
  intro e1
  induction e1 using Nat.strongRecOn with
  | _ e1 ih =>
  intro e2 he1 he2 hn
  cases hk : nev x1 e1 with
  | zero =>
    have z1 := cnt_zero (fev x1) e1 hk
    have z2 := cnt_zero (fev x2) e2 (by unfold nev at hn; rw [← hn]; exact hk)
    exact fnext_ev x1 x2 F ok1 ok2 hext _ 0 0 e1 e2 rfl (frel_init x1 x2) (Nat.zero_le _) (Nat.zero_le _)
      he1 (fun u _ b => z1 u b) he2 (fun u _ b => z2 u b)
  | succ j =>
    obtain ⟨p1, hp1, hpe1, hpn1, hpf1⟩ := cnt_last (fev x1) e1 j hk
    obtain ⟨p2, hp2, hpe2, hpn2, hpf2⟩ := cnt_last (fev x2) e2 j (by unfold nev at hn; rw [← hn]; exact hk)
    have hR := (ih p1 hp1 p2 hpe1 hpe2 (by unfold nev; rw [hpn1, hpn2])).1
    exact fnext_ev x1 x2 F ok1 ok2 hext _ (p1 + 1) (p2 + 1) e1 e2 rfl hR (by omega) (by omega)
      he1 (fun u a b => hpf1 u (by omega) b) he2 (fun u a b => hpf2 u (by omega) b)

/-! ## 4. At completions of the same rank -/

theorem fev_of_fe (x : Nat → FInV) (t : Nat) (h : fFE (R x t) = true) : fev x t = true := by
  simp [fev, h]

/-- One direction of the rank argument: a run cannot reach its `k`-th completion at an earlier event rank. -/
theorem rank_le (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F)
    (hext : ∀ T1 T2, fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1)
    (f1 f2 : Nat) (hf1 : fFE (R x1 f1) = true) (hf2 : fFE (R x2 f2) = true) (hn : nfe x1 f1 = nfe x2 f2) :
    ¬ nev x1 f1 < nev x2 f2 := by
  intro h
  have hq1 : ∀ t, fReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  obtain ⟨g2, hg2, hge, hgn⟩ := cnt_rank (fev x2) f2 (nev x1 f1) h
  have hgn' : nev x2 g2 = nev x1 f1 := hgn
  have K := fev_key x1 x2 F ok1 ok2 hext f1 g2 (fev_of_fe x1 f1 hf1) hge hgn'.symm
  have hG : fFE (R x2 g2) = true := K.2 ▸ hf1
  have nd := K.1.nd
  have s1 := nev_split x1 hq1 (f1 + 1)
  have s2 := nev_split x2 hq2 (g2 + 1)
  have n1 : nev x1 (f1 + 1) = nev x1 f1 + 1 := by unfold nev; rw [cnt_succ, fev_of_fe x1 f1 hf1]; rfl
  have n2 : nev x2 (g2 + 1) = nev x2 g2 + 1 := by unfold nev; rw [cnt_succ, hge]; rfl
  have m1 : nfe x1 (f1 + 1) = nfe x1 f1 + 1 := by unfold nfe; rw [cnt_succ, hf1]; rfl
  have m2 : nfe x2 (g2 + 1) ≤ nfe x2 f2 := cnt_le _ _ _ (by omega)
  omega

/-- FORS AT COMPLETIONS OF THE SAME RANK (all-length command compatibility): at `FE` cycles `f1` / `f2` with the
    same number of earlier completions, `FRel` holds at the cycle after them (the `doneR` cycle). -/
theorem f_fin (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F)
    (hext : ∀ T1 T2, fcmds x1 T1 <+: fcmds x2 T2 ∨ fcmds x2 T2 <+: fcmds x1 T1)
    (f1 f2 : Nat) (hf1 : fFE (R x1 f1) = true) (hf2 : fFE (R x2 f2) = true) (hn : nfe x1 f1 = nfe x2 f2) :
    FRel x1 x2 (f1 + 1) (f2 + 1) := by
  have a := rank_le x1 x2 F ok1 ok2 hext f1 f2 hf1 hf2 hn
  have b := rank_le x2 x1 F ok2 ok1 (fun T1 T2 => (hext T2 T1).symm) f2 f1 hf2 hf1 hn.symm
  exact (fev_key x1 x2 F ok1 ok2 hext f1 f2 (fev_of_fe x1 f1 hf1) (fev_of_fe x2 f2 hf2) (by omega)).1

theorem nfe_ftr (x : Nat → FInV) (B T : Nat) (h : T ≤ B) : nfe (ftr x B) T = nfe x T := by
  unfold nfe
  exact cnt_congr _ _ T (fun t ht => by rw [ftr_R x B t (by omega)])

/-- FORS AT COMPLETIONS OF THE SAME RANK, LOCALIZED: the idle commands compared only up to `B1 > f1`, `B2 > f2`. -/
theorem f_fin_loc (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F) (B1 B2 : Nat) (hext : FCmdPre x1 x2 B1 B2)
    (f1 f2 : Nat) (hb1 : f1 < B1) (hb2 : f2 < B2)
    (hf1 : fFE (R x1 f1) = true) (hf2 : fFE (R x2 f2) = true) (hn : nfe x1 f1 = nfe x2 f2) :
    FRel x1 x2 (f1 + 1) (f2 + 1) := by
  have H := f_fin (ftr x1 B1) (ftr x2 B2) F (ftr_ok x1 F ok1 B1) (ftr_ok x2 F ok2 B2)
    (pre_all _ _ _ _ B1 B2 (ftr_cmds x1 B1) (ftr_cmds x2 B2) hext) f1 f2
    (by rw [ftr_R x1 B1 f1 (by omega)]; exact hf1) (by rw [ftr_R x2 B2 f2 (by omega)]; exact hf2)
    (by rw [nfe_ftr x1 B1 f1 (by omega), nfe_ftr x2 B2 f2 (by omega)]; exact hn)
  obtain ⟨hs, hi, hc, hin, hout, hr, hnd⟩ := H
  rw [ftr_R x1 B1 _ (by omega), ftr_R x2 B2 _ (by omega)] at hs
  rw [ftr_R x1 B1 _ (by omega)] at hi
  rw [ftr_cmds, ftr_cmds, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hc
  rw [ftr_ins x1 B1 _ (by omega), ftr_ins x2 B2 _ (by omega)] at hin
  rw [ftr_outs x1 B1 _ (by omega), ftr_outs x2 B2 _ (by omega)] at hout
  rw [ftr_reqs x1 B1 _ (by omega), ftr_reqs x2 B2 _ (by omega)] at hr
  rw [ftr_ndone x1 B1 _ (by omega), ftr_ndone x2 B2 _ (by omega)] at hnd
  exact ⟨hs, hi, hc, hin, hout, hr, hnd⟩

/-! ## 5. The result at the `doneR` cycle -/

/-- `doneR` at the cycle after an `FE` cycle. -/
theorem doneR_succ (x : Nat → FInV) (f : Nat) : fr_doneR (R x (f + 1)) = fFE (R x f) := by
  show fr_doneR (fP (R x f) (x f)) = _
  rw [fr_doneR_fP]; rfl

theorem done_after_fe (x : Nat → FInV) (f : Nat) (h : fFE (R x f) = true) : fr_doneR (R x (f + 1)) = true := by
  rw [doneR_succ]; exact h

/-- Parts of the state kept by `nrm` (stated for state variables, so that the comparison does not unfold a run). -/
theorem nrm_parts {s s' : FSt} (h : nrm s = nrm s') :
    fr_stR s = fr_stR s' ∧ fr_curR s = fr_curR s' ∧ fr_okR s = fr_okR s' ∧ fr_nTR s = fr_nTR s' ∧ s.Msig = s'.Msig := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg fr_stR h; exact this
  · have := congrArg fr_curR h; exact this
  · have := congrArg fr_okR h; exact this
  · have := congrArg fr_nTR h; exact this
  · have := congrArg FSt.Msig h; exact this

/-- FORS'S RESULT AT ITS COMPLETION, LOCALIZED: at the cycle after `FE` cycles of the same rank (the `doneR` cycle),
    both sides show `doneR`, the same seven register outputs (`busy`, `done`, `stage`, the public key `pkLo` /
    `pkMid` / `pkHi` gated by `okR`, `rdOk`), the same signature memory, `okR`, tree count `nTR` and number of port
    `done`s; the requests, accepted pairs and received bytes so far agree. -/
theorem f_fin_res (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F) (B1 B2 : Nat) (hext : FCmdPre x1 x2 B1 B2)
    (f1 f2 : Nat) (hb1 : f1 < B1) (hb2 : f2 < B2)
    (hf1 : fFE (R x1 f1) = true) (hf2 : fFE (R x2 f2) = true) (hn : nfe x1 f1 = nfe x2 f2) :
    FSim (R x1 (f1 + 1)) (R x2 (f2 + 1)) ∧
    fr_doneR (R x1 (f1 + 1)) = true ∧ fr_doneR (R x2 (f2 + 1)) = true ∧
    fOutsS (R x1 (f1 + 1)) = fOutsS (R x2 (f2 + 1)) ∧
    (R x1 (f1 + 1)).Msig = (R x2 (f2 + 1)).Msig ∧
    fr_okR (R x1 (f1 + 1)) = fr_okR (R x2 (f2 + 1)) ∧
    fr_nTR (R x1 (f1 + 1)) = fr_nTR (R x2 (f2 + 1)) ∧
    fndone x1 (f1 + 1) = fndone x2 (f2 + 1) ∧
    freqs x1 (f1 + 1) = freqs x2 (f2 + 1) ∧
    (fPort x1).ins 0 (f1 + 1) = (fPort x2).ins 0 (f2 + 1) ∧
    (fPort x1).outs 0 (f1 + 1) = (fPort x2).outs 0 (f2 + 1) := by
  have hq1 : ∀ t, fReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  have hR := f_fin_loc x1 x2 F ok1 ok2 B1 B2 hext f1 f2 hb1 hb2 hf1 hf2 hn
  have e := hR.sim
  have d1 := done_after_fe x1 f1 hf1
  have d2 := done_after_fe x2 f2 hf2
  obtain ⟨hst, hcur, hok, hnt, hms⟩ := nrm_parts e
  refine ⟨fsim_of_lat e (run_invF x1 hq1 _) (run_lat x1 hq1 _) (run_lat x2 hq2 _), d1, d2, ?_,
    hms, hok, hnt, hR.nd, hR.reqs, hR.ins, hR.outs⟩
  simp only [fOutsS, fl_isIDLE, hst, hcur, hok, d1, d2]

end Sparkle.IP.PQC.Proof.ForsFin

#print axioms Sparkle.IP.PQC.Proof.ForsFin.fev_key
#print axioms Sparkle.IP.PQC.Proof.ForsFin.rank_le
#print axioms Sparkle.IP.PQC.Proof.ForsFin.f_fin
#print axioms Sparkle.IP.PQC.Proof.ForsFin.f_fin_loc
#print axioms Sparkle.IP.PQC.Proof.ForsFin.nrm_parts
#print axioms Sparkle.IP.PQC.Proof.ForsFin.doneR_succ
#print axioms Sparkle.IP.PQC.Proof.ForsFin.f_fin_res
