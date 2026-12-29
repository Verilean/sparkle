/-
  IP.PQC.Proof.LayerHold — what is held while one of the layer's four ports waits, the layer idle without command,
  and the extra control invariant `LInv2` (notes section 15.10.2 items 2 / 3).

  `LInv2` (`lInv2_step`, `l_inv2_run`): a sub-unit's done pulse is set only while the layer waits on that unit
  (`eD` / `gD` / `kD`; the layer leaves `E_W` / `S_W` / `L_W` only on `found` / `fail`, `rdOk`, `done`, which are low
  while the unit is busy), and an idle sign / public-key unit has no pending write (`gS` / `kS`).
  `l_stay_E` / `l_stay_G` / `l_stay_K`: while a sub-unit is busy the layer stays in its wait state.
  `l_hold_L`: in `E_W` / `S_W` / `L_W` with the waited-for unit's completion signal low and the node port quiet, the
  layer's registers are kept EXACTLY. `l_hold_CM`: in a wait state other than a running node hash, the adapter and the
  signature memory are kept. `l_hold_subs`: in a wait state every sub-unit other than the waited-for one is kept (the
  encoding unit exactly, the others up to `gI` / `pI`). `l_idle_hold`: the layer idle without command, all ports quiet:
  `LSim (lP s x) s`.
-/
import IP.PQC.Proof.LayerSim

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerHold

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSimSub Sparkle.IP.PQC.Proof.LayerSim
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)
open Sparkle.IP.PQC.Proof.Stutter (run)

theorem clNext_quiet (c : HList Sparkle.IP.PQC.Proof.SpArbiterBridge.CS) (ds : BitVec 8) (l : BitVec 16) :
    clNext c false ds l false = c := by
  obtain ⟨a, b, d, ⟨⟩⟩ := c; rfl

theorem l_stay_E (s : LSt) (x : LInV) (hI : LInv s) (h0 : wer_stR s.E ≠ 0#3) : ln_stR s x = 3#5 := by
  have h3 := hI.eB h0
  obtain ⟨hf1, hf2⟩ := hI.E.ff h0
  have e1 : s.eFound = false := hf1
  have e2 : s.eFail = false := hf2
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_encFound, vmux, h3, e1, e2]

theorem l_stay_G (s : LSt) (x : LInV) (hI : LInv s) (h0 : wsr_stR s.G ≠ 0#5) : ln_stR s x = 6#5 := by
  have h6 := hI.gB h0
  have e1 : s.gRdOk = false := hI.G.fin h0
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h6, e1]

theorem l_stay_K (s : LSt) (x : LInV) (hI : LInv s) (h0 : wpr_stR s.K ≠ 0#5) : ln_stR s x = 10#5 := by
  have h10 := hI.kB h0
  have e1 : s.kDone = false := by
    cases hx : wpr_doneR s.K
    · exact hx
    · exact absurd (hI.K.fin hx) h0
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h10, e1]

/-- The extra control invariant (see the header). -/
structure LInv2 (s : LSt) : Prop where
  eD : wer_doneR s.E = true → lr_stR s = 3#5
  gD : wsr_doneR s.G = true → lr_stR s = 6#5
  kD : wpr_doneR s.K = true → lr_stR s = 10#5
  gS : wsr_stR s.G = 0#5 → wsr_sWenR s.G = false
  kS : wpr_stR s.K = 0#5 → wpr_sWenR s.K = false
  lD : lr_doneR s = true → lr_stR s = 0#5

theorem lInv2_init : LInv2 lS0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => rfl, fun _ => rfl, fun h => rfl⟩ <;>
    simp [lS0, weS0, weL0, wsS0, wsL0, wpS0, wpL0] at h

theorem lInv2_step (s : LSt) (x : LInV) (hI : LInv s) (h2 : LInv2 s) : LInv2 (lP s x) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · change wel_isFE s.E = true at h
    have h0 : wer_stR s.E ≠ 0#3 := by
      intro h0; simp [wel_isFE, h0] at h
    exact l_stay_E s x hI h0
  · change wsl_isFE s.G = true at h
    have h0 : wsr_stR s.G ≠ 0#5 := by
      intro h0; simp [wsl_isFE, h0] at h
    exact l_stay_G s x hI h0
  · change wpl_isFE s.K = true at h
    have h0 : wpr_stR s.K ≠ 0#5 := by
      intro h0; simp [wpl_isFE, h0] at h
    exact l_stay_K s x hI h0
  · exact (Sparkle.IP.PQC.Proof.SubIdle.ws_idle_ctl s.G (lSgnU s x) hI.G h).1
  · exact (Sparkle.IP.PQC.Proof.SubIdle.wp_idle_ctl s.K (lPkU s x) hI.K h).1
  · change ll_isFE s = true at h
    have h20 : lr_stR s = 20#5 := by simpa [ll_isFE] using h
    show ln_stR s x = 0#5
    simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h20]

/-- `LInv` and `LInv2` at every cycle of a run from reset whose ports are quiet outside their requests. -/
theorem l_inv2_run (xs : Nat → LInV) (hq : ∀ t, LQuiet (run lP lS0 xs t) (xs t)) :
    ∀ t, LInv (run lP lS0 xs t) ∧ LInv2 (run lP lS0 xs t)
  | 0 => ⟨lInv_init, lInv2_init⟩
  | t + 1 => by
    have ih := l_inv2_run xs hq t
    exact ⟨lInv_step _ _ ih.1 (hq t), lInv2_step _ _ ih.1 ih.2⟩

set_option maxHeartbeats 16000000 in
/-- In `E_W` / `S_W` / `L_W` with the waited-for unit's completion signal low and no node operation, the layer's
    registers are kept exactly. -/
theorem l_hold_L (s : LSt) (x : LInV)
    (hW : (lr_stR s = 3#5 ∧ s.eFound = false ∧ s.eFail = false) ∨ (lr_stR s = 6#5 ∧ s.gRdOk = false) ∨
      (lr_stR s = 10#5 ∧ s.kDone = false))
    (hla : lr_launchR s = false) (hop : lr_opRunR s = false) (hv : lr_vR s = false) (hdR : lr_doneR s = false)
    (hdn : x.lDone = false) : lStepS s x = s.L := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  obtain ⟨L, C, M, D, E, G, K⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, ⟨⟩⟩ := L
  simp only [lr_stR, lr_launchR, lr_opRunR, lr_idxR, lr_phR, lr_endR, lr_pR, lr_mR, lr_leftR, lr_valR, lr_rootR, lr_adrsSh, lr_layerR, lr_treeR, lr_leafR, lr_hR, lr_capR, lr_jR, lr_zR, lr_iR, lr_sjR, lr_surR, lr_cntR, lr_lcR, lr_aR, lr_vR, lr_wAR, lr_kphR, lr_kLvR, lr_kIxR, lr_kBR, lr_failR, lr_okR, lr_doneR] at hW hla hop hv hdR
  subst hla hop hv hdR
  rcases hW with ⟨h1, f1, f2⟩ | ⟨h1, f1⟩ | ⟨h1, f1⟩ <;> subst h1 <;>
  simp only [lStepS, ln_stR, ln_launchR, ln_opRunR, ln_idxR, ln_phR, ln_endR, ln_pR, ln_mR, ln_leftR, ln_valR, ln_rootR, ln_adrsSh, ln_layerR, ln_treeR, ln_leafR, ln_hR, ln_capR, ln_jR, ln_zR, ln_iR, ln_sjR, ln_surR, ln_cntR, ln_lcR, ln_aR, ln_vR, ln_wAR, ln_kphR, ln_kLvR, ln_kIxR, ln_kBR, ln_failR, ln_okR, ln_doneR, hA, hd, hc, ll_encFound, f1] at * <;>
  simp [vmux, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, lr_stR, lr_launchR, lr_opRunR, lr_idxR, lr_phR, lr_endR, lr_pR, lr_mR, lr_leftR, lr_valR, lr_rootR, lr_adrsSh, lr_layerR, lr_treeR, lr_leafR, lr_hR, lr_capR, lr_jR, lr_zR, lr_iR, lr_sjR, lr_surR, lr_cntR, lr_lcR, lr_aR, lr_vR, lr_wAR, lr_kphR, lr_kLvR, lr_kIxR, lr_kBR, lr_failR, lr_okR, lr_doneR, f1] at * <;> simp_all

/-- In a wait state other than a running node hash the adapter and the signature memory are kept. -/
theorem l_hold_CM (s : LSt) (x : LInV) (hI : LInv s) (hW : lWait s) (hla : lr_launchR s = false)
    (hdn : x.lDone = false) : (lP s x).C = s.C ∧ (lP s x).Msig = s.Msig := by
  refine ⟨?_, ?_⟩
  · show clNext s.C (lr_launchR s) 1#8 20#16 x.lDone = s.C
    rw [hla, hdn]; exact clNext_quiet _ _ _
  · show (fun a => if lp_sigByte_we s x && a == lp_sigByte_wa s x then lp_sigByte_wd s x else s.Msig a) = s.Msig
    rw [l_sig_nowrite s x hI hW]; funext a; simp

/-- In a wait state every sub-unit other than the waited-for one is kept (if its port is quiet). -/
theorem l_hold_subs (s : LSt) (x : LInV) (hI : LInv s) (h2 : LInv2 s) (hW : lWait s) (hq : LQuiet s x) :
    (lr_stR s ≠ 3#5 → (lP s x).E = s.E) ∧ (lr_stR s ≠ 6#5 → gI (lP s x).G = gI s.G) ∧
    (lr_stR s ≠ 10#5 → pI (lP s x).K = pI s.K) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, i1, i2, i3, -⟩ := l_wait_cmds s x hI hW
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := i1 h
    have hla : wer_launchR s.E = false := by
      cases hx : wer_launchR s.E
      · rfl
      · have := (hI.E.la hx).1; rw [h0] at this; exact absurd this (by decide)
    have hop : wer_opRunR s.E = false := by
      cases hx : wer_opRunR s.E
      · rfl
      · have := (hI.E.op hx).1; rw [h0] at this; exact absurd this (by decide)
    have hd : wer_doneR s.E = false := by
      cases hx : wer_doneR s.E
      · rfl
      · exact absurd (h2.eD hx) h
    have hdn : (lEncU s x).dn = false := hq.1 (by rw [hI.E.req, hop])
    exact Sparkle.IP.PQC.Proof.SubIdle.we_idle_hold _ _ h0 hla hop hd c1 c2 hdn
  · have h0 := i2 h
    have hi : wsl_isIDLE s.G = true := by simp [wsl_isIDLE, h0]
    have hop : wsr_opRunR s.G = false := g_idle_op _ hI.G hi
    have hla : wsr_launchR s.G = false := by
      cases hx : wsr_launchR s.G
      · rfl
      · exact absurd h0 (g_w_noidle (hI.G.la hx).1)
    have hd : wsr_doneR s.G = false := by
      cases hx : wsr_doneR s.G
      · rfl
      · exact absurd (h2.gD hx) h
    have hdn : (lSgnU s x).dn = false := hq.2.1 (by rw [hI.G.req, hop]; rfl)
    exact ws_idle_holdI _ _ h0 hla hop hd (h2.gS h0) c3 c4 c5 hdn
  · have h0 := i3 h
    have hi : wpl_isIDLE s.K = true := by simp [wpl_isIDLE, h0]
    have hop : wpr_opRunR s.K = false := k_idle_op _ hI.K hi
    have hla : wpr_launchR s.K = false := by
      cases hx : wpr_launchR s.K
      · rfl
      · exact absurd h0 (k_w_noidle (hI.K.la hx).1)
    have hd : wpr_doneR s.K = false := by
      cases hx : wpr_doneR s.K
      · rfl
      · exact absurd (h2.kD hx) h
    have hdn : (lPkU s x).dn = false := hq.2.2.1 (by rw [hI.K.req, hop]; rfl)
    exact wp_idle_holdI _ _ h0 hla hop hd (h2.kS h0) c6 c7 hdn


theorem li_stR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_stR s x = lr_stR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_stR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_launchR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_launchR s x = lr_launchR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_launchR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_opRunR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_opRunR s x = lr_opRunR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_opRunR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_idxR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_idxR s x = lr_idxR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_idxR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_phR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_phR s x = lr_phR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_phR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_endR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_endR s x = lr_endR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_endR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_pR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_pR s x = lr_pR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_pR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_mR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_mR s x = lr_mR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_mR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_leftR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_leftR s x = lr_leftR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_leftR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_valR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_valR s x = lr_valR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_valR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_rootR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_rootR s x = lr_rootR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_rootR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_adrsSh (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_adrsSh s x = lr_adrsSh s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_adrsSh, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_layerR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_layerR s x = lr_layerR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_layerR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_treeR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_treeR s x = lr_treeR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_treeR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_leafR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_leafR s x = lr_leafR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_leafR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_hR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_hR s x = lr_hR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_hR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_capR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_capR s x = lr_capR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_capR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_jR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_jR s x = lr_jR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_jR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_zR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_zR s x = lr_zR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_zR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_iR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_iR s x = lr_iR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_iR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_sjR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_sjR s x = lr_sjR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_sjR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_surR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_surR s x = lr_surR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_surR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_cntR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_cntR s x = lr_cntR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_cntR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_lcR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_lcR s x = lr_lcR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_lcR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_aR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_aR s x = lr_aR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_aR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_vR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_vR s x = lr_vR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_vR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_wAR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_wAR s x = lr_wAR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_wAR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_kphR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_kphR s x = lr_kphR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_kphR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_kLvR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_kLvR s x = lr_kLvR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_kLvR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_kIxR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_kIxR s x = lr_kIxR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_kIxR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_kBR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_kBR s x = lr_kBR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_kBR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_failR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_failR s x = lr_failR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_failR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)
theorem li_okR (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : ln_okR s x = lr_okR s := by
  have hA : ll_accept s x = false := by simp [ll_accept, ll_inValidS, hop]
  have hd : ll_opDone s x = false := hdn
  have hc : ll_capO s x = false := by simp [ll_capO, hop]
  simp only [ln_okR, hA, hd, hc, ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, hl, hm, hla, hop, hv, vmux, band_def, bor_def, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  all_goals (try simp)

/-- Idle without command and no node operation: the registers are kept up to the done pulse. -/
theorem l_idle_L (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hla : lr_launchR s = false) (hop : lr_opRunR s = false)
    (hv : lr_vR s = false) (hs : x.start = false) (hl : x.loadEn = false) (hm : x.mLoadEn = false)
    (hdn : x.lDone = false) : setD (lStepS s x) = setD s.L := by
  show (ln_stR s x, ln_launchR s x, ln_opRunR s x, ln_idxR s x, ln_phR s x, ln_endR s x, ln_pR s x, ln_mR s x, ln_leftR s x, ln_valR s x, ln_rootR s x, ln_adrsSh s x, ln_layerR s x, ln_treeR s x, ln_leafR s x, ln_hR s x, ln_capR s x, ln_jR s x, ln_zR s x, ln_iR s x, ln_sjR s x, ln_surR s x, ln_cntR s x, ln_lcR s x, ln_aR s x, ln_vR s x, ln_wAR s x, ln_kphR s x, ln_kLvR s x, ln_kIxR s x, ln_kBR s x, ln_failR s x, ln_okR s x, false, ()) = (lr_stR s, lr_launchR s, lr_opRunR s, lr_idxR s, lr_phR s, lr_endR s, lr_pR s, lr_mR s, lr_leftR s, lr_valR s, lr_rootR s, lr_adrsSh s, lr_layerR s, lr_treeR s, lr_leafR s, lr_hR s, lr_capR s, lr_jR s, lr_zR s, lr_iR s, lr_sjR s, lr_surR s, lr_cntR s, lr_lcR s, lr_aR s, lr_vR s, lr_wAR s, lr_kphR s, lr_kLvR s, lr_kIxR s, lr_kBR s, lr_failR s, lr_okR s, false, ())
  rw [li_stR s x h0 hla hop hv hs hl hm hdn, li_launchR s x h0 hla hop hv hs hl hm hdn, li_opRunR s x h0 hla hop hv hs hl hm hdn, li_idxR s x h0 hla hop hv hs hl hm hdn, li_phR s x h0 hla hop hv hs hl hm hdn, li_endR s x h0 hla hop hv hs hl hm hdn, li_pR s x h0 hla hop hv hs hl hm hdn, li_mR s x h0 hla hop hv hs hl hm hdn, li_leftR s x h0 hla hop hv hs hl hm hdn, li_valR s x h0 hla hop hv hs hl hm hdn, li_rootR s x h0 hla hop hv hs hl hm hdn, li_adrsSh s x h0 hla hop hv hs hl hm hdn, li_layerR s x h0 hla hop hv hs hl hm hdn, li_treeR s x h0 hla hop hv hs hl hm hdn, li_leafR s x h0 hla hop hv hs hl hm hdn, li_hR s x h0 hla hop hv hs hl hm hdn, li_capR s x h0 hla hop hv hs hl hm hdn, li_jR s x h0 hla hop hv hs hl hm hdn, li_zR s x h0 hla hop hv hs hl hm hdn, li_iR s x h0 hla hop hv hs hl hm hdn, li_sjR s x h0 hla hop hv hs hl hm hdn, li_surR s x h0 hla hop hv hs hl hm hdn, li_cntR s x h0 hla hop hv hs hl hm hdn, li_lcR s x h0 hla hop hv hs hl hm hdn, li_aR s x h0 hla hop hv hs hl hm hdn, li_vR s x h0 hla hop hv hs hl hm hdn, li_wAR s x h0 hla hop hv hs hl hm hdn, li_kphR s x h0 hla hop hv hs hl hm hdn, li_kLvR s x h0 hla hop hv hs hl hm hdn, li_kIxR s x h0 hla hop hv hs hl hm hdn, li_kBR s x h0 hla hop hv hs hl hm hdn, li_failR s x h0 hla hop hv hs hl hm hdn, li_okR s x h0 hla hop hv hs hl hm hdn]

theorem lst_idle (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hs : x.start = false) : ln_stR s x = 0#5 := by
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h0, hs]

/-- THE LAYER IDLE WITHOUT COMMAND, every port quiet: the step keeps the state up to `LSim`. -/
theorem l_idle_hold (s : LSt) (x : LInV) (hI : LInv s) (h2 : LInv2 s) (h0 : lr_stR s = 0#5) (hs : x.start = false)
    (hl : x.loadEn = false) (hm : x.mLoadEn = false) (hq : LQuiet s x) : LSim (lP s x) s := by
  have hla : lr_launchR s = false := by
    cases hx : lr_launchR s
    · rfl
    · have := (hI.la hx).1; rw [h0] at this; exact absurd this (by decide)
  have hop : lr_opRunR s = false := by
    cases hx : lr_opRunR s
    · rfl
    · have := (hI.op hx).1; rw [h0] at this; exact absurd this (by decide)
  have hv : lr_vR s = false := by
    cases hx : lr_vR s
    · rfl
    · have := hI.v hx; rw [h0] at this; exact absurd this (by decide)
  have hdn : x.lDone = false := hq.2.2.2 (by rw [hI.req, hop])
  have hst' : lr_stR (lP s x) = 0#5 := lst_idle s x h0 hs
  have hidle : ll_isIDLE s = true := by simp [ll_isIDLE, h0]
  have hne3 : lr_stR s ≠ 3#5 := by rw [h0]; decide
  have hne6 : lr_stR s ≠ 6#5 := by rw [h0]; decide
  have hne10 : lr_stR s ≠ 10#5 := by rw [h0]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show lZ (lStepS s x) = lZ s.L
    have e1 : lg_stR (lStepS s x) = 0#5 := hst'
    have e2 : lg_stR s.L = 0#5 := h0
    unfold lZ; simp only [e1, e2, ↓reduceIte]
    exact l_idle_L s x h0 hla hop hv hs hl hm hdn
  · show clNext s.C (lr_launchR s) 1#8 20#16 x.lDone = s.C
    rw [hla, hdn]; exact clNext_quiet _ _ _
  · show (fun a => if ll_wEn s && a == lr_wAR s then ll_wData s x else s.Msig a) = s.Msig
    have : ll_wEn s = false := by simp [ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hv]
    rw [this]; funext a; simp
  · intro h; rw [hst'] at h; exact absurd h (by decide)
  · have hE0 : wer_stR s.E = 0#3 := Decidable.byContradiction fun h => hne3 (hI.eB h)
    have hla' : wer_launchR s.E = false := by
      cases hx : wer_launchR s.E
      · rfl
      · have := (hI.E.la hx).1; rw [hE0] at this; exact absurd this (by decide)
    have hop' : wer_opRunR s.E = false := by
      cases hx : wer_opRunR s.E
      · rfl
      · have := (hI.E.op hx).1; rw [hE0] at this; exact absurd this (by decide)
    have hd : wer_doneR s.E = false := by
      cases hx : wer_doneR s.E
      · rfl
      · exact absurd (h2.eD hx) hne3
    exact Sparkle.IP.PQC.Proof.SubIdle.we_idle_hold _ _ hE0 hla' hop' hd (by simp [lEncU, lu_enc_0, ll_isE_ST, h0])
      (by simp [lEncU, lu_enc_1, ll_isE_LD, h0]) (hq.1 (by rw [hI.E.req, hop']))
  · have hG0 : wsr_stR s.G = 0#5 := Decidable.byContradiction fun h => hne6 (hI.gB h)
    have hi : wsl_isIDLE s.G = true := by simp [wsl_isIDLE, hG0]
    have hop' : wsr_opRunR s.G = false := g_idle_op _ hI.G hi
    have hla' : wsr_launchR s.G = false := by
      cases hx : wsr_launchR s.G
      · rfl
      · exact absurd hG0 (g_w_noidle (hI.G.la hx).1)
    have hd : wsr_doneR s.G = false := by
      cases hx : wsr_doneR s.G
      · rfl
      · exact absurd (h2.gD hx) hne6
    exact ws_idle_holdI _ _ hG0 hla' hop' hd (h2.gS hG0) (by simp [lSgnU, lu_sgn_0, ll_isS_ST, h0])
      (by simp [lSgnU, lu_sgn_1, hl]) (by simp [lSgnU, lu_sgn_3, ll_isD_LD, h0])
      (hq.2.1 (by rw [hI.G.req, hop']; rfl))
  · intro h
    have hG0 : wsr_stR s.G = 0#5 := Decidable.byContradiction fun h => hne6 (hI.gB h)
    have hi : wsl_isIDLE s.G = true := by simp [wsl_isIDLE, hG0]
    have hop' : wsr_opRunR s.G = false := g_idle_op _ hI.G hi
    have hla' : wsr_launchR s.G = false := by
      cases hx : wsr_launchR s.G
      · rfl
      · exact absurd hG0 (g_w_noidle (hI.G.la hx).1)
    have e1 : wsr_opRunR (lP s x).G = false := by
      show wsn_opRunR s.G (lSgnU s x) = false
      simp [wsn_opRunR, vmux, hla', hop']
    have e2 : lr_vR (lP s x) = false := by
      show ln_vR s x = false
      simp [ln_vR, ll_isCP_M, h0]
    simp [gCopyRun, e1, e2] at h
  · have hK0 : wpr_stR s.K = 0#5 := Decidable.byContradiction fun h => hne10 (hI.kB h)
    have hi : wpl_isIDLE s.K = true := by simp [wpl_isIDLE, hK0]
    have hop' : wpr_opRunR s.K = false := k_idle_op _ hI.K hi
    have hla' : wpr_launchR s.K = false := by
      cases hx : wpr_launchR s.K
      · rfl
      · exact absurd hK0 (k_w_noidle (hI.K.la hx).1)
    have hd : wpr_doneR s.K = false := by
      cases hx : wpr_doneR s.K
      · rfl
      · exact absurd (h2.kD hx) hne10
    exact wp_idle_holdI _ _ hK0 hla' hop' hd (h2.kS hK0) (by simp [lPkU, lu_wpk_0, ll_isL_ST, h0])
      (by simp [lPkU, lu_wpk_1, hl]) (hq.2.2.1 (by rw [hI.K.req, hop']; rfl))
  · intro h
    have hK0 : wpr_stR s.K = 0#5 := Decidable.byContradiction fun h => hne10 (hI.kB h)
    have hi : wpl_isIDLE s.K = true := by simp [wpl_isIDLE, hK0]
    have hop' : wpr_opRunR s.K = false := k_idle_op _ hI.K hi
    have hla' : wpr_launchR s.K = false := by
      cases hx : wpr_launchR s.K
      · rfl
      · exact absurd hK0 (k_w_noidle (hI.K.la hx).1)
    have e1 : wpr_opRunR (lP s x).K = false := by
      show wpn_opRunR s.K (lPkU s x) = false
      simp [wpn_opRunR, vmux, hla', hop']
    simp [pCopyRun, e1] at h

end Sparkle.IP.PQC.Proof.LayerHold

#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_stay_E
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_stay_G
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_stay_K
#print axioms Sparkle.IP.PQC.Proof.LayerHold.lInv2_step
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_inv2_run
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_hold_L
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_hold_CM
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_hold_subs
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_idle_L
#print axioms Sparkle.IP.PQC.Proof.LayerHold.l_idle_hold
