/-
  IP.PQC.Proof.LayerSimSub — the three sub-units of the HT layer outside their request windows: what the layer
  relation `LSim` (IP/PQC/Proof/LayerSim.lean) keeps of each sub-unit, and the one-step congruence of each sub-unit's
  step in EVERY state (not only in its waiting states), notes section 15.10.2 item 2.

  Encoding unit: kept exactly (relation = equality). `we_V_all`: the step reads the port inputs only through `rdy`
  under `inValid`, `ov`, `ob` under `ov`, `dn`, and `loadData` only under `loadEn`.

  Sign unit (the public-key unit is the same, `p*`). The relation keeps `gI s = gNrm (gFr s)`: every register, the
  adapter, the chain memory and the P || S memory, and ignores exactly
  * `sDataR` while no write is pending (`sWenR` low; as `gNrm`),
  * the chain-memory read latch `DmemByte` (as `gNrm`) EXCEPT while a copy runs (`kCOPY` and `opRunR`: the only
    register update that reads it is `copyCur`, `gIDk` keeps it then); the layer's own read of it (`rdData` in `CP_M`
    under `vR`) is handled in `LSim`,
  * the P || S read latch `DpsMem` (read only by the offered byte, which no register update reads),
  * `freshR` while the unit is idle (`gFr` sets it: in an idle state no operation runs, so `freshR` is read nowhere,
    and every idle step sets it; this is what lets a run still at reset be related to one that has idled).
  `ws_fr` (the step from `gFr s` is the step from `s`), `ws_U_all` (the step reads nothing `gIDk` drops),
  `ws_V_all` (inputs only through the events, the commands and `loadData` under `loadEn` / `loadDigEn`),
  `ws_congr` (the one-step congruence: `gI`-related states with the copy latch agreeing step under related inputs
  to `gNrm`-related states with the same chain latch when the read addresses agree), `gi_of_nrm`.
  Window starts: `ws_launch` / `wp_launch` (a launch step of a hash from a reachable state ends in a waiting state
  with `GLat` / `PLat`). Idle holds up to the relation: `ws_idle_holdI`, `wp_idle_holdI` (no `freshR` hypothesis).
-/
import IP.PQC.Proof.SubIdle

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerSimSub

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv
open Sparkle.IP.PQC.Proof.WsgnWin Sparkle.IP.PQC.Proof.WpkWin
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)

/-! ## Sign unit -/

/-- `freshR` set (the rest kept). -/
def gSetF (s : WSSt) : WSSt :=
  ⟨(wsr_stR s, wsr_launchR s, wsr_opRunR s, true, wsr_kindR s, wsr_segR s, wsr_srcR s, wsr_addrR s, wsr_remR s,
   wsr_curR s, wsr_adrsSh s, wsr_layerR s, wsr_treeR s, wsr_leafR s, wsr_typeR s, wsr_w2R s, wsr_hR s, wsr_ptrR s,
   wsr_wptrR s, wsr_sWenR s, wsr_sDataR s, wsr_doneR s, wsr_digR s, wsr_cntR s, wsr_okR s, wsr_wpR s, wsr_pPR s,
   wsr_pSR s, ()), s.C, s.MmemByte, s.MpsMem, s.DmemByte, s.DpsMem⟩

/-- `freshR` set while idle. -/
def gFr (s : WSSt) : WSSt := if wsl_isIDLE s = true then gSetF s else s

/-- What `LSim` keeps of the sign unit (see the header). -/
def gI (s : WSSt) : WSSt := gNrm (gFr s)

/-- `gNrm` with the chain latch kept while a copy runs. -/
def gNrmK (s : WSSt) : WSSt :=
  ⟨gNrmL s, s.C, s.MmemByte, s.MpsMem, (if wsl_kCOPY s && wsr_opRunR s then s.DmemByte else 0#8), 0#8⟩

/-- What the sign unit's step reads (see the header). -/
def gIDk (s : WSSt) : WSSt := gNrmK (gFr s)

/-- The copy latch condition. -/
abbrev gCopyRun (s : WSSt) : Bool := wsl_kCOPY s && wsr_opRunR s

theorem gFr_idle (s : WSSt) (h : wsl_isIDLE s = true) : gFr s = gSetF s := by simp [gFr, h]
theorem gFr_nidle (s : WSSt) (h : wsl_isIDLE s = false) : gFr s = s := by simp [gFr, h]

@[simp] theorem gFr_stR (s : WSSt) : wsr_stR (gFr s) = wsr_stR s := by unfold gFr; split <;> rfl
@[simp] theorem gFr_opRunR (s : WSSt) : wsr_opRunR (gFr s) = wsr_opRunR s := by unfold gFr; split <;> rfl
@[simp] theorem gFr_kindR (s : WSSt) : wsr_kindR (gFr s) = wsr_kindR s := by unfold gFr; split <;> rfl
@[simp] theorem gFr_launchR (s : WSSt) : wsr_launchR (gFr s) = wsr_launchR s := by unfold gFr; split <;> rfl
@[simp] theorem gFr_D (s : WSSt) : (gFr s).DmemByte = s.DmemByte := by unfold gFr; split <;> rfl
@[simp] theorem gFr_M (s : WSSt) : (gFr s).MmemByte = s.MmemByte := by unfold gFr; split <;> rfl
@[simp] theorem gFr_P (s : WSSt) : (gFr s).MpsMem = s.MpsMem := by unfold gFr; split <;> rfl
@[simp] theorem gFr_C (s : WSSt) : (gFr s).C = s.C := by unfold gFr; split <;> rfl

set_option maxHeartbeats 16000000 in
/-- (Fr) While idle (no operation running) `freshR` is read nowhere: the step from `gSetF s` is the step from `s`. -/
theorem ws_fr (s : WSSt) (x : WSInV) (hop : wsl_isIDLE s = true → wsr_opRunR s = false) :
    gNrm (wsP s x) = gNrm (wsP (gFr s) x) := by
  by_cases hi : wsl_isIDLE s = true
  · rw [gFr_idle s hi]
    have ho := hop hi
    have ha : wsl_accept s x = false := by
      simp [wsl_accept, wsl_acceptHash, wsl_inValidS, vmux, ho]
    have ha' : wsl_accept (gSetF s) x = false := by
      have ho' : wsr_opRunR (gSetF s) = false := ho
      simp [wsl_accept, wsl_acceptHash, wsl_inValidS, vmux, ho']
    have hm : wsl_accM s x = false := by simp [wsl_accM, ho]
    have hm' : wsl_accM (gSetF s) x = false := by
      have ho' : wsr_opRunR (gSetF s) = false := ho
      simp [wsl_accM, ho']
    apply gnrm_eq
    · simp only [gNrmL, gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR,
        gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR,
        gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
      simp only [wsn_stR, wsn_opRunR, wsn_freshR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR, wsn_curR, wsn_adrsSh,
        wsn_pPR, wsn_pSR, wsl_srcN, wsl_pN, wsl_sN, wsl_segEnd, wsl_segEndM, wsl_opDone, wsl_copyCur, wsl_rotCur,
        wsl_rotP, wsl_rotS, wsn_launchR, wsn_kindR, ha, ha', hm, hm']
      rfl
    · rfl
    · rfl
    · rfl
  · rw [gFr_nidle s (by simpa using hi)]

set_option maxHeartbeats 16000000 in
/-- (U) The step reads nothing that `gNrmK` drops. -/
theorem ws_U_all (s : WSSt) (x : WSInV) : gNrm (wsP s x) = gNrm (wsP (gNrmK s) x) := by
  apply gnrm_eq
  · show gNrmL (wsP s x) = gNrmL (wsP (gNrmK s) x)
    have e : wsn_curR s x = wsn_curR (gNrmK s) x := by
      simp only [wsn_curR, vmux]
      by_cases h1 : wsl_capCur s x = true
      · have h1' : wsl_capCur (gNrmK s) x = true := h1
        simp only [h1, h1', ite_true]; rfl
      · have h1' : wsl_capCur (gNrmK s) x = false := by show wsl_capCur s x = false; simpa using h1
        simp only [h1', Bool.false_eq_true, ite_false]
        simp only [show wsl_capCur s x = false by simpa using h1, Bool.false_eq_true, ite_false]
        by_cases h2 : wsl_copyCur s x = true
        · have h2' : wsl_copyCur (gNrmK s) x = true := h2
          have hk : (wsl_kCOPY s && wsr_opRunR s) = true := by
            simp only [wsl_copyCur, wsl_accept, vmux, band_def, Bool.and_eq_true] at h2
            obtain ⟨hk, h2⟩ := h2
            have hh : wsl_isHash s = false := by
              simp [wsl_isHash, hk]
            have hw : wsl_kWR s = false := by
              simp only [wsl_kCOPY, wsl_kWR, beq_iff_eq] at hk ⊢
              rw [hk]; decide
            simp only [hh, hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h2
            simp [hk, h2.1]
          simp only [h2, h2', ite_true]
          show _ = (wsr_curR s).extractLsb' 0 152 ++ (if wsl_kCOPY s && wsr_opRunR s then s.DmemByte else 0#8)
          rw [hk]; rfl
        · have h2' : wsl_copyCur (gNrmK s) x = false := by show wsl_copyCur s x = false; simpa using h2
          simp only [show wsl_copyCur s x = false by simpa using h2, h2', Bool.false_eq_true, ite_false]
          rfl
    simp only [gNrmL, gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR,
      gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR,
      gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
    rw [e]
    rfl
  · rfl
  · funext a
    show (if wsl_wEn s && a == wsr_wptrR s then wsl_wData s else s.MmemByte a) =
      (if wsl_wEn (gNrmK s) && a == wsr_wptrR (gNrmK s) then wsl_wData (gNrmK s) else s.MmemByte a)
    have hA : wsl_wrActive (gNrmK s) = wsl_wrActive s := rfl
    simp only [wsl_wEn, wsl_wData, hA, vmux]
    cases h : wsr_sWenR s
    · have h' : wsr_sWenR (gNrmK s) = false := h
      cases hw : wsl_wrActive s
      · simp [h, h', hw]
      · simp [h, h', hw]; rfl
    · have h' : wsr_sWenR (gNrmK s) = true := h
      cases hw : wsl_wrActive s
      · simp [h, h', hw, gNrmK, gNrmL]
      · simp [h, h', hw]; rfl
  · rfl

/-- Related inputs of the sign unit at state `r` (the irrelevant ones may differ). -/
structure GInEq (r : WSSt) (x y : WSInV) : Prop where
  start : x.start = y.start
  loadEn : x.loadEn = y.loadEn
  loadDigEn : x.loadDigEn = y.loadDigEn
  loadData : (x.loadEn || x.loadDigEn) = true → x.loadData = y.loadData
  layerIn : x.layerIn = y.layerIn
  treeIn : x.treeIn = y.treeIn
  leafIn : x.leafIn = y.leafIn
  rdy : (wsl_inValidS r && x.rdy) = (wsl_inValidS r && y.rdy)
  ov : x.ov = y.ov
  ob : x.ov = true → x.ob = y.ob
  dn : x.dn = y.dn

set_option maxHeartbeats 16000000 in
/-- (V) In every state the step reads the inputs only as `GInEq` says. -/
theorem ws_V_all (r : WSSt) (x y : WSInV) (h : GInEq r x y) : gNrm (wsP r x) = gNrm (wsP r y) := by
  have hah : wsl_acceptHash r x = wsl_acceptHash r y := h.rdy
  have ha : wsl_accept r x = wsl_accept r y := by simp only [wsl_accept, hah]
  have hm : wsl_accM r x = wsl_accM r y := h.rdy
  have hse : wsl_segEnd r x = wsl_segEnd r y := by simp only [wsl_segEnd, ha]
  have hsm : wsl_segEndM r x = wsl_segEndM r y := by simp only [wsl_segEndM, hm]
  have hod : wsl_opDone r x = wsl_opDone r y := by simp only [wsl_opDone, hse, h.dn]
  have hcc : wsl_capCur r x = wsl_capCur r y := by simp only [wsl_capCur, h.ov]
  have hcs : wsl_capSec r x = wsl_capSec r y := by simp only [wsl_capSec, h.ov]
  have hcp : wsl_copyCur r x = wsl_copyCur r y := by simp only [wsl_copyCur, ha]
  have hrc : wsl_rotCur r x = wsl_rotCur r y := by simp only [wsl_rotCur, ha]
  have hrp : wsl_rotP r x = wsl_rotP r y := by simp only [wsl_rotP, ha]
  have hrs : wsl_rotS r x = wsl_rotS r y := by simp only [wsl_rotS, ha]
  have hlp : wsl_ldP r x = wsl_ldP r y := by simp only [wsl_ldP, h.loadEn]
  have hld : wsl_ldD r x = wsl_ldD r y := by simp only [wsl_ldD, h.loadDigEn]
  have eob : wsl_capCur r y = true ∨ wsl_capSec r y = true → x.ob = y.ob := by
    intro h'; apply h.ob
    rcases h' with h' | h'
    · rw [← hcc] at h'; simp only [wsl_capCur, band_def, Bool.and_eq_true] at h'; exact h'.1.1.1
    · rw [← hcs] at h'; simp only [wsl_capSec, band_def, Bool.and_eq_true] at h'; exact h'.1.1
  apply gnrm_eq
  · show gNrmL (wsP r x) = gNrmL (wsP r y)
    have ec : wsr_curR (wsP r x) = wsr_curR (wsP r y) := by
      show wsn_curR r x = wsn_curR r y
      simp only [wsn_curR, hcc, hcp, hrc, vmux]
      by_cases h' : wsl_capCur r y = true
      · simp only [h', ite_true, eob (Or.inl h')]
      · simp only [h', Bool.false_eq_true, ite_false]
    have ed : (if wsr_sWenR (wsP r x) then wsr_sDataR (wsP r x) else 0#8) =
        (if wsr_sWenR (wsP r y) then wsr_sDataR (wsP r y) else 0#8) := by
      show (if wsn_sWenR r x then wsn_sDataR r x else 0#8) = (if wsn_sWenR r y then wsn_sDataR r y else 0#8)
      simp only [wsn_sWenR, wsn_sDataR, hcs]
      by_cases h' : wsl_capSec r y = true
      · simp only [h', ite_true, eob (Or.inr h')]
      · simp only [h', Bool.false_eq_true, ite_false]
    have ecnt : wsr_cntR (wsP r x) = wsr_cntR (wsP r y) := by
      show wsn_cntR r x = wsn_cntR r y
      simp only [wsn_cntR, hld, vmux]
      by_cases h' : wsl_ldD r y = true
      · have : x.loadData = y.loadData := by
          apply h.loadData
          rw [← hld] at h'; simp only [wsl_ldD, band_def, Bool.and_eq_true] at h'; simp [h'.2]
        simp only [h', ite_true, this]
      · simp only [h', Bool.false_eq_true, ite_false]
    simp only [gNrmL]
    rw [ec, ed, ecnt]
    simp only [gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR, gp_curR,
      gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR, gp_sDataR,
      gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
    simp only [wsn_stR, wsn_launchR, wsn_opRunR, wsn_freshR, wsn_kindR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR,
      wsn_adrsSh, wsn_layerR, wsn_treeR, wsn_leafR, wsn_typeR, wsn_w2R, wsn_hR, wsn_ptrR, wsn_wptrR, wsn_sWenR,
      wsn_doneR, wsn_digR, wsn_okR, wsn_wpR, wsn_pPR, wsn_pSR, wsl_srcN, wsl_pN, wsl_sN, ha, hm, hse, hsm, hod, hcs,
      hlp, hld, h.start, h.layerIn, h.treeIn, h.leafIn, h.loadEn]
  · show clNext r.C (wsr_launchR r && wsq_isHash r x) (wsq_spDs r x) (wsq_spOutLen r x) x.dn = _
    rw [h.dn]; rfl
  · rfl
  · funext a
    show (if wsl_isIDLE r && x.loadEn && a == wsr_wpR r then x.loadData else r.MpsMem a) =
      (if wsl_isIDLE r && y.loadEn && a == wsr_wpR r then y.loadData else r.MpsMem a)
    rw [← h.loadEn]
    cases hl : x.loadEn
    · simp
    · have := h.loadData (by simp [hl]); rw [this]

/-- The chain latch after a step: the chain memory at the read address. -/
theorem ws_D (r : WSSt) (x : WSInV) : (wsP r x).DmemByte = r.MmemByte (wsl_rdSel r x) := rfl

theorem gnrmk_of (s s' : WSSt) (h : gNrm s = gNrm s') (hD : gCopyRun s = true → s.DmemByte = s'.DmemByte) :
    gNrmK s = gNrmK s' := by
  have hL := gnrm_L h
  have hC : s.C = s'.C := by have := congrArg WSSt.C h; exact this
  have hM : s.MmemByte = s'.MmemByte := by have := congrArg WSSt.MmemByte h; exact this
  have hP : s.MpsMem = s'.MpsMem := by have := congrArg WSSt.MpsMem h; exact this
  have hk : gCopyRun s = gCopyRun s' := by
    have e1 : wsr_kindR s = wsr_kindR s' := by have := congrArg wsr_kindR h; exact this
    have e2 : wsr_opRunR s = wsr_opRunR s' := by have := congrArg wsr_opRunR h; exact this
    simp only [gCopyRun, wsl_kCOPY, e1, e2]
  unfold gNrmK
  rw [hL, hC, hM, hP]
  congr 1
  show (if gCopyRun s then s.DmemByte else 0#8) = (if gCopyRun s' then s'.DmemByte else 0#8)
  rw [← hk]
  cases hc : gCopyRun s
  · rfl
  · simp [hD hc]

/-- THE SIGN UNIT'S ONE-STEP CONGRUENCE in every state: states related by `gI` whose chain latches agree while a
    copy runs step, under related inputs, to states equal up to `gNrm`. -/
theorem ws_congr (s s' : WSSt) (x y : WSInV) (hop : wsl_isIDLE s = true → wsr_opRunR s = false)
    (hop' : wsl_isIDLE s' = true → wsr_opRunR s' = false) (h : gI s = gI s')
    (hD : gCopyRun s = true → s.DmemByte = s'.DmemByte) (hx : GInEq s x y) :
    gNrm (wsP s x) = gNrm (wsP s' y) := by
  have hDk : gNrmK (gFr s) = gNrmK (gFr s') := by
    apply gnrmk_of _ _ h
    intro hc
    have e1 : wsr_kindR (gFr s) = wsr_kindR s := gFr_kindR s
    have hc' : gCopyRun s = true := by simpa [gCopyRun, wsl_kCOPY] using hc
    simpa using hD hc'
  have hx' : GInEq s' x y := by
    refine ⟨hx.start, hx.loadEn, hx.loadDigEn, hx.loadData, hx.layerIn, hx.treeIn, hx.leafIn, ?_, hx.ov, hx.ob,
      hx.dn⟩
    have hst : wsr_stR s = wsr_stR s' := by
      have := congrArg wsr_stR h; simpa [gI] using this
    have e : wsl_inValidS s = wsl_inValidS s' := by
      by_cases hi : wsl_isIDLE s = true
      · have hi' : wsl_isIDLE s' = true := by simp only [wsl_isIDLE] at hi ⊢; rw [← hst]; exact hi
        simp [wsl_inValidS, hop hi, hop' hi']
      · have hi' : wsl_isIDLE s' = false := by simp only [wsl_isIDLE] at hi ⊢; rw [← hst]; simpa using hi
        have h2 : gNrm s = gNrm s' := by
          unfold gI at h; rwa [gFr_nidle s (by simpa using hi), gFr_nidle s' hi'] at h
        have e1 : wsr_opRunR s = wsr_opRunR s' := by have := congrArg wsr_opRunR h2; exact this
        have e3 : wsr_freshR s = wsr_freshR s' := by have := congrArg wsr_freshR h2; exact this
        have e4 : wsr_kindR s = wsr_kindR s' := by have := congrArg wsr_kindR h2; exact this
        have e5 : wsr_srcR s = wsr_srcR s' := by have := congrArg wsr_srcR h2; exact this
        simp only [wsl_inValidS, wsl_isHash, wsl_kCOPY, wsl_kWR, wsl_freshEff, wsl_srcMem, e1, e3, e4, e5]
    rw [← e]; exact hx.rdy
  rw [ws_V_all s x y hx, ws_fr s y hop, ws_U_all, hDk, ← ws_U_all, ← ws_fr s' y hop']

@[simp] theorem gf_stR (s : WSSt) : wsr_stR (gSetF s) = wsr_stR s := rfl
@[simp] theorem gf_launchR (s : WSSt) : wsr_launchR (gSetF s) = wsr_launchR s := rfl
@[simp] theorem gf_opRunR (s : WSSt) : wsr_opRunR (gSetF s) = wsr_opRunR s := rfl
@[simp] theorem gf_freshR (s : WSSt) : wsr_freshR (gSetF s) = true := rfl
@[simp] theorem gf_kindR (s : WSSt) : wsr_kindR (gSetF s) = wsr_kindR s := rfl
@[simp] theorem gf_segR (s : WSSt) : wsr_segR (gSetF s) = wsr_segR s := rfl
@[simp] theorem gf_srcR (s : WSSt) : wsr_srcR (gSetF s) = wsr_srcR s := rfl
@[simp] theorem gf_addrR (s : WSSt) : wsr_addrR (gSetF s) = wsr_addrR s := rfl
@[simp] theorem gf_remR (s : WSSt) : wsr_remR (gSetF s) = wsr_remR s := rfl
@[simp] theorem gf_curR (s : WSSt) : wsr_curR (gSetF s) = wsr_curR s := rfl
@[simp] theorem gf_adrsSh (s : WSSt) : wsr_adrsSh (gSetF s) = wsr_adrsSh s := rfl
@[simp] theorem gf_layerR (s : WSSt) : wsr_layerR (gSetF s) = wsr_layerR s := rfl
@[simp] theorem gf_treeR (s : WSSt) : wsr_treeR (gSetF s) = wsr_treeR s := rfl
@[simp] theorem gf_leafR (s : WSSt) : wsr_leafR (gSetF s) = wsr_leafR s := rfl
@[simp] theorem gf_typeR (s : WSSt) : wsr_typeR (gSetF s) = wsr_typeR s := rfl
@[simp] theorem gf_w2R (s : WSSt) : wsr_w2R (gSetF s) = wsr_w2R s := rfl
@[simp] theorem gf_hR (s : WSSt) : wsr_hR (gSetF s) = wsr_hR s := rfl
@[simp] theorem gf_ptrR (s : WSSt) : wsr_ptrR (gSetF s) = wsr_ptrR s := rfl
@[simp] theorem gf_wptrR (s : WSSt) : wsr_wptrR (gSetF s) = wsr_wptrR s := rfl
@[simp] theorem gf_sWenR (s : WSSt) : wsr_sWenR (gSetF s) = wsr_sWenR s := rfl
@[simp] theorem gf_sDataR (s : WSSt) : wsr_sDataR (gSetF s) = wsr_sDataR s := rfl
@[simp] theorem gf_doneR (s : WSSt) : wsr_doneR (gSetF s) = wsr_doneR s := rfl
@[simp] theorem gf_digR (s : WSSt) : wsr_digR (gSetF s) = wsr_digR s := rfl
@[simp] theorem gf_cntR (s : WSSt) : wsr_cntR (gSetF s) = wsr_cntR s := rfl
@[simp] theorem gf_okR (s : WSSt) : wsr_okR (gSetF s) = wsr_okR s := rfl
@[simp] theorem gf_wpR (s : WSSt) : wsr_wpR (gSetF s) = wsr_wpR s := rfl
@[simp] theorem gf_pPR (s : WSSt) : wsr_pPR (gSetF s) = wsr_pPR s := rfl
@[simp] theorem gf_pSR (s : WSSt) : wsr_pSR (gSetF s) = wsr_pSR s := rfl

/-- `gI` reads only what `gNrm` keeps. -/
theorem gi_of_nrm (s s' : WSSt) (h : gNrm s = gNrm s') : gI s = gI s' := by
  have hi : wsl_isIDLE s = wsl_isIDLE s' := by
    have : wsr_stR s = wsr_stR s' := by have := congrArg wsr_stR h; exact this
    simp only [wsl_isIDLE, this]
  unfold gI
  by_cases h1 : wsl_isIDLE s = true
  · rw [gFr_idle s h1, gFr_idle s' (hi ▸ h1)]
    have hL := gnrm_L h
    have hC : s.C = s'.C := by have := congrArg WSSt.C h; exact this
    have hM : s.MmemByte = s'.MmemByte := by have := congrArg WSSt.MmemByte h; exact this
    have hP : s.MpsMem = s'.MpsMem := by have := congrArg WSSt.MpsMem h; exact this
    simp only [gNrmL, Prod.mk.injEq] at hL
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23,
      e24, e25, e26, e27, e28, -⟩ := hL
    apply gnrm_eq
    · simp only [gNrmL, gf_stR, gf_launchR, gf_opRunR, gf_freshR, gf_kindR, gf_segR, gf_srcR, gf_addrR, gf_remR, gf_curR, gf_adrsSh, gf_layerR, gf_treeR, gf_leafR, gf_typeR, gf_w2R, gf_hR, gf_ptrR, gf_wptrR, gf_sWenR, gf_sDataR, gf_doneR, gf_digR, gf_cntR, gf_okR, gf_wpR, gf_pPR, gf_pSR, e1, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e22, e23, e24, e25, e26, e27, e28]
      simp only [Prod.mk.injEq, and_true, true_and]
      exact ⟨e20, e21⟩
    · exact hC
    · exact hM
    · exact hP
  · have h1' : wsl_isIDLE s = false := by simpa using h1
    rw [gFr_nidle s h1', gFr_nidle s' (hi ▸ h1')]
    exact h

/-! ## Public-key unit -/

/-- `freshR` set (the rest kept). -/
def pSetF (s : WPSt) : WPSt :=
  ⟨(wpr_stR s, wpr_launchR s, wpr_opRunR s, true, wpr_kindR s, wpr_segR s, wpr_srcR s, wpr_addrR s, wpr_remR s,
   wpr_curR s, wpr_adrsSh s, wpr_layerR s, wpr_treeR s, wpr_leafR s, wpr_typeR s, wpr_w2R s, wpr_hR s, wpr_ptrR s,
   wpr_wptrR s, wpr_sWenR s, wpr_sDataR s, wpr_doneR s, wpr_wpR s, wpr_pPR s,
   wpr_pSR s, ()), s.C, s.MmemByte, s.MpsMem, s.DmemByte, s.DpsMem⟩

/-- `freshR` set while idle. -/
def pFr (s : WPSt) : WPSt := if wpl_isIDLE s = true then pSetF s else s

/-- What `LSim` keeps of the public-key unit (see the header). -/
def pI (s : WPSt) : WPSt := pNrm (pFr s)

/-- `pNrm` with the chain latch kept while a copy runs. -/
def pNrmK (s : WPSt) : WPSt :=
  ⟨pNrmL s, s.C, s.MmemByte, s.MpsMem, (if wpl_kCOPY s && wpr_opRunR s then s.DmemByte else 0#8), 0#8⟩

/-- What the public-key unit's step reads (see the header). -/
def pIDk (s : WPSt) : WPSt := pNrmK (pFr s)

/-- The copy latch condition. -/
abbrev pCopyRun (s : WPSt) : Bool := wpl_kCOPY s && wpr_opRunR s

theorem pFr_idle (s : WPSt) (h : wpl_isIDLE s = true) : pFr s = pSetF s := by simp [pFr, h]
theorem pFr_nidle (s : WPSt) (h : wpl_isIDLE s = false) : pFr s = s := by simp [pFr, h]

@[simp] theorem pFr_stR (s : WPSt) : wpr_stR (pFr s) = wpr_stR s := by unfold pFr; split <;> rfl
@[simp] theorem pFr_opRunR (s : WPSt) : wpr_opRunR (pFr s) = wpr_opRunR s := by unfold pFr; split <;> rfl
@[simp] theorem pFr_kindR (s : WPSt) : wpr_kindR (pFr s) = wpr_kindR s := by unfold pFr; split <;> rfl
@[simp] theorem pFr_launchR (s : WPSt) : wpr_launchR (pFr s) = wpr_launchR s := by unfold pFr; split <;> rfl
@[simp] theorem pFr_D (s : WPSt) : (pFr s).DmemByte = s.DmemByte := by unfold pFr; split <;> rfl
@[simp] theorem pFr_M (s : WPSt) : (pFr s).MmemByte = s.MmemByte := by unfold pFr; split <;> rfl
@[simp] theorem pFr_P (s : WPSt) : (pFr s).MpsMem = s.MpsMem := by unfold pFr; split <;> rfl
@[simp] theorem pFr_C (s : WPSt) : (pFr s).C = s.C := by unfold pFr; split <;> rfl

set_option maxHeartbeats 16000000 in
/-- (Fr) While idle (no operation running) `freshR` is read nowhere: the step from `pSetF s` is the step from `s`. -/
theorem wp_fr (s : WPSt) (x : WPInV) (hop : wpl_isIDLE s = true → wpr_opRunR s = false) :
    pNrm (wpP s x) = pNrm (wpP (pFr s) x) := by
  by_cases hi : wpl_isIDLE s = true
  · rw [pFr_idle s hi]
    have ho := hop hi
    have ha : wpl_accept s x = false := by
      simp [wpl_accept, wpl_acceptHash, wpl_inValidS, vmux, ho]
    have ha' : wpl_accept (pSetF s) x = false := by
      have ho' : wpr_opRunR (pSetF s) = false := ho
      simp [wpl_accept, wpl_acceptHash, wpl_inValidS, vmux, ho']
    have hm : wpl_accM s x = false := by simp [wpl_accM, ho]
    have hm' : wpl_accM (pSetF s) x = false := by
      have ho' : wpr_opRunR (pSetF s) = false := ho
      simp [wpl_accM, ho']
    apply pnrm_eq
    · simp only [pNrmL, pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR,
        pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR,
        pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR]
      simp only [wpn_stR, wpn_opRunR, wpn_freshR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR, wpn_curR, wpn_adrsSh,
        wpn_pPR, wpn_pSR, wpl_srcN, wpl_pN, wpl_sN, wpl_segEnd, wpl_segEndM, wpl_opDone, wpl_copyCur, wpl_rotCur,
        wpl_rotP, wpl_rotS, wpn_launchR, wpn_kindR, ha, ha', hm, hm']
      rfl
    · rfl
    · rfl
    · rfl
  · rw [pFr_nidle s (by simpa using hi)]

set_option maxHeartbeats 16000000 in
/-- (U) The step reads nothing that `pNrmK` drops. -/
theorem wp_U_all (s : WPSt) (x : WPInV) : pNrm (wpP s x) = pNrm (wpP (pNrmK s) x) := by
  apply pnrm_eq
  · show pNrmL (wpP s x) = pNrmL (wpP (pNrmK s) x)
    have e : wpn_curR s x = wpn_curR (pNrmK s) x := by
      simp only [wpn_curR, vmux]
      by_cases h1 : wpl_capCur s x = true
      · have h1' : wpl_capCur (pNrmK s) x = true := h1
        simp only [h1, h1', ite_true]; rfl
      · have h1' : wpl_capCur (pNrmK s) x = false := by show wpl_capCur s x = false; simpa using h1
        simp only [h1', Bool.false_eq_true, ite_false]
        simp only [show wpl_capCur s x = false by simpa using h1, Bool.false_eq_true, ite_false]
        by_cases h2 : wpl_copyCur s x = true
        · have h2' : wpl_copyCur (pNrmK s) x = true := h2
          have hk : (wpl_kCOPY s && wpr_opRunR s) = true := by
            simp only [wpl_copyCur, wpl_accept, vmux, band_def, Bool.and_eq_true] at h2
            obtain ⟨hk, h2⟩ := h2
            have hh : wpl_isHash s = false := by
              simp [wpl_isHash, hk]
            have hw : wpl_kWR s = false := by
              simp only [wpl_kCOPY, wpl_kWR, beq_iff_eq] at hk ⊢
              rw [hk]; decide
            simp only [hh, hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h2
            simp [hk, h2.1]
          simp only [h2, h2', ite_true]
          show _ = (wpr_curR s).extractLsb' 0 152 ++ (if wpl_kCOPY s && wpr_opRunR s then s.DmemByte else 0#8)
          rw [hk]; rfl
        · have h2' : wpl_copyCur (pNrmK s) x = false := by show wpl_copyCur s x = false; simpa using h2
          simp only [show wpl_copyCur s x = false by simpa using h2, h2', Bool.false_eq_true, ite_false]
          rfl
    simp only [pNrmL, pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR,
      pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR,
      pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR]
    rw [e]
    rfl
  · rfl
  · funext a
    show (if wpl_wEn s && a == wpr_wptrR s then wpl_wData s else s.MmemByte a) =
      (if wpl_wEn (pNrmK s) && a == wpr_wptrR (pNrmK s) then wpl_wData (pNrmK s) else s.MmemByte a)
    have hA : wpl_wrActive (pNrmK s) = wpl_wrActive s := rfl
    simp only [wpl_wEn, wpl_wData, hA, vmux]
    cases h : wpr_sWenR s
    · have h' : wpr_sWenR (pNrmK s) = false := h
      cases hw : wpl_wrActive s
      · simp [h, h', hw]
      · simp [h, h', hw]; rfl
    · have h' : wpr_sWenR (pNrmK s) = true := h
      cases hw : wpl_wrActive s
      · simp [h, h', hw, pNrmK, pNrmL]
      · simp [h, h', hw]; rfl
  · rfl

/-- Related inputs of the public-key unit at state `r` (the irrelevant ones may differ). -/
structure PInEq (r : WPSt) (x y : WPInV) : Prop where
  start : x.start = y.start
  loadEn : x.loadEn = y.loadEn
  loadData : x.loadEn = true → x.loadData = y.loadData
  layerIn : x.layerIn = y.layerIn
  treeIn : x.treeIn = y.treeIn
  leafIn : x.leafIn = y.leafIn
  rdy : (wpl_inValidS r && x.rdy) = (wpl_inValidS r && y.rdy)
  ov : x.ov = y.ov
  ob : x.ov = true → x.ob = y.ob
  dn : x.dn = y.dn

set_option maxHeartbeats 16000000 in
/-- (V) In every state the step reads the inputs only as `PInEq` says. -/
theorem wp_V_all (r : WPSt) (x y : WPInV) (h : PInEq r x y) : pNrm (wpP r x) = pNrm (wpP r y) := by
  have hah : wpl_acceptHash r x = wpl_acceptHash r y := h.rdy
  have ha : wpl_accept r x = wpl_accept r y := by simp only [wpl_accept, hah]
  have hm : wpl_accM r x = wpl_accM r y := h.rdy
  have hse : wpl_segEnd r x = wpl_segEnd r y := by simp only [wpl_segEnd, ha]
  have hsm : wpl_segEndM r x = wpl_segEndM r y := by simp only [wpl_segEndM, hm]
  have hod : wpl_opDone r x = wpl_opDone r y := by simp only [wpl_opDone, hse, h.dn]
  have hcc : wpl_capCur r x = wpl_capCur r y := by simp only [wpl_capCur, h.ov]
  have hcs : wpl_capSec r x = wpl_capSec r y := by simp only [wpl_capSec, h.ov]
  have hcp : wpl_copyCur r x = wpl_copyCur r y := by simp only [wpl_copyCur, ha]
  have hrc : wpl_rotCur r x = wpl_rotCur r y := by simp only [wpl_rotCur, ha]
  have hrp : wpl_rotP r x = wpl_rotP r y := by simp only [wpl_rotP, ha]
  have hrs : wpl_rotS r x = wpl_rotS r y := by simp only [wpl_rotS, ha]
  have hlp : wpl_ldP r x = wpl_ldP r y := by simp only [wpl_ldP, h.loadEn]
  have eob : wpl_capCur r y = true ∨ wpl_capSec r y = true → x.ob = y.ob := by
    intro h'; apply h.ob
    rcases h' with h' | h'
    · rw [← hcc] at h'; simp only [wpl_capCur, band_def, Bool.and_eq_true] at h'; exact h'.1.1.1
    · rw [← hcs] at h'; simp only [wpl_capSec, band_def, Bool.and_eq_true] at h'; exact h'.1.1
  apply pnrm_eq
  · show pNrmL (wpP r x) = pNrmL (wpP r y)
    have ec : wpr_curR (wpP r x) = wpr_curR (wpP r y) := by
      show wpn_curR r x = wpn_curR r y
      simp only [wpn_curR, hcc, hcp, hrc, vmux]
      by_cases h' : wpl_capCur r y = true
      · simp only [h', ite_true, eob (Or.inl h')]
      · simp only [h', Bool.false_eq_true, ite_false]
    have ed : (if wpr_sWenR (wpP r x) then wpr_sDataR (wpP r x) else 0#8) =
        (if wpr_sWenR (wpP r y) then wpr_sDataR (wpP r y) else 0#8) := by
      show (if wpn_sWenR r x then wpn_sDataR r x else 0#8) = (if wpn_sWenR r y then wpn_sDataR r y else 0#8)
      simp only [wpn_sWenR, wpn_sDataR, hcs]
      by_cases h' : wpl_capSec r y = true
      · simp only [h', ite_true, eob (Or.inr h')]
      · simp only [h', Bool.false_eq_true, ite_false]
    simp only [pNrmL]
    rw [ec, ed]
    simp only [pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR, pp_curR,
      pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR, pp_sDataR,
      pp_doneR, pp_wpR, pp_pPR, pp_pSR]
    simp only [wpn_stR, wpn_launchR, wpn_opRunR, wpn_freshR, wpn_kindR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR,
      wpn_adrsSh, wpn_layerR, wpn_treeR, wpn_leafR, wpn_typeR, wpn_w2R, wpn_hR, wpn_ptrR, wpn_wptrR, wpn_sWenR,
      wpn_doneR, wpn_wpR, wpn_pPR, wpn_pSR, wpl_srcN, wpl_pN, wpl_sN, ha, hm, hse, hsm, hod, hcs,
      hlp, h.start, h.layerIn, h.treeIn, h.leafIn, h.loadEn]
  · show clNext r.C (wpr_launchR r && wpq_isHash r x) (wpq_spDs r x) (wpq_spOutLen r x) x.dn = _
    rw [h.dn]; rfl
  · rfl
  · funext a
    show (if wpl_isIDLE r && x.loadEn && a == wpr_wpR r then x.loadData else r.MpsMem a) =
      (if wpl_isIDLE r && y.loadEn && a == wpr_wpR r then y.loadData else r.MpsMem a)
    rw [← h.loadEn]
    cases hl : x.loadEn
    · simp
    · have := h.loadData (by simp [hl]); rw [this]

/-- The chain latch after a step: the chain memory at the read address. -/
theorem wp_D (r : WPSt) (x : WPInV) : (wpP r x).DmemByte = r.MmemByte (wpr_addrR r) := rfl

theorem pnrmk_of (s s' : WPSt) (h : pNrm s = pNrm s') (hD : pCopyRun s = true → s.DmemByte = s'.DmemByte) :
    pNrmK s = pNrmK s' := by
  have hL := pnrm_L h
  have hC : s.C = s'.C := by have := congrArg WPSt.C h; exact this
  have hM : s.MmemByte = s'.MmemByte := by have := congrArg WPSt.MmemByte h; exact this
  have hP : s.MpsMem = s'.MpsMem := by have := congrArg WPSt.MpsMem h; exact this
  have hk : pCopyRun s = pCopyRun s' := by
    have e1 : wpr_kindR s = wpr_kindR s' := by have := congrArg wpr_kindR h; exact this
    have e2 : wpr_opRunR s = wpr_opRunR s' := by have := congrArg wpr_opRunR h; exact this
    simp only [pCopyRun, wpl_kCOPY, e1, e2]
  unfold pNrmK
  rw [hL, hC, hM, hP]
  congr 1
  show (if pCopyRun s then s.DmemByte else 0#8) = (if pCopyRun s' then s'.DmemByte else 0#8)
  rw [← hk]
  cases hc : pCopyRun s
  · rfl
  · simp [hD hc]

/-- THE SIGN UNIT'S ONE-STEP CONGRUENCE in every state: states related by `gI` whose chain latches agree while a
    copy runs step, under related inputs, to states equal up to `pNrm`. -/
theorem wp_congr (s s' : WPSt) (x y : WPInV) (hop : wpl_isIDLE s = true → wpr_opRunR s = false)
    (hop' : wpl_isIDLE s' = true → wpr_opRunR s' = false) (h : pI s = pI s')
    (hD : pCopyRun s = true → s.DmemByte = s'.DmemByte) (hx : PInEq s x y) :
    pNrm (wpP s x) = pNrm (wpP s' y) := by
  have hDk : pNrmK (pFr s) = pNrmK (pFr s') := by
    apply pnrmk_of _ _ h
    intro hc
    have e1 : wpr_kindR (pFr s) = wpr_kindR s := pFr_kindR s
    have hc' : pCopyRun s = true := by simpa [pCopyRun, wpl_kCOPY] using hc
    simpa using hD hc'
  have hx' : PInEq s' x y := by
    refine ⟨hx.start, hx.loadEn, hx.loadData, hx.layerIn, hx.treeIn, hx.leafIn, ?_, hx.ov, hx.ob,
      hx.dn⟩
    have hst : wpr_stR s = wpr_stR s' := by
      have := congrArg wpr_stR h; simpa [pI] using this
    have e : wpl_inValidS s = wpl_inValidS s' := by
      by_cases hi : wpl_isIDLE s = true
      · have hi' : wpl_isIDLE s' = true := by simp only [wpl_isIDLE] at hi ⊢; rw [← hst]; exact hi
        simp [wpl_inValidS, hop hi, hop' hi']
      · have hi' : wpl_isIDLE s' = false := by simp only [wpl_isIDLE] at hi ⊢; rw [← hst]; simpa using hi
        have h2 : pNrm s = pNrm s' := by
          unfold pI at h; rwa [pFr_nidle s (by simpa using hi), pFr_nidle s' hi'] at h
        have e1 : wpr_opRunR s = wpr_opRunR s' := by have := congrArg wpr_opRunR h2; exact this
        have e3 : wpr_freshR s = wpr_freshR s' := by have := congrArg wpr_freshR h2; exact this
        have e4 : wpr_kindR s = wpr_kindR s' := by have := congrArg wpr_kindR h2; exact this
        have e5 : wpr_srcR s = wpr_srcR s' := by have := congrArg wpr_srcR h2; exact this
        simp only [wpl_inValidS, wpl_isHash, wpl_kCOPY, wpl_kWR, wpl_freshEff, wpl_srcMem, e1, e3, e4, e5]
    rw [← e]; exact hx.rdy
  rw [wp_V_all s x y hx, wp_fr s y hop, wp_U_all, hDk, ← wp_U_all, ← wp_fr s' y hop']

@[simp] theorem pf_stR (s : WPSt) : wpr_stR (pSetF s) = wpr_stR s := rfl
@[simp] theorem pf_launchR (s : WPSt) : wpr_launchR (pSetF s) = wpr_launchR s := rfl
@[simp] theorem pf_opRunR (s : WPSt) : wpr_opRunR (pSetF s) = wpr_opRunR s := rfl
@[simp] theorem pf_freshR (s : WPSt) : wpr_freshR (pSetF s) = true := rfl
@[simp] theorem pf_kindR (s : WPSt) : wpr_kindR (pSetF s) = wpr_kindR s := rfl
@[simp] theorem pf_segR (s : WPSt) : wpr_segR (pSetF s) = wpr_segR s := rfl
@[simp] theorem pf_srcR (s : WPSt) : wpr_srcR (pSetF s) = wpr_srcR s := rfl
@[simp] theorem pf_addrR (s : WPSt) : wpr_addrR (pSetF s) = wpr_addrR s := rfl
@[simp] theorem pf_remR (s : WPSt) : wpr_remR (pSetF s) = wpr_remR s := rfl
@[simp] theorem pf_curR (s : WPSt) : wpr_curR (pSetF s) = wpr_curR s := rfl
@[simp] theorem pf_adrsSh (s : WPSt) : wpr_adrsSh (pSetF s) = wpr_adrsSh s := rfl
@[simp] theorem pf_layerR (s : WPSt) : wpr_layerR (pSetF s) = wpr_layerR s := rfl
@[simp] theorem pf_treeR (s : WPSt) : wpr_treeR (pSetF s) = wpr_treeR s := rfl
@[simp] theorem pf_leafR (s : WPSt) : wpr_leafR (pSetF s) = wpr_leafR s := rfl
@[simp] theorem pf_typeR (s : WPSt) : wpr_typeR (pSetF s) = wpr_typeR s := rfl
@[simp] theorem pf_w2R (s : WPSt) : wpr_w2R (pSetF s) = wpr_w2R s := rfl
@[simp] theorem pf_hR (s : WPSt) : wpr_hR (pSetF s) = wpr_hR s := rfl
@[simp] theorem pf_ptrR (s : WPSt) : wpr_ptrR (pSetF s) = wpr_ptrR s := rfl
@[simp] theorem pf_wptrR (s : WPSt) : wpr_wptrR (pSetF s) = wpr_wptrR s := rfl
@[simp] theorem pf_sWenR (s : WPSt) : wpr_sWenR (pSetF s) = wpr_sWenR s := rfl
@[simp] theorem pf_sDataR (s : WPSt) : wpr_sDataR (pSetF s) = wpr_sDataR s := rfl
@[simp] theorem pf_doneR (s : WPSt) : wpr_doneR (pSetF s) = wpr_doneR s := rfl
@[simp] theorem pf_wpR (s : WPSt) : wpr_wpR (pSetF s) = wpr_wpR s := rfl
@[simp] theorem pf_pPR (s : WPSt) : wpr_pPR (pSetF s) = wpr_pPR s := rfl
@[simp] theorem pf_pSR (s : WPSt) : wpr_pSR (pSetF s) = wpr_pSR s := rfl

/-- `gI` reads only what `pNrm` keeps. -/
theorem pi_of_nrm (s s' : WPSt) (h : pNrm s = pNrm s') : pI s = pI s' := by
  have hi : wpl_isIDLE s = wpl_isIDLE s' := by
    have : wpr_stR s = wpr_stR s' := by have := congrArg wpr_stR h; exact this
    simp only [wpl_isIDLE, this]
  unfold pI
  by_cases h1 : wpl_isIDLE s = true
  · rw [pFr_idle s h1, pFr_idle s' (hi ▸ h1)]
    have hL := pnrm_L h
    have hC : s.C = s'.C := by have := congrArg WPSt.C h; exact this
    have hM : s.MmemByte = s'.MmemByte := by have := congrArg WPSt.MmemByte h; exact this
    have hP : s.MpsMem = s'.MpsMem := by have := congrArg WPSt.MpsMem h; exact this
    simp only [pNrmL, Prod.mk.injEq] at hL
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23,
      e24, e25, -⟩ := hL
    apply pnrm_eq
    · simp only [pNrmL, pf_stR, pf_launchR, pf_opRunR, pf_freshR, pf_kindR, pf_segR, pf_srcR, pf_addrR, pf_remR, pf_curR, pf_adrsSh, pf_layerR, pf_treeR, pf_leafR, pf_typeR, pf_w2R, pf_hR, pf_ptrR, pf_wptrR, pf_sWenR, pf_sDataR, pf_doneR, pf_wpR, pf_pPR, pf_pSR, e1, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e22, e23, e24, e25]
      simp only [Prod.mk.injEq, and_true, true_and]
      exact ⟨e20, e21⟩
    · exact hC
    · exact hM
    · exact hP
  · have h1' : wpl_isIDLE s = false := by simpa using h1
    rw [pFr_nidle s h1', pFr_nidle s' (hi ▸ h1')]
    exact h


/-! ## Encoding unit -/

/-- Related inputs of the encoding unit at state `r`. -/
structure EInEq (r : WESt) (x y : WEInV) : Prop where
  start : x.start = y.start
  loadEn : x.loadEn = y.loadEn
  loadData : x.loadEn = true → x.loadData = y.loadData
  layerIn : x.layerIn = y.layerIn
  treeIn : x.treeIn = y.treeIn
  leafIn : x.leafIn = y.leafIn
  attemptCap : x.attemptCap = y.attemptCap
  rdy : (wel_inValidS r && x.rdy) = (wel_inValidS r && y.rdy)
  ov : x.ov = y.ov
  ob : x.ov = true → x.ob = y.ob
  dn : x.dn = y.dn

set_option maxHeartbeats 16000000 in
/-- THE ENCODING UNIT'S ONE-STEP CONGRUENCE in every state (relation = equality): the step reads the inputs only as
    `EInEq` says. -/
theorem we_V_all (s : WESt) (x y : WEInV) (h : EInEq s x y) : weP s x = weP s y := by
  have hA : wel_accept s x = wel_accept s y := h.rdy
  obtain ⟨L, C⟩ := s
  simp only [weP]
  congr 1
  · have hc : wel_capO ⟨L, C⟩ x = wel_capO ⟨L, C⟩ y := by simp [wel_capO, h.ov]
    have hd : wel_opDone ⟨L, C⟩ x = wel_opDone ⟨L, C⟩ y := by simp [wel_opDone, h.dn]
    have hh : wel_capO ⟨L, C⟩ x = true → wel_hiN ⟨L, C⟩ x = wel_hiN ⟨L, C⟩ y ∧ wel_loN ⟨L, C⟩ x = wel_loN ⟨L, C⟩ y ∧
        x.ob = y.ob := by
      intro h'; simp only [wel_capO, band_def, Bool.and_eq_true] at h'
      have := h.ob h'.1; simp [wel_hiN, wel_loN, this]
    have hld : (wel_isIDLE ⟨L, C⟩ && x.loadEn) = true → x.loadData = y.loadData := by
      intro h'; simp only [Bool.and_eq_true] at h'; exact h.loadData h'.2
    simp only [weStepS, wen_stR, wen_launchR, wen_opRunR, wen_idxR, wen_phR, wen_endR, wen_pR, wen_mR, wen_adrsSh,
      wen_layerR, wen_treeR, wen_leafR, wen_cntR, wen_capR, wen_sumR, wen_digR, wen_foundR, wen_failR, wen_doneR,
      hA, hd, band_def, h.start, h.layerIn, h.treeIn, h.leafIn, h.attemptCap]
    by_cases hcx : wel_capO ⟨L, C⟩ x = true
    · obtain ⟨e1', e2, e3⟩ := hh hcx
      have hcy : wel_capO ⟨L, C⟩ y = true := by rw [← hc]; exact hcx
      by_cases hl : (wel_isIDLE ⟨L, C⟩ && x.loadEn) = true
      · have hl' : (wel_isIDLE ⟨L, C⟩ && y.loadEn) = true := by rw [← h.loadEn]; exact hl
        simp only [vmux, hcx, hcy, e1', e2, e3, hl, hl', hld hl, Bool.false_eq_true, ↓reduceIte]
      · have hl' : (wel_isIDLE ⟨L, C⟩ && y.loadEn) = false := by rw [← h.loadEn]; simpa using hl
        have hl2 : (wel_isIDLE ⟨L, C⟩ && x.loadEn) = false := by simpa using hl
        simp only [vmux, hcx, hcy, e1', e2, e3, hl2, hl', Bool.false_eq_true, ↓reduceIte]
    · have hcy : wel_capO ⟨L, C⟩ y = false := by rw [← hc]; simpa using hcx
      have hcx' : wel_capO ⟨L, C⟩ x = false := by simpa using hcx
      by_cases hl : (wel_isIDLE ⟨L, C⟩ && x.loadEn) = true
      · have hl' : (wel_isIDLE ⟨L, C⟩ && y.loadEn) = true := by rw [← h.loadEn]; exact hl
        simp only [vmux, hcx', hcy, hl, hl', hld hl, Bool.false_eq_true, ↓reduceIte]
      · have hl' : (wel_isIDLE ⟨L, C⟩ && y.loadEn) = false := by rw [← h.loadEn]; simpa using hl
        have hl2 : (wel_isIDLE ⟨L, C⟩ && x.loadEn) = false := by simpa using hl
        simp only [vmux, hcx', hcy, hl2, hl', Bool.false_eq_true, ↓reduceIte]
  · show clNext C _ 1#8 20#16 x.dn = clNext C _ 1#8 20#16 y.dn
    rw [h.dn]

/-! ## Window starts (the bridge from a launch step to each window's start condition) -/

/-- A launch of the encoding unit ends in its waiting state. -/
theorem we_launch (s : WESt) (x : WEInV) (hI : InvE s) (hla : wer_launchR s = true) (hdn : x.dn = false) :
    Sparkle.IP.PQC.Proof.WencWin.eWait (weP s x) := by
  obtain ⟨h2, hop⟩ := hI.la hla
  refine ⟨we_st_W s x h2 hdn, ?_, ?_, ?_⟩
  · show wen_opRunR s x = true
    simp [wen_opRunR, vmux, hla]
  · show wel_isL s = false
    simp [wel_isL, h2]
  · show wen_doneR s x = false
    simp [wen_doneR, wel_isFE, h2]

/-- A launch of a sign-unit hash ends in a waiting state with the P || S latch restored. -/
theorem ws_launch (s : WSSt) (x : WSInV) (hI : InvG s) (hla : wsr_launchR s = true) (hh : wsl_isHash s = true)
    (hdn : x.dn = false) : gWait (wsP s x) ∧ GLat (wsP s x) := by
  obtain ⟨hW, hop⟩ := hI.la hla
  obtain ⟨hk, hl, hst⟩ := g_w_step s x hW
  have hod : wsl_opDone s x = false := by simp [wsl_opDone, vmux, hh, hdn]
  have hi : wsl_isIDLE s = false := by
    have := g_w_noidle hW; simpa [wsl_isIDLE] using this
  refine ⟨⟨?_, ?_, hl, ?_, ?_, ?_⟩, ?_⟩
  · unfold gIsW; show _ ; rw [show wsr_stR (wsP s x) = wsn_stR s x from rfl, hst hod]; exact hW
  · show wsn_opRunR s x = true
    simp [wsn_opRunR, vmux, hla]
  · rw [LayerInv.g_isHash_of_kind s x hk, hh]
  · show wsn_srcR s x ≠ 0#3
    simp only [wsn_srcR, vmux, hla, Bool.true_or, ite_true]
    exact g_dSrc s hh
  · show wsn_doneR s x = false
    unfold gIsW at hW
    rcases hW with h|h|h|h <;> simp [wsn_doneR, wsl_isFE, h]
  · show s.MpsMem (wsp_psMem_ra s x) =
      (if wsl_isIDLE s && x.loadEn && gPsAddr (wsP s x) == wsr_wpR s then x.loadData else s.MpsMem (gPsAddr (wsP s x)))
    simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 1
    simp only [wsp_psMem_ra, gPsAddr, gp_srcR, gp_pPR, gp_pSR, wsn_srcR, wsn_pPR, wsn_pSR, wsl_srcN, hla,
      bor_def, Bool.true_or, vmux, ite_true]

/-- A launch of a public-key-unit hash ends in a waiting state with `PLat`. -/
theorem wp_launch (s : WPSt) (x : WPInV) (hI : InvK s) (hla : wpr_launchR s = true) (hh : wpl_isHash s = true)
    (hdn : x.dn = false) : pWait (wpP s x) ∧ PLat (wpP s x) := by
  obtain ⟨hW, hop⟩ := hI.la hla
  obtain ⟨hk, hl, hst⟩ := k_w_step s x hW
  have hod : wpl_opDone s x = false := by simp [wpl_opDone, vmux, hh, hdn]
  have hi : wpl_isIDLE s = false := by
    have := k_w_noidle hW; simpa [wpl_isIDLE] using this
  refine ⟨⟨?_, ?_, hl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold kIsW; show _ ; rw [show wpr_stR (wpP s x) = wpn_stR s x from rfl, hst hod]; exact hW
  · show wpn_opRunR s x = true
    simp [wpn_opRunR, vmux, hla]
  · rw [LayerInv.k_isHash_of_kind s x hk, hh]
  · show wpn_doneR s x = false
    unfold kIsW at hW
    rcases hW with h|h|h|h|h <;> simp [wpn_doneR, wpl_isFE, h]
  · show s.MpsMem (wpp_psMem_ra s x) =
      (if wpl_isIDLE s && x.loadEn && pPsAddr (wpP s x) == wpr_wpR s then x.loadData else s.MpsMem (pPsAddr (wpP s x)))
    simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 1
    simp only [wpp_psMem_ra, pPsAddr, pp_srcR, pp_pPR, pp_pSR, wpn_srcR, wpn_pPR, wpn_pSR, wpl_srcN, hla,
      bor_def, Bool.true_or, vmux, ite_true]
  · show wpl_capSec s x = false
    simp [wpl_capSec, hop]
  · intro hf
    have : wpn_freshR s x = false := by simp [wpn_freshR, hla]
    exact absurd hf (by rw [show wpr_freshR (wpP s x) = wpn_freshR s x from rfl, this]; decide)

/-! ## Idle holds up to the relation (no `freshR` hypothesis) -/

theorem gi_fr (s : WSSt) : gI (gFr s) = gI s := by
  unfold gI
  by_cases h : wsl_isIDLE s = true
  · have h' : wsl_isIDLE (gSetF s) = true := h
    rw [gFr_idle s h, gFr_idle _ h']
    apply gnrm_eq
    · simp only [gNrmL, gf_stR, gf_launchR, gf_opRunR, gf_freshR, gf_kindR, gf_segR, gf_srcR, gf_addrR, gf_remR, gf_curR, gf_adrsSh, gf_layerR, gf_treeR, gf_leafR, gf_typeR, gf_w2R, gf_hR, gf_ptrR, gf_wptrR, gf_sWenR, gf_sDataR, gf_doneR, gf_digR, gf_cntR, gf_okR, gf_wpR, gf_pPR, gf_pSR]
      rfl
    · rfl
    · rfl
    · rfl
  · rw [gFr_nidle s (by simpa using h), gFr_nidle s (by simpa using h)]

theorem pi_fr (s : WPSt) : pI (pFr s) = pI s := by
  unfold pI
  by_cases h : wpl_isIDLE s = true
  · have h' : wpl_isIDLE (pSetF s) = true := h
    rw [pFr_idle s h, pFr_idle _ h']
    apply pnrm_eq
    · simp only [pNrmL, pf_stR, pf_launchR, pf_opRunR, pf_freshR, pf_kindR, pf_segR, pf_srcR, pf_addrR, pf_remR, pf_curR, pf_adrsSh, pf_layerR, pf_treeR, pf_leafR, pf_typeR, pf_w2R, pf_hR, pf_ptrR, pf_wptrR, pf_sWenR, pf_sDataR, pf_doneR, pf_wpR, pf_pPR, pf_pSR]
      rfl
    · rfl
    · rfl
    · rfl
  · rw [pFr_nidle s (by simpa using h), pFr_nidle s (by simpa using h)]

/-- The sign unit idle without command (no launch / operation / pending write, done pulse low): kept up to `gI`. -/
theorem ws_idle_holdI (s : WSSt) (x : WSInV) (hst : wsr_stR s = 0#5) (hla : wsr_launchR s = false)
    (hop : wsr_opRunR s = false) (hd : wsr_doneR s = false) (hsw : wsr_sWenR s = false)
    (hs : x.start = false) (hl : x.loadEn = false) (hld : x.loadDigEn = false) (hdn : x.dn = false) :
    gI (wsP s x) = gI s := by
  have hi : wsl_isIDLE s = true := by simp [wsl_isIDLE, hst]
  have e1 := ws_fr s x (fun _ => hop)
  rw [gFr_idle s hi] at e1
  have e2 := Sparkle.IP.PQC.Proof.SubIdle.ws_idle_hold (gSetF s) x hst hla hop hd hsw rfl hs hl hld hdn
  rw [gi_of_nrm _ _ (e1.trans e2), ← gFr_idle s hi, gi_fr]

/-- The public-key unit idle without command: kept up to `pI`. -/
theorem wp_idle_holdI (s : WPSt) (x : WPInV) (hst : wpr_stR s = 0#5) (hla : wpr_launchR s = false)
    (hop : wpr_opRunR s = false) (hd : wpr_doneR s = false) (hsw : wpr_sWenR s = false)
    (hs : x.start = false) (hl : x.loadEn = false) (hdn : x.dn = false) :
    pI (wpP s x) = pI s := by
  have hi : wpl_isIDLE s = true := by simp [wpl_isIDLE, hst]
  have e1 := wp_fr s x (fun _ => hop)
  rw [pFr_idle s hi] at e1
  have e2 := Sparkle.IP.PQC.Proof.SubIdle.wp_idle_hold (pSetF s) x hst hla hop hd hsw rfl hs hl hdn
  rw [pi_of_nrm _ _ (e1.trans e2), ← pFr_idle s hi, pi_fr]

end Sparkle.IP.PQC.Proof.LayerSimSub

#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_fr
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_U_all
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_V_all
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_congr
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.gi_of_nrm
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_fr
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_U_all
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_V_all
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_congr
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.pi_of_nrm
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.we_V_all
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.we_launch
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_launch
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_launch
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.ws_idle_holdI
#print axioms Sparkle.IP.PQC.Proof.LayerSimSub.wp_idle_holdI
