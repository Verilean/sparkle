/-
  IP.PQC.Proof.LayerInv — the HT layer's four sponge ports never overlap (notes section 15.10).

  The layer (`htLayerHWPortMem`) talks to the shared sponge through four ports: the WOTS+C encoding (client 3, `enc`),
  the WOTS sign unit (client 4, `sgn`), the WOTS public-key unit (client 5, `wpk`) and its own node hash (client 6).
  This module proves, for the whole layer state machine `lP` (= `lPhi`, `l_phi_split`), a control invariant `LInv` that
  is kept by every cycle in which each port gives `done` only while its own adapter requests (`LQuiet`: the `quiet`
  clause of the run contracts, which both the arbiter of the top and a dedicated sponge satisfy):

  * each sub-unit runs only while the layer waits for it: `enc` is busy only in the layer state `E_W`, `sgn` only in
    `S_W`, `wpk` only in `L_W`, and the layer's own operation (launch pulse or running request) only in `ND_W`;
  * each adapter requests only while its unit runs a hash (`req = opRunR` for `enc` and the layer's own port,
    `req = opRunR && isHash` for `sgn` / `wpk`), so at every cycle AT MOST ONE of the four ports has a request
    (`l_excl`); completions (`done`s) on the four ports are therefore totally ordered in time and never simultaneous;
  * the signature memory (the only memory shared between the layer's steps; the sub-units' memories are private to them
    by construction of `lPhi`) is written only in the layer states `CP_C`, `CP_M`, `PW`, `PUSH`, `T_RD`, none of which is
    a wait state (`l_sig_nowrite`), so no port wait sees a signature-memory write;
  * while the layer waits for one port, the other sub-units are idle and get no command (`start`, `loadEn`,
    `loadDigEn` low: `l_wait_cmds`).

  `l_inv_run`: `LInv` holds at every cycle of every run from reset with `LQuiet`. Axioms: see the `#print axioms` lines.
-/
import IP.PQC.Proof.LayerPhi

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerInv

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)

/-! ## The encoding unit -/

/-- The encoding unit's adapter request. -/
def eReq (s : WESt) : Bool := s.C.1

/-- The encoding unit's control invariant (states: 0 IDLE, 1 L, 2 W, 3 D, 4 FE, 5 FAIL). -/
structure InvE (s : WESt) : Prop where
  la : wer_launchR s = true → wer_stR s = 2#3 ∧ wer_opRunR s = false
  op : wer_opRunR s = true → wer_stR s = 2#3 ∧ wer_launchR s = false
  req : eReq s = wer_opRunR s
  ff : wer_stR s ≠ 0#3 → wer_foundR s = false ∧ wer_failR s = false

theorem invE_init : InvE weS0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, fun h => ?_⟩ <;> simp [weS0, weL0] at h ⊢

theorem we_st_W (s : WESt) (x : WEInV) (h : wer_stR s = 2#3) (hd : x.dn = false) : wen_stR s x = 2#3 := by
  simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, wel_opDone, vmux, h, hd]

theorem invE_step (s : WESt) (x : WEInV) (hI : InvE s) (hq : eReq s = false → x.dn = false) : InvE (weP s x) := by
  have hst : wer_stR (weP s x) = wen_stR s x := rfl
  have hla : wer_launchR (weP s x) = wel_isL s := rfl
  have hop : wer_opRunR (weP s x) = (wer_launchR s || (!x.dn && wer_opRunR s)) := by
    show wen_opRunR s x = _
    simp only [wen_opRunR, wel_opDone, vmux]; cases h1 : wer_launchR s <;> by_cases h2 : x.dn = true <;> simp [h2]
  refine ⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
  · rw [hla] at h
    have h1 : wer_stR s = 1#3 := by simpa [wel_isL] using h
    refine ⟨by rw [hst]; simp [wen_stR, wel_isIDLE, wel_isL, vmux, h1], ?_⟩
    rw [hop]
    have hl : wer_launchR s = false := by
      cases hx : wer_launchR s
      · rfl
      · have := (hI.la hx).1; rw [h1] at this; exact absurd this (by decide)
    have ho : wer_opRunR s = false := by
      cases hx : wer_opRunR s
      · rfl
      · have := (hI.op hx).1; rw [h1] at this; exact absurd this (by decide)
    simp [hl, ho]
  · rw [hop] at h
    by_cases hl : wer_launchR s = true
    · obtain ⟨h2, ho⟩ := hI.la hl
      have hd : x.dn = false := hq (by rw [hI.req, ho])
      refine ⟨by rw [hst]; exact we_st_W s x h2 hd, ?_⟩
      rw [hla]; simp [wel_isL, h2]
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      obtain ⟨h2, -⟩ := hI.op ho
      refine ⟨by rw [hst]; exact we_st_W s x h2 hd, ?_⟩
      rw [hla]; simp [wel_isL, h2]
  · show (clNext s.C (wer_launchR s) 1#8 20#16 x.dn).1 = wer_opRunR (weP s x)
    rw [hop]
    have hr := hI.req
    simp only [eReq] at hr
    simp only [clNext, hr]
    cases h1 : wer_launchR s <;> cases h2 : x.dn <;> cases h3 : wer_opRunR s <;> rfl
  · rw [hst] at h
    show wen_foundR s x = false ∧ wen_failR s x = false
    by_cases h0 : wer_stR s = 0#3
    · by_cases hs : x.start = true
      · simp [wen_foundR, wen_failR, wel_isIDLE, vmux, h0, hs]
      · exact absurd (by simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, vmux, h0, hs]) h
    · obtain ⟨hf1, hf2⟩ := hI.ff h0
      by_cases h4 : wer_stR s = 4#3
      · exact absurd (by simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, vmux, h4]) h
      by_cases h5 : wer_stR s = 5#3
      · exact absurd (by simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, vmux, h5]) h
      simp [wen_foundR, wen_failR, wel_isIDLE, wel_isFE, wel_isFAIL, vmux, h0, h4, h5, hf1, hf2]

/-! ## the WOTS sign unit -/

/-- The adapter request of the WOTS sign unit. -/
def gReq (s : WSSt) : Bool := s.C.1

/-- The W states of the WOTS sign unit (one operation running or being launched). -/
def gIsW (s : WSSt) : Prop := wsr_stR s = 2#5 ∨ wsr_stR s = 5#5 ∨ wsr_stR s = 8#5 ∨ wsr_stR s = 11#5

/-- The control invariant of the WOTS sign unit. -/
structure InvG (s : WSSt) : Prop where
  la : wsr_launchR s = true → gIsW s ∧ wsr_opRunR s = false
  op : wsr_opRunR s = true → gIsW s ∧ wsr_launchR s = false
  req : gReq s = (wsr_opRunR s && wsl_isHash s)
  fin : wsr_stR s ≠ 0#5 → wsr_okR s = false

theorem invG_init : InvG wsS0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, ?_⟩ <;> simp [wsS0, wsL0, wsl_isHash, wsl_kCOPY, wsl_kWR] at *

theorem g_w_noidle {s : WSSt} (hW : gIsW s) : wsr_stR s ≠ 0#5 := by
  unfold gIsW at hW; rcases hW with h|h|h|h <;> rw [h] <;> decide

/-- In a W state the step keeps the kind and gives no launch pulse; without `opDone` it keeps the state. -/
theorem g_w_step (s : WSSt) (x : WSInV) (hW : gIsW s) :
    wsn_kindR s x = wsr_kindR s ∧ wsn_launchR s x = false ∧
    (wsl_opDone s x = false → wsn_stR s x = wsr_stR s) := by
  unfold gIsW at hW
  rcases hW with h|h|h|h <;> simp [wsn_stR, wsn_launchR, wsn_kindR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h]

/-- The launch pulse is given only in launch states, and the next state is a W state. -/
theorem g_l_step (s : WSSt) (x : WSInV) (h : wsn_launchR s x = true) :
    gIsW (wsP s x) ∧ ¬ gIsW s := by
  simp only [wsn_launchR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, band_def, bor_def, bnot_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  unfold gIsW
  show _ ∧ ¬ _
  rcases h with ((h|h)|h)|⟨h, h'⟩ <;> simp [wsP, wsStepS, wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h] <;> simp_all

theorem g_opRun_step (s : WSSt) (x : WSInV) :
    wsn_opRunR s x = (wsr_launchR s || (!wsl_opDone s x && wsr_opRunR s)) := by
  simp only [wsn_opRunR, vmux]; cases h1 : wsr_launchR s <;> cases h2 : wsl_opDone s x <;> simp

theorem g_opDone_idle (s : WSSt) (x : WSInV) (hI : InvG s) (hq : gReq s = false → x.dn = false)
    (h : wsr_opRunR s = false) : wsl_opDone s x = false := by
  have hr : gReq s = false := by rw [hI.req, h]; rfl
  simp [wsl_opDone, wsl_segEnd, wsl_accept, wsl_acceptHash, wsl_inValidS, vmux, h, hq hr]

theorem g_isHash_of_kind (s : WSSt) (x : WSInV) (h : wsn_kindR s x = wsr_kindR s) :
    wsl_isHash (wsP s x) = wsl_isHash s := by
  simp only [wsl_isHash, wsl_kCOPY, wsl_kWR]
  show (~~~(wsn_kindR s x == _) &&& ~~~(wsn_kindR s x == _)) = _
  rw [h]

set_option maxHeartbeats 4000000 in
theorem invG_step (s : WSSt) (x : WSInV) (hI : InvG s) (hq : gReq s = false → x.dn = false) :
    InvG (wsP s x) := by
  have hopR := g_opRun_step s x
  have hW : wsr_launchR s = true ∨ wsr_opRunR s = true → gIsW s := by
    rintro (h | h)
    · exact (hI.la h).1
    · exact (hI.op h).1
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := g_l_step s x h
    refine ⟨h1, ?_⟩
    have hl : wsr_launchR s = false := by
      cases hx : wsr_launchR s
      · rfl
      · exact absurd (hW (Or.inl hx)) h2
    have ho : wsr_opRunR s = false := by
      cases hx : wsr_opRunR s
      · rfl
      · exact absurd (hW (Or.inr hx)) h2
    show wsn_opRunR s x = false
    rw [hopR, hl, ho]; simp
  · show gIsW (wsP s x) ∧ wsn_launchR s x = false
    change wsn_opRunR s x = true at h
    rw [hopR] at h
    by_cases hl : wsr_launchR s = true
    · have hw := (hI.la hl).1
      obtain ⟨-, h2, h4⟩ := g_w_step s x hw
      have hd := g_opDone_idle s x hI hq (hI.la hl).2
      exact ⟨by unfold gIsW at hw ⊢; rw [show wsr_stR (wsP s x) = wsr_stR s from h4 hd]; exact hw, h2⟩
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      have hw := (hI.op ho).1
      obtain ⟨-, h2, h4⟩ := g_w_step s x hw
      exact ⟨by unfold gIsW at hw ⊢; rw [show wsr_stR (wsP s x) = wsr_stR s from h4 hd]; exact hw, h2⟩
  · show (clNext s.C (wsr_launchR s && wsl_isHash s) (wsq_spDs s x) (wsq_spOutLen s x) x.dn).1 =
      (wsn_opRunR s x && wsl_isHash (wsP s x))
    rw [hopR]
    simp only [clNext]
    by_cases hlo : wsr_launchR s = true ∨ wsr_opRunR s = true
    · have hk := (g_w_step s x (hW hlo)).1
      rw [g_isHash_of_kind s x hk]
      have hr := hI.req
      simp only [gReq] at hr
      rw [hr]
      by_cases hh : wsl_isHash s = true
      · have hod : wsl_opDone s x = x.dn := by simp [wsl_opDone, vmux, hh]
        rw [hod, hh]
        by_cases h1 : wsr_launchR s = true <;> by_cases h2 : x.dn = true <;> by_cases h3 : wsr_opRunR s = true <;> simp [h1, h2, h3]
      · simp [hh]
    · simp only [not_or, Bool.not_eq_true] at hlo
      obtain ⟨h1, h2⟩ := hlo
      have hr := hI.req
      simp only [gReq] at hr
      rw [h1, h2]
      rw [h2] at hr
      simp [hr]
  · intro h
    change wsn_stR s x ≠ 0#5 at h
    show wsn_okR s x = false
    by_cases h0 : wsr_stR s = 0#5
    · by_cases hs : x.start = true
      · simp [wsn_okR, wsl_isIDLE, vmux, h0, hs]
      · exact absurd (by simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h0, hs]) h
    · by_cases h13 : wsr_stR s = 13#5
      · exact absurd (by simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h13]) h
      simp [wsn_okR, wsl_isIDLE, wsl_isFE, vmux, h0, h13, hI.fin h0]

/-! ## the WOTS public-key unit -/

/-- The adapter request of the WOTS public-key unit. -/
def kReq (s : WPSt) : Bool := s.C.1

/-- The W states of the WOTS public-key unit (one operation running or being launched). -/
def kIsW (s : WPSt) : Prop := wpr_stR s = 2#5 ∨ wpr_stR s = 5#5 ∨ wpr_stR s = 8#5 ∨ wpr_stR s = 11#5 ∨ wpr_stR s = 14#5

/-- The control invariant of the WOTS public-key unit. -/
structure InvK (s : WPSt) : Prop where
  la : wpr_launchR s = true → kIsW s ∧ wpr_opRunR s = false
  op : wpr_opRunR s = true → kIsW s ∧ wpr_launchR s = false
  req : kReq s = (wpr_opRunR s && wpl_isHash s)
  fin : wpr_doneR s = true → wpr_stR s = 0#5

theorem invK_init : InvK wpS0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, ?_⟩ <;> simp [wpS0, wpL0, wpl_isHash, wpl_kCOPY, wpl_kWR] at *

theorem k_w_noidle {s : WPSt} (hW : kIsW s) : wpr_stR s ≠ 0#5 := by
  unfold kIsW at hW; rcases hW with h|h|h|h|h <;> rw [h] <;> decide

/-- In a W state the step keeps the kind and gives no launch pulse; without `opDone` it keeps the state. -/
theorem k_w_step (s : WPSt) (x : WPInV) (hW : kIsW s) :
    wpn_kindR s x = wpr_kindR s ∧ wpn_launchR s x = false ∧
    (wpl_opDone s x = false → wpn_stR s x = wpr_stR s) := by
  unfold kIsW at hW
  rcases hW with h|h|h|h|h <;> simp [wpn_stR, wpn_launchR, wpn_kindR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h]

/-- The launch pulse is given only in launch states, and the next state is a W state. -/
theorem k_l_step (s : WPSt) (x : WPInV) (h : wpn_launchR s x = true) :
    kIsW (wpP s x) ∧ ¬ kIsW s := by
  simp only [wpn_launchR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, band_def, bor_def, bnot_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  unfold kIsW
  show _ ∧ ¬ _
  rcases h with (((h|h)|h)|h)|⟨h, h'⟩ <;> simp [wpP, wpStepS, wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h] <;> simp_all

theorem k_opRun_step (s : WPSt) (x : WPInV) :
    wpn_opRunR s x = (wpr_launchR s || (!wpl_opDone s x && wpr_opRunR s)) := by
  simp only [wpn_opRunR, vmux]; cases h1 : wpr_launchR s <;> cases h2 : wpl_opDone s x <;> simp

theorem k_opDone_idle (s : WPSt) (x : WPInV) (hI : InvK s) (hq : kReq s = false → x.dn = false)
    (h : wpr_opRunR s = false) : wpl_opDone s x = false := by
  have hr : kReq s = false := by rw [hI.req, h]; rfl
  simp [wpl_opDone, wpl_segEnd, wpl_accept, wpl_acceptHash, wpl_inValidS, vmux, h, hq hr]

theorem k_isHash_of_kind (s : WPSt) (x : WPInV) (h : wpn_kindR s x = wpr_kindR s) :
    wpl_isHash (wpP s x) = wpl_isHash s := by
  simp only [wpl_isHash, wpl_kCOPY, wpl_kWR]
  show (~~~(wpn_kindR s x == _) &&& ~~~(wpn_kindR s x == _)) = _
  rw [h]

set_option maxHeartbeats 4000000 in
theorem invK_step (s : WPSt) (x : WPInV) (hI : InvK s) (hq : kReq s = false → x.dn = false) :
    InvK (wpP s x) := by
  have hopR := k_opRun_step s x
  have hW : wpr_launchR s = true ∨ wpr_opRunR s = true → kIsW s := by
    rintro (h | h)
    · exact (hI.la h).1
    · exact (hI.op h).1
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := k_l_step s x h
    refine ⟨h1, ?_⟩
    have hl : wpr_launchR s = false := by
      cases hx : wpr_launchR s
      · rfl
      · exact absurd (hW (Or.inl hx)) h2
    have ho : wpr_opRunR s = false := by
      cases hx : wpr_opRunR s
      · rfl
      · exact absurd (hW (Or.inr hx)) h2
    show wpn_opRunR s x = false
    rw [hopR, hl, ho]; simp
  · show kIsW (wpP s x) ∧ wpn_launchR s x = false
    change wpn_opRunR s x = true at h
    rw [hopR] at h
    by_cases hl : wpr_launchR s = true
    · have hw := (hI.la hl).1
      obtain ⟨-, h2, h4⟩ := k_w_step s x hw
      have hd := k_opDone_idle s x hI hq (hI.la hl).2
      exact ⟨by unfold kIsW at hw ⊢; rw [show wpr_stR (wpP s x) = wpr_stR s from h4 hd]; exact hw, h2⟩
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      have hw := (hI.op ho).1
      obtain ⟨-, h2, h4⟩ := k_w_step s x hw
      exact ⟨by unfold kIsW at hw ⊢; rw [show wpr_stR (wpP s x) = wpr_stR s from h4 hd]; exact hw, h2⟩
  · show (clNext s.C (wpr_launchR s && wpl_isHash s) (wpq_spDs s x) (wpq_spOutLen s x) x.dn).1 =
      (wpn_opRunR s x && wpl_isHash (wpP s x))
    rw [hopR]
    simp only [clNext]
    by_cases hlo : wpr_launchR s = true ∨ wpr_opRunR s = true
    · have hk := (k_w_step s x (hW hlo)).1
      rw [k_isHash_of_kind s x hk]
      have hr := hI.req
      simp only [kReq] at hr
      rw [hr]
      by_cases hh : wpl_isHash s = true
      · have hod : wpl_opDone s x = x.dn := by simp [wpl_opDone, vmux, hh]
        rw [hod, hh]
        by_cases h1 : wpr_launchR s = true <;> by_cases h2 : x.dn = true <;> by_cases h3 : wpr_opRunR s = true <;> simp [h1, h2, h3]
      · simp [hh]
    · simp only [not_or, Bool.not_eq_true] at hlo
      obtain ⟨h1, h2⟩ := hlo
      have hr := hI.req
      simp only [kReq] at hr
      rw [h1, h2]
      rw [h2] at hr
      simp [hr]
  · intro h
    change wpl_isFE s = true at h
    show wpn_stR s x = 0#5
    have h16 : wpr_stR s = 16#5 := by simpa [wpl_isFE] using h
    simp [wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h16]

/-! ## The whole layer -/

/-- The layer's own adapter request (client 6, the node hash). -/
def lReq (s : LSt) : Bool := s.C.1

/-- Each port gives `done` only while its own adapter requests (the `quiet` clause of the run contracts). -/
def LQuiet (s : LSt) (x : LInV) : Prop :=
  (eReq s.E = false → x.eDone = false) ∧ (gReq s.G = false → x.sDone = false) ∧
  (kReq s.K = false → x.pDone = false) ∧ (lReq s = false → x.lDone = false)

/-- The layer's control invariant. Layer states: 3 `E_W` (waits for the encoding), 6 `S_W` (waits for the sign unit),
    10 `L_W` (waits for the public-key unit), 15 `ND_W` (waits for its own node hash), 8 `CP_M` (copy). -/
structure LInv (s : LSt) : Prop where
  E : InvE s.E
  G : InvG s.G
  K : InvK s.K
  la : lr_launchR s = true → lr_stR s = 15#5 ∧ lr_opRunR s = false
  op : lr_opRunR s = true → lr_stR s = 15#5 ∧ lr_launchR s = false
  req : lReq s = lr_opRunR s
  v : lr_vR s = true → lr_stR s = 8#5
  eB : wer_stR s.E ≠ 0#3 → lr_stR s = 3#5
  gB : wsr_stR s.G ≠ 0#5 → lr_stR s = 6#5
  kB : wpr_stR s.K ≠ 0#5 → lr_stR s = 10#5

theorem lInv_init : LInv lS0 := by
  refine ⟨invE_init, invG_init, invK_init, fun h => ?_, fun h => ?_, rfl, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩ <;> simp [lS0, lL0, weS0, weL0, wsS0, wsL0, wpS0, wpL0] at h ⊢

theorem l_st_hold (s : LSt) (x : LInV) (h : lr_stR s = 15#5) (hd : x.lDone = false) : ln_stR s x = 15#5 := by
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_opDone, vmux, h, hd]

set_option maxHeartbeats 4000000 in
theorem lInv_step (s : LSt) (x : LInV) (hI : LInv s) (hq : LQuiet s x) : LInv (lP s x) := by
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have hst : lr_stR (lP s x) = ln_stR s x := rfl
  have hla : lr_launchR (lP s x) = ll_isND_L s := rfl
  have hop : lr_opRunR (lP s x) = (lr_launchR s || (!x.lDone && lr_opRunR s)) := by
    show ln_opRunR s x = _
    simp only [ln_opRunR, ll_opDone, vmux]; cases h1 : lr_launchR s <;> by_cases h2 : x.lDone = true <;> simp [h2]
  refine ⟨invE_step s.E (lEncU s x) hI.E q1, invG_step s.G (lSgnU s x) hI.G q2, invK_step s.K (lPkU s x) hI.K q3,
    fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- la
    rw [hla] at h
    have h1 : lr_stR s = 14#5 := by simpa [ll_isND_L] using h
    refine ⟨by rw [hst]; simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h1], ?_⟩
    rw [hop]
    have hl : lr_launchR s = false := by
      cases hx : lr_launchR s
      · rfl
      · have := (hI.la hx).1; rw [h1] at this; exact absurd this (by decide)
    have ho : lr_opRunR s = false := by
      cases hx : lr_opRunR s
      · rfl
      · have := (hI.op hx).1; rw [h1] at this; exact absurd this (by decide)
    simp [hl, ho]
  · -- op
    rw [hop] at h
    by_cases hl : lr_launchR s = true
    · obtain ⟨h2, ho⟩ := hI.la hl
      have hd : x.lDone = false := q4 (by rw [hI.req, ho])
      refine ⟨by rw [hst]; exact l_st_hold s x h2 hd, ?_⟩
      rw [hla]; simp [ll_isND_L, h2]
    · simp [hl] at h
      obtain ⟨hd, ho⟩ := h
      obtain ⟨h2, -⟩ := hI.op ho
      refine ⟨by rw [hst]; exact l_st_hold s x h2 hd, ?_⟩
      rw [hla]; simp [ll_isND_L, h2]
  · -- req
    show (clNext s.C (lr_launchR s) 1#8 20#16 x.lDone).1 = lr_opRunR (lP s x)
    rw [hop]
    have hr := hI.req
    simp only [lReq] at hr
    simp only [clNext, hr]
    cases h1 : lr_launchR s <;> by_cases h2 : x.lDone = true <;> cases h3 : lr_opRunR s <;> simp [h2]
  · -- v
    change ln_vR s x = true at h
    simp only [ln_vR, ll_isCP_M, band_def, bnot_def, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    obtain ⟨h8, ha⟩ := h
    rw [hst]
    simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h8, ha]
  · -- eB
    change wen_stR s.E (lEncU s x) ≠ 0#3 at h
    rw [hst]
    by_cases h0 : wer_stR s.E = 0#3
    · by_cases hs : ll_isE_ST s = true
      · have h2 : lr_stR s = 2#5 := by simpa [ll_isE_ST] using hs
        simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h2]
      · exact absurd (by simp [wen_stR, wel_isIDLE, wel_isL, wel_isW, wel_isD, wel_isFE, wel_isFAIL, vmux, h0, lEncU, lu_enc_0, hs]) h
    · have h3 := hI.eB h0
      obtain ⟨hf1, hf2⟩ := hI.E.ff h0
      have e1 : s.eFound = false := hf1
      have e2 : s.eFail = false := hf2
      simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_encFound, vmux, h3, e1, e2]
  · -- gB
    change wsn_stR s.G (lSgnU s x) ≠ 0#5 at h
    rw [hst]
    by_cases h0 : wsr_stR s.G = 0#5
    · by_cases hs : ll_isS_ST s = true
      · have h5 : lr_stR s = 5#5 := by simpa [ll_isS_ST] using hs
        simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h5]
      · exact absurd (by simp [wsn_stR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, vmux, h0, lSgnU, lu_sgn_0, hs]) h
    · have h6 := hI.gB h0
      have e1 : s.gRdOk = false := hI.G.fin h0
      simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h6, e1]
  · -- kB
    change wpn_stR s.K (lPkU s x) ≠ 0#5 at h
    rw [hst]
    by_cases h0 : wpr_stR s.K = 0#5
    · by_cases hs : ll_isL_ST s = true
      · have h9 : lr_stR s = 9#5 := by simpa [ll_isL_ST] using hs
        simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h9]
      · exact absurd (by simp [wpn_stR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_isFE, vmux, h0, lPkU, lu_wpk_0, hs]) h
    · have h10 := hI.kB h0
      have e1 : s.kDone = false := by
        cases hx : wpr_doneR s.K
        · exact hx
        · exact absurd (hI.K.fin hx) h0
      simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h10, e1]

/-! ## Consequences -/

/-- A request on a port means its unit is busy, which pins the layer state. -/
theorem e_busy (s : LSt) (hI : LInv s) (h : eReq s.E = true) : lr_stR s = 3#5 := by
  rw [hI.E.req] at h
  exact hI.eB (by rw [(hI.E.op h).1]; decide)

theorem g_busy (s : LSt) (hI : LInv s) (h : gReq s.G = true) : lr_stR s = 6#5 := by
  rw [hI.G.req, Bool.and_eq_true] at h
  exact hI.gB (g_w_noidle (hI.G.op h.1).1)

theorem k_busy (s : LSt) (hI : LInv s) (h : kReq s.K = true) : lr_stR s = 10#5 := by
  rw [hI.K.req, Bool.and_eq_true] at h
  exact hI.kB (k_w_noidle (hI.K.op h.1).1)

theorem l_busy (s : LSt) (hI : LInv s) (h : lReq s = true) : lr_stR s = 15#5 := by
  rw [hI.req] at h
  exact (hI.op h).1

/-- AT MOST ONE OF THE FOUR PORTS REQUESTS at any cycle (clients 3 `enc`, 4 `sgn`, 5 `wpk`, 6 the node hash): each
    request pins the layer to its own wait state. Hence the four ports' completions never coincide and are totally
    ordered in time; a port gives `done` only inside its own request (`LQuiet`). -/
theorem l_excl (s : LSt) (hI : LInv s) :
    (eReq s.E && gReq s.G) = false ∧ (eReq s.E && kReq s.K) = false ∧ (eReq s.E && lReq s) = false ∧
    (gReq s.G && kReq s.K) = false ∧ (gReq s.G && lReq s) = false ∧ (kReq s.K && lReq s) = false := by
  have pe := e_busy s hI; have pg := g_busy s hI; have pk := k_busy s hI; have pl := l_busy s hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Bool.eq_false_iff]; intro h; rw [Bool.and_eq_true] at h
    first
    | (have := (pe h.1).symm.trans (pg h.2); exact absurd this (by decide))
    | (have := (pe h.1).symm.trans (pk h.2); exact absurd this (by decide))
    | (have := (pe h.1).symm.trans (pl h.2); exact absurd this (by decide))
    | (have := (pg h.1).symm.trans (pk h.2); exact absurd this (by decide))
    | (have := (pg h.1).symm.trans (pl h.2); exact absurd this (by decide))
    | (have := (pk h.1).symm.trans (pl h.2); exact absurd this (by decide))

/-- The layer's wait states. -/
def lWait (s : LSt) : Prop := lr_stR s = 3#5 ∨ lr_stR s = 6#5 ∨ lr_stR s = 10#5 ∨ lr_stR s = 15#5

/-- No signature-memory write in a wait state (the only memory the layer's steps share; the sub-units' memories are
    private to them in `lP`). -/
theorem l_sig_nowrite (s : LSt) (x : LInV) (hI : LInv s) (hW : lWait s) : lp_sigByte_we s x = false := by
  have hv : lr_vR s = false := by
    cases hx : lr_vR s
    · rfl
    · have := hI.v hx; rcases hW with h | h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
  show ll_wEn s = false
  rcases hW with h | h | h | h <;> simp [ll_wEn, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, hv, h]

/-- While the layer waits for one port, the other sub-units are idle and get no command: `start`, `loadEn`
    (and the sign unit's `loadDigEn`) are low for all three sub-units; only the waited-for unit runs. -/
theorem l_wait_cmds (s : LSt) (x : LInV) (hI : LInv s) (hW : lWait s) :
    (lEncU s x).start = false ∧ (lEncU s x).loadEn = false ∧
    (lSgnU s x).start = false ∧ (lSgnU s x).loadEn = false ∧ (lSgnU s x).loadDigEn = false ∧
    (lPkU s x).start = false ∧ (lPkU s x).loadEn = false ∧
    (lr_stR s ≠ 3#5 → wer_stR s.E = 0#3) ∧ (lr_stR s ≠ 6#5 → wsr_stR s.G = 0#5) ∧
    (lr_stR s ≠ 10#5 → wpr_stR s.K = 0#5) ∧ (lr_stR s ≠ 15#5 → lr_launchR s = false ∧ lr_opRunR s = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · show ll_isE_ST s = false; rcases hW with h | h | h | h <;> simp [ll_isE_ST, h]
  · show ll_isE_LD s = false; rcases hW with h | h | h | h <;> simp [ll_isE_LD, h]
  · show ll_isS_ST s = false; rcases hW with h | h | h | h <;> simp [ll_isS_ST, h]
  · show (x.loadEn && ll_idle s) = false; rcases hW with h | h | h | h <;> simp [ll_idle, ll_isIDLE, h]
  · show ll_isD_LD s = false; rcases hW with h | h | h | h <;> simp [ll_isD_LD, h]
  · show ll_isL_ST s = false; rcases hW with h | h | h | h <;> simp [ll_isL_ST, h]
  · show (x.loadEn && ll_idle s) = false; rcases hW with h | h | h | h <;> simp [ll_idle, ll_isIDLE, h]
  · exact Decidable.byContradiction fun h0 => h (hI.eB h0)
  · exact Decidable.byContradiction fun h0 => h (hI.gB h0)
  · exact Decidable.byContradiction fun h0 => h (hI.kB h0)
  · refine ⟨?_, ?_⟩
    · cases hx : lr_launchR s
      · rfl
      · exact absurd (hI.la hx).1 h
    · cases hx : lr_opRunR s
      · rfl
      · exact absurd (hI.op hx).1 h

/-- `LInv` at every cycle of a run from reset in which every port is quiet outside its own request. -/
theorem l_inv_run (xs : Nat → LInV) (hq : ∀ t, LQuiet (run lP lS0 xs t) (xs t)) : ∀ t, LInv (run lP lS0 xs t)
  | 0 => lInv_init
  | t + 1 => lInv_step _ _ (l_inv_run xs hq t) (hq t)

open Sparkle.Core.Domain in
/-- The same for the generated layer circuit: its whole state `lState` (registers, adapter, signature memory, the three
    sub-units) satisfies `LInv` at every cycle, if each port gives `done` only while its adapter requests. -/
theorem l_inv_circuit {dom : DomainConfig} (i : LIn dom) (hq : ∀ t, LQuiet (lState i t) (lInAt i t)) :
    ∀ t, LInv (lState i t) := by
  intro t
  have e : ∀ t, run lP lS0 (lInAt i) t = lState i t := fun t => by rw [← l_run_split, l_run_eq]
  rw [← e]
  exact l_inv_run (lInAt i) (fun t => by rw [e]; exact hq t) t

end Sparkle.IP.PQC.Proof.LayerInv

#print axioms Sparkle.IP.PQC.Proof.LayerInv.invE_step
#print axioms Sparkle.IP.PQC.Proof.LayerInv.invG_step
#print axioms Sparkle.IP.PQC.Proof.LayerInv.invK_step
#print axioms Sparkle.IP.PQC.Proof.LayerInv.lInv_step
#print axioms Sparkle.IP.PQC.Proof.LayerInv.l_excl
#print axioms Sparkle.IP.PQC.Proof.LayerInv.l_sig_nowrite
#print axioms Sparkle.IP.PQC.Proof.LayerInv.l_wait_cmds
#print axioms Sparkle.IP.PQC.Proof.LayerInv.l_inv_run
#print axioms Sparkle.IP.PQC.Proof.LayerInv.l_inv_circuit
