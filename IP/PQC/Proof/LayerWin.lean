/-
  IP.PQC.Proof.LayerWin — one request window of each of the HT layer's four ports, for the WHOLE layer state (notes
  section 15.10.2 item 3): the waited-for port's window theorem (WencWin / WsgnWin / WpkWin / LayerNodeWin) for its
  engine, and everything else held along the window (LayerHold), so that two layer traces whose windows satisfy
  `ClientOK` (same `F`, `ds`, `len`) and start `LSim`-related in the waiting state accept the same pairs, receive the
  same bytes (`F ds len ins`) and are `LSim`-related after their `done`.

  Hypotheses of each window theorem (`LWinCtx`): the trace equation, `LInv` and `LInv2` from `w` to `d + 1`, and
  `LQuiet` (each port's `done` only while it requests) from `w` to `d`; the engine's start condition (`eWait`;
  `gWait` + `GLat`; `pWait` + `PLat`; `ndWait`), obtained from a launch step by `we_launch` / `ws_launch` /
  `wp_launch` / `nd_launch`.
-/
import IP.PQC.Proof.LayerHold
import IP.PQC.Proof.LayerNodeWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerHold
open Sparkle.IP.PQC.Proof.WencWin (eWait we_wait_step weEngine we_request2)
open Sparkle.IP.PQC.Proof.WsgnWin (gWait GLat gEngine g_request2 g_wait_step gNrm)
open Sparkle.IP.PQC.Proof.WpkWin (pWait PLat pEngine p_request2 p_wait_step pNrm)
open Sparkle.IP.PQC.Proof.LayerNodeWin (ndWait ndNrm ndEngine nd_request2 nd_wait_step)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

/-- The context of a window `w .. d` of a layer trace. -/
structure LWinCtx (S : Nat → LSt) (X : Nat → LInV) (w d : Nat) : Prop where
  step : ∀ t, S (t + 1) = lP (S t) (X t)
  inv : ∀ t, w ≤ t → t ≤ d + 1 → LInv (S t) ∧ LInv2 (S t)
  quiet : ∀ t, w ≤ t → t ≤ d → LQuiet (S t) (X t)

theorem along {α : Type} (f : Nat → α) (w d : Nat) (hle : w ≤ d) (h : ∀ t, w ≤ t → t ≤ d → f (t + 1) = f t) :
    f (d + 1) = f w := by
  have : ∀ k, w + k ≤ d + 1 → f (w + k) = f w := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← Nat.add_assoc, h (w + k) (by omega) (by omega), ih (by omega)]
  have e := this (d + 1 - w) (by omega)
  rwa [show w + (d + 1 - w) = d + 1 by omega] at e

theorem keep {P : Nat → Prop} (w d : Nat) (h0 : P w) (h : ∀ t, w ≤ t → t < d → P t → P (t + 1)) :
    ∀ t, w ≤ t → t ≤ d → P t := by
  intro t h1 h2
  induction t with
  | zero => have : w = 0 := by omega
            subst this; exact h0
  | succ t ih =>
    by_cases hw : w = t + 1
    · subst hw; exact h0
    · exact h t (by omega) (by omega) (ih (by omega) (by omega))

/-- In `E_W` / `S_W` / `L_W` with the waited-for unit busy, the registers, the adapter and the signature memory are
    kept. -/
theorem l_busy_hold (s : LSt) (x : LInV) (hI : LInv s) (h2 : LInv2 s) (hq : LQuiet s x)
    (hb : wer_stR s.E ≠ 0#3 ∨ wsr_stR s.G ≠ 0#5 ∨ wpr_stR s.K ≠ 0#5) :
    (lP s x).L = s.L ∧ (lP s x).C = s.C ∧ (lP s x).Msig = s.Msig := by
  have hst : lr_stR s = 3#5 ∨ lr_stR s = 6#5 ∨ lr_stR s = 10#5 := by
    rcases hb with h | h | h
    · exact Or.inl (hI.eB h)
    · exact Or.inr (Or.inl (hI.gB h))
    · exact Or.inr (Or.inr (hI.kB h))
  have hW : lWait s := by rcases hst with h | h | h <;> simp [lWait, h]
  have hn15 : lr_stR s ≠ 15#5 := by rcases hst with h | h | h <;> rw [h] <;> decide
  obtain ⟨hla, hop⟩ := (l_wait_cmds s x hI hW).2.2.2.2.2.2.2.2.2.2 hn15
  have hv : lr_vR s = false := by
    cases hx : lr_vR s
    · rfl
    · have := hI.v hx; rcases hst with h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
  have hdR : lr_doneR s = false := by
    cases hx : lr_doneR s
    · rfl
    · have := h2.lD hx; rcases hst with h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
  have hdn : x.lDone = false := hq.2.2.2 (by rw [hI.req, hop])
  obtain ⟨hC, hM⟩ := l_hold_CM s x hI hW hla hdn
  refine ⟨?_, hC, hM⟩
  show lStepS s x = s.L
  apply l_hold_L s x _ hla hop hv hdR hdn
  rcases hb with h | h | h
  · obtain ⟨f1, f2⟩ := hI.E.ff h
    exact Or.inl ⟨hI.eB h, f1, f2⟩
  · exact Or.inr (Or.inl ⟨hI.gB h, hI.G.fin h⟩)
  · refine Or.inr (Or.inr ⟨hI.kB h, ?_⟩)
    cases hx : wpr_doneR s.K
    · exact hx
    · exact absurd (hI.K.fin hx) h

/-- A launch of the node hash ends in its waiting state. -/
theorem nd_launch (s : LSt) (x : LInV) (hI : LInv s) (hla : lr_launchR s = true) (hdn : x.lDone = false) :
    ndWait (lP s x) := by
  obtain ⟨h15, hop⟩ := hI.la hla
  refine ⟨l_st_hold s x h15 hdn, ?_, ?_, ?_, ?_⟩
  · show ln_opRunR s x = true
    simp [ln_opRunR, vmux, hla]
  · show ll_isND_L s = false
    simp [ll_isND_L, h15]
  · show ln_vR s x = false
    simp [ln_vR, ll_isCP_M, h15]
  · show ln_doneR s x = false
    simp [ln_doneR, ll_isFE, h15]

theorem lsim_st {s s' : LSt} (h : LSim s s') : lr_stR s = lr_stR s' := by
  have := congrArg lg_stR h.L; rw [lz_st, lz_st] at this; exact this

theorem lsim_L {s s' : LSt} (h : LSim s s') (h0 : lr_stR s ≠ 0#5) : s.L = s'.L := by
  have h0' : lr_stR s' ≠ 0#5 := by rw [← lsim_st h]; exact h0
  have := h.L; unfold lZ at this
  have e1 : ¬ lg_stR s.L = 0#5 := h0
  have e2 : ¬ lg_stR s'.L = 0#5 := h0'
  simp only [e1, e2, ↓reduceIte] at this; exact this

/-! ## The encoding unit's window -/

theorem ewin_hold (S : Nat → LSt) (X : Nat → LInV) (w d : Nat) (hle : w ≤ d) (c : LWinCtx S X w d)
    (hw : ∀ t, w ≤ t → t ≤ d → eWait (S t).E) :
    (S (d + 1)).L = (S w).L ∧ (S (d + 1)).C = (S w).C ∧ (S (d + 1)).Msig = (S w).Msig ∧
    gI (S (d + 1)).G = gI (S w).G ∧ pI (S (d + 1)).K = pI (S w).K := by
  have st : ∀ t, w ≤ t → t ≤ d → (S (t + 1)).L = (S t).L ∧ (S (t + 1)).C = (S t).C ∧
      (S (t + 1)).Msig = (S t).Msig ∧ gI (S (t + 1)).G = gI (S t).G ∧ pI (S (t + 1)).K = pI (S t).K := by
    intro t h1 h2
    obtain ⟨hI, hI2⟩ := c.inv t h1 (by omega)
    have hq := c.quiet t h1 h2
    have hb : wer_stR (S t).E ≠ 0#3 := by rw [(hw t h1 h2).1]; decide
    have h3 := hI.eB hb
    have hW : lWait (S t) := by simp [lWait, h3]
    obtain ⟨hL, hC, hM⟩ := l_busy_hold _ (X t) hI hI2 hq (Or.inl hb)
    obtain ⟨-, hG, hK⟩ := l_hold_subs _ (X t) hI hI2 hW hq
    rw [c.step t]
    exact ⟨hL, hC, hM, hG (by rw [h3]; decide), hK (by rw [h3]; decide)⟩
  exact ⟨along (fun t => (S t).L) w d hle (fun t a b => (st t a b).1),
    along (fun t => (S t).C) w d hle (fun t a b => (st t a b).2.1),
    along (fun t => (S t).Msig) w d hle (fun t a b => (st t a b).2.2.1),
    along (fun t => gI (S t).G) w d hle (fun t a b => (st t a b).2.2.2.1),
    along (fun t => pI (S t).K) w d hle (fun t a b => (st t a b).2.2.2.2)⟩

/-- The encoding unit's engine port inside the layer. -/
abbrev ePort (S : Nat → LSt) (X : Nat → LInV) : Port :=
  weEngine.port (fun t => (S t).E) (fun t => lEncU (S t) (X t))

theorem idle_sub_end (s : LSt) (hI : LInv s) (h2 : LInv2 s) (hst : lr_stR s ≠ 6#5) (hst' : lr_stR s ≠ 10#5)
    (hv : lr_vR s = false) :
    (gCopyRun s.G || lr_vR s) = false ∧ pCopyRun s.K = false := by
  have hG0 : wsr_stR s.G = 0#5 := Decidable.byContradiction fun h => hst (hI.gB h)
  have hK0 : wpr_stR s.K = 0#5 := Decidable.byContradiction fun h => hst' (hI.kB h)
  have hg := g_idle_op _ hI.G (by simp [wsl_isIDLE, hG0])
  have hk := k_idle_op _ hI.K (by simp [wpl_isIDLE, hK0])
  simp [gCopyRun, pCopyRun, hg, hk, hv]

/-- TWO ENVIRONMENTS, ONE ENCODING REQUEST of the whole layer. -/
theorem lwin_E (S1 S2 : Nat → LSt) (X1 X2 : Nat → LInV) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (c1 : LWinCtx S1 X1 w1 d1) (c2 : LWinCtx S2 X2 w2 d2)
    (ok1 : ClientOK (ePort S1 X1) F ds len w1 d1) (ok2 : ClientOK (ePort S2 X2) F ds len w2 d2)
    (hw1 : eWait (S1 w1).E) (h : LSim (S1 w1) (S2 w2)) :
    (ePort S1 X1).ins w1 (d1 + 1 - w1) = (ePort S2 X2).ins w2 (d2 + 1 - w2) ∧
    (ePort S1 X1).outs w1 (d1 + 1 - w1) = (ePort S2 X2).outs w2 (d2 + 1 - w2) ∧
    (ePort S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((ePort S1 X1).ins w1 (d1 + 1 - w1)) ∧
    LSim (S1 (d1 + 1)) (S2 (d2 + 1)) := by
  have hS1 : ∀ t, (S1 (t + 1)).E = weP (S1 t).E (lEncU (S1 t) (X1 t)) := fun t => by rw [c1.step]; rfl
  have hS2 : ∀ t, (S2 (t + 1)).E = weP (S2 t).E (lEncU (S2 t) (X2 t)) := fun t => by rw [c2.step]; rfl
  obtain ⟨i, o, f, e⟩ := we_request2 _ _ _ _ hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2 hw1 h.E
  have hw2 : eWait (S2 w2).E := h.E ▸ hw1
  have W1 : ∀ t, w1 ≤ t → t ≤ d1 → eWait (S1 t).E := keep w1 d1 hw1 (fun t a b hw => by
    rw [hS1]; exact we_wait_step _ _ hw (ok1.first t a b))
  have W2 : ∀ t, w2 ≤ t → t ≤ d2 → eWait (S2 t).E := keep w2 d2 hw2 (fun t a b hw => by
    rw [hS2]; exact we_wait_step _ _ hw (ok2.first t a b))
  obtain ⟨L1, C1, M1, G1, K1⟩ := ewin_hold S1 X1 w1 d1 ok1.le c1 W1
  obtain ⟨L2, C2, M2, G2, K2⟩ := ewin_hold S2 X2 w2 d2 ok2.le c2 W2
  have h3 : lr_stR (S1 w1) = 3#5 := (c1.inv w1 (Nat.le_refl _) (by have := ok1.le; omega)).1.eB
    (by rw [hw1.1]; decide)
  have h3' : lr_stR (S1 (d1 + 1)) = 3#5 := by show lg_stR (S1 (d1 + 1)).L = _; rw [L1]; exact h3
  have hI := c1.inv (d1 + 1) (by have := ok1.le; omega) (Nat.le_refl _)
  have hv : lr_vR (S1 (d1 + 1)) = false := by
    cases hx : lr_vR (S1 (d1 + 1))
    · rfl
    · have := hI.1.v hx; rw [h3'] at this; exact absurd this (by decide)
  obtain ⟨n1, n2⟩ := idle_sub_end _ hI.1 hI.2 (by rw [h3']; decide) (by rw [h3']; decide) hv
  refine ⟨i, o, f, ⟨?_, ?_, ?_, ?_, e, ?_, ?_, ?_, ?_⟩⟩
  · rw [L1, L2]; exact h.L
  · rw [C1, C2]; exact h.C
  · rw [M1, M2]; exact h.M
  · intro hp; rw [h3'] at hp; exact absurd hp (by decide)
  · rw [G1, G2]; exact h.G
  · intro hc; rw [n1] at hc; exact absurd hc (by decide)
  · rw [K1, K2]; exact h.K
  · intro hc; rw [n2] at hc; exact absurd hc (by decide)


/-! ## The sign unit's window -/

theorem gwin_hold (S : Nat → LSt) (X : Nat → LInV) (w d : Nat) (hle : w ≤ d) (c : LWinCtx S X w d)
    (hw : ∀ t, w ≤ t → t ≤ d → gWait (S t).G) :
    (S (d + 1)).L = (S w).L ∧ (S (d + 1)).C = (S w).C ∧ (S (d + 1)).Msig = (S w).Msig ∧
    (S (d + 1)).E = (S w).E ∧ pI (S (d + 1)).K = pI (S w).K := by
  have st : ∀ t, w ≤ t → t ≤ d → (S (t + 1)).L = (S t).L ∧ (S (t + 1)).C = (S t).C ∧
      (S (t + 1)).Msig = (S t).Msig ∧ (S (t + 1)).E = (S t).E ∧ pI (S (t + 1)).K = pI (S t).K := by
    intro t h1 h2
    obtain ⟨hI, hI2⟩ := c.inv t h1 (by omega)
    have hq := c.quiet t h1 h2
    have hb : wsr_stR (S t).G ≠ 0#5 := g_w_noidle (hw t h1 h2).1
    have h6 := hI.gB hb
    have hW : lWait (S t) := by simp [lWait, h6]
    obtain ⟨hL, hC, hM⟩ := l_busy_hold _ (X t) hI hI2 hq (Or.inr (Or.inl hb))
    obtain ⟨hE, -, hK⟩ := l_hold_subs _ (X t) hI hI2 hW hq
    rw [c.step t]
    exact ⟨hL, hC, hM, hE (by rw [h6]; decide), hK (by rw [h6]; decide)⟩
  exact ⟨along (fun t => (S t).L) w d hle (fun t a b => (st t a b).1),
    along (fun t => (S t).C) w d hle (fun t a b => (st t a b).2.1),
    along (fun t => (S t).Msig) w d hle (fun t a b => (st t a b).2.2.1),
    along (fun t => (S t).E) w d hle (fun t a b => (st t a b).2.2.2.1),
    along (fun t => pI (S t).K) w d hle (fun t a b => (st t a b).2.2.2.2)⟩

/-- The sign unit's engine port inside the layer. -/
abbrev gPort (S : Nat → LSt) (X : Nat → LInV) : Port :=
  gEngine.port (fun t => (S t).G) (fun t => lSgnU (S t) (X t))

theorem gi_nrm_busy {a b : WSSt} (hi : wsl_isIDLE a = false) (h : gI a = gI b) : gNrm a = gNrm b := by
  have hi' : wsl_isIDLE b = false := by simp only [wsl_isIDLE] at hi ⊢; rw [← gi_st h]; exact hi
  unfold gI at h; rw [gFr_nidle a hi, gFr_nidle b hi'] at h; exact h

theorem pi_nrm_busy {a b : WPSt} (hi : wpl_isIDLE a = false) (h : pI a = pI b) : pNrm a = pNrm b := by
  have hi' : wpl_isIDLE b = false := by simp only [wpl_isIDLE] at hi ⊢; rw [← pi_st h]; exact hi
  unfold pI at h; rw [pFr_nidle a hi, pFr_nidle b hi'] at h; exact h

/-- TWO ENVIRONMENTS, ONE SIGN-UNIT REQUEST of the whole layer. -/
theorem lwin_G (S1 S2 : Nat → LSt) (X1 X2 : Nat → LInV) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (c1 : LWinCtx S1 X1 w1 d1) (c2 : LWinCtx S2 X2 w2 d2)
    (ok1 : ClientOK (gPort S1 X1) F ds len w1 d1) (ok2 : ClientOK (gPort S2 X2) F ds len w2 d2)
    (hw1 : gWait (S1 w1).G) (hw2 : gWait (S2 w2).G) (hL1 : GLat (S1 w1).G) (hL2 : GLat (S2 w2).G)
    (h : LSim (S1 w1) (S2 w2)) :
    (gPort S1 X1).ins w1 (d1 + 1 - w1) = (gPort S2 X2).ins w2 (d2 + 1 - w2) ∧
    (gPort S1 X1).outs w1 (d1 + 1 - w1) = (gPort S2 X2).outs w2 (d2 + 1 - w2) ∧
    (gPort S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((gPort S1 X1).ins w1 (d1 + 1 - w1)) ∧
    LSim (S1 (d1 + 1)) (S2 (d2 + 1)) := by
  have hS1 : ∀ t, (S1 (t + 1)).G = wsP (S1 t).G (lSgnU (S1 t) (X1 t)) := fun t => by rw [c1.step]; rfl
  have hS2 : ∀ t, (S2 (t + 1)).G = wsP (S2 t).G (lSgnU (S2 t) (X2 t)) := fun t => by rw [c2.step]; rfl
  have hi1 : wsl_isIDLE (S1 w1).G = false := by
    have := g_w_noidle hw1.1; simpa [wsl_isIDLE] using this
  obtain ⟨i, o, f, e⟩ := g_request2 (fun t => (S1 t).G) (fun t => (S2 t).G) (fun t => lSgnU (S1 t) (X1 t))
    (fun t => lSgnU (S2 t) (X2 t)) hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2 hw1 hw2 hL1 hL2
    (gi_nrm_busy hi1 h.G)
  have W1 : ∀ t, w1 ≤ t → t ≤ d1 → gWait (S1 t).G := keep w1 d1 hw1 (fun t a b hw => by
    rw [hS1]; exact g_wait_step _ _ hw (ok1.first t a b))
  have W2 : ∀ t, w2 ≤ t → t ≤ d2 → gWait (S2 t).G := keep w2 d2 hw2 (fun t a b hw => by
    rw [hS2]; exact g_wait_step _ _ hw (ok2.first t a b))
  obtain ⟨L1, C1, M1, E1, K1⟩ := gwin_hold S1 X1 w1 d1 ok1.le c1 W1
  obtain ⟨L2, C2, M2, E2, K2⟩ := gwin_hold S2 X2 w2 d2 ok2.le c2 W2
  have h6 : lr_stR (S1 w1) = 6#5 := (c1.inv w1 (Nat.le_refl _) (by have := ok1.le; omega)).1.gB
    (g_w_noidle hw1.1)
  have h6' : lr_stR (S1 (d1 + 1)) = 6#5 := by show lg_stR (S1 (d1 + 1)).L = _; rw [L1]; exact h6
  have hI := c1.inv (d1 + 1) (by have := ok1.le; omega) (Nat.le_refl _)
  have hv : lr_vR (S1 (d1 + 1)) = false := by
    cases hx : lr_vR (S1 (d1 + 1))
    · rfl
    · have := hI.1.v hx; rw [h6'] at this; exact absurd this (by decide)
  have hK0 : wpr_stR (S1 (d1 + 1)).K = 0#5 := Decidable.byContradiction fun hh => by
    have := hI.1.kB hh; rw [h6'] at this; exact absurd this (by decide)
  have hk := k_idle_op _ hI.1.K (by simp [wpl_isIDLE, hK0])
  have hcopy : gCopyRun (S1 (d1 + 1)).G = false := by
    have hwd := W1 d1 ok1.le (Nat.le_refl _)
    have hk1 : wsr_kindR (S1 (d1 + 1)).G = wsr_kindR (S1 d1).G := by
      rw [hS1]; exact (g_w_step _ (lSgnU (S1 d1) (X1 d1)) hwd.1).1
    have hh := hwd.2.2.2.1
    simp only [wsl_isHash, band_def, bnot_def, Bool.and_eq_true, Bool.not_eq_true'] at hh
    simp only [gCopyRun, wsl_kCOPY, hk1]
    simp only [wsl_kCOPY] at hh
    rw [hh.1]; rfl
  refine ⟨i, o, f, ⟨?_, ?_, ?_, ?_, ?_, gi_of_nrm _ _ e, ?_, ?_, ?_⟩⟩
  · rw [L1, L2]; exact h.L
  · rw [C1, C2]; exact h.C
  · rw [M1, M2]; exact h.M
  · intro hp; rw [h6'] at hp; exact absurd hp (by decide)
  · rw [E1, E2]; exact h.E
  · intro hc; rw [hcopy, hv] at hc; exact absurd hc (by decide)
  · rw [K1, K2]; exact h.K
  · intro hc; simp [pCopyRun, hk] at hc

/-! ## The public-key unit's window -/

theorem kwin_hold (S : Nat → LSt) (X : Nat → LInV) (w d : Nat) (hle : w ≤ d) (c : LWinCtx S X w d)
    (hw : ∀ t, w ≤ t → t ≤ d → pWait (S t).K) :
    (S (d + 1)).L = (S w).L ∧ (S (d + 1)).C = (S w).C ∧ (S (d + 1)).Msig = (S w).Msig ∧
    (S (d + 1)).E = (S w).E ∧ gI (S (d + 1)).G = gI (S w).G := by
  have st : ∀ t, w ≤ t → t ≤ d → (S (t + 1)).L = (S t).L ∧ (S (t + 1)).C = (S t).C ∧
      (S (t + 1)).Msig = (S t).Msig ∧ (S (t + 1)).E = (S t).E ∧ gI (S (t + 1)).G = gI (S t).G := by
    intro t h1 h2
    obtain ⟨hI, hI2⟩ := c.inv t h1 (by omega)
    have hq := c.quiet t h1 h2
    have hb : wpr_stR (S t).K ≠ 0#5 := k_w_noidle (hw t h1 h2).1
    have h10 := hI.kB hb
    have hW : lWait (S t) := by simp [lWait, h10]
    obtain ⟨hL, hC, hM⟩ := l_busy_hold _ (X t) hI hI2 hq (Or.inr (Or.inr hb))
    obtain ⟨hE, hG, -⟩ := l_hold_subs _ (X t) hI hI2 hW hq
    rw [c.step t]
    exact ⟨hL, hC, hM, hE (by rw [h10]; decide), hG (by rw [h10]; decide)⟩
  exact ⟨along (fun t => (S t).L) w d hle (fun t a b => (st t a b).1),
    along (fun t => (S t).C) w d hle (fun t a b => (st t a b).2.1),
    along (fun t => (S t).Msig) w d hle (fun t a b => (st t a b).2.2.1),
    along (fun t => (S t).E) w d hle (fun t a b => (st t a b).2.2.2.1),
    along (fun t => gI (S t).G) w d hle (fun t a b => (st t a b).2.2.2.2)⟩

/-- The public-key unit's engine port inside the layer. -/
abbrev kPort (S : Nat → LSt) (X : Nat → LInV) : Port :=
  pEngine.port (fun t => (S t).K) (fun t => lPkU (S t) (X t))

/-- TWO ENVIRONMENTS, ONE PUBLIC-KEY-UNIT REQUEST of the whole layer. -/
theorem lwin_K (S1 S2 : Nat → LSt) (X1 X2 : Nat → LInV) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (c1 : LWinCtx S1 X1 w1 d1) (c2 : LWinCtx S2 X2 w2 d2)
    (ok1 : ClientOK (kPort S1 X1) F ds len w1 d1) (ok2 : ClientOK (kPort S2 X2) F ds len w2 d2)
    (hw1 : pWait (S1 w1).K) (hw2 : pWait (S2 w2).K) (hL1 : PLat (S1 w1).K) (hL2 : PLat (S2 w2).K)
    (h : LSim (S1 w1) (S2 w2)) :
    (kPort S1 X1).ins w1 (d1 + 1 - w1) = (kPort S2 X2).ins w2 (d2 + 1 - w2) ∧
    (kPort S1 X1).outs w1 (d1 + 1 - w1) = (kPort S2 X2).outs w2 (d2 + 1 - w2) ∧
    (kPort S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((kPort S1 X1).ins w1 (d1 + 1 - w1)) ∧
    LSim (S1 (d1 + 1)) (S2 (d2 + 1)) := by
  have hS1 : ∀ t, (S1 (t + 1)).K = wpP (S1 t).K (lPkU (S1 t) (X1 t)) := fun t => by rw [c1.step]; rfl
  have hS2 : ∀ t, (S2 (t + 1)).K = wpP (S2 t).K (lPkU (S2 t) (X2 t)) := fun t => by rw [c2.step]; rfl
  have hi1 : wpl_isIDLE (S1 w1).K = false := by
    have := k_w_noidle hw1.1; simpa [wpl_isIDLE] using this
  obtain ⟨i, o, f, e⟩ := p_request2 (fun t => (S1 t).K) (fun t => (S2 t).K) (fun t => lPkU (S1 t) (X1 t))
    (fun t => lPkU (S2 t) (X2 t)) hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2 hw1 hw2 hL1 hL2
    (pi_nrm_busy hi1 h.K)
  have W1 : ∀ t, w1 ≤ t → t ≤ d1 → pWait (S1 t).K := keep w1 d1 hw1 (fun t a b hw => by
    rw [hS1]; exact p_wait_step _ _ hw (ok1.first t a b))
  have W2 : ∀ t, w2 ≤ t → t ≤ d2 → pWait (S2 t).K := keep w2 d2 hw2 (fun t a b hw => by
    rw [hS2]; exact p_wait_step _ _ hw (ok2.first t a b))
  obtain ⟨L1, C1, M1, E1, G1⟩ := kwin_hold S1 X1 w1 d1 ok1.le c1 W1
  obtain ⟨L2, C2, M2, E2, G2⟩ := kwin_hold S2 X2 w2 d2 ok2.le c2 W2
  have h10 : lr_stR (S1 w1) = 10#5 := (c1.inv w1 (Nat.le_refl _) (by have := ok1.le; omega)).1.kB
    (k_w_noidle hw1.1)
  have h10' : lr_stR (S1 (d1 + 1)) = 10#5 := by show lg_stR (S1 (d1 + 1)).L = _; rw [L1]; exact h10
  have hI := c1.inv (d1 + 1) (by have := ok1.le; omega) (Nat.le_refl _)
  have hv : lr_vR (S1 (d1 + 1)) = false := by
    cases hx : lr_vR (S1 (d1 + 1))
    · rfl
    · have := hI.1.v hx; rw [h10'] at this; exact absurd this (by decide)
  have hG0 : wsr_stR (S1 (d1 + 1)).G = 0#5 := Decidable.byContradiction fun hh => by
    have := hI.1.gB hh; rw [h10'] at this; exact absurd this (by decide)
  have hg := g_idle_op _ hI.1.G (by simp [wsl_isIDLE, hG0])
  have hcopy : pCopyRun (S1 (d1 + 1)).K = false := by
    have hwd := W1 d1 ok1.le (Nat.le_refl _)
    have hk1 : wpr_kindR (S1 (d1 + 1)).K = wpr_kindR (S1 d1).K := by
      rw [hS1]; exact (k_w_step _ (lPkU (S1 d1) (X1 d1)) hwd.1).1
    have hh := hwd.2.2.2.1
    simp only [wpl_isHash, band_def, bnot_def, Bool.and_eq_true, Bool.not_eq_true'] at hh
    simp only [pCopyRun, wpl_kCOPY, hk1]
    simp only [wpl_kCOPY] at hh
    rw [hh.1]; rfl
  refine ⟨i, o, f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, pi_of_nrm _ _ e, ?_⟩⟩
  · rw [L1, L2]; exact h.L
  · rw [C1, C2]; exact h.C
  · rw [M1, M2]; exact h.M
  · intro hp; rw [h10'] at hp; exact absurd hp (by decide)
  · rw [E1, E2]; exact h.E
  · rw [G1, G2]; exact h.G
  · intro hc; simp [gCopyRun, hg, hv] at hc
  · intro hc; rw [hcopy] at hc; exact absurd hc (by decide)

/-! ## The layer's own node hash -/

theorem nwin_hold (S : Nat → LSt) (X : Nat → LInV) (w d : Nat) (hle : w ≤ d) (c : LWinCtx S X w d)
    (hw : ∀ t, w ≤ t → t ≤ d → ndWait (S t)) :
    (S (d + 1)).E = (S w).E ∧ gI (S (d + 1)).G = gI (S w).G ∧ pI (S (d + 1)).K = pI (S w).K := by
  have st : ∀ t, w ≤ t → t ≤ d →
      (S (t + 1)).E = (S t).E ∧ gI (S (t + 1)).G = gI (S t).G ∧ pI (S (t + 1)).K = pI (S t).K := by
    intro t h1 h2
    obtain ⟨hI, hI2⟩ := c.inv t h1 (by omega)
    have hq := c.quiet t h1 h2
    have h15 := (hw t h1 h2).1
    have hW : lWait (S t) := by simp [lWait, h15]
    obtain ⟨hE, hG, hK⟩ := l_hold_subs _ (X t) hI hI2 hW hq
    rw [c.step t]
    exact ⟨hE (by rw [h15]; decide), hG (by rw [h15]; decide), hK (by rw [h15]; decide)⟩
  exact ⟨along (fun t => (S t).E) w d hle (fun t a b => (st t a b).1),
    along (fun t => gI (S t).G) w d hle (fun t a b => (st t a b).2.1),
    along (fun t => pI (S t).K) w d hle (fun t a b => (st t a b).2.2)⟩

/-- The node port. -/
abbrev nPort (S : Nat → LSt) (X : Nat → LInV) : Port := ndEngine.port S X

theorem nd_end_st (s : LSt) (x : LInV) (h : ndWait s) (hdn : x.lDone = true) : ln_stR s x = 11#5 := by
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M,
    ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
    ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, ll_opDone, vmux, h.1, hdn]

/-- TWO ENVIRONMENTS, ONE NODE HASH of the whole layer. -/
theorem lwin_N (S1 S2 : Nat → LSt) (X1 X2 : Nat → LInV) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (c1 : LWinCtx S1 X1 w1 d1) (c2 : LWinCtx S2 X2 w2 d2)
    (ok1 : ClientOK (nPort S1 X1) F ds len w1 d1) (ok2 : ClientOK (nPort S2 X2) F ds len w2 d2)
    (hw1 : ndWait (S1 w1)) (h : LSim (S1 w1) (S2 w2)) :
    (nPort S1 X1).ins w1 (d1 + 1 - w1) = (nPort S2 X2).ins w2 (d2 + 1 - w2) ∧
    (nPort S1 X1).outs w1 (d1 + 1 - w1) = (nPort S2 X2).outs w2 (d2 + 1 - w2) ∧
    (nPort S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((nPort S1 X1).ins w1 (d1 + 1 - w1)) ∧
    LSim (S1 (d1 + 1)) (S2 (d2 + 1)) := by
  have hL0 : (S1 w1).L = (S2 w2).L := lsim_L h (by rw [hw1.1]; decide)
  have hn : ndNrm (S1 w1) = ndNrm (S2 w2) := by
    unfold ndNrm; rw [hL0, h.C, h.M]
  obtain ⟨i, o, f, e⟩ := nd_request2 _ _ _ _ c1.step c2.step w1 d1 w2 d2 F ds len ok1 ok2 hw1 hn
  have hw2 : ndWait (S2 w2) := Sparkle.IP.PQC.Proof.LayerNodeWin.nd_wait_L hL0 hw1
  have W1 : ∀ t, w1 ≤ t → t ≤ d1 → ndWait (S1 t) := keep w1 d1 hw1 (fun t a b hw => by
    rw [c1.step]; exact nd_wait_step _ _ hw (ok1.first t a b))
  have W2 : ∀ t, w2 ≤ t → t ≤ d2 → ndWait (S2 t) := keep w2 d2 hw2 (fun t a b hw => by
    rw [c2.step]; exact nd_wait_step _ _ hw (ok2.first t a b))
  obtain ⟨E1, G1, K1⟩ := nwin_hold S1 X1 w1 d1 ok1.le c1 W1
  obtain ⟨E2, G2, K2⟩ := nwin_hold S2 X2 w2 d2 ok2.le c2 W2
  have hL : (S1 (d1 + 1)).L = (S2 (d2 + 1)).L := by have := congrArg LSt.L e; exact this
  have hC : (S1 (d1 + 1)).C = (S2 (d2 + 1)).C := by have := congrArg LSt.C e; exact this
  have hM : (S1 (d1 + 1)).Msig = (S2 (d2 + 1)).Msig := by have := congrArg LSt.Msig e; exact this
  have h11 : lr_stR (S1 (d1 + 1)) = 11#5 := by
    rw [c1.step]; exact nd_end_st _ _ (W1 d1 ok1.le (Nat.le_refl _)) ok1.done
  have hI := c1.inv (d1 + 1) (by have := ok1.le; omega) (Nat.le_refl _)
  have hv : lr_vR (S1 (d1 + 1)) = false := by
    cases hx : lr_vR (S1 (d1 + 1))
    · rfl
    · have := hI.1.v hx; rw [h11] at this; exact absurd this (by decide)
  obtain ⟨n1, n2⟩ := idle_sub_end _ hI.1 hI.2 (by rw [h11]; decide) (by rw [h11]; decide) hv
  refine ⟨i, o, f, ⟨by rw [hL], hC, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hp; rw [h11] at hp; exact absurd hp (by decide)
  · rw [E1, E2]; exact h.E
  · rw [G1, G2]; exact h.G
  · intro hc; rw [n1] at hc; exact absurd hc (by decide)
  · rw [K1, K2]; exact h.K
  · intro hc; rw [n2] at hc; exact absurd hc (by decide)

end Sparkle.IP.PQC.Proof.LayerWin

#print axioms Sparkle.IP.PQC.Proof.LayerWin.l_busy_hold
#print axioms Sparkle.IP.PQC.Proof.LayerWin.nd_launch
#print axioms Sparkle.IP.PQC.Proof.LayerWin.lwin_E
#print axioms Sparkle.IP.PQC.Proof.LayerWin.lwin_G
#print axioms Sparkle.IP.PQC.Proof.LayerWin.lwin_K
#print axioms Sparkle.IP.PQC.Proof.LayerWin.lwin_N
