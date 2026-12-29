/-
  IP.PQC.Proof.RunAlign — the run index of a layer capture, aligned between the two configurations; `RunPair`
  DISCHARGED (notes/pqc/shared-sponge.md, section 15.16).

  `RunPair` (ExtChain, 15.15) said: paired captures (same rank, same address, below the bounds) lie in layer runs with
  the same index `nrun` (the number of `L_S -> L_W` transitions before them). Here it is a THEOREM, by an induction
  over the captures (their rank) that carries, at every pair of corresponding captures `t1` / `t2`:
  - `LRel x1 x2 t1 t2`: the two layer states are `LSim`, no port requests, the observations `lobs` are EQUAL (every
    port's requests, accepted pairs and received bytes; the completion tags `ltags`, so the union-of-4-ports
    completion count `lnd` is equal; the layer's accepted idle commands `lcmds`), and the capture counts `lncap` are
    equal;
  - the run index: `nrun` equal.
  1. LOCKSTEP UP TO A CAPTURE (`lnextC`, generic in the two layer runs): from related boundaries `LRel x1 x2 t1 t2` to
     captures `d1` / `d2` with the same count, the relation holds AT the captures. As `LayerChain.lnext`, except that
     the stopping point is a capture: a launch at the current cycle opens a window which, since the target is a
     capture (not a wait state, `launch_nocap`), ends with a completion BEFORE the capture on both sides; `lnext` is
     applied up to these first completions (`first_true`) and the induction continues after them. Runs with zero
     captures, failed runs, completions without captures, idle phases with or without commands are all covered (the
     induction is over cycles, not over runs). `lcap_rel`: from reset (`lrel_init`).
  2. THE RUN INDEX IS THE LAYER'S START COUNT (`nrun_lnst`): for a configuration with `SeqOK` (keygen quiet, layer
     `LInv2`), `nrun W D E T` = the number of `start` commands in the layer's accepted idle commands before `T`
     (`lnst`): the layer's `start` input is `st == L_S` (`SeqOK.lst`), the layer is idle in `L_S` (`g_inv`) and
     `L_S` always steps to `L_W` (`nx15`).
  3. THE INDUCTION (`capture_align`): for paired captures of rank `k`, `RunPair` for the captures before them (ranks
     `< k`, induction hypothesis) gives `SignPair` (`signpair_of_ext`, with `SHistPre` from `EPre` + `BPre`), so
     `KeyPair` (`keypair_of_hist`), so `OtherKeys` (`ded_otherkeys`), so `LKAgree` up to them (`top_lkagree`); then
     `lcap_rel` gives `LRel` at the pair, so equal `lcmds`, so equal `lnst`, so equal `nrun`. `runpair_ext`: `RunPair`.
     The layer's command list `lcmds` is compared only through `LCmdPre` (prefix compatibility, assumed as before:
     the layer's command DATA is still open); its EQUALITY at the captures, hence the equal start counts, is DERIVED
     by the lockstep.
  4. The chain / result / outcome theorems without `RunPair`: `top_layer_chain_ra`, `top_layer_result_ra`,
     `layer_outcome_ra`, `top_layer_chain_elive_ra`. For the result and outcome forms `LCmdPre` is required up to the
     result cycles `e1` / `e2` (instead of `d1 + 1` / `d2 + 1`): the paired captures in the stretch after the last
     completion are aligned by the same lockstep, which compares commands up to them (the layer is busy over the
     stretch, so no command is recorded there in either configuration; the bound is a hypothesis, not derived).
  NOT DONE here (kept open, see the notes): the exact equality of the sequencer histories `shist` at every layer-run
  boundary (the reviewer's suggested invariant; not needed for `RunPair` along this route, since the run index is
  read off the layer's own command list) and with it the layer's done / fail part of `BPre` (`BPre` remains a
  hypothesis as a whole: the digest's found / fail, the layer's done / fail, the last-layer flag); `LCmdPre` (the
  layer's command data); `FCmdPre` / `DCmdPre`; the dedicated `CopySeq` / `RD` read; a concrete layer request;
  liveness; `F`.
  NOTE on the dedicated model (`ExtChain.dE`, `DedModel.lxD`): in `dE ext g` the message load and the sign settings
  come from the SEPARATE argument `g : MIn`, while the model's layer inputs `lxD sp ext` read ONLY `ext`; the model's
  layer commands are therefore not connected to `g` (no dedicated message / digest data path): the connection to a
  dedicated data path is NOT done. `EPre` is the prefix compatibility of the lists of offers presented at each
  configuration's `IDLE` cycles (not a cycle-by-cycle equality of the inputs).
-/
import IP.PQC.Proof.ExtChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.RunAlign

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.LayerKRead (lCap)
open Sparkle.IP.PQC.Proof.DigestModel (acc_step prefix_last)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)

/-! ## 1. Lockstep up to a capture (generic in the two layer runs) -/

/-- The capture count does not decrease. -/
theorem lncap_mono (x : Nat → LInV) (a : Nat) : ∀ k, lncap x a ≤ lncap x (a + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [← Nat.add_assoc, lncap_succ]
    have := lncap_mono x a k
    omega

theorem lncap_le (x : Nat → LInV) {a b : Nat} (h : a ≤ b) : lncap x a ≤ lncap x b := by
  have := lncap_mono x a (b - a)
  rwa [Nat.add_sub_cancel' h] at this

/-- A capture is counted: a later count is strictly larger. -/
theorem lncap_lt (x : Nat → LInV) {a b : Nat} (hc : lCap (R x a) = true) (h : a < b) : lncap x a < lncap x b := by
  have h1 := lncap_le x (show a + 1 ≤ b by omega)
  rw [lncap_succ, hc] at h1
  simp only [ite_true] at h1
  omega

/-- The first cycle of an interval where a predicate holds. -/
theorem first_true (p : Nat → Bool) (a : Nat) : ∀ b, (∃ u, a ≤ u ∧ u < b ∧ p u = true) →
    ∃ q, a ≤ q ∧ q < b ∧ p q = true ∧ ∀ u, a ≤ u → u < q → p u = false := by
  intro b
  induction b with
  | zero => intro ⟨u, _, h, _⟩; omega
  | succ b ih =>
    intro ⟨u, h1, h2, h3⟩
    by_cases hx : ∃ u, a ≤ u ∧ u < b ∧ p u = true
    · obtain ⟨q, a1, a2, a3, a4⟩ := ih hx
      exact ⟨q, a1, by omega, a3, a4⟩
    · have hu : u = b := by
        rcases Nat.lt_or_ge u b with h | h
        · exact absurd ⟨u, h1, h, h3⟩ hx
        · omega
      subst hu
      refine ⟨u, h1, by omega, h3, fun v a b => ?_⟩
      cases hv : p v
      · rfl
      · exact absurd ⟨v, a, b, hv⟩ hx

/-- A LAUNCH WITHOUT A LATER COMPLETION KEEPS THE LAYER IN A WAIT STATE, so no capture: a launch at `u` with no
    completion over `u .. e - 1` leaves the layer in that port's wait state at `e` (as `LayerResult.launch_none`). -/
theorem launch_nocap (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (u e : Nat) (hue : u < e) (hnd : ∀ v, u ≤ v → v < e → lDn (x v) = false)
    (hl : eL (R x u) = true ∨ gL (R x u) = true ∨ kL (R x u) = true ∨ nL (R x u) = true) :
    lCap (R x e) = false := by
  have dn : ∀ v, u ≤ v → v < e → (x v).eDone = false ∧ (x v).sDone = false ∧ (x v).pDone = false ∧
      (x v).lDone = false := fun v a b => by
    have := hnd v a b; simp only [lDn, Bool.or_eq_false_iff] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hI := (run_inv x F ok u).1
  rcases hl with hl | hl | hl | hl
  · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WencWin.eWait (R x v).E) (u + 1) e
      (we_launch _ (lEncU (R x u) (x u)) hI.E hl (dn u (Nat.le_refl _) hue).1)
      (fun v a b hw => Sparkle.IP.PQC.Proof.WencWin.we_wait_step _ _ hw (dn v (by omega) b).1)
    have := (run_inv x F ok e).1.eB (by rw [(W e (by omega) (Nat.le_refl _)).1]; decide)
    simp [lCap, ll_isT_RD, ll_isR_RD, this]
  · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WsgnWin.gWait (R x v).G) (u + 1) e
      (ws_launch _ (lSgnU (R x u) (x u)) hI.G (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2
        (dn u (Nat.le_refl _) hue).2.1).1
      (fun v a b hw => Sparkle.IP.PQC.Proof.WsgnWin.g_wait_step _ _ hw (dn v (by omega) b).2.1)
    have := (run_inv x F ok e).1.gB (g_w_noidle (W e (by omega) (Nat.le_refl _)).1)
    simp [lCap, ll_isT_RD, ll_isR_RD, this]
  · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WpkWin.pWait (R x v).K) (u + 1) e
      (wp_launch _ (lPkU (R x u) (x u)) hI.K (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2
        (dn u (Nat.le_refl _) hue).2.2.1).1
      (fun v a b hw => Sparkle.IP.PQC.Proof.WpkWin.p_wait_step _ _ hw (dn v (by omega) b).2.2.1)
    have := (run_inv x F ok e).1.kB (k_w_noidle (W e (by omega) (Nat.le_refl _)).1)
    simp [lCap, ll_isT_RD, ll_isR_RD, this]
  · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.LayerNodeWin.ndWait (R x v)) (u + 1) e
      (nd_launch _ (x u) hI hl (dn u (Nat.le_refl _) hue).2.2.2)
      (fun v a b hw => Sparkle.IP.PQC.Proof.LayerNodeWin.nd_wait_step _ _ hw (dn v (by omega) b).2.2.2)
    have := (W e (by omega) (Nat.le_refl _)).1
    simp [lCap, ll_isT_RD, ll_isR_RD, this]

set_option maxHeartbeats 8000000 in
/-- LOCKSTEP UP TO A CAPTURE: from related boundaries to captures `d1` / `d2` with the same capture count (and the
    keygen words agreeing at the captures before them), the two runs are related AT the captures. -/
theorem lnextC (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) :
    ∀ m t1 t2 d1 d2, d1 < B1 → d2 < B2 → (d1 - t1) + (d2 - t2) = m → LRel x1 x2 t1 t2 → t1 ≤ d1 → t2 ≤ d2 →
      lCap (R x1 d1) = true → lCap (R x2 d2) = true → lncap x1 d1 = lncap x2 d2 → LKAgree x1 x2 d1 d2 →
      LRel x1 x2 d1 d2 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 d1 d2 hB1 hB2 hm hR h1 h2 c1 c2 hc hk
  have hRc := hR.cap
  by_cases hd : t1 = d1
  · subst hd
    have c2' : lCap (R x2 t2) = true := by rw [← lcap_sim hR.sim]; exact c1
    have : t2 = d2 := by
      rcases Nat.lt_or_ge t2 d2 with h | h
      · have := lncap_lt x2 c2' h; omega
      · omega
    subst this; exact hR
  have hlt1 : t1 < d1 := by omega
  have hlt2 : t2 < d2 := by
    rcases Nat.lt_or_ge t2 d2 with h | h
    · exact h
    · exfalso
      have e : t2 = d2 := by omega
      subst e
      have c1' : lCap (R x1 t1) = true := by rw [lcap_sim hR.sim]; exact c2
      have := lncap_lt x1 c1' hlt1
      omega
  have hI1 := run_inv x1 F ok1 t1
  have hI2 := run_inv x2 F ok2 t2
  have hn1 := hR.nreq
  have hn2 := lsim_noreq hR.sim hn1
  have hq1 := ok1.quiet t1
  have hq2 := ok2.quiet t2
  obtain ⟨l1, l2, l3, l4⟩ := lsim_launch hR.sim
  -- a launch: the window ends with a completion before the capture, on both sides
  have launchCase : (eL (R x1 t1) = true ∨ gL (R x1 t1) = true ∨ kL (R x1 t1) = true ∨ nL (R x1 t1) = true) →
      LRel x1 x2 d1 d2 := fun hl1 => by
    have hl2 : eL (R x2 t2) = true ∨ gL (R x2 t2) = true ∨ kL (R x2 t2) = true ∨ nL (R x2 t2) = true := by
      rcases hl1 with h | h | h | h
      · exact Or.inl (l1 ▸ h)
      · exact Or.inr (Or.inl (l2 ▸ h))
      · exact Or.inr (Or.inr (Or.inl (l3 ▸ h)))
      · exact Or.inr (Or.inr (Or.inr (l4 ▸ h)))
    have ex1 : ∃ u, t1 ≤ u ∧ u < d1 ∧ lDn (x1 u) = true := Classical.byContradiction fun hne => by
      have hnd : ∀ v, t1 ≤ v → v < d1 → lDn (x1 v) = false := fun v a b => by
        cases h : lDn (x1 v)
        · rfl
        · exact absurd ⟨v, a, b, h⟩ hne
      rw [launch_nocap x1 F ok1 t1 d1 hlt1 hnd hl1] at c1; exact absurd c1 (by decide)
    have ex2 : ∃ u, t2 ≤ u ∧ u < d2 ∧ lDn (x2 u) = true := Classical.byContradiction fun hne => by
      have hnd : ∀ v, t2 ≤ v → v < d2 → lDn (x2 v) = false := fun v a b => by
        cases h : lDn (x2 v)
        · rfl
        · exact absurd ⟨v, a, b, h⟩ hne
      rw [launch_nocap x2 F ok2 t2 d2 hlt2 hnd hl2] at c2; exact absurd c2 (by decide)
    obtain ⟨q1, a1, b1, e1, f1⟩ := first_true (fun u => lDn (x1 u)) t1 d1 ex1
    obtain ⟨q2, a2, b2, e2, f2⟩ := first_true (fun u => lDn (x2 u)) t2 d2 ex2
    have hR' := lnext x1 x2 F ok1 ok2 B1 B2 hext _ t1 t2 q1 q2 (by omega) (by omega) rfl hR a1 a2 e1 f1 e2 f2
      (lkagree_mono hk (by omega) (by omega))
    exact ih _ (by omega) (q1 + 1) (q2 + 1) d1 d2 hB1 hB2 rfl hR' (by omega) (by omega) c1 c2 hc hk
  have lock : lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) →
      LSim (R x1 (t1 + 1)) (R x2 (t2 + 1)) ∧ lobs x1 (t1 + 1) = lobs x2 (t2 + 1) ∧
      lncap x1 (t1 + 1) = lncap x2 (t2 + 1) := fun hx => by
    have hS := lsim_step _ _ _ _ hI1.1 hI2.1 hR.sim hx
    refine ⟨hS, lobs_lock x1 x2 t1 t2 hI1.1 hI2.1 hn1 hn2 hq1 hq2 hR.sim hS hx hR.obs, ?_⟩
    rw [lncap_succ, lncap_succ, hR.cap, lcap_sim hR.sim]
  have nid : lr_stR (R x1 t1) ≠ 0#5 → lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) := fun h0 =>
    lxn_nidle x1 x2 d1 d2 hk t1 t2 hlt1 hlt2 hR.cap hI1.1 hI2.1 hR.sim hn1 hn2 hq1 hq2 h0
  by_cases hE : eL (R x1 t1) = true
  · exact launchCase (Or.inl hE)
  by_cases hG : gL (R x1 t1) = true
  · exact launchCase (Or.inr (Or.inl hG))
  by_cases hK : kL (R x1 t1) = true
  · exact launchCase (Or.inr (Or.inr (Or.inl hK)))
  by_cases hN : nL (R x1 t1) = true
  · exact launchCase (Or.inr (Or.inr (Or.inr hN)))
  have le1 : eL (R x1 t1) = false := by simpa using hE
  have lg1 : gL (R x1 t1) = false := by simpa using hG
  have lk1 : kL (R x1 t1) = false := by simpa using hK
  have ln1 : nL (R x1 t1) = false := by simpa using hN
  have le2 : eL (R x2 t2) = false := l1 ▸ le1
  have lg2 : gL (R x2 t2) = false := l2 ▸ lg1
  have lk2 : kL (R x2 t2) = false := l3 ▸ lk1
  have ln2 : nL (R x2 t2) = false := l4 ▸ ln1
  have nr1 := noreq_step _ _ hn1 hq1 le1 lg1 lk1 ln1
  have nr2 := noreq_step _ _ hn2 hq2 le2 lg2 lk2 ln2
  by_cases h0 : lr_stR (R x1 t1) = 0#5
  · have h0' : lr_stR (R x2 t2) = 0#5 := by rw [← lsim_st hR.sim]; exact h0
    have hi1 : ll_isIDLE (R x1 t1) = true := by simp [ll_isIDLE, h0]
    have hi2 : ll_isIDLE (R x2 t2) = true := by simp [ll_isIDLE, h0']
    by_cases cm1 : lIsCmd (R x1 t1) (x1 t1) = true
    · by_cases cm2 : lIsCmd (R x2 t2) (x2 t2) = true
      · have hcx : lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) := by
          have e1 : lcmds x1 (t1 + 1) = lcmds x1 t1 ++ [lxn (R x1 t1) (x1 t1)] := by
            unfold lcmds; rw [acc_step]; simp only [cm1, ite_true]
          have e2 : lcmds x2 (t2 + 1) = lcmds x2 t2 ++ [lxn (R x2 t2) (x2 t2)] := by
            unfold lcmds; rw [acc_step]; simp only [cm2, ite_true]
          have e0 : lcmds x1 t1 = lcmds x2 t2 := congrArg LObs.cm hR.obs
          have := hext (t1 + 1) (t2 + 1) (by omega) (by omega)
          rw [e1, e2, e0] at this
          exact prefix_last _ _ _ this
        obtain ⟨hS, hO, hC⟩ := lock hcx
        exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 hB1 hB2 rfl ⟨hS, nr1, hO, hC⟩ (by omega) (by omega) c1 c2 hc hk
      · have cm2' : lIsCmd (R x2 t2) (x2 t2) = false := by simpa using cm2
        obtain ⟨s2, l2', m2⟩ := lcmd_parts _ _ hi2 cm2'
        have hold := l_idle_hold _ _ hI2.1 hI2.2 h0' s2 l2' m2 (quiet_of _ _ hq2)
        have hR' : LRel x1 x2 t1 (t2 + 1) :=
          ⟨lsim_trans hR.sim (lsim_symm hold), hn1, hR.obs.trans (lobs_hold x2 t2 hI2.1 hn2 hq2 h0' cm2').symm,
           by rw [lncap_succ x2 t2, lcap_idle _ h0', hR.cap]; rfl⟩
        exact ih _ (by omega) t1 (t2 + 1) d1 d2 hB1 hB2 rfl hR' h1 (by omega) c1 c2 hc hk
    · have cm1' : lIsCmd (R x1 t1) (x1 t1) = false := by simpa using cm1
      obtain ⟨s1, l1', m1⟩ := lcmd_parts _ _ hi1 cm1'
      have hold := l_idle_hold _ _ hI1.1 hI1.2 h0 s1 l1' m1 (quiet_of _ _ hq1)
      have hR' : LRel x1 x2 (t1 + 1) t2 :=
        ⟨lsim_trans hold hR.sim, nr1, (lobs_hold x1 t1 hI1.1 hn1 hq1 h0 cm1').trans hR.obs,
         by rw [lncap_succ x1 t1, lcap_idle _ h0, ← hR.cap]; rfl⟩
      exact ih _ (by omega) (t1 + 1) t2 d1 d2 hB1 hB2 rfl hR' (by omega) h2 c1 c2 hc hk
  · obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 hB1 hB2 rfl ⟨hS, nr1, hO, hC⟩ (by omega) (by omega) c1 c2 hc hk

/-- PAIRED CAPTURES ARE RELATED: two layer runs with the run contract and prefix-compatible idle commands up to the
    bounds, at captures `d1 < B1` / `d2 < B2` with the same capture count, with the keygen words agreeing at the
    captures before them, are `LRel`-related at the captures (`LSim`, equal observations — so equal completion tags,
    completion count `lnd` and accepted idle commands —, equal capture count). -/
theorem lcap_rel (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) (d1 d2 : Nat)
    (hB1 : d1 < B1) (hB2 : d2 < B2) (c1 : lCap (R x1 d1) = true) (c2 : lCap (R x2 d2) = true)
    (hc : lncap x1 d1 = lncap x2 d2) (hk : LKAgree x1 x2 d1 d2) : LRel x1 x2 d1 d2 :=
  lnextC x1 x2 F ok1 ok2 B1 B2 hext _ 0 0 d1 d2 hB1 hB2 rfl (lrel_init x1 x2) (Nat.zero_le _) (Nat.zero_le _) c1 c2
    hc hk

/-! ## 2. The run index is the layer's start count -/

/-- The number of `start` commands among the layer's accepted idle commands before `T`. -/
def lnst (x : Nat → LInV) (T : Nat) : Nat := ((lcmds x T).filter (·.start)).length

theorem lnst_succ (x : Nat → LInV) (t : Nat) :
    lnst x (t + 1) = lnst x t + (if (lxn (R x t) (x t)).start then 1 else 0) := by
  unfold lnst lcmds
  rw [acc_step]
  cases hs : (lxn (R x t) (x t)).start
  · cases hc : lIsCmd (R x t) (x t) <;> simp [hs]
  · have hc : lIsCmd (R x t) (x t) = true := by simp [lIsCmd, hs]
    simp [hc, hs]

section Seq
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit

/-- THE RUN INDEX IS THE LAYER'S START COUNT: `nrun` (the `L_S -> L_W` transitions before `T`) equals the number of
    `start` commands the layer accepted before `T`. -/
theorem nrun_lnst {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} (D : Sparkle.IP.PQC.Proof.CmdHist.SeqD)
    (E : Nat → EIn) (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, LInv2 (LR lx t)) : ∀ T, nrun W D E T = lnst lx T
  | 0 => by simp [nrun, shist, lnst, lcmds, Sparkle.IP.PQC.Proof.SpArbiter.acc]
  | T + 1 => by
    rw [nrun_succ, lnst_succ, nrun_lnst D E h hq hl T]
    congr 1
    by_cases h15 : W.st T = 15#5
    · have h0 : lr_stR (LR lx T) = 0#5 := Classical.byContradiction fun c => by
        have := (g_inv h hq hl T).2 c; rw [h15] at this; exact absurd this (by decide)
      have hi : ll_isIDLE (R lx T) = true := by simp [ll_isIDLE, h0]
      have hn : W.st (T + 1) = 16#5 := by
        rw [g_st_step h T (by rw [h15]; decide) (by rw [h15]; decide), h15]
        exact Sparkle.IP.PQC.Proof.TopSeqInv.nx15 _ _ _ _ _ _ _ _ _ _
      have hs : (lxn (R lx T) (lx T)).start = true := by simp [lxn, hi, h.lst, h15]
      rw [h15, hn, hs]; rfl
    · have hs : (lxn (R lx T) (lx T)).start = false := by simp [lxn, h.lst, h15]
      have : (W.st T == 15#5 && W.st (T + 1) == 16#5) = false := by simp [h15]
      rw [this, hs]

end Seq

/-! ## 3. The induction over the captures; `RunPair` -/

section Top
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0 seq_units)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kInAt)
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.SpArbiter (Svc)

variable {dom : DomainConfig}

/-- THE CAPTURE ALIGNMENT (the induction over the captures): for the dedicated configuration (layer `x1` on its own
    sponges, keygen `i1` on its own sponge, sequencer `W` with the sequencer / data / external wiring) and the top,
    with prefix-compatible layer commands (`LCmdPre`), external offers (`EPre`) and branch outcomes (`BPre`) up to
    `D1` / `D2`, at every pair of corresponding captures `t1 < D1` / `t2 < D2` (same rank): the two layers are
    `LRel`-related (`LSim`, equal observations — completion tags, so `lnd`, accepted idle commands —, equal capture
    count) and the two sequencers are in layer runs with the SAME INDEX (`nrun`). -/
theorem capture_align (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (D1 D2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) D1 D2) (hep : EPre W E (topW x) (topE x) D1 D2)
    (hbp : BPre W (topW x) D1 D2) :
    ∀ t1 t2, t1 < D1 → t2 < D2 → lCap (LR x1 t1) = true → lCap (lState (lI0 x) t2) = true →
      lncap x1 t1 = lncap (lInAt (lI0 x)) t2 →
      LRel x1 (lInAt (lI0 x)) t1 t2 ∧ lnd x1 t1 = lnd (lInAt (lI0 x)) t2 ∧
      nrun W D E t1 = nrun (topW x) (topD x) (topE x) t2 := by
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  have hok1 : LRunOK x1 F := fE ▸ hok
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  suffices H : ∀ k t1 t2, lncap x1 t1 = k → t1 < D1 → t2 < D2 → lCap (LR x1 t1) = true →
      lCap (lState (lI0 x) t2) = true → lncap x1 t1 = lncap (lInAt (lI0 x)) t2 →
      LRel x1 (lInAt (lI0 x)) t1 t2 ∧ lnd x1 t1 = lnd (lInAt (lI0 x)) t2 ∧
      nrun W D E t1 = nrun (topW x) (topD x) (topE x) t2 by
    intro t1 t2 h1 h2 c1 c2 hn; exact H _ t1 t2 rfl h1 h2 c1 c2 hn
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro t1 t2 hk h1 h2 c1 c2 hn
  -- `RunPair` for the captures before the pair (smaller rank)
  have hrp : RunPair x W D E x1 t1 t2 := fun s1 s2 a b d1' d2' hn' _ =>
    (ih (lncap x1 s1) (by rw [← hk]; exact lncap_lt x1 d1' a) s1 s2 rfl (by omega) (by omega) d1' d2' hn').2.2
  have ep : EPre W E (topW x) (topE x) t1 t2 := epre_mono hep (by omega) (by omega)
  have bp : BPre W (topW x) t1 t2 := bpre_mono hbp (by omega) (by omega)
  have hsp := shist_pre hW hX (top_seqOK x) (top_seqE x) ep bp
  have hsg := signpair_of_ext x busy F hS hO W D E sc i1 x1 hW hX hq1 hl1 t1 t2 hsp hrp
  have hkp := keypair_of_hist x busy F hS hO i1 S' hS' hO' hW' hF W D x1 hW hD hl1 t1 t2
    (histpre_of_ext hW hX (top_seqOK x) (top_seqE x) ep bp) hsg
  have hka := Sparkle.IP.PQC.Proof.TopSeqInv.top_lkagree x hq2 x1 t1 t2
    (Sparkle.IP.PQC.Proof.DedKeys.ded_otherkeys x busy F hS hO i1 S' hS' hO' hW' hF W x1 hW hl1 t1 t2 hkp)
  have hR := lcap_rel x1 (lInAt (lI0 x)) F hok1 hok2 D1 D2 hext t1 t2 h1 h2 c1 (lcap_top x t2 c2) hn hka
  have hcm : lcmds x1 t1 = lcmds (lInAt (lI0 x)) t2 := congrArg LObs.cm hR.obs
  have htg : ltags x1 t1 = ltags (lInAt (lI0 x)) t2 := congrArg LObs.tg hR.obs
  refine ⟨hR, by unfold lnd; rw [htg], ?_⟩
  rw [nrun_lnst D E hW hq1 hl1, nrun_lnst (topD x) (topE x) (top_seqOK x) hq2 (top_linv2 x)]
  unfold lnst; rw [hcm]

/-- `RunPair` DISCHARGED: paired captures lie in layer runs with the same index, from `LCmdPre` + `EPre` + `BPre` up
    to the bounds (with the dedicated configuration's contracts and wiring). -/
theorem runpair_ext (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (x1 : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hWl : LDedWired x1 SE SG SK SN) (fE : SE.F = F) (fG : SG.F = F) (fK : SK.F = F) (fN : SN.F = F)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) (hW : SeqOK W (kInAt i1) x1)
    (hD : SeqDOK W D (kInAt i1)) (hX : SeqE W D E sc) (D1 D2 : Nat)
    (hext : LCmdPre x1 (lInAt (lI0 x)) D1 D2) (hep : EPre W E (topW x) (topE x) D1 D2)
    (hbp : BPre W (topW x) D1 D2) :
    RunPair x W D E x1 D1 D2 := fun t1 t2 h1 h2 c1 c2 hn _ =>
  (capture_align x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
    hW hD hX D1 D2 hext hep hbp t1 t2 h1 h2 c1 c2 hn).2.2

theorem lcmdpre_mono {x1 x2 : Nat → LInV} {B1 B2 C1 C2 : Nat} (h : LCmdPre x1 x2 B1 B2) (a : C1 ≤ B1)
    (b : C2 ≤ B2) : LCmdPre x1 x2 C1 C2 := fun T1 T2 u v => h T1 T2 (by omega) (by omega)

/-! ## 4. The chain / result / outcome theorems without `RunPair` -/

open Sparkle.IP.PQC.Proof.LayerSim in
/-- THE TOP'S HT LAYER vs THE DEDICATED CONFIGURATION FROM EXTERNAL INPUTS, `RunPair` discharged:
    `top_layer_chain_ext` with only `LCmdPre`, `EPre`, `BPre` (and the contracts / wiring) left. -/
theorem top_layer_chain_ra (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) d1 d2) (hbp : BPre W (topW x) d1 d2) :
    LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 hext hd1 hd2 hn hep hbp
    (runpair_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX d1 d2 (lcmdpre_mono hext (by omega) (by omega)) hep hbp)

open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerResult in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION FROM EXTERNAL INPUTS, `RunPair` discharged (the layer's
    commands compared up to the result cycles). -/
theorem top_layer_result_ra (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) :=
  top_layer_result_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1 (lcmdpre_mono hext (by omega) (by omega)) hd1 hd2 hn hde hidle hfirst hlast hep hbp
    (runpair_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX e1 (d2 + (e1 - d1)) hext hep hbp)

open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerResult in
/-- THE STAGE OF A LAYER RUN, `RunPair` discharged (`layer_outcome_ext`): both sequencers stay in `L_W` up to the
    result cycles, the same layer `done` / `fail` there, the SAME TRANSITION out of `L_W`. -/
theorem layer_outcome_ra (x : TIn dom) (busy : Nat → Bool)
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
    (hep : EPre W E (topW x) (topE x) e1 (d2 + (e1 - d1))) (hbp : BPre W (topW x) e1 (d2 + (e1 - d1))) :
    (∀ u, d1 < u → u ≤ e1 → W.st u = 16#5) ∧ (∀ u, d2 < u → u ≤ d2 + (e1 - d1) → (topW x).st u = 16#5) ∧
    lr_doneR (R x1 e1) = lr_doneR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    lr_failR (R x1 e1) = lr_failR (lState (lI0 x) (d2 + (e1 - d1))) ∧
    W.st (e1 + 1) = (topW x).st (d2 + (e1 - d1) + 1) :=
  layer_outcome_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D
    E sc hW hD hX d1 d2 e1 (lcmdpre_mono hext (by omega) (by omega)) hd1 hd2 hn hde hidle hfirst hlast hep hbp
    (runpair_ext x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D E sc
      hW hD hX e1 (d2 + (e1 - d1)) hext hep hbp)

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.LayerSim in
/-- THE TOP'S HT LAYER vs THE CONCRETE DEDICATED MODEL ON THE LIVE SPONGE, driven by its external inputs, `RunPair`
    discharged: left the shared sponge's contracts, `LCmdPre`, the matched completions, `EPre`, `BPre`. (The model's
    layer inputs `lxD` read only `ext`; the message / settings `g` are carried for `EPre` only, see the header.) -/
theorem top_layer_chain_elive_ra (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hep : EPre (WD (liveSponge F) ext) (dE ext g) (topW x) (topE x) d1 d2)
    (hbp : BPre (WD (liveSponge F) ext) (topW x) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨⟨hK, oK⟩, ⟨hE, oE⟩, ⟨hG, oG⟩, ⟨hP, oP⟩, ⟨hN, oN⟩, fK, fE, fG, fP, fN⟩ :=
    ded_svcOK dom (liveSponge F) F (liveSponge_ok dom F) ext
  obtain ⟨hWl, hWk, hW, hD, -⟩ := ded_hyps_live dom F ext
  exact top_layer_chain_ra x busy F hS hO (lxD (liveSponge F) ext) _ _ _ _ hE hG hP hN oE oG oP oN hWl fE fG fP fN
    (kInD dom (liveSponge F) ext) _ hK oK hWk fK (WD (liveSponge F) ext) (DD (liveSponge F) ext) (dE ext g)
    (fun t => (dR (liveSponge F) ext t).sc) hW hD (ded_seqE (liveSponge F) ext g) d1 d2 hext hd1 hd2 hn hep hbp

end Top

end Sparkle.IP.PQC.Proof.RunAlign

#print axioms Sparkle.IP.PQC.Proof.RunAlign.lncap_lt
#print axioms Sparkle.IP.PQC.Proof.RunAlign.first_true
#print axioms Sparkle.IP.PQC.Proof.RunAlign.launch_nocap
#print axioms Sparkle.IP.PQC.Proof.RunAlign.lnextC
#print axioms Sparkle.IP.PQC.Proof.RunAlign.lcap_rel
#print axioms Sparkle.IP.PQC.Proof.RunAlign.lnst_succ
#print axioms Sparkle.IP.PQC.Proof.RunAlign.nrun_lnst
#print axioms Sparkle.IP.PQC.Proof.RunAlign.capture_align
#print axioms Sparkle.IP.PQC.Proof.RunAlign.runpair_ext
#print axioms Sparkle.IP.PQC.Proof.RunAlign.top_layer_chain_ra
#print axioms Sparkle.IP.PQC.Proof.RunAlign.top_layer_result_ra
#print axioms Sparkle.IP.PQC.Proof.RunAlign.layer_outcome_ra
#print axioms Sparkle.IP.PQC.Proof.RunAlign.top_layer_chain_elive_ra
