/-
  IP.PQC.Proof.LayerResult — the HT layer's outputs after its last completion (notes section 15.10.2 item 4).

  After the `n`-th completion (`l_chain`) no port requests; if from there each run takes `k` steps outside `IDLE`
  without launching any port, the two runs move in LOCKSTEP (`l_lock`): they stay `LSim`-related with the same capture
  count, and after every such step their 34 registers are EQUAL (the done pulse included). THE STRETCH IS DERIVED
  (`l_result`): take `d1` = the `n`-th completion of the first run and `e1` = its RESULT CYCLE, the first cycle after
  `d1` at which the layer is `IDLE` again (`done` / `fail` visible there), with no completion in between. Then
  `d1 + 1 < e1` (a completion comes in a wait state, `done_wait`, and a wait state never steps into `IDLE`,
  `l_wait_next`), nothing is launched over `d1 + 1 .. e1 - 1` (`launch_none`: a launch keeps the layer in that port's
  wait state up to a further completion, so it could not be idle at `e1`), and those cycles are not idle (minimality
  of `e1`). So the second run reaches its own result cycle `e2 = d2 + (e1 - d1)` with the same phase structure (idle
  at `e2`, not idle and no completion before), and every output the top reads except `rdData` (`busy`, `done`, `fail`,
  `rdOk`, `stage`, `rootHi` / `rootMid` / `rootLo`, `kRdLevel` / `kRdIdx` / `kRdByte`: `lOutR`) agrees at `e1` / `e2`.
  `rdData` is `rdOk ? Dsig : 0` with `Dsig` the signature memory at the address of the previous cycle (`rdAddr` while
  idle): `l_rddata` — two idle `LSim`-related states read with the same `rdAddr` (and no command) give `LSim`-related
  states with the same `rdOk` and the same `Dsig`, hence the same `rdData`. `top_layer_result` / `l_run_rddata`: the
  same for the layer instance of the generated top against the dedicated configuration. Hypotheses beyond
  `top_layer_chain`: `e1` as above (counted on the dedicated run; no liveness: its existence is assumed, the top's
  `e2` and its phase structure are derived), `LKAgree` up to `e1` / `e2` (captures happen in the stretch: `T_RD` /
  `R_RD`), and for `rdData` the same `rdAddr` at the two read cycles with the layer idle and no command.
-/
import IP.PQC.Proof.TopLayerChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerResult

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.DigestStep (vmux)

/-- The register outputs the top reads (everything but `rdData`). -/
def lOutR (s : LSt) : Bool × Bool × Bool × Bool × BitVec 5 × BitVec 160 × BitVec 5 × BitVec 10 × BitVec 5 :=
  (!ll_isIDLE s, lr_doneR s, lr_failR s, lr_okR s, lr_stR s, vmux (lr_okR s) (lr_rootR s) 0#160, lr_kLvR s,
   lr_kIxR s, lr_kBR s)

/-- The `rdData` output. -/
def lRdData (s : LSt) : BitVec 8 := vmux (lr_okR s) s.Dsig 0#8

theorem lout_L {s s' : LSt} (h : s.L = s'.L) : lOutR s = lOutR s' := by
  simp only [lOutR, ll_isIDLE, lr_stR, lr_doneR, lr_failR, lr_okR, lr_rootR, lr_kLvR, lr_kIxR, lr_kBR, h]

/-- A lockstep step from a non-idle related pair gives equal registers. -/
theorem lstep_L (s s' : LSt) (x y : LInV) (hI : LInv s) (hI' : LInv s') (h : LSim s s') (h0 : lr_stR s ≠ 0#5)
    (hx : lxn s x = lxn s' y) : (lP s x).L = (lP s' y).L := by
  have hL := lsim_L h h0
  exact (lsimx_step s s' x y hI hI' ⟨hL, h.C, h.M, h.D, h.E, h.G, h.GD, h.K, h.KD⟩ hx).L

/-- LOCKSTEP after a related boundary: `k` launch-free non-idle steps keep `LSim` and the capture count, and after
    each the registers are equal. Captures in the stretch use `LKAgree` up to the bounds `D1` / `D2`. -/
theorem l_lock (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (D1 D2 : Nat) (hk : LKAgree x1 x2 D1 D2) (t1 t2 : Nat)
    (hR : LSim (R x1 t1) (R x2 t2)) (hn : LNoReq (R x1 t1)) (hc : lncap x1 t1 = lncap x2 t2) :
    ∀ k, t1 + k ≤ D1 → t2 + k ≤ D2 →
      (∀ j, j < k → eL (R x1 (t1 + j)) = false ∧ gL (R x1 (t1 + j)) = false ∧ kL (R x1 (t1 + j)) = false ∧
        nL (R x1 (t1 + j)) = false ∧ lr_stR (R x1 (t1 + j)) ≠ 0#5) →
      LSim (R x1 (t1 + k)) (R x2 (t2 + k)) ∧ LNoReq (R x1 (t1 + k)) ∧ lncap x1 (t1 + k) = lncap x2 (t2 + k) ∧
      (0 < k → (R x1 (t1 + k)).L = (R x2 (t2 + k)).L) := by
  intro k
  induction k with
  | zero => intro _ _ _; exact ⟨hR, hn, hc, fun h => absurd h (by decide)⟩
  | succ k ih =>
    intro b1 b2 hj
    obtain ⟨hS, hn1, hc1, -⟩ := ih (by omega) (by omega) (fun j a => hj j (by omega))
    obtain ⟨le, lg, lk, ln, h0⟩ := hj k (by omega)
    have hI1 := (run_inv x1 F ok1 (t1 + k)).1
    have hI2 := (run_inv x2 F ok2 (t2 + k)).1
    have hn2 := lsim_noreq hS hn1
    have hx := lxn_nidle x1 x2 D1 D2 hk (t1 + k) (t2 + k) (by omega) (by omega) hc1 hI1 hI2 hS hn1 hn2
      (ok1.quiet _) (ok2.quiet _) h0
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · exact lsim_step _ _ _ _ hI1 hI2 hS hx
    · exact noreq_step _ _ hn1 (ok1.quiet _) le lg lk ln
    · show lncap x1 (t1 + k + 1) = lncap x2 (t2 + k + 1)
      rw [lncap_succ, lncap_succ, hc1, lcap_sim hS]
    · exact lstep_L _ _ _ _ hI1 hI2 hS h0 hx

/-- A launch on any port at `u` keeps the layer in that port's wait state until the port's `done`: so if no
    completion comes over `u .. e - 1`, the layer is not idle at `e`. Contrapositive used here: before an idle cycle
    `e` with no completion since `u`, nothing is launched at `u`. -/
theorem launch_none (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (u e : Nat) (hue : u < e) (hnd : ∀ v, u ≤ v → v < e → lDn (x v) = false)
    (he : lr_stR (R x e) = 0#5) :
    eL (R x u) = false ∧ gL (R x u) = false ∧ kL (R x u) = false ∧ nL (R x u) = false := by
  have dn : ∀ v, u ≤ v → v < e → (x v).eDone = false ∧ (x v).sDone = false ∧ (x v).pDone = false ∧
      (x v).lDone = false := fun v a b => by
    have := hnd v a b; simp only [lDn, Bool.or_eq_false_iff] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hI := (run_inv x F ok u).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hl : eL (R x u)
    · rfl
    · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WencWin.eWait (R x v).E) (u + 1) e
        (we_launch _ (lEncU (R x u) (x u)) hI.E hl (dn u (Nat.le_refl _) hue).1)
        (fun v a b hw => Sparkle.IP.PQC.Proof.WencWin.we_wait_step _ _ hw (dn v (by omega) b).1)
      have := (run_inv x F ok e).1.eB (by rw [(W e (by omega) (Nat.le_refl _)).1]; decide)
      rw [he] at this; exact absurd this (by decide)
  · cases hl : gL (R x u)
    · rfl
    · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WsgnWin.gWait (R x v).G) (u + 1) e
        (ws_launch _ (lSgnU (R x u) (x u)) hI.G (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2
          (dn u (Nat.le_refl _) hue).2.1).1
        (fun v a b hw => Sparkle.IP.PQC.Proof.WsgnWin.g_wait_step _ _ hw (dn v (by omega) b).2.1)
      have := (run_inv x F ok e).1.gB (g_w_noidle (W e (by omega) (Nat.le_refl _)).1)
      rw [he] at this; exact absurd this (by decide)
  · cases hl : kL (R x u)
    · rfl
    · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.WpkWin.pWait (R x v).K) (u + 1) e
        (wp_launch _ (lPkU (R x u) (x u)) hI.K (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2
          (dn u (Nat.le_refl _) hue).2.2.1).1
        (fun v a b hw => Sparkle.IP.PQC.Proof.WpkWin.p_wait_step _ _ hw (dn v (by omega) b).2.2.1)
      have := (run_inv x F ok e).1.kB (k_w_noidle (W e (by omega) (Nat.le_refl _)).1)
      rw [he] at this; exact absurd this (by decide)
  · cases hl : nL (R x u)
    · rfl
    · have W := keep (P := fun v => Sparkle.IP.PQC.Proof.LayerNodeWin.ndWait (R x v)) (u + 1) e
        (nd_launch _ (x u) hI hl (dn u (Nat.le_refl _) hue).2.2.2)
        (fun v a b hw => Sparkle.IP.PQC.Proof.LayerNodeWin.nd_wait_step _ _ hw (dn v (by omega) b).2.2.2)
      have := (W e (by omega) (Nat.le_refl _)).1
      rw [he] at this; exact absurd this (by decide)

/-- THE LAYER'S RESULT at its result cycle (see the header). With the hypotheses of `l_chain`: let `d1` be the
    `n`-th completion of the first run and `e1` its RESULT CYCLE: the first cycle after `d1` at which the layer is
    `IDLE` again (where `done` / `fail` are visible), with no completion in between (`d1` is the last completion of
    this layer run). Then the stretch `d1 + 1 .. e1 - 1` is DERIVED: it is not empty (`d1 + 1 < e1`: a completion
    comes in a wait state and a wait state never steps into `IDLE`), nothing is launched in it (a launch would keep
    the layer in that port's wait state up to a further completion) and it is not idle (`e1` is the first idle cycle).
    So the second run, from its `n`-th completion `d2`, reaches its result cycle `e2 = d2 + (e1 - d1)` with the same
    phase structure (idle at `e2`, not idle and no completion over `d2 + 1 .. e2 - 1`), and at `e1` / `e2` the states
    are `LSim` and the register outputs the top reads are EQUAL (`done`, `fail`, `rdOk`, root, ...). The keygen
    captures in the stretch are covered by `LKAgree` up to `e1` / `e2`. -/
theorem l_result_loc (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (d1 d2 e1 : Nat) (hext : LCmdPre x1 x2 (d1 + 1) (d2 + 1)) (hd1 : lDn (x1 d1) = true) (hd2 : lDn (x2 d2) = true)
    (hn : lnd x1 d1 = lnd x2 d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false) (hk : LKAgree x1 x2 e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (R x2 (d2 + (e1 - d1))) ∧ lOutR (R x1 e1) = lOutR (R x2 (d2 + (e1 - d1))) ∧
    lr_stR (R x2 (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (R x2 u) ≠ 0#5 ∧ lDn (x2 u) = false) := by
  obtain ⟨hS, hn1, -, -, hc⟩ := l_chain_loc x1 x2 F ok1 ok2 (d1 + 1) (d2 + 1) hext d1 d2 (by omega) (by omega) hd1 hd2 hn
    (lkagree_mono hk (by omega) (by omega))
  have hW : lWait (R x1 d1) := done_wait _ _ (run_inv x1 F ok1 d1).1 (ok1.quiet d1) hd1
  have hne : lr_stR (R x1 (d1 + 1)) ≠ 0#5 := l_wait_next (R x1 d1) (x1 d1) hW
  have hlt : d1 + 1 < e1 := by
    rcases Nat.lt_or_ge (d1 + 1) e1 with h | h
    · exact h
    · have : e1 = d1 + 1 := by omega
      subst this; exact absurd hidle hne
  have hj : ∀ k, k ≤ e1 - (d1 + 1) → ∀ j, j < k → eL (R x1 (d1 + 1 + j)) = false ∧ gL (R x1 (d1 + 1 + j)) = false ∧
      kL (R x1 (d1 + 1 + j)) = false ∧ nL (R x1 (d1 + 1 + j)) = false ∧ lr_stR (R x1 (d1 + 1 + j)) ≠ 0#5 :=
    fun k hk' j hjk => by
      obtain ⟨a, b, c, d⟩ := launch_none x1 F ok1 (d1 + 1 + j) e1 (by omega) (fun v a b => hlast v (by omega) b) hidle
      exact ⟨a, b, c, d, hfirst _ (by omega) (by omega)⟩
  have L := fun k (hk' : k ≤ e1 - (d1 + 1)) =>
    l_lock x1 x2 F ok1 ok2 e1 (d2 + (e1 - d1)) hk (d1 + 1) (d2 + 1) hS hn1 hc k (by omega) (by omega) (hj k hk')
  obtain ⟨h1, -, -, h3⟩ := L (e1 - (d1 + 1)) (Nat.le_refl _)
  have q1 : d1 + 1 + (e1 - (d1 + 1)) = e1 := by omega
  have q2 : d2 + 1 + (e1 - (d1 + 1)) = d2 + (e1 - d1) := by omega
  rw [q1, q2] at h1 h3
  have hL := h3 (by omega)
  refine ⟨hlt, h1, lout_L hL, ?_, fun u a b => ?_⟩
  · show (R x2 (d2 + (e1 - d1))).L.1 = 0#5
    rw [← hL]; exact hidle
  · obtain ⟨j, rfl⟩ : ∃ j, u = d2 + 1 + j := ⟨u - (d2 + 1), by omega⟩
    obtain ⟨g1, g2, -, -⟩ := L j (by omega)
    refine ⟨?_, ldn_q _ _ (lsim_noreq g1 g2) (ok2.quiet _)⟩
    rw [← lsim_st g1]; exact hfirst _ (by omega) (by omega)

theorem lz_okR (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_okR (lZ L) = lg_okR L := by
  by_cases h : lg_stR L = 0#5 <;> simp only [lZ, h, ↓reduceIte] <;> rfl

/-- `l_result_loc` with the command sequences compared at every length. -/
theorem l_result (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (hext : ∀ T1 T2, lcmds x1 T1 <+: lcmds x2 T2 ∨ lcmds x2 T2 <+: lcmds x1 T1)
    (d1 d2 e1 : Nat) (hd1 : lDn (x1 d1) = true) (hd2 : lDn (x2 d2) = true) (hn : lnd x1 d1 = lnd x2 d2)
    (hde : d1 < e1) (hidle : lr_stR (R x1 e1) = 0#5) (hfirst : ∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5)
    (hlast : ∀ u, d1 < u → u < e1 → lDn (x1 u) = false) (hk : LKAgree x1 x2 e1 (d2 + (e1 - d1))) :
    d1 + 1 < e1 ∧ LSim (R x1 e1) (R x2 (d2 + (e1 - d1))) ∧ lOutR (R x1 e1) = lOutR (R x2 (d2 + (e1 - d1))) ∧
    lr_stR (R x2 (d2 + (e1 - d1))) = 0#5 ∧
    (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (R x2 u) ≠ 0#5 ∧ lDn (x2 u) = false) :=
  l_result_loc x1 x2 F ok1 ok2 d1 d2 e1 (fun T1 T2 _ _ => hext T1 T2) hd1 hd2 hn hde hidle hfirst hlast hk

/-- THE `rdData` READ: two idle related states read with the same address and no command step to related states with
    the same `rdData`. -/
theorem l_rddata (s1 s2 : LSt) (y1 y2 : LInV) (hI1 : LInv s1) (hI2 : LInv s2) (h21 : LInv2 s1) (h22 : LInv2 s2)
    (h : LSim s1 s2) (h0 : lr_stR s1 = 0#5) (ha : y1.rdAddr = y2.rdAddr)
    (c1 : y1.start = false ∧ y1.loadEn = false ∧ y1.mLoadEn = false)
    (c2 : y2.start = false ∧ y2.loadEn = false ∧ y2.mLoadEn = false)
    (q1 : LQuiet s1 y1) (q2 : LQuiet s2 y2) :
    LSim (lP s1 y1) (lP s2 y2) ∧ lRdData (lP s1 y1) = lRdData (lP s2 y2) := by
  have h0' : lr_stR s2 = 0#5 := by rw [← lsim_st h]; exact h0
  have e1 := l_idle_hold s1 y1 hI1 h21 h0 c1.1 c1.2.1 c1.2.2 q1
  have e2 := l_idle_hold s2 y2 hI2 h22 h0' c2.1 c2.2.1 c2.2.2 q2
  have hS : LSim (lP s1 y1) (lP s2 y2) := lsim_trans e1 (lsim_trans h (lsim_symm e2))
  refine ⟨hS, ?_⟩
  have hok : lr_okR (lP s1 y1) = lr_okR (lP s2 y2) := by
    have this : lg_okR (lZ (lP s1 y1).L) = lg_okR (lZ (lP s2 y2).L) := by rw [hS.L]
    exact (lz_okR (lP s1 y1).L).symm.trans (this.trans (lz_okR (lP s2 y2).L))
  have hD : (lP s1 y1).Dsig = (lP s2 y2).Dsig := by
    show s1.Msig (lp_sigByte_ra s1 y1) = s2.Msig (lp_sigByte_ra s2 y2)
    have hi1 : ll_isIDLE s1 = true := by simp [ll_isIDLE, h0]
    have hi2 : ll_isIDLE s2 = true := by simp [ll_isIDLE, h0']
    simp only [lp_sigByte_ra, hi1, hi2, vmux, ite_true, ha, h.M]
  simp only [lRdData, hok, hD]


open Sparkle.IP.PQC.Proof.SpArbiter (Svc)
open Sparkle.IP.PQC.Proof.TopLayerInv (l_R)

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- THE HT LAYER'S RESULT IN THE TOP vs THE DEDICATED CONFIGURATION (see the header): with the hypotheses of
    `top_layer_chain`, if `d1` is the dedicated run's `n`-th completion and `e1` its result cycle (first `IDLE` cycle
    after `d1`, no completion in between), then the top's layer, from its own `n`-th completion `d2`, reaches its result
    cycle `e2 = d2 + (e1 - d1)` with the same phase structure (DERIVED), the states at `e1` / `e2` are `LSim` and the
    register outputs the top reads (`busy`, `done`, `fail`, `rdOk`, `stage`, the root, the keygen read address) agree.
    The keygen captures up to the result cycles are covered by the per-capture obligation `LKAgree`. -/
theorem top_layer_result {dom : DomainConfig} (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧ LRunOK (lInAt i) F ∧
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      (∀ T1 T2, lcmds x1 T1 <+: lcmds (lInAt i) T2 ∨ lcmds (lInAt i) T2 <+: lcmds x1 T1) →
      ∀ d1 d2 e1, lDn (x1 d1) = true → lDn (lInAt i d2) = true → lnd x1 d1 = lnd (lInAt i) d2 →
      d1 < e1 → lr_stR (R x1 e1) = 0#5 → (∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5) →
      (∀ u, d1 < u → u < e1 → lDn (x1 u) = false) → LKAgree x1 (lInAt i) e1 (d2 + (e1 - d1)) →
        d1 + 1 < e1 ∧ LSim (R x1 e1) (lState i (d2 + (e1 - d1))) ∧
        lOutR (R x1 e1) = lOutR (lState i (d2 + (e1 - d1))) ∧ lr_stR (lState i (d2 + (e1 - d1))) = 0#5 ∧
        (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState i u) ≠ 0#5 ∧ lDn (lInAt i u) = false) := by
  obtain ⟨i, hlay, hok2⟩ := top_layer_runOK x busy F hS hO
  refine ⟨i, hlay, hok2, fun x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN hext d1 d2 e1 hd1 hd2 hn hde
    hidle hfirst hlast hka => ?_⟩
  have hok1 : LRunOK x1 F := fE ▸ l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hW (fG.trans fE.symm)
    (fK.trans fE.symm) (fN.trans fE.symm)
  obtain ⟨h0, h1, h2, h3, h4⟩ := l_result x1 (lInAt i) F hok1 hok2 hext d1 d2 e1 hd1 hd2 hn hde hidle hfirst hlast hka
  have hRl : R (lInAt i) (d2 + (e1 - d1)) = lState i (d2 + (e1 - d1)) := l_R i _
  rw [hRl] at h1 h2 h3
  exact ⟨h0, h1, h2, h3, fun u a b => by rw [← l_R i u]; exact h4 u a b⟩

/-- THE RESULT FOR ANY LAYER RUN WITH THE RUN CONTRACT (in the top: `lInAt i` for an input record `i` of the layer
    instance with `top_layer_runOK_of`), with the idle command sequences compared only up to the completions
    (`LCmdPre x1 (lInAt i) (d1 + 1) (d2 + 1)`). -/
theorem top_layer_result_of {dom : DomainConfig} (i : LIn dom)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (hok2 : LRunOK (lInAt i) F) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ d1 d2 e1, LCmdPre x1 (lInAt i) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt i d2) = true → lnd x1 d1 = lnd (lInAt i) d2 →
      d1 < e1 → lr_stR (R x1 e1) = 0#5 → (∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5) →
      (∀ u, d1 < u → u < e1 → lDn (x1 u) = false) → LKAgree x1 (lInAt i) e1 (d2 + (e1 - d1)) →
        d1 + 1 < e1 ∧ LSim (R x1 e1) (lState i (d2 + (e1 - d1))) ∧
        lOutR (R x1 e1) = lOutR (lState i (d2 + (e1 - d1))) ∧ lr_stR (lState i (d2 + (e1 - d1))) = 0#5 ∧
        (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState i u) ≠ 0#5 ∧ lDn (lInAt i u) = false) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hka
  have hok1 : LRunOK x1 F := fE ▸ l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hW (fG.trans fE.symm)
    (fK.trans fE.symm) (fN.trans fE.symm)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    l_result_loc x1 (lInAt i) F hok1 hok2 d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hka
  have hRl : R (lInAt i) (d2 + (e1 - d1)) = lState i (d2 + (e1 - d1)) := l_R i _
  rw [hRl] at h1 h2 h3
  exact ⟨h0, h1, h2, h3, fun u a b => by rw [← l_R i u]; exact h4 u a b⟩

/-- THE `rdData` COROLLARY for two layer runs with the run contract (in the top: `lInAt i` of `top_layer_result`):
    at two `LSim`-related idle cycles with the same `rdAddr` and no command, the next cycles are related and give the
    same `rdData`. -/
theorem l_run_rddata (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (c1 c2 : Nat) (h : LSim (R x1 c1) (R x2 c2))
    (h0 : lr_stR (R x1 c1) = 0#5) (ha : (x1 c1).rdAddr = (x2 c2).rdAddr)
    (n1 : (x1 c1).start = false ∧ (x1 c1).loadEn = false ∧ (x1 c1).mLoadEn = false)
    (n2 : (x2 c2).start = false ∧ (x2 c2).loadEn = false ∧ (x2 c2).mLoadEn = false) :
    LSim (R x1 (c1 + 1)) (R x2 (c2 + 1)) ∧ lRdData (R x1 (c1 + 1)) = lRdData (R x2 (c2 + 1)) :=
  l_rddata _ _ _ _ (run_inv x1 F ok1 c1).1 (run_inv x2 F ok2 c2).1 (run_inv x1 F ok1 c1).2
    (run_inv x2 F ok2 c2).2 h h0 ha n1 n2 (quiet_of _ _ (ok1.quiet c1)) (quiet_of _ _ (ok2.quiet c2))

end Sparkle.IP.PQC.Proof.LayerResult

#print axioms Sparkle.IP.PQC.Proof.LayerResult.lstep_L
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_lock
#print axioms Sparkle.IP.PQC.Proof.LayerResult.launch_none
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_result_loc
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_result
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_rddata
#print axioms Sparkle.IP.PQC.Proof.LayerResult.top_layer_result
#print axioms Sparkle.IP.PQC.Proof.LayerResult.top_layer_result_of
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_run_rddata
