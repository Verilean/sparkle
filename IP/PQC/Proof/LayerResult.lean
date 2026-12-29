/-
  IP.PQC.Proof.LayerResult — the HT layer's outputs after its last completion (notes section 15.10.2 item 4).

  After the `n`-th completion (`l_chain`) no port requests; if from there each run takes `k` steps outside `IDLE`
  without launching any port (the post-processing up to `FE` and the step into `IDLE` that raises `done`), the two runs
  move in LOCKSTEP (`l_lock`): they stay `LSim`-related, and after every such step their 34 registers are EQUAL (the
  done pulse included). Every output the top reads except `rdData` is a function of the registers (`busy`, `done`,
  `fail`, `rdOk`, `stage`, `rootHi` / `rootMid` / `rootLo`, `kRdLevel` / `kRdIdx` / `kRdByte`: `lOutR`), so these agree
  (`l_result`). `rdData` is `rdOk ? Dsig : 0` with `Dsig` the signature memory at the address of the previous cycle
  (`rdAddr` while idle): `l_rddata` — two idle `LSim`-related states read with the same `rdAddr` (and no command) give
  `LSim`-related states with the same `rdOk` and the same `Dsig`, hence the same `rdData`. `top_layer_result` /
  `top_layer_rddata`: the same for the layer instance of the generated top against the dedicated configuration.
  Hypotheses beyond `top_layer_chain`: the stretch `k` (no launch, not idle, counted on the dedicated run; the top's
  run follows by `LSim`), and for `rdData` the same `rdAddr` at the two read cycles with the layer idle and no command.
-/
import IP.PQC.Proof.TopLayerChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerResult

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim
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

/-- LOCKSTEP after a related boundary: `k` launch-free non-idle steps keep `LSim`, and after each the registers are
    equal. -/
theorem l_lock (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (kw : BitVec 5 → BitVec 10 → BitVec 5 → BitVec 8) (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (hk1 : LKRd x1 kw) (hk2 : LKRd x2 kw) (t1 t2 : Nat) (hR : LSim (R x1 t1) (R x2 t2)) (hn : LNoReq (R x1 t1)) :
    ∀ k, (∀ j, j < k → eL (R x1 (t1 + j)) = false ∧ gL (R x1 (t1 + j)) = false ∧ kL (R x1 (t1 + j)) = false ∧
        nL (R x1 (t1 + j)) = false ∧ lr_stR (R x1 (t1 + j)) ≠ 0#5) →
      LSim (R x1 (t1 + k)) (R x2 (t2 + k)) ∧ LNoReq (R x1 (t1 + k)) ∧
      (0 < k → (R x1 (t1 + k)).L = (R x2 (t2 + k)).L) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hR, hn, fun h => absurd h (by decide)⟩
  | succ k ih =>
    intro hj
    obtain ⟨hS, hn1, -⟩ := ih (fun j a => hj j (by omega))
    obtain ⟨le, lg, lk, ln, h0⟩ := hj k (by omega)
    have hI1 := (run_inv x1 F ok1 (t1 + k)).1
    have hI2 := (run_inv x2 F ok2 (t2 + k)).1
    have hn2 := lsim_noreq hS hn1
    have hx := lxn_nidle x1 x2 kw hk1 hk2 (t1 + k) (t2 + k) hI1 hI2 hS hn1 hn2 (ok1.quiet _) (ok2.quiet _) h0
    refine ⟨?_, ?_, fun _ => ?_⟩
    · exact lsim_step _ _ _ _ hI1 hI2 hS hx
    · exact noreq_step _ _ hn1 (ok1.quiet _) le lg lk ln
    · exact lstep_L _ _ _ _ hI1 hI2 hS h0 hx

/-- THE LAYER'S RESULT after its last completion (see the header): with the hypotheses of `l_chain`, after the
    `n`-th completion of each run and `k ≥ 1` launch-free non-idle steps, the register outputs the top reads agree. -/
theorem l_result (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (kw : BitVec 5 → BitVec 10 → BitVec 5 → BitVec 8) (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (hk1 : LKRd x1 kw) (hk2 : LKRd x2 kw)
    (hext : ∀ T1 T2, lcmds x1 T1 <+: lcmds x2 T2 ∨ lcmds x2 T2 <+: lcmds x1 T1)
    (d1 d2 : Nat) (hd1 : lDn (x1 d1) = true) (hd2 : lDn (x2 d2) = true) (hn : lnd x1 d1 = lnd x2 d2) (k : Nat)
    (hk : 0 < k)
    (hj : ∀ j, j < k → eL (R x1 (d1 + 1 + j)) = false ∧ gL (R x1 (d1 + 1 + j)) = false ∧
      kL (R x1 (d1 + 1 + j)) = false ∧ nL (R x1 (d1 + 1 + j)) = false ∧ lr_stR (R x1 (d1 + 1 + j)) ≠ 0#5) :
    LSim (R x1 (d1 + 1 + k)) (R x2 (d2 + 1 + k)) ∧ lOutR (R x1 (d1 + 1 + k)) = lOutR (R x2 (d2 + 1 + k)) := by
  obtain ⟨hS, hn1, -, -⟩ := l_chain x1 x2 F kw ok1 ok2 hk1 hk2 hext d1 d2 hd1 hd2 hn
  obtain ⟨h1, -, h3⟩ := l_lock x1 x2 F kw ok1 ok2 hk1 hk2 (d1 + 1) (d2 + 1) hS hn1 k hj
  exact ⟨h1, lout_L (h3 hk)⟩

theorem lz_okR (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_okR (lZ L) = lg_okR L := by
  by_cases h : lg_stR L = 0#5 <;> simp only [lZ, h, ↓reduceIte] <;> rfl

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
    `top_layer_chain`, after the `n`-th completion of each and `k ≥ 1` launch-free non-idle steps (counted on the
    dedicated run), the states are `LSim` and the register outputs the top reads (`busy`, `done`, `fail`, `rdOk`,
    `stage`, the root, the keygen read address) agree. -/
theorem top_layer_result {dom : DomainConfig} (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧ LRunOK (lInAt i) F ∧
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ kw : BitVec 5 → BitVec 10 → BitVec 5 → BitVec 8, LKRd x1 kw → LKRd (lInAt i) kw →
      (∀ T1 T2, lcmds x1 T1 <+: lcmds (lInAt i) T2 ∨ lcmds (lInAt i) T2 <+: lcmds x1 T1) →
      ∀ d1 d2, lDn (x1 d1) = true → lDn (lInAt i d2) = true → lnd x1 d1 = lnd (lInAt i) d2 →
      ∀ k, 0 < k → (∀ j, j < k → eL (R x1 (d1 + 1 + j)) = false ∧ gL (R x1 (d1 + 1 + j)) = false ∧
        kL (R x1 (d1 + 1 + j)) = false ∧ nL (R x1 (d1 + 1 + j)) = false ∧ lr_stR (R x1 (d1 + 1 + j)) ≠ 0#5) →
        LSim (R x1 (d1 + 1 + k)) (lState i (d2 + 1 + k)) ∧
        lOutR (R x1 (d1 + 1 + k)) = lOutR (lState i (d2 + 1 + k)) := by
  obtain ⟨i, hlay, hok2⟩ := top_layer_runOK x busy F hS hO
  refine ⟨i, hlay, hok2, fun x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN kw hk1 hk2 hext d1 d2 hd1 hd2 hn k
    hk hj => ?_⟩
  have hok1 : LRunOK x1 F := fE ▸ l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hW (fG.trans fE.symm)
    (fK.trans fE.symm) (fN.trans fE.symm)
  have h := l_result x1 (lInAt i) F kw hok1 hok2 hk1 hk2 hext d1 d2 hd1 hd2 hn k hk hj
  have hRl : R (lInAt i) (d2 + 1 + k) = lState i (d2 + 1 + k) := l_R i _
  rw [hRl] at h
  exact h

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
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_result
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_rddata
#print axioms Sparkle.IP.PQC.Proof.LayerResult.top_layer_result
#print axioms Sparkle.IP.PQC.Proof.LayerResult.l_run_rddata
