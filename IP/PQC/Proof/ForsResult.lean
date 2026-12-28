/-
  IP.PQC.Proof.ForsResult — FORS's own outputs after a request (notes/pqc/shared-sponge.md, section 15.8), the
  analogue of IP/PQC/Proof/DigestResult.lean.

  After the `n`-th `done` of the sponge port (`top_fors_chain`: `FSim`), FORS goes on without its port: every step that
  is not idle and not a hash launch reads no input (`f_det`; this includes the copy and write operations, the D / J /
  EV / EV2 / NX / TN / FE states and the launch cycles of non-hash operations) until it launches the next hash
  operation or becomes idle. `f_after`: the two runs stay `FSim` in lock step over that stretch, with the same done
  pulse; it includes the first idle cycle, where `done` (= `doneR`) is pulsed after the roots hash. `f_outs`: FORS's
  outputs `busy`, `done`, `stage`, `pkLo`, `pkMid`, `pkHi`, `rdOk` at a cycle are functions of its registers there, and
  `rdData` is `okR ? sigLatch : 0` where the sig latch is the signature memory at the external `rdAddr` of the cycle
  before (kernel `rfl`). `top_fors_result`: FORS in the top and a dedicated FORS circuit are `FSim` and show the same
  seven outputs at every cycle of that stretch (in particular `done` and the public key at the done pulse), and hold the
  same signature memory there. `top_fors_rddata`: if the stretch covers a read cycle and both sides are given the same
  `rdAddr` there, `rdData` agrees at the next cycle. `top_fors_idle` / `top_fors_idle_rddata`: from the first idle
  cycle, while neither side is given a command (`start`, `loadEn`, `loadIdxEn` low), the states stay equal up to `nrm`
  (`f_idle_run`, iterating `f_idle_hold`), so the signature memory and `okR` are held and `rdData` agrees for equal
  `rdAddr`. Left to the sequencer side (not proved here): the same `rdAddr` on both sides during the copy, and no FORS
  command between the first idle cycle and the last copy read.
  As in `top_fors_chain`, the comparison is between completions of the same rank and the command sequences need only be
  prefix-compatible.
-/
import IP.PQC.Proof.TopForsChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- After a request (no request running), the two runs stay equal up to `nrm`, with the same done pulse, while
    neither is idle nor launches a hash operation. -/
theorem f_after (x1 x2 : Nat → FInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : FRunOK x1 F) (ok2 : FRunOK x2 F) (a1 a2 : Nat) (heq : nrm (R x1 a1) = nrm (R x2 a2))
    (hd : fr_doneR (R x1 a1) = fr_doneR (R x2 a2)) (hrq : fReq (R x1 a1) = false) :
    ∀ k, (∀ j, j < k → fr_stR (R x1 (a1 + j)) ≠ 0#6 ∧ fLaunchH (R x1 (a1 + j)) = false) →
      nrm (R x1 (a1 + k)) = nrm (R x2 (a2 + k)) ∧ fr_doneR (R x1 (a1 + k)) = fr_doneR (R x2 (a2 + k)) ∧
      fReq (R x1 (a1 + k)) = false := by
  have hq1 : ∀ t, fReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  intro k
  induction k with
  | zero => intro _; exact ⟨heq, hd, hrq⟩
  | succ k ih =>
    intro h
    obtain ⟨e, -, r⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨hs, hl⟩ := h k (by omega)
    have r2 : fReq (R x2 (a2 + k)) = false := by
      have h' : fReq (R x1 (a1 + k)) = fReq (R x2 (a2 + k)) := by have := congrArg fReq e; exact this
      rw [← h']; exact r
    have hst : fr_stR (R x1 (a1 + k)) = fr_stR (R x2 (a2 + k)) := by have := congrArg fr_stR e; exact this
    have hr1 : (fr_opRunR (R x1 (a1 + k)) && fl_isHash (R x1 (a1 + k))) = false := by
      rw [← (run_invF x1 hq1 _).req]; exact r
    have hr2 : (fr_opRunR (R x2 (a2 + k)) && fl_isHash (R x2 (a2 + k))) = false := by
      rw [← (run_invF x2 hq2 _).req]; exact r2
    have s1 : R x1 (a1 + (k + 1)) = fP (R x1 (a1 + k)) (x1 (a1 + k)) := rfl
    have s2 : R x2 (a2 + (k + 1)) = fP (R x2 (a2 + k)) (x2 (a2 + k)) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [s1, s2, f_det _ _ hs hr1 (hq1 _ r),
        congr_run (run_invF x1 hq1 _) (run_lat x1 hq1 _) (run_lat x2 hq2 _) e noX,
        ← f_det _ _ (hst ▸ hs) hr2 (hq2 _ r2)]
    · rw [s1, s2, fr_doneR_fP, fr_doneR_fP]
      simp only [fn_doneR, fl_isFE, hst]
    · rw [s1, req_step]; simp only [fLaunchH] at hl; rw [hl, r]; simp

/-! ## What the relation ignores is not read (explicit statements) -/

/-- `sDataR` replaced. -/
def setSData (s : FSt) (v : BitVec 8) : FSt :=
  { s with L := (fr_stR s, fr_launchR s, fr_opRunR s, fr_freshR s, fr_kindR s, fr_segR s, fr_srcR s, fr_addrR s,
      fr_remR s, fr_curR s, fr_adrsSh s, fr_idxsR s, fr_treeR s, fr_leafR s, fr_nTR s, fr_cR s, fr_qR s, fr_jR s,
      fr_ptrR s, fr_zR s, fr_iR s, fr_lptrR s, fr_typeR s, fr_wptrR s, fr_wtgtR s, fr_skipR s, fr_sbWR s, fr_sWenR s,
      v, fr_doneR s, fr_okR s, fr_wpR s, fr_pPR s, fr_pSR s, ()) }

/-- WHILE NO secBuf WRITE IS PENDING, `sDataR` IS NOT READ: the step (registers, adapter, all four memories and their
    read latches) is the same whatever `sDataR` holds; FORS's port and result outputs do not read it either
    (`fOffer`, `f_outs`). Equality is restored before use: every step loads `sDataR` from `outByte`, and a step that
    sets `sWenR` (an output byte of a secret squeeze) loads it from that byte, which the two runs share. -/
theorem f_sdata_insens (s : FSt) (v : BitVec 8) (x : FInV) (h : fr_sWenR s = false) :
    fP (setSData s v) x = fP s x := by
  have hD : cD (setSData s v) x = cD s x := by
    have hc : fl_copyCur (setSData s v) x = fl_copyCur s x := by
      rw [← fl_copyCur_cD (setSData s v) x x, ← fl_copyCur_cD s x x]
      have : csL (setSData s v) = csL s := by simp [csL, setSData, h]
      show fl_copyCur ⟨csL (setSData s v), _, _, _, _, _, _, _, _, _⟩ x = fl_copyCur ⟨csL s, _, _, _, _, _, _, _, _, _⟩ x
      rw [this]; rfl
    simp only [cD, hc]
    have : csL (setSData s v) = csL s := by simp [csL, setSData, h]
    rw [this]; rfl
  have hL : (fP (setSData s v) x).L = (fP s x).L := by
    show fStepS (setSData s v) x = fStepS s x
    rw [fStep_cD (setSData s v) x, hD, ← fStep_cD s x]
  have hM : (fP (setSData s v) x).Msec = (fP s x).Msec := by
    simp only [fP_Msec]
    have h' : fr_sWenR (setSData s v) = false := h
    simp [h, h']
    rfl
  cases s
  simp only [fP, setSData] at hL hM ⊢
  rw [FSt.mk.injEq]
  exact ⟨hL, rfl, hM, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The read latches replaced. -/
def setLat (s : FSt) (a b c d : BitVec 8) : FSt := { s with Dsec := a, Dwk := b, Dsig := c, Dps := d }

/-- THE READ LATCHES ARE READ BY A STEP ONLY AS THE COPY'S secBuf BYTE: whatever the latches hold, the next state is the
    same up to `nrm` (whose latches are recomputed from the memories) unless the step is a copy accept (`copyCur`),
    where `Lat` gives the restored value. The offered byte (`theByte`, the port's `inByte`) reads them; when FORS offers
    a byte the latch is restored (`theByte_fresh`); `Dsig` feeds only `rdData`. -/
theorem f_latch_insens (s : FSt) (a b c d : BitVec 8) (x : FInV) (hI : InvF s) (hc : fl_copyCur s x = false) :
    nrm (fP (setLat s a b c d) x) = nrm (fP s x) := by
  apply f_congr
  · rfl
  · intro h0
    refine ⟨?_, ?_⟩
    · show fr_launchR s = false
      cases hx : fr_launchR s
      · rfl
      · have := (hI.la hx).1; unfold fIsW at this; rw [show fr_stR s = 0#6 from h0] at this
        rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
    · show fr_opRunR s = false
      cases hx : fr_opRunR s
      · rfl
      · have := (hI.op hx).1; unfold fIsW at this; rw [show fr_stR s = 0#6 from h0] at this
        rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
  · intro h; exact absurd (show fl_copyCur s x = true from h) (by rw [hc]; decide)

end Sparkle.IP.PQC.Proof.ForsSplit

namespace Sparkle.IP.PQC.Proof.ForsResult

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel Sparkle.IP.PQC.Proof.ForsSplit
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU fV fLoop fState fInAt f_run_eq f_out)
open Sparkle.IP.PQC.Proof.TopForsChain (f_R top_fors_runOK)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter
open Sparkle.IP.PQC.Proof.Stutter (run)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

variable {dom : DomainConfig}

/-- The seven register-only outputs of FORS at cycle `t`. -/
def fOuts (o : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom) (t : Nat) :=
  (o.busy.val t, o.done.val t, o.stage.val t, o.pkLo.val t, o.pkMid.val t, o.pkHi.val t, o.rdOk.val t)

/-- The same read from a state: `busy = !isIDLE`, `done = doneR`, `stage = stR`, the public key `cur` gated by `okR`,
    `rdOk = okR`. -/
def fOutsS (s : FSt) :=
  (!fl_isIDLE s, fr_doneR s, fr_stR s, (if fr_okR s then (fr_curR s).extractLsb' 0 64 else 0#64),
   (if fr_okR s then (fr_curR s).extractLsb' 64 64 else 0#64),
   (if fr_okR s then (fr_curR s).extractLsb' 128 32 else 0#32), fr_okR s)

/-- FORS's outputs at cycle `t` are read from its state (kernel `rfl`); `rdData` is the sig latch gated by `okR`. -/
theorem f_outs (i : FIn dom) (t : Nat) :
    fOuts (fU i) t = fOutsS (fState i t) ∧
    (fU i).rdData.val t = (if fr_okR (fState i t) then (fState i t).Dsig else 0#8) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl'

/-- The sig latch is the signature memory at the external `rdAddr` of the cycle before. -/
theorem f_sig_latch (x : Nat → FInV) (t : Nat) : (R x (t + 1)).Dsig = (R x t).Msig (x t).rdAddr := rfl

/-- The body of `top_fors_result` for any FORS run `i` satisfying the run contract. -/
theorem f_result_core (i : FIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : FRunOK (fInAt i) F) :
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        FSim (fState i1 (d1 + 1 + k)) (fState i (d2 + 1 + k)) ∧
        fOuts (fU i1) (d1 + 1 + k) = fOuts (fU i) (d2 + 1 + k) ∧
        (fState i1 (d1 + 1 + k)).Msig = (fState i (d2 + 1 + k)).Msig := by
  intro i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk
  have hok1 : FRunOK (fInAt i1) F := hF ▸ f_ded_runOK (fInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, fReq (R (fInAt i1) t) = false → (fInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  obtain ⟨hsim, hrq, -, -, -⟩ := f_chain (fInAt i1) (fInAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  -- the done pulse right after a port `done` is low on both sides (the state at the `done` is a W state)
  have hdn0 : ∀ (j : FIn dom) (d : Nat), FRunOK (fInAt j) F → (fInAt j d).dn = true →
      fr_doneR (R (fInAt j) (d + 1)) = false := by
    intro j d ok hd
    have hq : ∀ t, fReq (R (fInAt j) t) = false → (fInAt j t).dn = false := fun t h => (ok.quiet t h).2
    have hr : fReq (R (fInAt j) d) = true := by
      cases h : fReq (R (fInAt j) d)
      · rw [hq d h] at hd; exact absurd hd (by decide)
      · rfl
    have hop : fr_opRunR (R (fInAt j) d) = true := by
      have h1 := (run_invF _ hq d).req; rw [hr] at h1
      have h2 := h1.symm
      simp only [Bool.and_eq_true] at h2; exact h2.1
    exact (w_step _ (fInAt j d) ((run_invF _ hq d).op hop).1).2.2.1
  have hk' : ∀ j, j < k → fr_stR (R (fInAt i1) (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (R (fInAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [f_R]; exact hk j hj
  obtain ⟨e, ed, -⟩ := f_after (fInAt i1) (fInAt i) F hok1 hok2 (d1 + 1) (d2 + 1) hsim.1
    (by rw [hdn0 i1 d1 hok1 hd1, hdn0 i d2 hok2 hd2]) hrq k hk'
  rw [f_R, f_R] at e ed
  have hS1 : FSim (fState i1 (d1 + 1 + k)) (fState i (d2 + 1 + k)) := by
    rw [← f_R, ← f_R] at e ⊢
    exact fsim_of_lat e (run_invF _ hq1 _) (run_lat _ hq1 _) (run_lat _ hq2 _)
  refine ⟨hS1, ?_, ?_⟩
  · rw [(f_outs i1 _).1, (f_outs i _).1]
    have hst : fr_stR (fState i1 (d1 + 1 + k)) = fr_stR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_stR e; exact this
    have hcur : fr_curR (fState i1 (d1 + 1 + k)) = fr_curR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_curR e; exact this
    have hok : fr_okR (fState i1 (d1 + 1 + k)) = fr_okR (fState i (d2 + 1 + k)) := by
      have := congrArg fr_okR e; exact this
    simp only [fOutsS, fl_isIDLE, hst, hcur, hok, ed]
  · have := congrArg FSt.Msig e; exact this

/-- FORS'S RESULTS: FORS in the top and a dedicated FORS circuit `i1` (wired to a dedicated sponge as in
    `top_fors_chain`), after their `n`-th port `done`s, are `FSim` and show the same seven outputs (`busy`, `done`,
    `stage`, `pkLo`, `pkMid`, `pkHi`, `rdOk`) and hold the same signature memory at every cycle until either launches a
    hash operation again or becomes idle (included: the first idle cycle, which carries `done` after the roots hash). -/
theorem top_fors_result (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : FIn dom, (SpArbiterTop.tInt x).fors = fU i ∧
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        FSim (fState i1 (d1 + 1 + k)) (fState i (d2 + 1 + k)) ∧
        fOuts (fU i1) (d1 + 1 + k) = fOuts (fU i) (d2 + 1 + k) ∧
        (fState i1 (d1 + 1 + k)).Msig = (fState i (d2 + 1 + k)).Msig := by
  obtain ⟨i, hfors, hok2⟩ := top_fors_runOK x busy F hS hO
  exact ⟨i, hfors, f_result_core i F hok2⟩

/-- `rdData` AT THE CYCLE AFTER A READ: in the setting of `top_fors_result`, if the stretch covers the read cycle
    (`d1 + 1 + k` / `d2 + 1 + k`, that is the window hypothesis up to `k + 1`) and both sides are given the same
    `rdAddr` there, then `rdData` agrees at the next cycle (the sig latch is the signature memory at `rdAddr` of the
    read cycle, `f_sig_latch`; the memories agree at `k` and `okR` at `k + 1`). -/
theorem top_fors_rddata (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : FIn dom, (SpArbiterTop.tInt x).fors = fU i ∧
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k + 1 → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        (fInAt i1 (d1 + 1 + k)).rdAddr = (fInAt i (d2 + 1 + k)).rdAddr →
        (fU i1).rdData.val (d1 + 1 + k + 1) = (fU i).rdData.val (d2 + 1 + k + 1) := by
  obtain ⟨i, hfors, hok2⟩ := top_fors_runOK x busy F hS hO
  have H := f_result_core i F hok2
  refine ⟨i, hfors, fun i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk hA => ?_⟩
  have h0 := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k (fun j hj => hk j (by omega))
  have h1 := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn (k + 1) hk
  have hok : fr_okR (fState i1 (d1 + 1 + k + 1)) = fr_okR (fState i (d2 + 1 + k + 1)) := by
    have := congrArg fr_okR h1.1.1; exact this
  have hD : (fState i1 (d1 + 1 + k + 1)).Dsig = (fState i (d2 + 1 + k + 1)).Dsig := by
    rw [← f_R i1, ← f_R i, f_sig_latch, f_sig_latch, f_R, f_R, h0.2.2, hA]
  rw [(f_outs i1 _).2, (f_outs i _).2, hok, hD]

/-- No command at an input: `start`, `loadEn`, `loadIdxEn` low. -/
def fNoCmd (y : FInV) : Prop := y.start = false ∧ y.loadEn = false ∧ y.loadIdxEn = false

/-- At a reachable idle state no launch pulse, no operation and no request are pending. -/
theorem idle_ctl (s : FSt) (hI : InvF s) (h0 : fr_stR s = 0#6) :
    fr_launchR s = false ∧ fr_opRunR s = false ∧ fReq s = false := by
  have hla : fr_launchR s = false := by
    cases hx : fr_launchR s
    · rfl
    · have := (hI.la hx).1; unfold fIsW at this; rw [h0] at this
      rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
  have hop : fr_opRunR s = false := by
    cases hx : fr_opRunR s
    · rfl
    · have := (hI.op hx).1; unfold fIsW at this; rw [h0] at this
      rcases this with h|h|h|h|h|h|h|h|h <;> exact absurd h (by decide)
  exact ⟨hla, hop, by rw [hI.req, hop]; rfl⟩

/-- IDLE HOLD ON A RUN: from an idle cycle `t` of a run whose port gives no `done` outside requests, as long as no
    command is presented the state holds up to `nrm` (registers, adapter, all four memories, in particular `Msig` and
    `okR`; `f_idle_hold`). -/
theorem f_idle_run (x : Nat → FInV) (hq : ∀ t, fReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h0 : fr_stR (R x t) = 0#6) :
    ∀ m, (∀ j, j < m → fNoCmd (x (t + j))) → nrm (R x (t + m)) = nrm (R x t) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have e := ih (fun j hj => h j (by omega))
    obtain ⟨hs, hl, hli⟩ := h m (by omega)
    have hst : fr_stR (R x (t + m)) = 0#6 := by
      have := congrArg fr_stR e; rw [← h0]; exact this
    obtain ⟨hla, hop, hrq⟩ := idle_ctl _ (run_invF x hq _) hst
    have hsw := run_sw x hq _ hst
    have s1 : R x (t + (m + 1)) = fP (R x (t + m)) (x (t + m)) := rfl
    rw [s1, f_idle_hold _ _ hst hla hop hsw hrq hs hl hli (hq _ hrq), e]

/-- The body of `top_fors_idle` for any FORS run `i` satisfying the run contract. -/
theorem f_idle_core (i : FIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : FRunOK (fInAt i) F) :
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        fr_stR (fState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → fNoCmd (fInAt i1 (d1 + 1 + k + j)) ∧ fNoCmd (fInAt i (d2 + 1 + k + j))) →
        nrm (fState i1 (d1 + 1 + k + m)) = nrm (fState i (d2 + 1 + k + m)) ∧
        (fState i1 (d1 + 1 + k + m)).Msig = (fState i (d2 + 1 + k + m)).Msig ∧
        fr_okR (fState i1 (d1 + 1 + k + m)) = fr_okR (fState i (d2 + 1 + k + m)) := by
  have H := f_result_core i F hok2
  intro i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m hm
  have hok1 : FRunOK (fInAt i1) F := hF ▸ f_ded_runOK (fInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, fReq (R (fInAt i1) t) = false → (fInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, fReq (R (fInAt i) t) = false → (fInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  have e0 := (H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk).1.1
  have h0' : fr_stR (fState i (d2 + 1 + k)) = 0#6 := by
    have := congrArg fr_stR e0; rw [← h0]; exact this.symm
  have e1 := f_idle_run (fInAt i1) hq1 (d1 + 1 + k) (by rw [f_R]; exact h0) m (fun j hj => (hm j hj).1)
  have e2 := f_idle_run (fInAt i) hq2 (d2 + 1 + k) (by rw [f_R]; exact h0') m (fun j hj => (hm j hj).2)
  rw [f_R, f_R] at e1 e2
  have e : nrm (fState i1 (d1 + 1 + k + m)) = nrm (fState i (d2 + 1 + k + m)) := by rw [e1, e2, e0]
  refine ⟨e, ?_, ?_⟩
  · have := congrArg FSt.Msig e; exact this
  · have := congrArg fr_okR e; exact this

/-- FORS IDLE AFTER ITS RESULT: in the setting of `top_fors_result`, from the first idle cycle `d1 + 1 + k` /
    `d2 + 1 + k`, as long as neither side is given a command (`start`, `loadEn`, `loadIdxEn` low; the port gives no
    `done` there by the run contract), the two FORS states stay equal up to `nrm`; in particular the signature memory
    and `okR` agree. -/
theorem top_fors_idle (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : FIn dom, (SpArbiterTop.tInt x).fors = fU i ∧
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        fr_stR (fState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → fNoCmd (fInAt i1 (d1 + 1 + k + j)) ∧ fNoCmd (fInAt i (d2 + 1 + k + j))) →
        nrm (fState i1 (d1 + 1 + k + m)) = nrm (fState i (d2 + 1 + k + m)) ∧
        (fState i1 (d1 + 1 + k + m)).Msig = (fState i (d2 + 1 + k + m)).Msig ∧
        fr_okR (fState i1 (d1 + 1 + k + m)) = fr_okR (fState i (d2 + 1 + k + m)) := by
  obtain ⟨i, hfors, hok2⟩ := top_fors_runOK x busy F hS hO
  exact ⟨i, hfors, f_idle_core i F hok2⟩

/-- `rdData` WHILE FORS IS IDLE AFTER ITS RESULT: in the setting of `top_fors_idle`, a read at `d1 + 1 + k + m` /
    `d2 + 1 + k + m` (with no command on either side from the first idle cycle up to and including the read cycle)
    with the same `rdAddr` on both sides gives the same `rdData` at the next cycle. -/
theorem top_fors_idle_rddata (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : FIn dom, (SpArbiterTop.tInt x).fors = fU i ∧
    ∀ (i1 : FIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → FDedWired (fInAt i1) S' → S'.F = F →
      (∀ T1 T2, fcmds (fInAt i1) T1 <+: fcmds (fInAt i) T2 ∨ fcmds (fInAt i) T2 <+: fcmds (fInAt i1) T1) →
      ∀ d1 d2, (fInAt i1 d1).dn = true → (fInAt i d2).dn = true → fndone (fInAt i1) d1 = fndone (fInAt i) d2 →
      ∀ k, (∀ j, j < k → fr_stR (fState i1 (d1 + 1 + j)) ≠ 0#6 ∧ fLaunchH (fState i1 (d1 + 1 + j)) = false) →
        fr_stR (fState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m + 1 → fNoCmd (fInAt i1 (d1 + 1 + k + j)) ∧ fNoCmd (fInAt i (d2 + 1 + k + j))) →
        (fInAt i1 (d1 + 1 + k + m)).rdAddr = (fInAt i (d2 + 1 + k + m)).rdAddr →
        (fU i1).rdData.val (d1 + 1 + k + m + 1) = (fU i).rdData.val (d2 + 1 + k + m + 1) := by
  obtain ⟨i, hfors, hok2⟩ := top_fors_runOK x busy F hS hO
  have H := f_idle_core i F hok2
  refine ⟨i, hfors, fun i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m hm hA => ?_⟩
  have h0m := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m (fun j hj => hm j (by omega))
  have h1m := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 (m + 1) hm
  have ha : d1 + 1 + k + (m + 1) = d1 + 1 + k + m + 1 := by omega
  have hb : d2 + 1 + k + (m + 1) = d2 + 1 + k + m + 1 := by omega
  rw [ha, hb] at h1m
  have hD : (fState i1 (d1 + 1 + k + m + 1)).Dsig = (fState i (d2 + 1 + k + m + 1)).Dsig := by
    rw [← f_R i1, ← f_R i, f_sig_latch, f_sig_latch, f_R, f_R, h0m.2.1, hA]
  rw [(f_outs i1 _).2, (f_outs i _).2, h1m.2.2, hD]

end Sparkle.IP.PQC.Proof.ForsResult

#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_after
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_sdata_insens
#print axioms Sparkle.IP.PQC.Proof.ForsSplit.f_latch_insens
#print axioms Sparkle.IP.PQC.Proof.ForsResult.f_outs
#print axioms Sparkle.IP.PQC.Proof.ForsResult.top_fors_result
#print axioms Sparkle.IP.PQC.Proof.ForsResult.top_fors_rddata
#print axioms Sparkle.IP.PQC.Proof.ForsResult.f_idle_run
#print axioms Sparkle.IP.PQC.Proof.ForsResult.top_fors_idle
#print axioms Sparkle.IP.PQC.Proof.ForsResult.top_fors_idle_rddata
