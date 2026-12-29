/-
  IP.PQC.Proof.ForsExit — FORS's RESULT AT THE SEQUENCER'S `F_W` EXITS, in order, for any sequencer that reads FORS
  (`FOK`), and for the top vs the closed model with its own FORS from the external offers before each exit
  (notes/pqc/shared-sponge.md, section 15.27, item 1).

  * `exit_iff`: an `F_W` exit at `t + 1` (`st = 11` with `fd`) is exactly a FORS `FE` cycle at `t` (`fd` is FORS's
    `doneR`, which is the `FE` flag of the cycle before; FORS is busy only in `F_W`, `fors_inv`); no exit at 0. So
    `nexit_succ`: the exits up to and including `t` are the completions (`FE` cycles) before `t` (`ForsFin.nfe`).
  * `nT_fw`: in `F_W` the sequencer's latched tree count `nT` is FORS's latched `nTR` (FORS latches `nTIn = nT` at its
    start in `F_S`; neither changes until the exit: `nT` changes only at an accepted sign command, in `IDLE`).
  * `f_exit_res`: two sequencers reading two FORS runs (run contract, idle commands prefix-compatible up to the exit
    cycles `t1` / `t2`, i.e. only the history BEFORE the exits): at their `k`-th exits FORS's states are `FSim`, both
    show `doneR`, the same register outputs (public key, `rdOk`), signature memory, `okR`, `nTR`, number of port
    `done`s, requests, accepted pairs, received bytes, and the sequencers' `nT` agree.
  * `top_fors_exit_cgx`: the top vs the closed model `cgR (liveSponge F) ext g` from `EPre` up to the exits alone
    (`fcmdpre_cgx` with the bounds at the exits), stated with the top's FORS outputs (`fOuts (fU (fI0 x))`) and the
    closed model's FORS state.
-/
import IP.PQC.Proof.ForsFin
import IP.PQC.Proof.SeedLive

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsExit

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.ForsSplit (fP R fr_stR fn_stR fr_doneR fn_doneR fl_isFE fl_isIDLE fr_nTR fn_nTR fr_okR
  fr_curR fcmds FRunOK fReq FSim fndone freqs fPort run_invF InvF)
open Sparkle.IP.PQC.Proof.ForsLoc (FCmdPre)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsFin
open Sparkle.IP.PQC.Proof.ForsResult (fOutsS fOuts f_outs)
open Sparkle.IP.PQC.Proof.DigestStep (vmux)

/-! ## 1. Exits of `F_W` are FORS's completions -/

/-- An exit of `F_W` at `t`: the sequencer is in `F_W` and sees FORS's `done`. -/
def isExit (W : SeqW) (t : Nat) : Bool := W.st t == 11#5 && W.fd t

/-- The `F_W` exits before `T`. -/
def nexit (W : SeqW) (T : Nat) : Nat := cnt (isExit W) T

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {xf : Nat → FInV}

theorem exit_zero (hW : SeqOK W kx lx) : isExit W 0 = false := by
  simp [isExit, hW.st0]

/-- AN `F_W` EXIT AT `t + 1` IS A FORS `FE` CYCLE AT `t`. -/
theorem exit_iff (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (t : Nat) : isExit W (t + 1) = fFE (R xf t) := by
  have hfd : W.fd (t + 1) = fFE (R xf t) := by rw [hf.fd, doneR_succ]
  unfold isExit
  rw [hfd]
  cases hF : fFE (R xf t)
  · simp
  · have hb := fe_ne0 _ hF
    have h11 : W.st t = 11#5 := by
      apply Classical.byContradiction; intro c
      exact hb ((fors_inv hW hf hq t).1 c)
    have hd : W.fd t = false := by
      cases c : W.fd t
      · rfl
      · rw [hf.fd] at c; exact absurd ((run_invF xf hq t).dn c) hb
    rw [w_st11 hW t h11, hd]; rfl

/-- The exits up to and including `T` are FORS's completions before `T`. -/
theorem nexit_succ (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false) :
    ∀ T, nexit W (T + 1) = nfe xf T
  | 0 => by unfold nexit nfe; rw [cnt_succ, exit_zero hW]; rfl
  | T + 1 => by
    have ih := nexit_succ hW hf hq T
    unfold nexit nfe at ih ⊢
    rw [cnt_succ (isExit W) (T + 1), ih, cnt_succ (fun t => fFE (R xf t)) T, exit_iff hW hf hq T]

/-- An exit is at a positive cycle `f + 1` with FORS in `FE` at `f`. -/
theorem exit_fe (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (t : Nat) (h : isExit W t = true) : ∃ f, t = f + 1 ∧ fFE (R xf f) = true := by
  match t, h with
  | 0, h => rw [exit_zero hW] at h; exact absurd h (by decide)
  | f + 1, h => exact ⟨f, rfl, by rw [← exit_iff hW hf hq f]; exact h⟩

/-- FORS's tree-count register: held while busy, loaded from `nTIn` at an idle start. -/
theorem nTR_busy (s : FSt) (x : FInV) (h : fr_stR s ≠ 0#6) : fn_nTR s x = fr_nTR s := by
  have h' : fl_isIDLE s = false := by simp [fl_isIDLE, h]
  simp [fn_nTR, h']

theorem nTR_start (s : FSt) (x : FInV) (h : fr_stR s = 0#6) (hs : x.start = true) : fn_nTR s x = x.nTIn := by
  have h' : fl_isIDLE s = true := by simp [fl_isIDLE, h]
  simp [fn_nTR, h', hs]

variable {E : Nat → EIn} {F : Sparkle.IP.PQC.Proof.DigFeed.FdS} {G : GS}
  {xD : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV}

/-- IN `F_W` THE SEQUENCER'S TREE COUNT IS FORS'S LATCHED `nTR`. -/
theorem nT_fw (hW : SeqOK W kx lx) (hf : FOK W xf) (hq : ∀ t, fReq (R xf t) = false → (xf t).dn = false)
    (hg : FFeed W E xf F G xD) : ∀ t, W.st t = 11#5 → G.nT t = fr_nTR (R xf t)
  | 0 => fun h => by rw [hW.st0] at h; exact absurd h (by decide)
  | t + 1 => fun h => by
    have hstep : R xf (t + 1) = fP (R xf t) (xf t) := rfl
    by_cases ht : W.st t = 11#5
    · have hfd : W.fd t = false := by
        cases c : W.fd t
        · rfl
        · rw [w_st11 hW t ht, c] at h; exact absurd h (by decide)
      have hb : fr_stR (R xf t) ≠ 0#6 := by
        rcases (fors_inv hW hf hq t).2 ht with q | q
        · exact q
        · rw [hfd] at q; exact absurd q (by decide)
      obtain ⟨-, -, a3, a4, -⟩ := hW.off t (by rw [ht]; decide)
      rw [hg.nts, a3, a4, hstep, Sparkle.IP.PQC.Proof.ForsSplit.fr_nTR_fP, nTR_busy _ _ hb,
        nT_fw hW hf hq hg t ht]
      simp
    · have h10 := w_into11 hW t ht h
      have h0 := (fors_inv hW hf hq t).1 ht
      obtain ⟨-, -, a3, a4, -⟩ := hW.off t (by rw [h10]; decide)
      rw [hg.nts, a3, a4, hstep, Sparkle.IP.PQC.Proof.ForsSplit.fr_nTR_fP,
        nTR_start _ _ h0 (by rw [hf.start t, h10]; rfl), hg.nt]
      simp

end G

/-! ## 2. Two configurations at their `k`-th exits -/

/-- FORS'S RESULT AT THE `k`-TH `F_W` EXITS OF TWO SEQUENCERS (idle commands compared only before the exits). -/
theorem f_exit_res {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {xf1 xf2 : Nat → FInV}
    {F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}
    (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hf1 : FOK W1 xf1) (hf2 : FOK W2 xf2)
    (ok1 : FRunOK xf1 F') (ok2 : FRunOK xf2 F') (t1 t2 : Nat) (hext : FCmdPre xf1 xf2 t1 t2)
    (hx1 : isExit W1 t1 = true) (hx2 : isExit W2 t2 = true) (hn : nexit W1 t1 = nexit W2 t2) :
    FSim (R xf1 t1) (R xf2 t2) ∧
    fr_doneR (R xf1 t1) = true ∧ fr_doneR (R xf2 t2) = true ∧
    fOutsS (R xf1 t1) = fOutsS (R xf2 t2) ∧
    (R xf1 t1).Msig = (R xf2 t2).Msig ∧
    fr_okR (R xf1 t1) = fr_okR (R xf2 t2) ∧
    fr_nTR (R xf1 t1) = fr_nTR (R xf2 t2) ∧
    fndone xf1 t1 = fndone xf2 t2 ∧
    freqs xf1 t1 = freqs xf2 t2 ∧
    (fPort xf1).ins 0 t1 = (fPort xf2).ins 0 t2 ∧
    (fPort xf1).outs 0 t1 = (fPort xf2).outs 0 t2 := by
  have hq1 : ∀ t, fReq (R xf1 t) = false → (xf1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R xf2 t) = false → (xf2 t).dn = false := fun t h => (ok2.quiet t h).2
  obtain ⟨f1, rfl, hF1⟩ := exit_fe h1 hf1 hq1 t1 hx1
  obtain ⟨f2, rfl, hF2⟩ := exit_fe h2 hf2 hq2 t2 hx2
  rw [nexit_succ h1 hf1 hq1, nexit_succ h2 hf2 hq2] at hn
  exact f_fin_res xf1 xf2 F' ok1 ok2 (f1 + 1) (f2 + 1) hext f1 f2 (by omega) (by omega) hF1 hF2 hn

/-- The same with the sequencers' tree counts (`FFeed`): equal at the exits. -/
theorem nT_exit {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {xf1 xf2 : Nat → FInV}
    {F' : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}
    {E1 E2 : Nat → EIn} {Fd1 Fd2 : Sparkle.IP.PQC.Proof.DigFeed.FdS} {G1 G2 : GS}
    {xD1 xD2 : Nat → Sparkle.IP.PQC.Proof.DigestModel.DInV}
    (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hf1 : FOK W1 xf1) (hf2 : FOK W2 xf2)
    (hg1 : FFeed W1 E1 xf1 Fd1 G1 xD1) (hg2 : FFeed W2 E2 xf2 Fd2 G2 xD2)
    (ok1 : FRunOK xf1 F') (ok2 : FRunOK xf2 F') (t1 t2 : Nat) (hext : FCmdPre xf1 xf2 t1 t2)
    (hx1 : isExit W1 t1 = true) (hx2 : isExit W2 t2 = true) (hn : nexit W1 t1 = nexit W2 t2) :
    G1.nT t1 = G2.nT t2 := by
  have hq1 : ∀ t, fReq (R xf1 t) = false → (xf1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, fReq (R xf2 t) = false → (xf2 t).dn = false := fun t h => (ok2.quiet t h).2
  have e1 : W1.st t1 = 11#5 := by simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx1; exact hx1.1
  have e2 : W2.st t2 = 11#5 := by simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx2; exact hx2.1
  rw [nT_fw h1 hf1 hq1 hg1 t1 e1, nT_fw h2 hf2 hq2 hg2 t2 e2]
  exact (f_exit_res h1 h2 hf1 hf2 ok1 ok2 t1 t2 hext hx1 hx2 hn).2.2.2.2.2.2.1

/-! ## 3. The top vs the closed model with its own FORS -/

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (fI0)
open Sparkle.IP.PQC.Proof.ForsLink (fInAt fState fU)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopForsFeed
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- FORS'S RESULT AT THE `k`-TH `F_W` EXITS, TOP vs CLOSED MODEL, from `EPre` up to the exits alone: FORS in the closed
    model (`R (xfG ..) t1` = its FORS register state) and FORS in the top (`fState (fI0 x) t2`) are `FSim`, both show
    `doneR`, the top's seven FORS outputs (public key `pkLo` / `pkMid` / `pkHi`, `rdOk`, ...) are the closed FORS's
    `fOutsS`, the signature memories, `okR`, `nTR` agree, as do the cumulative port-done counts, the requests, the
    accepted pairs, the received bytes and the sequencers' latched `nT`. -/
theorem top_fors_exit_cgx (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (t1 t2 : Nat)
    (hep : EPre (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) (dE ext g) (topW x)
      (topE x) t1 t2)
    (hx1 : isExit (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) t1 = true)
    (hx2 : isExit (topW x) t2 = true)
    (hn : nexit (WD (liveSponge F) (extF (liveSponge F) (extG (liveSponge F) ext g) g)) t1 = nexit (topW x) t2) :
    FSim (R (xfG (liveSponge F) ext g) t1) (fState (fI0 x) t2) ∧
    fr_doneR (R (xfG (liveSponge F) ext g) t1) = true ∧ fr_doneR (fState (fI0 x) t2) = true ∧
    fOutsS (R (xfG (liveSponge F) ext g) t1) = fOuts (fU (fI0 x)) t2 ∧
    (R (xfG (liveSponge F) ext g) t1).Msig = (fState (fI0 x) t2).Msig ∧
    fr_okR (R (xfG (liveSponge F) ext g) t1) = fr_okR (fState (fI0 x) t2) ∧
    fr_nTR (R (xfG (liveSponge F) ext g) t1) = fr_nTR (fState (fI0 x) t2) ∧
    fndone (xfG (liveSponge F) ext g) t1 = fndone (fInAt (fI0 x)) t2 ∧
    freqs (xfG (liveSponge F) ext g) t1 = freqs (fInAt (fI0 x)) t2 ∧
    (fPort (xfG (liveSponge F) ext g)).ins 0 t1 = (fPort (fInAt (fI0 x))).ins 0 t2 ∧
    (fPort (xfG (liveSponge F) ext g)).outs 0 t1 = (fPort (fInAt (fI0 x))).outs 0 t2 ∧
    (GDc (liveSponge F) ext g).nT t1 = (topG x).nT t2 := by
  have okf1 := ded_fRunOK_G (liveSponge F) ext g dom F (liveSponge_ok dom F)
  have okf2 := Sparkle.IP.PQC.Proof.ForsHold.top_fors_runOK_fI0 x busy F hS hO
  have hc := Sparkle.IP.PQC.Proof.SeedLive.fcmdpre_cgx x busy F hS hO ext g t1 t2 hep
  have H := f_exit_res (ded_seqOK _ _) (top_seqOK x) (ded_fOK_G (liveSponge F) ext g) (top_fOK x) okf1 okf2
    t1 t2 hc hx1 hx2 hn
  have hN := nT_exit (ded_seqOK _ _) (top_seqOK x) (ded_fOK_G (liveSponge F) ext g) (top_fOK x)
    (ded_ffeed_G (liveSponge F) ext g) (top_ffeed x) okf1 okf2 t1 t2 hc hx1 hx2 hn
  rw [Sparkle.IP.PQC.Proof.TopForsChain.f_R] at H
  obtain ⟨a, b, c, d, e, f, g', h, i, j, k⟩ := H
  exact ⟨a, b, c, by rw [(f_outs (fI0 x) t2).1]; exact d, e, f, g', h, i, j, k, hN⟩

end Sparkle.IP.PQC.Proof.ForsExit

#print axioms Sparkle.IP.PQC.Proof.ForsExit.exit_iff
#print axioms Sparkle.IP.PQC.Proof.ForsExit.nexit_succ
#print axioms Sparkle.IP.PQC.Proof.ForsExit.exit_fe
#print axioms Sparkle.IP.PQC.Proof.ForsExit.nT_fw
#print axioms Sparkle.IP.PQC.Proof.ForsExit.f_exit_res
#print axioms Sparkle.IP.PQC.Proof.ForsExit.nT_exit
#print axioms Sparkle.IP.PQC.Proof.ForsExit.top_fors_exit_cgx
