/-
  IP.PQC.Proof.CopyProfile — the copy lengths at the OFFICIAL PROFILE (notes/pqc/shared-sponge.md, section 15.14,
  item 3).

  * `lLenV_le`, `lLenV_lt2048`: the layer's copy length is at most 1204 < 2048, so the layer's 11-bit read address
    `aR[10:0]` of the `j`-th copied byte is `j` itself (`ext11`; no wrap of the layer's read port).
  * `nTR` (the number of FORS trees latched at `cmdSign`): its register line (`nt_regs`, `nt_next`, kernel `rfl`
    against the generated text: `nTR <~ cmdSign ? nTIn : nTR`, state slot 19), `nTR_step` along the run.
  * `nTR_profile`: with the profile's tied port `nTIn = 17` (the product ties bIn = bDig = 10, hIn = 5, nTIn = 17,
    attemptCap = 2^32; only `nTIn` is used here), `nTR = 17` at EVERY cycle in `F_W` (in particular at FORS's `done`),
    because `F_W` is reached only after an accepted sign command (`sign_back`) and `nTR` takes the value of `nTIn`
    there and never another one.
  * `cpf_seq_profile`: `cpf_seq` with its hypothesis `nTR <> 0` discharged for the profile: the FORS copy stretch is
    `4 * 3740` cycles long and writes FORS's signature memory at its completion at addresses `0 .. 3739` (< 4096, no
    wrap), gated by `okR`.
  * `cpl_seq_ext`: `cpl_seq` with the layer address written as `BitVec.ofNat 11 j` (`j < 1204 < 2048`).
  * OUTSIDE THE POSITIVE-LENGTH THEOREM: `nTR = 0` (`nTIn = 0` at the sign command, not the profile). Then
    `lenR = fLenV 0 = 0` after FORS's `done` (`lenR_fors_zero`) and `cp_stretch` / `cpf_seq` do not apply (the
    circuit's `cpEnd` would need `aR + 1 = 0`, a 4096-byte stretch with `aR` wrapping; not analysed, circuits
    unchanged).
-/
import IP.PQC.Proof.CopyLen

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.CopyProfile

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.TopHistView
open Sparkle.IP.PQC.Proof.CopyLen
open Sparkle.IP.PQC.Proof.TopCopyView (tCp)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS sq_comb lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st fI0 sign_back inSign)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.LayerLink (lState)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_okR)
open Sparkle.IP.PQC.Proof.ForsLink (fState)
open Sparkle.IP.PQC.Proof.ForsSplit (fr_okR)

/-! ## The layer's length -/

theorem lLenV_le (ly : BitVec 2) (h : BitVec 5) : (lLenV ly h).toNat ≤ 1204 := by
  unfold lLenV
  repeat' split
  all_goals decide

theorem lLenV_lt2048 (ly : BitVec 2) (h : BitVec 5) : (lLenV ly h).toNat < 2048 := by
  have := lLenV_le ly h; omega

/-- Below 2048 the low 11 bits of the 12-bit address `j` are `j`. -/
theorem ext11 (j : Nat) (hj : j < 2048) : (BitVec.ofNat 12 j).extractLsb' 0 11 = BitVec.ofNat 11 j := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem fLenV_17 : fLenV 17#5 = 3740#12 := by decide

variable {dom : DomainConfig}

noncomputable section

/-! ## `nTR` -/

/-- State slot 19 (`nTR`, `TS_eq`). -/
def slNT (s : HList TS) : BitVec 5 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The register `nTR` of the sequencer view is state slot 19. -/
theorem nt_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (sV x live).nTR.val t = slNT (live.val t) := by
  kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `nTR`'s next value (the generated register line `nTR <~ cmdSign ? nTIn : nTR`). -/
theorem nt_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    slNT ((tN x live).val (t + 1)) = (if (sV x live).cmdSign.val t then x.nTIn.val t else (sV x live).nTR.val t) := by
  kernel_rfl

/-- `nTR` along the top's run. -/
theorem nTR_step (x : TIn dom) (t : Nat) :
    (tSeq x).nTR.val (t + 1) = (if (tSeq x).cmdSign.val t then x.nTIn.val t else (tSeq x).nTR.val t) := by
  have l1 := congrArg slNT (loop_fixS x (t + 1))
  have r1 := nt_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have n1 := nt_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact r1.trans (l1.trans n1)

/-- With `nTIn` tied to `v`: once `nTR = v` it stays `v`. -/
theorem nTR_keep (x : TIn dom) (v : BitVec 5) (hn : ∀ t, x.nTIn.val t = v) (a : Nat) (ha : (tSeq x).nTR.val a = v) :
    ∀ k, (tSeq x).nTR.val (a + k) = v
  | 0 => ha
  | k + 1 => by
    rw [← Nat.add_assoc, nTR_step, hn]
    split
    · rfl
    · exact nTR_keep x v hn a ha k

/-- THE PROFILE'S NUMBER OF FORS TREES: with `nTIn` tied to 17, `nTR = 17` at every cycle in `F_W`. -/
theorem nTR_profile (x : TIn dom) (hn : ∀ t, x.nTIn.val t = 17#5) (d : Nat) (h11 : st x d = 11#5) :
    (tSeq x).nTR.val d = 17#5 := by
  obtain ⟨s0, hs0, hok, -⟩ := sign_back x d (by rw [h11]; unfold inSign; decide)
  have hsg : (tSeq x).cmdSign.val s0 = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hso, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) s0
    change (tSeq x).cmdSignOk.val s0 = true at hok
    rw [hso] at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1
  have h1 : (tSeq x).nTR.val (s0 + 1) = 17#5 := by rw [nTR_step, hsg, hn]; rfl
  have := nTR_keep x 17#5 hn (s0 + 1) h1 (d - (s0 + 1))
  rwa [show s0 + 1 + (d - (s0 + 1)) = d by omega] at this

/-- OUTSIDE THE POSITIVE-LENGTH THEOREM: with `nTR = 0` at FORS's `done` the copy length is 0. -/
theorem lenR_fors_zero (x : TIn dom) (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true)
    (h0 : (tSeq x).nTR.val d = 0#5) : (tHv x).lenR.val (d + 1) = 0#12 := by
  rw [lenR_fors x d h11 hfd, h0]; decide

/-- THE FORS COPY AT THE PROFILE: `cpf_seq` with `nTR <> 0` discharged by the tied `nTIn = 17`; the stretch has
    `4 * 3740` cycles and writes FORS's signature memory at its completion at the addresses `0 .. 3739`. -/
theorem cpf_seq_profile (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn : ∀ t, x.nTIn.val t = 17#5)
    (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → st x j ≠ 14#5)
    (he : st x (e + 1) = 13#5) (hpre : st x e ≠ 13#5) :
    (tSeq x).nTR.val d = 17#5 ∧
    (∀ m, m < 4 * 3740 → st x (e + 1 + m) = 13#5) ∧ st x (e + 1 + 4 * 3740) = 14#5 ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e + 1) (4 * 3740) =
      (List.range 3740).map (fun j => if fr_okR (fState (fI0 x) d) then
        (fState (fI0 x) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) := by
  have h17 := nTR_profile x hn d h11
  obtain ⟨-, a, b, c⟩ := cpf_seq x busy F hS hO d h11 hfd (by rw [h17]; decide) e hde hmid he hpre
  simp only [h17, fLenV_17] at a b c
  exact ⟨h17, a, b, c⟩

/-- THE LAYER COPY with the 11-bit address written as `j` itself (`j < L <= 1204 < 2048`). -/
theorem cpl_seq_ext (x : TIn dom)
    (hq : ∀ t, Sparkle.IP.PQC.Proof.KeygenSplit.kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (Sparkle.IP.PQC.Proof.KeygenLink.kInAt
      (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x)) t) = false →
      (Sparkle.IP.PQC.Proof.KeygenLink.kInAt (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x) t).dn = false)
    (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) :
    let L := (lLenV ((tSeq x).lyR.val d) ((tHv x).hR.val d)).toNat
    804 ≤ L ∧ L ≤ 1204 ∧ (∀ m, m < 4 * L → st x (d + 1 + m) = 17#5) ∧
    (st x (d + 1 + 4 * L) = 14#5 ∨ st x (d + 1 + 4 * L) = 18#5) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d + 1) (4 * L) =
      (List.range L).map (fun j => if lr_okR (lState (lI0 x) d) then
        (lState (lI0 x) d).Msig (BitVec.ofNat 11 j) else 0#8) := by
  intro L
  obtain ⟨a, b, c, e⟩ := cpl_seq x hq d h16 hld
  refine ⟨a, lLenV_le _ _, b, c, ?_⟩
  rw [e]
  apply List.map_congr_left
  intro j hj
  rw [ext11 j (by have := List.mem_range.mp hj; have := lLenV_lt2048 ((tSeq x).lyR.val d) ((tHv x).hR.val d); omega)]

end

end Sparkle.IP.PQC.Proof.CopyProfile

#print axioms Sparkle.IP.PQC.Proof.CopyProfile.lLenV_le
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.lLenV_lt2048
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.ext11
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.nt_regs
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.nt_next
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.nTR_step
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.nTR_profile
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.lenR_fors_zero
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.cpf_seq_profile
#print axioms Sparkle.IP.PQC.Proof.CopyProfile.cpl_seq_ext
