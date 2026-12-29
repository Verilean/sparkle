/-
  IP.PQC.Proof.SigOutAll — THE ACCEPTED BYTES OF A SUCCESSFUL SIGNATURE AFTER ANY SAME-RANK `F_W` EXIT, at the official
  profile (notes/pqc/shared-sponge.md, section 15.37).

  `sig_out_done_cl3`: LayInd's `sig_out_agree_cl3` (any sign: the `k`-th `F_W` exits for every `k`, `hbase` / `hlnd`
  discharged) gives the matched completions `D1` / `D2` with `RunH` and the timing equation
  `D2 j + (E1 j - D1 j) = E2 j`; these are passed into OutDone's `sig_out_done` (the accepted bytes at the first
  `doneLast`) and OutAgree's `profile_len` (`hIn = 5`, `nTIn = 17`: lengths 904 / 904 / 1204). Result, stated in the
  top's own cycles (`E2`, no `D1` / `D2` in the statement): the top's accepted byte list over the `OUT` phase up to the
  first `doneLast` is exactly the 6772-byte signature buffer at the `OUT` entry, i.e. the write list
  `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` with lengths 20 + 3740 + 904 + 904 + 1204, equal to the closed model's
  buffer, and both sequencers are in `SWP` right after.

  CONDITIONAL, NO LIVENESS: the statement assumes (a) the existence of the CURRENT sign's three `L_W` exits on both
  sides (`hord0` / `hnext` / `hdn` for the closed model, `ht` for the top) and (b) the occurrence of the first
  `doneLast` at some offset `m` after the `OUT` entry (`hf` / `hd`). Neither is proved: the layer runs of the current
  sign may never finish, and `outReady` is a free external input that may stay low forever, in which case there is no
  such `m`. The theorem is about a successful signature IF it happens; it says nothing about the reachability of the
  current run.
-/
import IP.PQC.Proof.LayInd
import IP.PQC.Proof.OutDone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.SigOutAll

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.LayerSplit (lr_doneR)
open Sparkle.IP.PQC.Proof.LayerChain (R)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive
open Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.CopyLNext (RunH tL cL)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.Bpre8 (DR)
open Sparkle.IP.PQC.Proof.TopDigView (iD)
open Sparkle.IP.PQC.Proof.DigestStutter (inAt)
open Sparkle.IP.PQC.Proof.TopRView (dRS)
open Sparkle.IP.PQC.Proof.TopOutView (tOv)
open Sparkle.IP.PQC.Proof.OutPhase (oBuf oAcc oDat)
open Sparkle.IP.PQC.Proof.OutGen
open Sparkle.IP.PQC.Proof.OutClosed
open Sparkle.IP.PQC.Proof.SpArbiter (acc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.LayClosed
open Sparkle.IP.PQC.Proof.LaySig2 (tLe sXt)

variable {dom : DomainConfig}

set_option maxHeartbeats 16000000 in
/-- THE ACCEPTED BYTES OF A SUCCESSFUL SIGNATURE AFTER ANY SAME-RANK `F_W` EXIT (official profile `nTIn = 17`,
    `hIn = 5`). Hypotheses: those of LayInd's `sig_out_agree_cl3` (sponge contracts `hS` / `hO`, `nTIn = 17`, `EPre`
    up to the `F_W` exits `d1` / `d2`, both exits of the same rank `k` (any `k`), the closed model's three `L_W` exits
    `E1 j` with the layer's `done` there, the top's three `L_W` exits `E2 j`, `outReady` agreement after the `OUT`
    entries), plus `hIn = 5` and the FIRST `doneLast` of the top at offset `m` after its `OUT` entry
    `E2 2 + 4 * 1204 + 1`. Conclusion: the three `CP_L` lengths are 904 / 904 / 1204; the top's accepted byte list
    over `OUT` up to that `doneLast` has 6772 elements, is the signature buffer at the `OUT` entry at addresses
    `0 .. 6771`, is the write list `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` (lengths 20, 3740, 904, 904, 1204;
    `CP_R` = the digest's `R` at its found exit before `d2`), equals the closed model's buffer at its `OUT` entry,
    and both sequencers are in `SWP` (0) right after.
    CONDITIONAL on the existence of the current sign's `L_W` exits (`hdn`, `hord0`, `hnext`, `ht`) and on the
    occurrence of the first `doneLast` (`hf`, `hd`). NO LIVENESS IS CLAIMED: the current sign's layer runs need not
    finish, and `outReady` may stay low forever (then there is no `m`). -/
theorem sig_out_done_cl3 (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (hn17 : ∀ t, x.nTIn.val t = 17#5) (hh5 : ∀ t, x.hIn.val t = 5#5)
    (ext : Nat → DIn) (g : Nat → MIn) (r : Nat → Bool) (d1 d2 : Nat)
    (hep : EPre (WL (liveSponge F) ext g r) (dE ext g) (topW x) (topE x) d1 d2)
    (hx1 : isExit (WL (liveSponge F) ext g r) d1 = true) (hx2 : isExit (topW x) d2 = true)
    (hn : nexit (WL (liveSponge F) ext g r) d1 = nexit (topW x) d2)
    (E1 E2 : Nat → Nat)
    (hdn : ∀ j, j ≤ 2 → lr_doneR (R (lxX (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g) (E1 j)) = true)
    (hord0 : d1 + 21 + 4 * 3740 + 72 < E1 0 ∧ ∀ v, d1 + 21 + 4 * 3740 + 72 < v → v ≤ E1 0 →
      stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (hnext : ∀ j, j < 2 → E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < E1 (j + 1) ∧
      ∀ v, E1 j + 1 + 4 * cL F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (E1 j) + 72 < v → v ≤ E1 (j + 1) →
        stx (liveSponge F) (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g v = 16#5)
    (ht : ∀ j, j ≤ 2 → sXt x d2 E2 j < E2 j ∧ (∀ v, sXt x d2 E2 j < v → v ≤ E2 j → (topW x).st v = 16#5) ∧
      (topW x).st (E2 j + 1) ≠ 16#5)
    (hr : ∀ m, r (E1 2 + 4 * tLe x (E2 2) + 1 + m) = x.outReady.val (E2 2 + 4 * tLe x (E2 2) + 1 + m))
    (m : Nat)
    (hf : ∀ i, i < m → (topW x).dl (E2 2 + 4 * 1204 + 1 + i) = false)
    (hd : (topW x).dl (E2 2 + 4 * 1204 + 1 + m) = true) :
    tLe x (E2 0) = 904 ∧ tLe x (E2 1) = 904 ∧ tLe x (E2 2) = 1204 ∧
    (acc (oAcc x) (oDat x) (E2 2 + 4 * 1204 + 1) (m + 1)).length = 6772 ∧
    acc (oAcc x) (oDat x) (E2 2 + 4 * 1204 + 1) (m + 1) =
      (List.range 6772).map (fun j => oBuf x (E2 2 + 4 * 1204 + 1) (BitVec.ofNat 13 j)) ∧
    acc (oAcc x) (oDat x) (E2 2 + 4 * 1204 + 1) (m + 1) =
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 0 + 1) (4 * 904) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 1 + 1) (4 * 904) ++
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 2 + 1) (4 * 1204) ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20).length = 20 ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 21) (4 * 3740)).length = 3740 ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 0 + 1) (4 * 904)).length = 904 ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 1 + 1) (4 * 904)).length = 904 ∧
    (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (E2 2 + 1) (4 * 1204)).length = 1204 ∧
    (∃ c, c < d2 ∧ st x c = 8#5 ∧ st x (c + 1) = 9#5 ∧
      acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (d2 + 1) 20 = rBytes (dRS (DR (inAt (iD x)) c))) ∧
    acc (oAcc x) (oDat x) (E2 2 + 4 * 1204 + 1) (m + 1) =
      (List.range 6772).map
        (fun j => (coR (liveSponge F) (extL (liveSponge F) ext g r) g r (E1 2 + 4 * 1204 + 1)).Mb (BitVec.ofNat 13 j)) ∧
    (topW x).st (E2 2 + 4 * 1204 + 1 + m + 1) = 0#5 ∧
    (WL (liveSponge F) ext g r).st (E1 2 + 4 * 1204 + 1 + m + 1) = 0#5 := by
  obtain ⟨D1, D2, HD, hsig⟩ := Sparkle.IP.PQC.Proof.LayInd.sig_out_agree_cl3 x busy F hS hO hn17 ext g r d1 d2 hep
    hx1 hx2 hn E1 E2 hdn hord0 hnext ht hr
  have H : ∀ j, j ≤ 2 → RunH x F (extO (liveSponge F) (extL (liveSponge F) ext g r) g r) g (D1 j) (D2 j) (E1 j) :=
    fun j hj => (HD j hj).1
  have hep' : EPre (WO (liveSponge F) (extL (liveSponge F) ext g r) g r) (dE (extL (liveSponge F) ext g r) g)
      (topW x) (topE x) d1 d2 := by
    rw [dE_extL]; exact hep
  -- the timing equation: `tL` at the matched completions is the top's `tLe` at its exits
  have htl : ∀ j, j ≤ 2 → tL x (D1 j) (D2 j) (E1 j) = tLe x (E2 j) := by
    intro j hj
    show tLe x (D2 j + (E1 j - D1 j)) = tLe x (E2 j); rw [(HD j hj).2]
  have hE : ∀ j, j ≤ 2 → D2 j + (E1 j - D1 j) = E2 j := fun j hj => (HD j hj).2
  -- the profile's lengths
  obtain ⟨p0, p1, p2, -⟩ := Sparkle.IP.PQC.Proof.OutAgree.profile_len x busy F hS hO hn17 hh5
    (extL (liveSponge F) ext g r) g r d1 d2 hep' hx1 hx2 hn D1 D2 E1 H hord0 hnext
  have l0 : tLe x (E2 0) = 904 := by rw [← htl 0 (by decide)]; exact p0
  have l1 : tLe x (E2 1) = 904 := by rw [← htl 1 (by decide)]; exact p1
  have l2 : tLe x (E2 2) = 1204 := by rw [← htl 2 (by decide)]; exact p2
  -- `outReady` and `doneLast` in `sig_out_done`'s form
  have hr' : ∀ m, r (E1 2 + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) =
      x.outReady.val (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) := by
    intro m; rw [htl 2 (by decide), hE 2 (by decide)]; exact hr m
  have hf' : ∀ i, i < m → (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + i) = false := by
    intro i hi; rw [htl 2 (by decide), hE 2 (by decide), l2]; exact hf i hi
  have hd' : (topW x).dl (D2 2 + (E1 2 - D1 2) + 4 * tL x (D1 2) (D2 2) (E1 2) + 1 + m) = true := by
    rw [htl 2 (by decide), hE 2 (by decide), l2]; exact hd
  have hO' := Sparkle.IP.PQC.Proof.OutDone.sig_out_done x busy F hS hO hn17 (extL (liveSponge F) ext g r) g r d1 d2
    hep' hx1 hx2 hn D1 D2 E1 H hord0 hnext hr' m hf' hd'
  -- the pieces' lengths
  obtain ⟨-, -, -, -, -, hF, -⟩ := Sparkle.IP.PQC.Proof.OutAgree.pre_facts x busy F hS hO hn17
    (extL (liveSponge F) ext g r) g r d1 d2 (E1 0) hep' hx1 hx2 hn hord0
  have hL : ∀ j, j ≤ 2 → (acc (fun t => (tOv x).wEn.val t) (fun t => (tOv x).wData.val t) (D2 j + (E1 j - D1 j) + 1)
      (4 * tL x (D1 j) (D2 j) (E1 j))).length = tL x (D1 j) (D2 j) (E1 j) := fun j hj =>
    (Sparkle.IP.PQC.Proof.OutAgree.run_facts x busy F hS hO (extL (liveSponge F) ext g r) g r (D1 j) (D2 j) (E1 j)
      (H j hj)).2.2.2.2.2.2.2.2.1
  have h0 := hL 0 (by decide)
  have h1 := hL 1 (by decide)
  have h2 := hL 2 (by decide)
  obtain ⟨-, -, -, -, -, -, hRb, -⟩ := hsig
  rw [htl 0 (by decide), htl 1 (by decide), htl 2 (by decide), hE 0 (by decide), hE 1 (by decide),
    hE 2 (by decide), l0, l1, l2] at hO'
  rw [htl 0 (by decide), hE 0 (by decide), l0] at h0
  rw [htl 1 (by decide), hE 1 (by decide), l1] at h1
  rw [htl 2 (by decide), hE 2 (by decide), l2] at h2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hO'
  obtain ⟨c, hc, hc8, hc9, hcR⟩ := hRb
  refine ⟨l0, l1, l2, a1, a2, a3, ?_, hF, h0, h1, h2,
    ⟨c, hc, hc8, hc9, hcR⟩, a4, a5, a6⟩
  rw [hcR]; unfold rBytes; rw [List.length_map, List.length_range]

end Sparkle.IP.PQC.Proof.SigOutAll

#print axioms Sparkle.IP.PQC.Proof.SigOutAll.sig_out_done_cl3
