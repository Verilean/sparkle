/-
  IP.PQC.Proof.OutPhase — THE OUTPUT PHASE `OUT` (18): the top's byte stream and handshake, and what the closed model
  has of it (notes/pqc/shared-sponge.md, section 15.30, item 2).

  1. GENERIC (`out_step`, any sequencer with `SeqOK`): in `OUT` the next state is `SWP` (0) if `dl` (the top's
     `doneLast`), else `OUT`. `out_align`: two such sequencers that enter `OUT` together and see the same `dl` stay in
     `OUT` together until the first `dl` and leave to `SWP` at the same offset.
  2. THE TOP's STREAM (`top_out`, TopOutView): over an `OUT` stretch entered at `u + 1` (`u` not in `OUT`), with
     `Mb` = the signature buffer's contents after the writes of cycles `<= u` (`memState` at `u + 1`; no buffer write
     in `OUT`):
     * the read pointer `oaR` at `u + 1 + m` is the number of bytes accepted (`outAcc = OUT & outValid & outReady`)
       over `u + 1 .. u + m`;
     * the accepted bytes (`outData` at the `outAcc` cycles) are `Mb` at addresses `0, 1, ..., k - 1` in order
       (the registered read at `oaR`: a byte is shown only after `oaR` has been stable for a cycle);
     * `totR` is constant over the stretch; `outLast = outValid & (k + 1 == totR)`; the next state is `SWP` exactly
       at the accepted byte with `k + 1 == totR`, else `OUT`;
     * `outValid` is low at the entry `u + 1`.
  3. THE CLOSED MODEL (`wx_dl`, `out_align_x`): the closed model `cxR` has no signature buffer, no `oaR` / `totR` /
     `outValidR`: its `dl` is `OUT & dlIn` with the EXTERNAL `dlIn` (`kph` holds in `OUT`). So agreement of the states
     in and after `OUT` needs `dlIn` to be the top's `doneLast` (`OPre`, `out_align_x`: then both stay in `OUT` and
     leave to `SWP` at the same offset); agreement of the byte stream cannot be stated for the closed model: it would
     need its own buffer (written as the top's in `SWP` / `CP_R` / `CP_F` / `CP_L` at `dR`), `oaR`, `totR`,
     `outValidR` and the `OUT` branch of `kph`, driven by `outReady` as an external input; and the `CP_R` bytes
     (still open) to compare the buffer contents.
-/
import IP.PQC.Proof.CopyLNext
import IP.PQC.Proof.TopOutView
import IP.PQC.Proof.TopCopy

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.OutPhase

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.ExtChain
open Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.TopSeqView (stNext tSeq sV)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqInv (st)
open Sparkle.IP.PQC.Proof.TopOutView
open Sparkle.IP.PQC.Proof.SpArbiter (acc)

/-! ## 1. Generic -/

theorem stNext18 (sw kd se df dfl fd cp ld lf l2 dl : Bool) :
    stNext 18#5 sw false false false false false kd se df dfl fd cp ld lf l2 dl = (if dl then 0#5 else 18#5) := by
  cases dl <;> rfl

section G
variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LayerLink.LInV}

/-- IN `OUT` the next state is `SWP` if `dl`, else `OUT`. -/
theorem out_step (hW : SeqOK W kx lx) (t : Nat) (h18 : W.st t = 18#5) :
    W.st (t + 1) = (if W.dl t then 0#5 else 18#5) := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hW.off t (by rw [h18]; decide)
  rw [hW.step t, a1, a2, a3, a4, a5, h18, stNext18]

/-- TWO SEQUENCERS IN `OUT` WITH THE SAME `dl`: both in `OUT` up to the first `dl`, and both in `SWP` just after it. -/
theorem out_align {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LayerLink.LInV}
    (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (u1 u2 n : Nat)
    (e1 : W1.st (u1 + 1) = 18#5) (e2 : W2.st (u2 + 1) = 18#5)
    (hdl : ∀ m, m < n → W1.dl (u1 + 1 + m) = W2.dl (u2 + 1 + m)) :
    (∀ m, m ≤ n → (∀ i, i < m → W1.dl (u1 + 1 + i) = false) →
      W1.st (u1 + 1 + m) = 18#5 ∧ W2.st (u2 + 1 + m) = 18#5) ∧
    (∀ m, m < n → (∀ i, i < m → W1.dl (u1 + 1 + i) = false) → W1.dl (u1 + 1 + m) = true →
      W1.st (u1 + 1 + m + 1) = 0#5 ∧ W2.st (u2 + 1 + m + 1) = 0#5) := by
  have A : ∀ m, m ≤ n → (∀ i, i < m → W1.dl (u1 + 1 + i) = false) →
      W1.st (u1 + 1 + m) = 18#5 ∧ W2.st (u2 + 1 + m) = 18#5 := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨e1, e2⟩
    | succ m ih =>
      intro hm hb
      obtain ⟨a, b⟩ := ih (by omega) (fun i hi => hb i (by omega))
      have d1 := hb m (by omega)
      have d2 : W2.dl (u2 + 1 + m) = false := by rw [← hdl m (by omega)]; exact d1
      rw [← Nat.add_assoc, ← Nat.add_assoc, out_step h1 _ a, out_step h2 _ b, d1, d2]
      exact ⟨rfl, rfl⟩
  refine ⟨A, fun m hm hb hd => ?_⟩
  obtain ⟨a, b⟩ := A m (by omega) hb
  have d2 : W2.dl (u2 + 1 + m) = true := by rw [← hdl m hm]; exact hd
  rw [out_step h1 _ a, out_step h2 _ b, hd, d2]
  exact ⟨rfl, rfl⟩

end G

/-! ## 2. The top's output stream -/

theorem memState_hold {aw dw : Nat} {dom : DomainConfig} (init : BitVec aw → BitVec dw)
    (wa : Signal dom (BitVec aw)) (wd : Signal dom (BitVec dw)) (we : Signal dom Bool) (a : Nat) :
    ∀ k, (∀ i, i < k → we.val (a + i) = false) → Signal.memState init wa wd we (a + k) = Signal.memState init wa wd we a
  | 0, _ => rfl
  | k + 1, h => by
    funext addr
    rw [← Nat.add_assoc, Signal.memState_succ, h k (by omega), Bool.false_and]
    exact congrFun (memState_hold init wa wd we a k (fun i hi => h i (by omega))) addr

theorem ofNat13_succ (n : Nat) : BitVec.ofNat 13 (n + 1) = BitVec.ofNat 13 n + 1#13 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

variable {dom : DomainConfig}

noncomputable section

/-- The view's state is the top's state. -/
theorem ost (x : TIn dom) (t : Nat) : (tOv x).stR.val t = st x t := by
  rw [(ov_same x (Signal.loop (nextOf (tI x) (tB x)))).1]

/-- `changed` is high exactly when the state changes. -/
theorem ochanged (x : TIn dom) (t : Nat) : (tOv x).changed.val t = !(st x (t + 1) == st x t) := by
  rw [(ov_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.2.2.2.2.2.1]
  exact Sparkle.IP.PQC.Proof.TopCopy.changed_eq x t

/-- The top's `dl` (`doneLast`) is the view's. -/
theorem odl (x : TIn dom) (t : Nat) : (topW x).dl t = (tOv x).doneLast.val t := by
  rw [(ov_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.1]; rfl

/-- The accepted bytes of the top's output port. -/
abbrev oAcc (x : TIn dom) (t : Nat) : Bool := (tOv x).outAcc.val t
abbrev oDat (x : TIn dom) (t : Nat) : BitVec 8 := (tOv x).out.outData.val t
/-- The signature buffer's contents after the writes of cycles `< a`. -/
abbrev oBuf (x : TIn dom) (a : Nat) : BitVec 13 → BitVec 8 :=
  Signal.memState (fun _ => 0#8) (tOv x).wAddr (tOv x).wData (tOv x).wEn a

set_option maxHeartbeats 4000000 in
/-- THE TOP's OUTPUT STREAM over an `OUT` stretch `u + 1 .. u + n` (`u` not in `OUT`), `Mb = oBuf x (u + 1)`,
    `k m` = the number of accepted bytes over `u + 1 .. u + m` (see the header, item 2). -/
theorem top_out (x : TIn dom) (u n : Nat) (hu : st x u ≠ 18#5) (hs : ∀ m, m < n → st x (u + 1 + m) = 18#5) :
    (tOv x).outValidR.val (u + 1) = false ∧
    (∀ m, m < n → (tOv x).oaR.val (u + 1 + m) = BitVec.ofNat 13 (acc (oAcc x) (oDat x) (u + 1) m).length) ∧
    (∀ m, m ≤ n → acc (oAcc x) (oDat x) (u + 1) m =
      (List.range (acc (oAcc x) (oDat x) (u + 1) m).length).map (fun j => oBuf x (u + 1) (BitVec.ofNat 13 j))) ∧
    (∀ m, m ≤ n → (tOv x).totR.val (u + 1 + m) = (tOv x).totR.val (u + 1)) ∧
    (∀ m, m < n → oAcc x (u + 1 + m) = ((tOv x).out.outValid.val (u + 1 + m) && x.outReady.val (u + 1 + m))) ∧
    (∀ m, m < n → (tOv x).out.outLast.val (u + 1 + m) = ((tOv x).out.outValid.val (u + 1 + m) &&
      (BitVec.ofNat 13 (acc (oAcc x) (oDat x) (u + 1) m).length + 1#13 == (tOv x).totR.val (u + 1)))) ∧
    (∀ m, m < n → st x (u + 1 + m + 1) = (if (oAcc x (u + 1 + m) &&
      (BitVec.ofNat 13 (acc (oAcc x) (oDat x) (u + 1) m).length + 1#13 == (tOv x).totR.val (u + 1))) then 0#5
      else 18#5)) := by
  have C := fun t => ov_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  have R := ov_run x
  -- decode in `OUT`
  have hout : ∀ t, st x t = 18#5 → (tOv x).isOUT.val t = true ∧ (tOv x).isCP_L.val t = false ∧
      (tOv x).wEn.val t = false := by
    intro t h
    obtain ⟨c0, c1, c2, c3, c4, -, -, -, -, cw, -⟩ := C t
    have hs' : (tOv x).stR.val t = 18#5 := by rw [ost]; exact h
    refine ⟨by rw [c4, hs']; rfl, by rw [c3, hs']; rfl, ?_⟩
    rw [cw, c0, c1, c2, c3, hs']; rfl
  have hacc_ov : ∀ t, oAcc x t = true → (tOv x).outValidR.val t = true := by
    intro t h
    have := (C t).2.2.2.2.2.2.2.1
    simp only [oAcc] at h
    rw [this] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  -- the entry
  have hv0 : (tOv x).outValidR.val (u + 1) = false := by
    rw [(R u).2.2.2.2.2]
    have : (tOv x).isOUT.val u = false := by
      rw [(C u).2.2.2.2.1, ost]; simpa using hu
    rw [this]; rfl
  -- inside the stretch: `changed` low, `isOUT` high
  have hnc : ∀ m, m + 1 < n → (tOv x).changed.val (u + 1 + m) = false := by
    intro m hm
    rw [ochanged, show u + 1 + m + 1 = u + 1 + (m + 1) by omega, hs (m + 1) hm, hs m (by omega)]; rfl
  -- invariant: a shown byte has `oaR` stable for a cycle
  have I : ∀ m, m < n → (tOv x).outValidR.val (u + 1 + m) = true →
      1 ≤ m ∧ (tOv x).oaR.val (u + 1 + m - 1) = (tOv x).oaR.val (u + 1 + m) := by
    intro m
    induction m with
    | zero => intro _ h; rw [Nat.add_zero, hv0] at h; exact absurd h (by decide)
    | succ m ih =>
      intro hm h
      have ho := hout _ (hs m (by omega))
      rw [← Nat.add_assoc, (R _).2.2.2.2.2, ho.1] at h
      have ha : (tOv x).outAcc.val (u + 1 + m) = false := by
        cases e : (tOv x).outAcc.val (u + 1 + m)
        · rfl
        · rw [e] at h; simp at h
      refine ⟨by omega, ?_⟩
      rw [show u + 1 + (m + 1) - 1 = u + 1 + m by omega, ← Nat.add_assoc, (R _).2.2.2.1, hnc m hm, ha]; rfl
  -- the read pointer counts the accepted bytes
  have P : ∀ m, m < n → (tOv x).oaR.val (u + 1 + m) = BitVec.ofNat 13 (acc (oAcc x) (oDat x) (u + 1) m).length := by
    intro m
    induction m with
    | zero =>
      intro hn
      have hc : (tOv x).changed.val u = true := by
        rw [ochanged, hs 0 hn]; simpa using (Ne.symm hu)
      rw [Nat.add_zero, (R u).2.2.2.1, hc]; rfl
    | succ m ih =>
      intro hm
      rw [← Nat.add_assoc, (R _).2.2.2.1, hnc m hm, ih (by omega), Sparkle.IP.PQC.Proof.SpArbiter.acc_succ,
        List.length_append, show oAcc x (u + 1 + m) = (tOv x).outAcc.val (u + 1 + m) from rfl]
      cases (tOv x).outAcc.val (u + 1 + m)
      · simp
      · simp only [ite_true, Bool.false_eq_true, ite_false, List.length_singleton]; exact (ofNat13_succ _).symm
  have Q : ∀ m, m ≤ n → acc (oAcc x) (oDat x) (u + 1) m =
      (List.range (acc (oAcc x) (oDat x) (u + 1) m).length).map (fun j => oBuf x (u + 1) (BitVec.ofNat 13 j)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Sparkle.IP.PQC.Proof.SpArbiter.acc_succ]
      cases e : oAcc x (u + 1 + m)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ih (by omega)
      · simp only [↓reduceIte, List.length_append, List.length_singleton, List.range_succ, List.map_append,
          List.map_singleton]
        rw [← ih (by omega)]
        congr 2
        -- the byte shown at an accepted cycle
        have hv := hacc_ov _ e
        obtain ⟨h1, h2⟩ := I m (by omega) hv
        have hd : oDat x (u + 1 + m) = (tOv x).sigByte.val (u + 1 + m) := by
          simp only [oDat]; rw [(C _).2.2.2.2.2.2.2.2.2.2.2.2.1, hv]; rfl
        rw [hd, ov_mem, show u + 1 + m = (u + 1 + (m - 1)) + 1 by omega, Signal.memory_val_succ,
          memState_hold _ _ _ _ (u + 1) (m - 1) (fun i hi => (hout _ (hs i (by omega))).2.2)]
        rw [show u + 1 + (m - 1) = u + 1 + m - 1 by omega, h2, P m (by omega)]
  have T : ∀ m, m ≤ n → (tOv x).totR.val (u + 1 + m) = (tOv x).totR.val (u + 1) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← Nat.add_assoc, (R _).2.2.2.2.1, (hout _ (hs m (by omega))).2.1, Bool.false_and, Bool.false_and]
      exact ih (by omega)
  refine ⟨hv0, P, Q, T, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · show (tOv x).outAcc.val _ = _
    rw [(C _).2.2.2.2.2.2.2.1, (hout _ (hs m hm)).1, (C _).2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  · rw [(C _).2.2.2.2.2.2.2.2.2.2.2.2.2, (C _).2.2.2.2.2.2.1, (C _).2.2.2.2.2.2.2.2.2.2.2.1, P m hm, T m (by omega)]
    cases (tOv x).outValidR.val (u + 1 + m) <;> rfl
  · show (topW x).st _ = _
    rw [out_step (top_seqOK x) _ (hs m hm), odl, (C _).2.2.2.2.2.2.2.2.1, (C _).2.2.2.2.2.2.1, P m hm,
      T m (by omega), show (tOv x).outAcc.val (u + 1 + m) = oAcc x (u + 1 + m) from rfl]
    cases e : oAcc x (u + 1 + m)
    · rfl
    · rw [hacc_ov _ e]; rfl

/-! ## 3. The closed model in `OUT` -/

open Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.DedLive Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsClosed Sparkle.IP.PQC.Proof.CopyClosed Sparkle.IP.PQC.Proof.CopyLay
open Sparkle.IP.PQC.Proof.LyCount (lyc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)

/-- THE CLOSED MODEL's `dl` is `OUT & dlIn` with the external `dlIn`. -/
theorem wx_dl {σ : Type} (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) :
    (WX sp ext g).dl t = (((WX sp ext g).st t == 18#5) && (ext t).dlIn) := rfl

set_option maxHeartbeats 4000000 in
/-- THE OUTPUT PHASE, TOP vs CLOSED MODEL, at the `OUT` branch of `cpl_next_x` (`u1 = e1 + 4 L`, `u2 = e2 + 4 L`):
    with `OPre` (the closed model's external `dlIn` is the top's `doneLast` over `n` cycles of the phase), both stay
    in `OUT` until the first `doneLast` and both are in `SWP` just after it. -/
theorem out_align_x (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (g : Nat → MIn) (d1 d2 e1 : Nat) (H : CopyLNext.RunH x F ext g d1 d2 e1)
    (h2 : lyc (topW x) (d2 + (e1 - d1)) % 4 = 2) (n : Nat)
    (hop : ∀ m, m < n → (ext (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m)).dlIn =
      (tOv x).doneLast.val (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m)) :
    (∀ m, m ≤ n → (∀ i, i < m → (tOv x).doneLast.val (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + i) = false) →
      stx (liveSponge F) ext g (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = 18#5 ∧
      st x (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = 18#5) ∧
    (∀ m, m < n → (∀ i, i < m → (tOv x).doneLast.val (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + i) = false) →
      (tOv x).doneLast.val (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = true →
      stx (liveSponge F) ext g (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m + 1) = 0#5 ∧
      st x (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m + 1) = 0#5) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hx⟩ := CopyLNext.cpl_next_x x busy F hS hO ext g d1 d2 e1 H
  have hW := ded_seqOK (liveSponge F) (eX (liveSponge F) ext g)
  have o : stx (liveSponge F) ext g (e1 + 1 + 4 * CopyLNext.tL x d1 d2 e1) = 18#5 ∧
      st x (d2 + (e1 - d1) + 1 + 4 * CopyLNext.tL x d1 d2 e1) = 18#5 := by
    rcases hx with ⟨a, b, -⟩ | ⟨-, -, -, -, -, -, c⟩
    · exact ⟨a, b⟩
    · exact absurd h2 c
  rw [show e1 + 1 + 4 * CopyLNext.tL x d1 d2 e1 = e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 by omega,
    show d2 + (e1 - d1) + 1 + 4 * CopyLNext.tL x d1 d2 e1 = d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 by omega]
    at o
  have e1' : (WX (liveSponge F) ext g).st (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1) = 18#5 := by rw [stX]; exact o.1
  -- first: up to the first `doneLast` both in `OUT` (induction carrying the closed state)
  have S : ∀ m, m ≤ n → (∀ i, i < m → (tOv x).doneLast.val (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + i) =
      false) → (WX (liveSponge F) ext g).st (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = 18#5 ∧
      st x (d2 + (e1 - d1) + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = 18#5 := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨e1', o.2⟩
    | succ m ih =>
      intro hm hb
      obtain ⟨a, b⟩ := ih (by omega) (fun i hi => hb i (by omega))
      have d2' := hb m (by omega)
      have d1' : (WX (liveSponge F) ext g).dl (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = false := by
        rw [wx_dl, a, hop m (by omega), d2']; rfl
      rw [← Nat.add_assoc, ← Nat.add_assoc, out_step hW _ a, d1']
      refine ⟨rfl, ?_⟩
      show (topW x).st _ = _
      rw [out_step (top_seqOK x) _ b, odl, d2']; rfl
  refine ⟨fun m hm hb => by rw [← stX]; exact S m hm hb, fun m hm hb hd => ?_⟩
  obtain ⟨a, b⟩ := S m (by omega) hb
  have d1' : (WX (liveSponge F) ext g).dl (e1 + 4 * CopyLNext.tL x d1 d2 e1 + 1 + m) = true := by
    rw [wx_dl, a, hop m hm, hd]; rfl
  refine ⟨by rw [← stX, out_step hW _ a, d1']; rfl, ?_⟩
  show (topW x).st _ = _
  rw [out_step (top_seqOK x) _ b, odl, hd]; rfl

end

end Sparkle.IP.PQC.Proof.OutPhase

#print axioms Sparkle.IP.PQC.Proof.OutPhase.stNext18
#print axioms Sparkle.IP.PQC.Proof.OutPhase.out_step
#print axioms Sparkle.IP.PQC.Proof.OutPhase.out_align
#print axioms Sparkle.IP.PQC.Proof.OutPhase.memState_hold
#print axioms Sparkle.IP.PQC.Proof.OutPhase.top_out
#print axioms Sparkle.IP.PQC.Proof.OutPhase.wx_dl
#print axioms Sparkle.IP.PQC.Proof.OutPhase.out_align_x
