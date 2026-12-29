/-
  IP.PQC.Proof.CopyLen — the LENGTH and the WHOLE BYTE SEQUENCE of the top's copy phases `CP_F` / `CP_L`
  (notes/pqc/shared-sponge.md, section 15.13, item 4).

  `cpf_byte` / `cpl_byte` (TopCopy) give the byte at offset `4 j + 3` of a copy stretch at address `j` (low 12 / 11 bits
  of `aR = j`). For the whole copied sequence this module adds, for the top:
  * `lenR_step`, `lenR_hold`, `lenR_fors`, `lenR_lay`: `lenR` is set when the top sees the unit's `done` (`F_W`:
    `fLenV nTR`, 220 bytes per tree; `L_W`: `lLenV lyR hR`, 804 .. 904 / 1204) and held in every other state;
  * `cpEnd_at`: inside a copy stretch, `cpEnd` at offset `m` is `m % 4 = 3 && j + 1 == lenR` (`j = m / 4`);
  * `cp_stretch` (THE RANGE, NO WRAP-AROUND): if `lenR = L` at the entry with `1 <= L` (`L < 4096` as a 12-bit value),
    the stretch lasts exactly `4 L` cycles (state kept over offsets `0 .. 4 L - 1`, left at `4 L`), `cpEnd` is high
    exactly at offset `4 L - 1`, and the addresses written are `0 .. L - 1`, each below 4096 (no wrap). With `L = 0`
    (`nTR = 0` for FORS: `fLenV_zero`) `cpEnd` would need `aR + 1 = 0`, i.e. 4096 bytes with `aR` wrapping; the layer
    always has `L >= 804` (`lLenV_ge`);
  * `cp_wlist`: the list of bytes the top writes over the stretch (`acc wEn wData`) is the list of the bytes written at
    offsets `4 j + 3`, `j < L` (no other write: `wEn` in a copy state is `kph3`);
  * `cpl_seq`, `cpf_seq`: THE WHOLE COPIED SEQUENCE as a function of the unit's result: the layer's (FORS's) signature
    memory AT ITS COMPLETION at addresses `0 .. L - 1`, gated by `okR` at the completion, with `L` the length of
    `lenR` (`cpf_seq` needs `nTR <> 0` at FORS's completion).
  `CopySeq` states this result for any configuration's copy signals; it is the CONNECTION OBLIGATION for the dedicated
  configuration's copy phase (abstract, not stated as a circuit here): two configurations satisfying `CopySeq` with the
  same length and the same unit memory / `okR` write the same byte list (`copyseq_eq`).
-/
import IP.PQC.Proof.ForsHold
import IP.PQC.Proof.TopHistView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.CopyLen

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.TopHistView
open Sparkle.IP.PQC.Proof.TopCopyView (tCp cp_comb cp_same)
open Sparkle.IP.PQC.Proof.TopCopy (cst caR cp_addr cpl_byte cpfl kph_eq)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq stNext seq_run lI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st st_step fI0 fors_copy)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract (SvcOrdered)
open Sparkle.IP.PQC.Proof.LayerLink (lState)
open Sparkle.IP.PQC.Proof.LayerSplit (lr_okR)
open Sparkle.IP.PQC.Proof.ForsLink (fState)
open Sparkle.IP.PQC.Proof.ForsSplit (fr_okR)

/-! ## Length values -/

theorem fLenV_zero (n : BitVec 5) : fLenV n = 0#12 ↔ n = 0#5 := by
  revert n; decide

theorem lLenV_ge (ly : BitVec 2) (h : BitVec 5) : 804 ≤ (lLenV ly h).toNat := by
  unfold lLenV
  repeat' split
  all_goals decide

theorem fLenV_lt (n : BitVec 5) : (fLenV n).toNat < 4096 := (fLenV n).isLt

theorem bv_beq_ofNat (a : Nat) (v : BitVec 12) (ha : a < 4096) : (BitVec.ofNat 12 a == v) = decide (a = v.toNat) := by
  by_cases h : a = v.toNat
  · subst h; simp
  · have : BitVec.ofNat 12 a ≠ v := fun e => h (by rw [← e]; simp; omega)
    simp [this, h]

theorem bv_succ12 (a : Nat) : BitVec.ofNat 12 a + 1#12 = BitVec.ofNat 12 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

variable {dom : DomainConfig}

noncomputable section

/-! ## `lenR` and `cpEnd` in the top -/

theorem hst (x : TIn dom) (t : Nat) : (tHv x).stR.val t = st x t := by
  rw [(hv_same x (Signal.loop (nextOf (tI x) (tB x)))).1]

/-- `lenR`'s next value in terms of the sequencer state. -/
theorem lenR_step (x : TIn dom) (t : Nat) :
    (tHv x).lenR.val (t + 1) =
      (if (st x t == 11#5 && (tSeq x).fors.done.val t) then fLenV ((tSeq x).nTR.val t) else
       if (st x t == 16#5 && (tSeq x).lay.done.val t) then lLenV ((tSeq x).lyR.val t) ((tHv x).hR.val t) else
       (tHv x).lenR.val t) := by
  obtain ⟨-, -, e, -⟩ := hv_run x t
  obtain ⟨c11, c16, -, -, -, -, cf, cl⟩ := hv_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  obtain ⟨-, -, -, -, -, -, sf, sl, sn, sy⟩ := hv_same x (Signal.loop (nextOf (tI x) (tB x)))
  rw [e, c11, c16, cf, cl, hst, sf, sl, sn, sy]

/-- `lenR` is held in every state other than `F_W` / `L_W`. -/
theorem lenR_hold (x : TIn dom) (a : Nat) : ∀ n, (∀ i, i < n → st x (a + i) ≠ 11#5 ∧ st x (a + i) ≠ 16#5) →
    (tHv x).lenR.val (a + n) = (tHv x).lenR.val a
  | 0 => fun _ => rfl
  | n + 1 => fun h => by
    rw [show a + (n + 1) = (a + n) + 1 by omega, lenR_step]
    obtain ⟨h11, h16⟩ := h n (by omega)
    have e11 : (st x (a + n) == 11#5) = false := by simpa using h11
    have e16 : (st x (a + n) == 16#5) = false := by simpa using h16
    simp only [e11, e16, Bool.false_and, Bool.false_eq_true, ite_false]
    exact lenR_hold x a n (fun i hi => h i (by omega))

theorem lenR_fors (x : TIn dom) (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true) :
    (tHv x).lenR.val (d + 1) = fLenV ((tSeq x).nTR.val d) := by
  rw [lenR_step, h11, hfd]; rfl

theorem lenR_lay (x : TIn dom) (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) :
    (tHv x).lenR.val (d + 1) = lLenV ((tSeq x).lyR.val d) ((tHv x).hR.val d) := by
  rw [lenR_step, h16, hld]; rfl

/-- `cpEnd` in terms of the state, `kphR`, `aR`, `lenR`. -/
theorem cpEnd_eq (x : TIn dom) (t : Nat) :
    (tSeq x).cpEnd.val t = ((((st x t == 13#5) || (st x t == 17#5)) && ((tCp x).kphR.val t == 3#2)) &&
      ((tCp x).aR.val t + 1#12 == (tHv x).lenR.val t)) := by
  obtain ⟨-, -, c13, c17, ck, ce, -⟩ := hv_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  obtain ⟨-, sa, sk, sc, -⟩ := hv_same x (Signal.loop (nextOf (tI x) (tB x)))
  rw [← sc, ce, c13, c17, ck, hst, sk, sa, caR]

/-- `cpEnd` INSIDE A COPY STRETCH: at offset `m`, high iff `m % 4 = 3` and `m / 4 + 1` is `lenR` (as 12-bit values). -/
theorem cpEnd_at (x : TIn dom) (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : st x (e + 1) = c)
    (hpre : st x e ≠ c) (m : Nat) (hs : ∀ i, i ≤ m → st x (e + 1 + i) = c) :
    (tSeq x).cpEnd.val (e + 1 + m) =
      ((BitVec.ofNat 2 (m % 4) == 3#2) && (BitVec.ofNat 12 (m / 4 + 1) == (tHv x).lenR.val (e + 1 + m))) := by
  obtain ⟨k, a⟩ := cp_addr x e c hc he hpre m hs
  rw [cpEnd_eq, hs m (Nat.le_refl _), k, a, bv_succ12]
  rcases hc with rfl | rfl <;> simp

theorem stay13 (sw kd se df dfl fd ld lf l2 : Bool) :
    stNext 13#5 sw false false false false false kd se df dfl fd false ld lf l2 false = 13#5 := by simp [stNext]
theorem stay17 (sw kd se df dfl fd ld lf l2 : Bool) :
    stNext 17#5 sw false false false false false kd se df dfl fd false ld lf l2 false = 17#5 := by simp [stNext]
theorem leave13 (sw kd se df dfl fd ld lf l2 : Bool) :
    stNext 13#5 sw false false false false false kd se df dfl fd true ld lf l2 false = 14#5 := by simp [stNext]
theorem leave17 (sw kd se df dfl fd ld lf l2 : Bool) :
    stNext 17#5 sw false false false false false kd se df dfl fd true ld lf l2 false = 14#5 ∨
    stNext 17#5 sw false false false false false kd se df dfl fd true ld lf l2 false = 18#5 := by
  cases l2 <;> simp [stNext]

/-- THE COPY STRETCH HAS LENGTH `4 L` (THE RANGE, NO WRAP-AROUND): entered at `e + 1` (state `c` = `CP_F` / `CP_L`)
    with `lenR = L`, `1 <= L` (`L` a 12-bit value, so `L < 4096`), the top stays in `c` over offsets `0 .. 4 L - 1`,
    `cpEnd` is high at offset `4 L - 1` and low before, the top leaves `c` at offset `4 L` (to `LD_L`, or `OUT` from
    `CP_L`), and the byte at offset `4 j + 3`, `j < L`, has address `aR = j < 4096`. -/
theorem cp_stretch (x : TIn dom) (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : st x (e + 1) = c)
    (hpre : st x e ≠ c) (L : Nat) (hLv : ((tHv x).lenR.val (e + 1)).toNat = L) (hL1 : 1 ≤ L) :
    (∀ m, m < 4 * L → st x (e + 1 + m) = c) ∧
    (∀ m, m + 1 < 4 * L → (tSeq x).cpEnd.val (e + 1 + m) = false) ∧
    (tSeq x).cpEnd.val (e + 1 + (4 * L - 1)) = true ∧ st x (e + 1 + 4 * L) ≠ c ∧
    (st x (e + 1 + 4 * L) = 14#5 ∨ st x (e + 1 + 4 * L) = 18#5) ∧
    (∀ j, j < L → (tCp x).kphR.val (e + 1 + (4 * j + 3)) = 3#2 ∧
      (tCp x).aR.val (e + 1 + (4 * j + 3)) = BitVec.ofNat 12 j ∧ (BitVec.ofNat 12 j).toNat = j) := by
  have hLt : L < 4096 := hLv ▸ ((tHv x).lenR.val (e + 1)).isLt
  have hc1 : c ≠ 1#5 := by rcases hc with rfl | rfl <;> decide
  have hc18 : c ≠ 18#5 := by rcases hc with rfl | rfl <;> decide
  have hc11 : c ≠ 11#5 := by rcases hc with rfl | rfl <;> decide
  have hc16 : c ≠ 16#5 := by rcases hc with rfl | rfl <;> decide
  -- lenR constant while in the stretch
  have hlen : ∀ m, (∀ i, i ≤ m → st x (e + 1 + i) = c) → (tHv x).lenR.val (e + 1 + m) = (tHv x).lenR.val (e + 1) :=
    fun m hs => lenR_hold x (e + 1) m (fun i hi => by rw [hs i (by omega)]; exact ⟨hc11, hc16⟩)
  -- cpEnd at offset m of the stretch
  have hcp : ∀ m, m < 4 * L → (∀ i, i ≤ m → st x (e + 1 + i) = c) →
      (tSeq x).cpEnd.val (e + 1 + m) = decide (m % 4 = 3 ∧ m / 4 + 1 = L) := by
    intro m hm hs
    rw [cpEnd_at x e c hc he hpre m hs, hlen m hs, bv_beq_ofNat _ _ (by omega), hLv]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  -- the state over the stretch
  have hstay : ∀ m, m < 4 * L → ∀ i, i ≤ m → st x (e + 1 + i) = c := by
    intro m
    induction m with
    | zero => intro _ i hi; rw [show i = 0 by omega]; exact he
    | succ m ih =>
      intro hm i hi
      by_cases hi' : i ≤ m
      · exact ih (by omega) i hi'
      rw [show i = m + 1 by omega]
      have hs := ih (by omega)
      have hcf : (tSeq x).cpEnd.val (e + 1 + m) = false := by
        rw [hcp m (by omega) hs]; simp <;> omega
      have h0 := hs m (Nat.le_refl _)
      rw [show e + 1 + (m + 1) = (e + 1 + m) + 1 by omega, st_step x _ (by rw [h0]; exact hc1) (by rw [h0]; exact hc18),
        h0, hcf]
      rcases hc with rfl | rfl
      · exact stay13 _ _ _ _ _ _ _ _ _
      · exact stay17 _ _ _ _ _ _ _ _ _
  have hsL := hstay (4 * L - 1) (by omega)
  have hend : (tSeq x).cpEnd.val (e + 1 + (4 * L - 1)) = true := by
    rw [hcp _ (by omega) hsL]; simp <;> omega
  have hlast : st x (e + 1 + 4 * L) = 14#5 ∨ st x (e + 1 + 4 * L) = 18#5 := by
    have h0 := hsL (4 * L - 1) (Nat.le_refl _)
    rw [show e + 1 + 4 * L = (e + 1 + (4 * L - 1)) + 1 by omega,
      st_step x _ (by rw [h0]; exact hc1) (by rw [h0]; exact hc18), h0, hend]
    rcases hc with rfl | rfl
    · exact Or.inl (leave13 _ _ _ _ _ _ _ _ _)
    · exact leave17 _ _ _ _ _ _ _ _ _
  refine ⟨fun m hm => hstay m hm m (Nat.le_refl _), fun m hm => ?_, hend, ?_, hlast, fun j hj => ?_⟩
  · rw [hcp m (by omega) (hstay m (by omega))]; simp <;> omega
  · rcases hlast with h | h <;> rw [h] <;> rcases hc with rfl | rfl <;> decide
  · obtain ⟨k, a⟩ := cp_addr x e c hc he hpre (4 * j + 3) (hstay (4 * j + 3) (by omega))
    refine ⟨by rw [k, show (4 * j + 3) % 4 = 3 by omega], by rw [a, show (4 * j + 3) / 4 = j by omega], ?_⟩
    simp; omega

/-- `wEn` in a copy state is `kph3`. -/
theorem wEn_cpst (x : TIn dom) (t : Nat) (hc : st x t = 13#5 ∨ st x t = 17#5) :
    (tCp x).wEn.val t = ((tCp x).kphR.val t == 3#2) := by
  rw [(cp_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2.2.2.2.2.2.1, kph_eq]
  obtain ⟨-, r13, r17, r0, r12, -⟩ := cpfl x t
  rw [r13, r17, r0, r12]
  rcases hc with h | h <;> rw [h] <;> simp

/-- THE BYTES WRITTEN OVER THE STRETCH: the list of bytes the top writes over the `4 L` cycles of a copy stretch is the
    list of the bytes written at offsets `4 j + 3`, `j < L` (no write at the other offsets). -/
theorem cp_wlist (x : TIn dom) (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : st x (e + 1) = c)
    (hpre : st x e ≠ c) (L : Nat) (hLv : ((tHv x).lenR.val (e + 1)).toNat = L) (hL1 : 1 ≤ L) :
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e + 1) (4 * L) =
      (List.range L).map (fun j => (tCp x).wData.val (e + 1 + (4 * j + 3))) := by
  obtain ⟨hstay, -, -, -, -, -⟩ := cp_stretch x e c hc he hpre L hLv hL1
  have hw : ∀ m, m < 4 * L →
      (tCp x).wEn.val (e + 1 + m) = decide (m % 4 = 3) := by
    intro m hm
    have hs := hstay m hm
    rw [wEn_cpst x _ (by rw [hs]; exact hc)]
    obtain ⟨k, -⟩ := cp_addr x e c hc he hpre m (fun i hi => hstay i (by omega))
    rw [k]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  have key : ∀ j, j ≤ L →
      acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e + 1) (4 * j) =
        (List.range j).map (fun j => (tCp x).wData.val (e + 1 + (4 * j + 3))) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by omega, acc_succ, acc_succ, acc_succ, acc_succ, ih (by omega),
        hw (4 * j) (by omega), hw (4 * j + 1) (by omega), hw (4 * j + 2) (by omega), hw (4 * j + 3) (by omega),
        List.range_succ, List.map_append]
      simp [show (4 * j) % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
        show (4 * j + 3) % 4 = 3 by omega]
  exact key _ (Nat.le_refl _)

/-- THE WHOLE SEQUENCE COPIED FROM THE LAYER: after the top in `L_W` sees the layer's `done` at `d`, the copy stretch
    lasts `4 L` cycles with `L = lLenV lyR hR >= 804` (taken at `d`), and the bytes the top writes over it are the
    layer's signature memory AT ITS COMPLETION at addresses `0 .. L - 1`, gated by `okR` at `d`. Hypothesis: keygen's
    port quiet outside requests (for `cpl_byte`). -/
theorem cpl_seq (x : TIn dom)
    (hq : ∀ t, Sparkle.IP.PQC.Proof.KeygenSplit.kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (Sparkle.IP.PQC.Proof.KeygenLink.kInAt
      (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x)) t) = false →
      (Sparkle.IP.PQC.Proof.KeygenLink.kInAt (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x) t).dn = false)
    (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) :
    let L := (lLenV ((tSeq x).lyR.val d) ((tHv x).hR.val d)).toNat
    804 ≤ L ∧ (∀ m, m < 4 * L → st x (d + 1 + m) = 17#5) ∧
    (st x (d + 1 + 4 * L) = 14#5 ∨ st x (d + 1 + 4 * L) = 18#5) ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (d + 1) (4 * L) =
      (List.range L).map (fun j => if lr_okR (lState (lI0 x) d) then
        (lState (lI0 x) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 11) else 0#8) := by
  intro L
  have hlen := lenR_lay x d h16 hld
  have hGe : 804 ≤ L := lLenV_ge _ _
  have he : st x (d + 1) = 17#5 := by
    rw [st_step x d (by rw [h16]; decide) (by rw [h16]; decide), h16, hld]
    exact Sparkle.IP.PQC.Proof.TopCopy.nx16d _ _ _ _ _ _ _ _ _
  have hpre : st x d ≠ 17#5 := by rw [h16]; decide
  have hLv : ((tHv x).lenR.val (d + 1)).toNat = L := by rw [hlen]
  obtain ⟨hstay, -, -, -, hlast, -⟩ := cp_stretch x d 17#5 (Or.inr rfl) he hpre L hLv (by omega)
  have hw := cp_wlist x d 17#5 (Or.inr rfl) he hpre L hLv (by omega)
  refine ⟨hGe, hstay, hlast, ?_⟩
  rw [hw]
  apply List.map_congr_left
  intro j hj
  have hj' : j < L := List.mem_range.mp hj
  obtain ⟨-, hb⟩ := cpl_byte x hq d h16 hld (4 * j + 3) (fun i hi => hstay i (by omega)) (by omega)
  rw [hb, show (4 * j + 3) / 4 = j by omega]

/-- THE WHOLE SEQUENCE COPIED FROM FORS: after the top in `F_W` sees FORS's `done` at `d` with `nTR <> 0`, the `CP_F`
    stretch entered at `e + 1` (`d <= e`, no `LD_L` over `d + 1 .. e`) lasts `4 L` cycles with `L = fLenV nTR`
    (220 per tree, taken at `d`), and the bytes the top writes over it are FORS's signature memory AT ITS COMPLETION
    at addresses `0 .. L - 1`, gated by `okR` at `d`. Hypotheses: the shared sponge's contracts (FORS's run
    contract, `ForsHold`). -/
theorem cpf_seq (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true) (hn : (tSeq x).nTR.val d ≠ 0#5)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → st x j ≠ 14#5)
    (he : st x (e + 1) = 13#5) (hpre : st x e ≠ 13#5) :
    let L := (fLenV ((tSeq x).nTR.val d)).toNat
    1 ≤ L ∧ (∀ m, m < 4 * L → st x (e + 1 + m) = 13#5) ∧ st x (e + 1 + 4 * L) = 14#5 ∧
    acc (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) (e + 1) (4 * L) =
      (List.range L).map (fun j => if fr_okR (fState (fI0 x) d) then
        (fState (fI0 x) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) := by
  intro L
  have hL0 : 1 ≤ L := by
    have : fLenV ((tSeq x).nTR.val d) ≠ 0#12 := fun c => hn ((fLenV_zero _).mp c)
    apply Classical.byContradiction; intro c
    exact this (BitVec.eq_of_toNat_eq (by simp; omega))
  -- lenR at the entry: set at d, held over CP_R
  have hmid' : ∀ i, i < e - d → st x (d + 1 + i) ≠ 11#5 ∧ st x (d + 1 + i) ≠ 16#5 := by
    intro i hi
    rcases fors_copy x d h11 hfd i (fun j hj => hmid _ (by omega) (by omega)) i (Nat.le_refl _) with h | h <;>
      rw [h] <;> exact ⟨by decide, by decide⟩
  have hlen : (tHv x).lenR.val (e + 1) = fLenV ((tSeq x).nTR.val d) := by
    have := lenR_hold x (d + 1) (e - d) hmid'
    rw [show d + 1 + (e - d) = e + 1 by omega] at this
    rw [this, lenR_fors x d h11 hfd]
  have hLv : ((tHv x).lenR.val (e + 1)).toNat = L := by rw [hlen]
  obtain ⟨hstay, -, -, -, hlast, -⟩ := cp_stretch x e 13#5 (Or.inl rfl) he hpre L hLv hL0
  have hw := cp_wlist x e 13#5 (Or.inl rfl) he hpre L hLv hL0
  have hlast' : st x (e + 1 + 4 * L) = 14#5 := by
    have h0 := hstay (4 * L - 1) (by omega)
    rcases hlast with h | h
    · exact h
    · exfalso
      rw [show e + 1 + 4 * L = (e + 1 + (4 * L - 1)) + 1 by omega,
        st_step x _ (by rw [h0]; decide) (by rw [h0]; decide), h0] at h
      cases hc : (tSeq x).cpEnd.val (e + 1 + (4 * L - 1)) <;> rw [hc] at h <;> simp [stNext] at h
  refine ⟨hL0, hstay, hlast', ?_⟩
  rw [hw]
  apply List.map_congr_left
  intro j hj
  have hj' : j < L := List.mem_range.mp hj
  obtain ⟨-, hb⟩ := Sparkle.IP.PQC.Proof.ForsHold.cpf_byte_held x busy F hS hO d h11 hfd e hde hmid he hpre
    (4 * j + 3) (fun i hi => hstay i (by omega)) (by omega)
  rw [hb, show (4 * j + 3) / 4 = j by omega]

end

/-! ## The connection obligation for any configuration's copy phase -/

/-- THE COPY RESULT of a configuration (the statement `cpl_seq` / `cpf_seq` prove for the top): the copy stretch
    entered at `e + 1` lasts `4 L` cycles (state `c` kept), and the bytes written over it (`wEn` / `wData`) are the
    unit's memory `mem` at addresses `0 .. L - 1`, gated by its `ok`. For the dedicated configuration this is the
    CONNECTION OBLIGATION of its copy phase (`lenR` from the same length function, `cpEnd = kph3 & aR + 1 == lenR`,
    `1 <= L`). -/
def CopySeq (stF : Nat → BitVec 5) (wEn : Nat → Bool) (wData : Nat → BitVec 8) (c : BitVec 5) (e L : Nat)
    (ok : Bool) (mem : Nat → BitVec 8) : Prop :=
  1 ≤ L ∧ (∀ m, m < 4 * L → stF (e + 1 + m) = c) ∧ stF (e + 1 + 4 * L) ≠ c ∧
  acc wEn wData (e + 1) (4 * L) = (List.range L).map (fun j => if ok then mem j else 0#8)

/-- Two configurations with the same copy result data write the same byte list. -/
theorem copyseq_eq (st1 st2 : Nat → BitVec 5) (w1 w2 : Nat → Bool) (v1 v2 : Nat → BitVec 8) (c : BitVec 5)
    (e1 e2 L : Nat) (ok : Bool) (mem : Nat → BitVec 8)
    (h1 : CopySeq st1 w1 v1 c e1 L ok mem) (h2 : CopySeq st2 w2 v2 c e2 L ok mem) :
    acc w1 v1 (e1 + 1) (4 * L) = acc w2 v2 (e2 + 1) (4 * L) := by
  rw [h1.2.2.2, h2.2.2.2]

/-- The top's layer copy satisfies `CopySeq`. -/
theorem top_copyseq_lay {dom : DomainConfig} (x : TIn dom)
    (hq : ∀ t, Sparkle.IP.PQC.Proof.KeygenSplit.kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (Sparkle.IP.PQC.Proof.KeygenLink.kInAt
      (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x)) t) = false →
      (Sparkle.IP.PQC.Proof.KeygenLink.kInAt (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x) t).dn = false)
    (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) :
    CopySeq (st x) (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) 17#5 d
      (lLenV ((tSeq x).lyR.val d) ((tHv x).hR.val d)).toNat (lr_okR (lState (lI0 x) d))
      (fun j => (lState (lI0 x) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 11)) := by
  obtain ⟨hge, hs, hl, hw⟩ := cpl_seq x hq d h16 hld
  refine ⟨by omega, hs, by rcases hl with h | h <;> rw [h] <;> decide, ?_⟩
  rw [hw]

/-- The top's FORS copy satisfies `CopySeq` (`nTR <> 0`). -/
theorem top_copyseq_fors {dom : DomainConfig} (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true) (hn : (tSeq x).nTR.val d ≠ 0#5)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → st x j ≠ 14#5)
    (he : st x (e + 1) = 13#5) (hpre : st x e ≠ 13#5) :
    CopySeq (st x) (fun t => (tCp x).wEn.val t) (fun t => (tCp x).wData.val t) 13#5 e
      (fLenV ((tSeq x).nTR.val d)).toNat (fr_okR (fState (fI0 x) d))
      (fun j => (fState (fI0 x) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12)) := by
  obtain ⟨h1, hs, hl, hw⟩ := cpf_seq x busy F hS hO d h11 hfd hn e hde hmid he hpre
  refine ⟨h1, hs, by rw [hl]; decide, ?_⟩
  rw [hw]

end Sparkle.IP.PQC.Proof.CopyLen

#print axioms Sparkle.IP.PQC.Proof.CopyLen.fLenV_zero
#print axioms Sparkle.IP.PQC.Proof.CopyLen.lLenV_ge
#print axioms Sparkle.IP.PQC.Proof.CopyLen.lenR_step
#print axioms Sparkle.IP.PQC.Proof.CopyLen.lenR_hold
#print axioms Sparkle.IP.PQC.Proof.CopyLen.lenR_fors
#print axioms Sparkle.IP.PQC.Proof.CopyLen.lenR_lay
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cpEnd_eq
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cpEnd_at
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cp_stretch
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cp_wlist
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cpl_seq
#print axioms Sparkle.IP.PQC.Proof.CopyLen.cpf_seq
#print axioms Sparkle.IP.PQC.Proof.CopyLen.copyseq_eq
#print axioms Sparkle.IP.PQC.Proof.CopyLen.top_copyseq_lay
#print axioms Sparkle.IP.PQC.Proof.CopyLen.top_copyseq_fors
