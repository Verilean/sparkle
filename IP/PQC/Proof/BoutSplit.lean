/-
  IP.PQC.Proof.BoutSplit — the branch outcomes `BPre` split by branch state (notes/pqc/shared-sponge.md, section
  15.18).

  `ExtHist.BPre` compares the list of ALL branch outcomes (the transitions out of `D_W` (8), `L_W` (16) and `CP_L`
  (17), interleaved in time). Here the outcomes are taken per branch state: `boutS s W T` is the list of the
  transitions out of state `s` before `T`, `BPreS s` its prefix compatibility up to the bounds; `BPre8` (the digest's
  found / fail), `BPre16` (the layer's done / fail), `BPre17` (the last-layer flag at a layer copy's end).
  - `vrun_compat3` / `shist_pre3`: the abstract sequencer is deterministic given its offers and, in each branch state,
    the next outcome OF THAT STATE; so `EPre` + `BPre8` + `BPre16` + `BPre17` give `SHistPre` (the interleaving is
    determined by the machine).
  - `bpre_of_shist`, `bpreS_of_bpre`, `bpre_iff`: with `EPre`, `BPre` is equivalent to the three parts.
  - Counting facts for `boutS` (`boutS_last`, `boutS_nth`, `boutS_none`) and `bpreS_of_exits`: `BPreS s` follows
    from the equality of the outcome lists just after every pair of corresponding transitions (same index).
-/
import IP.PQC.Proof.ExtHist

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.BoutSplit

open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.SignHist (filterMap_acc prefix_filterMap)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)

/-! ## Outcomes per branch state -/

/-- A transition out of state `s` at `t`. -/
def isOutS (s : BitVec 5) (W : SeqW) (t : Nat) : Bool := (W.st t == s) && (W.st (t + 1) != W.st t)

/-- The transitions out of state `s` before `T`. -/
def boutS (s : BitVec 5) (W : SeqW) (T : Nat) : List (BitVec 5 × BitVec 5) :=
  acc (isOutS s W) (fun t => (W.st t, W.st (t + 1))) 0 T

/-- The outcomes out of state `s` agree up to the bounds. -/
def BPreS (s : BitVec 5) (W1 W2 : SeqW) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → Compat (boutS s W1 T1) (boutS s W2 T2)

/-- The digest's found / fail (`D_W`). -/
abbrev BPre8 := BPreS 8#5
/-- The layer's done / fail (`L_W`). -/
abbrev BPre16 := BPreS 16#5
/-- The last-layer flag at a layer copy's end (`CP_L`). -/
abbrev BPre17 := BPreS 17#5

/-- The outcome of state `s` recorded by an event. -/
def outOfS (s : BitVec 5) (ev : SEv) : Option (BitVec 5 × BitVec 5) :=
  match ev.tr with
  | some p => if p.1 == s then some p else none
  | none => none

theorem branch_cases {s : BitVec 5} (h : branch s = true) : s = 8#5 ∨ s = 16#5 ∨ s = 17#5 := by
  simpa [branch, or_assoc] using h

theorem outOfS_idle (s : BitVec 5) (a : AS) (e : EIn) (h : a.st = 1#5) (hs : branch s = true) :
    outOfS s (idleEv a e) = none := by
  have h1 : (1#5 == s) = false := by
    rcases branch_cases hs with rfl | rfl | rfl <;> decide
  unfold outOfS idleEv
  cases (aTgt a e != a.st) <;> simp [h, h1]

theorem compat_tail {α β : Type} (g : α → Option β) (x : α) {L1 L2 : List α}
    (h : Compat ((x :: L1).filterMap g) ((x :: L2).filterMap g)) : Compat (L1.filterMap g) (L2.filterMap g) := by
  cases hx : g x with
  | none => rwa [fm_none g x L1 hx, fm_none g x L2 hx] at h
  | some b => rw [fm_some g x L1 b hx, fm_some g x L2 b hx] at h; exact (compat_cons h).2

/-- ONE STAGE, outcomes per branch state: two steps from the same state with compatible offers and, for every branch
    state, compatible outcomes of that state, are the same step. -/
theorem step_det3 {a b1 b2 : AS} {ev1 ev2 : SEv} {L1 L2 : List SEv} (s1 : VStep a ev1 b1) (s2 : VStep a ev2 b2)
    (ho : Compat ((ev1 :: L1).filterMap SEv.off) ((ev2 :: L2).filterMap SEv.off))
    (hb : ∀ s, branch s = true → Compat ((ev1 :: L1).filterMap (outOfS s)) ((ev2 :: L2).filterMap (outOfS s))) :
    ev1 = ev2 ∧ b1 = b2 ∧ Compat (L1.filterMap SEv.off) (L2.filterMap SEv.off) ∧
      ∀ s, branch s = true → Compat (L1.filterMap (outOfS s)) (L2.filterMap (outOfS s)) := by
  have key : ev1 = ev2 ∧ b1 = b2 := by
    rcases s1 with ⟨h1, e1, p1, rfl, rfl⟩ | ⟨h1, t1, n1, f1, rfl, rfl⟩ <;>
      rcases s2 with ⟨h2, e2, p2, rfl, rfl⟩ | ⟨h2, t2, n2, f2, rfl, rfl⟩
    · rw [fm_some SEv.off (idleEv a e1) L1 e1 rfl, fm_some SEv.off (idleEv a e2) L2 e2 rfl] at ho
      obtain ⟨rfl, -⟩ := compat_cons ho
      exact ⟨rfl, rfl⟩
    · exact absurd h1 h2
    · exact absurd h2 h1
    · cases hbr : branch a.st
      · rw [f1 hbr, f2 hbr]; exact ⟨rfl, rfl⟩
      · have hb' := hb a.st hbr
        have hs : ∀ t, outOfS a.st (trEv a.st t) = some (a.st, t) := fun t => by simp [outOfS, trEv]
        rw [fm_some _ _ L1 _ (hs t1), fm_some _ _ L2 _ (hs t2)] at hb'
        obtain ⟨e, -⟩ := compat_cons hb'
        have : t1 = t2 := (Prod.mk.inj e).2
        subst this
        exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨rfl, rfl, compat_tail _ _ ho, fun s hs => compat_tail _ _ (hb s hs)⟩

/-- RUNS WITH COMPATIBLE OFFERS AND COMPATIBLE OUTCOMES PER BRANCH STATE ARE COMPATIBLE. -/
theorem vrun_compat3 : ∀ {a : AS} {L1 : List SEv} {b1 : AS}, VRun a L1 b1 → ∀ {L2 : List SEv} {b2 : AS},
    VRun a L2 b2 → Compat (L1.filterMap SEv.off) (L2.filterMap SEv.off) →
    (∀ s, branch s = true → Compat (L1.filterMap (outOfS s)) (L2.filterMap (outOfS s))) → Compat L1 L2 := by
  intro a L1 b1 h1
  induction h1 with
  | nil a => intro L2 b2 _ _ _; exact Or.inl (List.nil_prefix)
  | cons s1 r1 ih =>
    intro L2 b2 h2 ho hb
    cases h2 with
    | nil => exact Or.inr List.nil_prefix
    | cons s2 r2 =>
      obtain ⟨rfl, rfl, ho', hb'⟩ := step_det3 s1 s2 ho hb
      exact compat_cons' _ (ih r2 ho' hb')

/-- The outcomes of state `s` in the history are `boutS s`. -/
theorem boutS_of_shist (s : BitVec 5) (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) :
    (shist W D E T).filterMap (outOfS s) = boutS s W T := by
  refine filterMap_acc (sact W E) (isOutS s W) (sev W D E) (fun t => (W.st t, W.st (t + 1))) (outOfS s) 0
    (fun t h => ?_) (fun t _ => ?_) T
  · simp only [isOutS, Bool.and_eq_true] at h; simp [sact, h.2]
  · by_cases hc : W.st (t + 1) = W.st t
    · simp [sev, outOfS, isOutS, hc]
    · have : (W.st (t + 1) != W.st t) = true := by simp [hc]
      simp only [sev, outOfS, isOutS, this, ↓reduceIte, Bool.and_true]

/-- The three parts, as one statement over the branch states. -/
theorem bpre_branch {W1 W2 : SeqW} {B1 B2 : Nat} (h8 : BPre8 W1 W2 B1 B2) (h16 : BPre16 W1 W2 B1 B2)
    (h17 : BPre17 W1 W2 B1 B2) : ∀ s, branch s = true → BPreS s W1 W2 B1 B2 := by
  intro s hs
  rcases branch_cases hs with rfl | rfl | rfl
  · exact h8
  · exact h16
  · exact h17

section P

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6}

/-- THE SEQUENCER'S HISTORY FROM EXTERNAL INPUTS AND THE OUTCOMES PER BRANCH STATE: `EPre` + `BPre8` + `BPre16` +
    `BPre17` give `SHistPre` (as `shist_pre`, with the outcomes compared per branch state). -/
theorem shist_pre3 (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2) (he2 : SeqE W2 D2 E2 sc2)
    {B1 B2 : Nat} (hep : EPre W1 E1 W2 E2 B1 B2) (h8 : BPre8 W1 W2 B1 B2) (h16 : BPre16 W1 W2 B1 B2)
    (h17 : BPre17 W1 W2 B1 B2) : SHistPre W1 D1 E1 W2 D2 E2 B1 B2 := by
  intro T1 T2 a b
  refine vrun_compat3 (shist_vrun h1 he1 T1) (shist_vrun h2 he2 T2) ?_ ?_
  · rw [eoff_of_shist, eoff_of_shist]; exact hep T1 T2 a b
  · intro s hs
    rw [boutS_of_shist, boutS_of_shist]; exact bpre_branch h8 h16 h17 s hs T1 T2 a b

/-- Compatible histories have compatible branch outcomes (`BPre`). -/
theorem bpre_of_shist {B1 B2 : Nat} (h : SHistPre W1 D1 E1 W2 D2 E2 B1 B2) : BPre W1 W2 B1 B2 := by
  intro T1 T2 a b
  rw [← bout_of_shist W1 D1 E1, ← bout_of_shist W2 D2 E2]
  rcases h T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

/-- Compatible histories have compatible outcomes of each state. -/
theorem bpreS_of_shist (s : BitVec 5) {B1 B2 : Nat} (h : SHistPre W1 D1 E1 W2 D2 E2 B1 B2) :
    BPreS s W1 W2 B1 B2 := by
  intro T1 T2 a b
  rw [← boutS_of_shist s W1 D1 E1, ← boutS_of_shist s W2 D2 E2]
  rcases h T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

/-- The outcomes of a branch state are a projection of all the branch outcomes. -/
theorem boutS_of_bout (s : BitVec 5) (hs : branch s = true) (W : SeqW) (T : Nat) :
    (bout W T).filterMap (fun p => if p.1 == s then some p else none) = boutS s W T := by
  refine filterMap_acc _ (isOutS s W) _ (fun t => (W.st t, W.st (t + 1))) _ 0 (fun t h => ?_) (fun t h => ?_) T
  · simp only [isOutS, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Bool.and_eq_true]; exact ⟨h.1 ▸ hs, h.2⟩
  · simp only [Bool.and_eq_true] at h
    simp only [isOutS, h.2, Bool.and_true]

theorem bpreS_of_bpre (s : BitVec 5) (hs : branch s = true) {B1 B2 : Nat} (h : BPre W1 W2 B1 B2) :
    BPreS s W1 W2 B1 B2 := by
  intro T1 T2 a b
  rw [← boutS_of_bout s hs W1, ← boutS_of_bout s hs W2]
  rcases h T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

/-- WITH `EPre`, `BPre` IS EQUIVALENT TO ITS THREE PARTS. -/
theorem bpre_iff (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2) (he2 : SeqE W2 D2 E2 sc2)
    {B1 B2 : Nat} (hep : EPre W1 E1 W2 E2 B1 B2) :
    BPre W1 W2 B1 B2 ↔ (BPre8 W1 W2 B1 B2 ∧ BPre16 W1 W2 B1 B2 ∧ BPre17 W1 W2 B1 B2) :=
  ⟨fun h => ⟨bpreS_of_bpre _ (by decide) h, bpreS_of_bpre _ (by decide) h, bpreS_of_bpre _ (by decide) h⟩,
   fun ⟨a, b, c⟩ => bpre_of_shist (shist_pre3 (D1 := D1) (D2 := D2) h1 he1 h2 he2 hep a b c)⟩

end P

theorem bpreS_mono {s : BitVec 5} {W1 W2 : SeqW} {B1 B2 C1 C2 : Nat} (h : BPreS s W1 W2 B1 B2) (a : C1 ≤ B1)
    (b : C2 ≤ B2) : BPreS s W1 W2 C1 C2 := fun T1 T2 x y => h T1 T2 (by omega) (by omega)

/-! ## Counting the transitions out of a state -/

section C

variable (s : BitVec 5) (W : SeqW)

theorem boutS_succ (t : Nat) :
    boutS s W (t + 1) = boutS s W t ++ (if isOutS s W t then [(W.st t, W.st (t + 1))] else []) := by
  unfold boutS; rw [acc_succ, Nat.zero_add]

theorem boutS_len_succ (t : Nat) :
    (boutS s W (t + 1)).length = (boutS s W t).length + (if isOutS s W t then 1 else 0) := by
  rw [boutS_succ]; cases isOutS s W t <;> simp

theorem boutS_prefix (a : Nat) : ∀ k, boutS s W a <+: boutS s W (a + k)
  | 0 => List.prefix_refl _
  | k + 1 => by
    rw [← Nat.add_assoc, boutS_succ]
    exact (boutS_prefix a k).trans (List.prefix_append _ _)

theorem boutS_le {a b : Nat} (h : a ≤ b) : boutS s W a <+: boutS s W b := by
  have := boutS_prefix s W a (b - a); rwa [Nat.add_sub_cancel' h] at this

theorem boutS_len_le {a b : Nat} (h : a ≤ b) : (boutS s W a).length ≤ (boutS s W b).length :=
  (boutS_le s W h).length_le

/-- No transition out of `s` between two cycles with the same count. -/
theorem boutS_none {a b z : Nat} (hc : (boutS s W a).length = (boutS s W b).length) (h1 : a ≤ z) (h2 : z < b) :
    isOutS s W z = false := by
  cases hz : isOutS s W z
  · rfl
  · exfalso
    have p1 := boutS_len_le s W h1
    have p2 := boutS_len_le s W (show z + 1 ≤ b by omega)
    rw [boutS_len_succ, hz] at p2
    simp at p2
    omega

/-- The last transition before `T`. -/
theorem boutS_last : ∀ T j, (boutS s W T).length = j + 1 →
    ∃ y, y < T ∧ isOutS s W y = true ∧ (boutS s W y).length = j ∧ boutS s W T = boutS s W (y + 1) := by
  intro T
  induction T with
  | zero => intro j h; simp [boutS, acc] at h
  | succ T ih =>
    intro j h
    cases hx : isOutS s W T
    · rw [boutS_len_succ, hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨y, a, b, c, d⟩ := ih j h
      refine ⟨y, by omega, b, c, ?_⟩
      rw [boutS_succ, hx, ← d]; simp
    · rw [boutS_len_succ, hx] at h
      simp only [↓reduceIte] at h
      exact ⟨T, by omega, hx, by omega, rfl⟩

/-- The `j`-th transition before `T` exists when there are more than `j`. -/
theorem boutS_nth : ∀ T j, j < (boutS s W T).length →
    ∃ c, c < T ∧ isOutS s W c = true ∧ (boutS s W c).length = j := by
  intro T
  induction T with
  | zero => intro j h; simp [boutS, acc] at h
  | succ T ih =>
    intro j h
    rw [boutS_len_succ] at h
    by_cases hj : j < (boutS s W T).length
    · obtain ⟨c, a, b, d⟩ := ih j hj; exact ⟨c, by omega, b, d⟩
    · cases hx : isOutS s W T
      · rw [hx] at h; simp at h; omega
      · rw [hx] at h; simp at h; exact ⟨T, by omega, hx, by omega⟩

end C

/-- `BPreS s` FROM THE TRANSITIONS: if just after every pair of corresponding transitions out of `s` (same index,
    before the bounds) the outcome lists are equal, the outcome lists are compatible up to the bounds. -/
theorem bpreS_of_exits (s : BitVec 5) (W1 W2 : SeqW) (C1 C2 : Nat)
    (P : ∀ j c1 c2, c1 < C1 → c2 < C2 → isOutS s W1 c1 = true → isOutS s W2 c2 = true →
      (boutS s W1 c1).length = j → (boutS s W2 c2).length = j → boutS s W1 (c1 + 1) = boutS s W2 (c2 + 1)) :
    BPreS s W1 W2 C1 C2 := by
  intro T1 T2 a b
  by_cases hm : (boutS s W1 T1).length ≤ (boutS s W2 T2).length
  · cases h1 : (boutS s W1 T1).length with
    | zero => exact Or.inl (by rw [List.length_eq_zero_iff.mp h1]; exact List.nil_prefix)
    | succ j =>
      obtain ⟨y1, p1, q1, r1, e1⟩ := boutS_last s W1 T1 j h1
      obtain ⟨y2, p2, q2, r2⟩ := boutS_nth s W2 T2 j (by omega)
      have := P j y1 y2 (by omega) (by omega) q1 q2 r1 r2
      left
      rw [e1, this]
      exact boutS_le s W2 (by omega)
  · cases h2 : (boutS s W2 T2).length with
    | zero => exact Or.inr (by rw [List.length_eq_zero_iff.mp h2]; exact List.nil_prefix)
    | succ j =>
      obtain ⟨y2, p2, q2, r2, e2⟩ := boutS_last s W2 T2 j h2
      obtain ⟨y1, p1, q1, r1⟩ := boutS_nth s W1 T1 j (by omega)
      have := P j y1 y2 (by omega) (by omega) q1 q2 r1 r2
      right
      rw [e2, ← this]
      exact boutS_le s W1 (by omega)

end Sparkle.IP.PQC.Proof.BoutSplit

#print axioms Sparkle.IP.PQC.Proof.BoutSplit.step_det3
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.vrun_compat3
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.boutS_of_shist
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.shist_pre3
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.bpre_of_shist
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.bpreS_of_bpre
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.bpre_iff
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.boutS_last
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.boutS_nth
#print axioms Sparkle.IP.PQC.Proof.BoutSplit.bpreS_of_exits
