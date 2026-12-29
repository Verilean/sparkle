/-
  IP.PQC.Proof.ArbInv — global invariants of the arbiter (any number of clients), for chaining requests
  (notes/pqc/shared-sponge.md, section 15.6). From `Arb.Spec`, `Svc.OK` of the shared sponge, and the priority select:
  * `grant_origin`: while a grant is held, it was given at some `g` and no `done` has come since;
  * `sel_req`: a grant goes to a requesting client;
  * `req_of_own`: a client whose request falls only on its own `done` still requests while it owns the grant;
  * `buf_inv`: the one-byte buffer is empty whenever no grant is held (so every grant starts with an empty buffer:
    the `hclean` premise of `transparency`), without any assumption on the clients' input lists.
-/
import IP.PQC.Proof.ArbClientOK

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ArbInv

open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.ArbClientOK (acc_mem)

variable {dom : Sparkle.Core.Domain.DomainConfig} {w : Nat}

theorem grant_origin (A : Arb dom w) (hA : A.Spec) : ∀ t, A.act.val t = true →
    ∃ g, g < t ∧ A.cg.val g = true ∧ A.own.val t = A.sel.val g ∧ ∀ u, g + 1 ≤ u → u < t → A.S.done.val u = false := by
  intro t
  induction t with
  | zero => intro h; rw [hA.act0] at h; exact absurd h (by decide)
  | succ t ih =>
    intro h
    by_cases hcg : A.cg.val t = true
    · exact ⟨t, by omega, hcg, by rw [hA.ownS, if_pos hcg], fun u a b => by omega⟩
    · rw [hA.actS, if_neg hcg] at h
      have hd : A.S.done.val t = false := by
        cases hx : A.S.done.val t
        · rfl
        · rw [hx] at h; simp at h
      rw [hd] at h
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨g, hg, hcg', hown, hnd⟩ := ih h
      refine ⟨g, by omega, hcg', by rw [hA.ownS, if_neg hcg]; exact hown, fun u a b => ?_⟩
      by_cases hu : u < t
      · exact hnd u a hu
      · have : u = t := by omega
        subst this; exact hd

theorem sel_req (A : Arb dom w) (hA : A.Spec) (n : Nat) (hn0 : 0 < n) (hn : n ≤ 2 ^ w)
    (hnone : ∀ t (j : BitVec w), n ≤ j.toNat → (A.req j).val t = false)
    (hsel : ∀ t, A.sel.val t = BitVec.ofNat w (prioAux (fun j => (A.req (BitVec.ofNat w j)).val t) 0 (n - 1)))
    (g : Nat) (hg : A.cg.val g = true) : (A.req (A.sel.val g)).val g = true := by
  obtain ⟨i, hi⟩ := ((hA.cgDef g).1 hg).2
  have hlt : i.toNat < n := by
    by_cases h : i.toNat < n
    · exact h
    · have := hnone g i (by omega); rw [hi] at this; exact absurd this (by decide)
  have hreqF : (fun j => (A.req (BitVec.ofNat w j)).val g) i.toNat = true := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hi
  have hpr := prioAux_req (fun j => (A.req (BitVec.ofNat w j)).val g) (n - 1) 0 i.toNat (by omega) (by omega) hreqF
  rw [hsel g]; exact hpr

theorem req_of_own (A : Arb dom w) (hA : A.Spec) (k : BitVec w)
    (hreq : ∀ t, (A.req k).val t = true → (A.req k).val (t + 1) = true ∨ A.dn k t = true)
    (hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true) :
    ∀ t, A.own_ k t = true → (A.req k).val t = true := by
  intro t
  induction t with
  | zero => intro h; simp [own_, hA.act0] at h
  | succ t ih =>
    intro h
    simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hact, hown⟩ := h
    by_cases hcg : A.cg.val t = true
    · rw [hA.ownS, if_pos hcg] at hown
      have hr := hsr t hcg
      rw [hown] at hr
      have hact_t : A.act.val t = false := ((hA.cgDef t).1 hcg).1
      rcases hreq t hr with h | h
      · exact h
      · simp [dn, own_, hact_t] at h
    · rw [hA.actS, if_neg hcg] at hact
      have hd : A.S.done.val t = false := by
        cases hx : A.S.done.val t
        · rfl
        · rw [hx] at hact; simp at hact
      rw [hd] at hact
      simp only [Bool.false_eq_true, ite_false] at hact
      rw [hA.ownS, if_neg hcg] at hown
      have hr := ih (by simp [own_, hact, hown])
      rcases hreq t hr with h | h
      · exact h
      · simp [dn, hd] at h

/-- The buffer invariant (see the header): `bufV → act`, and a buffered pair flagged last implies `endR`. -/
theorem buf_inv (A : Arb dom w) (hA : A.Spec) (hS : A.S.OK) : ∀ t,
    (A.bufV.val t = true → A.act.val t = true) ∧
    (A.bufV.val t = true → A.bufL.val t = true → A.endR.val t = true) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  cases t with
  | zero => refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hA.bufV0] at h <;> exact absurd h (by decide)
  | succ t =>
    obtain ⟨iA, iB⟩ := ih t (by omega)
    -- a `done` at t: the sponge accepted a pair flagged last at some v ≤ t of the current request, `endR` holds on
    -- v .. t, and the buffer is empty from v + 1 on
    have doneFacts : A.S.done.val t = true → ∃ v, v ≤ t ∧ A.S.inReady.val v = true ∧
        (∀ u, v ≤ u → u ≤ t → A.endR.val u = true) ∧ (∀ u, v < u → u ≤ t → A.bufV.val u = false) := by
      intro hd
      have hbusy := hS.doneBusy t hd
      have hact := (inv hA hS t).1 hbusy
      obtain ⟨g, hg, hcg, -, hnd⟩ := grant_origin A hA t hact
      have hstart : A.S.start.val (g + 1) = true := by rw [hA.wStart, hA.stRS]; exact hcg
      have hidle : A.S.busy (g + 1) = false := ((inv hA hS (g + 1)).2.1 (by rw [← hA.wStart]; exact hstart)).2
      obtain ⟨p, hp, hp2⟩ := hS.doneAfterLast (g + 1) t hstart hidle (by omega) hd hnd
      obtain ⟨k, hk, hacc, hv⟩ := acc_mem _ _ _ _ _ hp
      let v := g + 1 + k
      have hvt : v ≤ t := by omega
      simp only [Bool.and_eq_true] at hacc
      have hbv : A.bufV.val v = true := by rw [← hA.wInV]; exact hacc.1
      have hbl : A.bufL.val v = true := by rw [← hA.wInL, ← hp2, ← hv]
      have hwin := window hA hS g t hcg hnd
      have hactu : ∀ u, g + 1 ≤ u → u ≤ t → A.act.val u = true := fun u a b => by
        have := (hwin (u - (g + 1)) (by omega)).1; rwa [show g + 1 + (u - (g + 1)) = u by omega] at this
      have hcgu : ∀ u, g + 1 ≤ u → u ≤ t → A.cg.val u = false := fun u a b => by
        cases h : A.cg.val u
        · rfl
        · have := ((hA.cgDef u).1 h).1; rw [hactu u a b] at this; exact absurd this (by decide)
      have hend : ∀ u, v ≤ u → u ≤ t → A.endR.val u = true := by
        intro u h1 h2
        induction u with
        | zero => have : v = 0 := by omega
                  rw [← this]; exact (ih v (by omega)).2 hbv hbl
        | succ u ihu =>
          by_cases hu : v = u + 1
          · rw [← hu]; exact (ih v (by omega)).2 hbv hbl
          · rw [hA.endS u, if_neg (by rw [hcgu u (by omega) (by omega)]; simp), ihu (by omega) (by omega)]
            split <;> rfl
      have hnopush : ∀ u, v ≤ u → u ≤ t → A.pushV u = false := fun u a b => by
        simp [pushV, hend u a b]
      have hbuf : ∀ u, v < u → u ≤ t → A.bufV.val u = false := by
        intro u h1 h2
        induction u with
        | zero => omega
        | succ u ihu =>
          rw [hA.bufVS u, hnopush u (by omega) (by omega)]
          by_cases hu : u = v
          · subst hu; simp; exact fun _ => hacc.2
          · simp [ihu (by omega) (by omega)]
      exact ⟨v, hvt, hacc.2, hend, hbuf⟩
    refine ⟨fun hb => ?_, fun hb hl => ?_⟩
    · -- A at t + 1
      rw [hA.bufVS t] at hb
      by_cases hp : A.pushV t = true
      · have hact : A.act.val t = true := by simp only [pushV, Bool.and_eq_true] at hp; exact hp.1.1.1.1
        have hcg : A.cg.val t = false := by
          cases h : A.cg.val t
          · rfl
          · have := ((hA.cgDef t).1 h).1; rw [hact] at this; exact absurd this (by decide)
        rw [hA.actS, hcg]
        by_cases hd : A.S.done.val t = true
        · obtain ⟨v, hv, -, hend, -⟩ := doneFacts hd
          simp [pushV, hend t hv (Nat.le_refl t)] at hp
        · simp [hd, hact]
      · rw [if_neg hp] at hb
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
        have hact := iA hb.1
        have hcg : A.cg.val t = false := by
          cases h : A.cg.val t
          · rfl
          · have := ((hA.cgDef t).1 h).1; rw [hact] at this; exact absurd this (by decide)
        rw [hA.actS, hcg]
        by_cases hd : A.S.done.val t = true
        · obtain ⟨v, hv, hrdy, -, hbuf⟩ := doneFacts hd
          by_cases hvt : v = t
          · subst hvt; rw [hrdy] at hb; exact absurd hb.2 (by simp)
          · rw [hbuf t (by omega) (Nat.le_refl t)] at hb; exact absurd hb.1 (by simp)
        · simp [hd, hact]
    · -- B at t + 1
      rw [hA.bufVS t] at hb
      by_cases hp : A.pushV t = true
      · have hact : A.act.val t = true := by simp only [pushV, Bool.and_eq_true] at hp; exact hp.1.1.1.1
        have hcg : A.cg.val t = false := by
          cases h : A.cg.val t
          · rfl
          · have := ((hA.cgDef t).1 h).1; rw [hact] at this; exact absurd this (by decide)
        rw [hA.bufLS t, if_pos hp] at hl
        rw [hA.endS t, hcg]; simp [hp, hl]
      · rw [if_neg hp] at hb
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
        rw [hA.bufLS t, if_neg hp] at hl
        have hact := iA hb.1
        have hcg : A.cg.val t = false := by
          cases h : A.cg.val t
          · rfl
          · have := ((hA.cgDef t).1 h).1; rw [hact] at this; exact absurd this (by decide)
        rw [hA.endS t, hcg, iB hb.1 hl]
        simp only [Bool.false_eq_true, ite_false]
        split <;> rfl

/-- Every grant starts with an empty buffer. -/
theorem clean_at_grant (A : Arb dom w) (hA : A.Spec) (hS : A.S.OK) (g : Nat) (hg : A.cg.val g = true) :
    A.bufV.val g = false := by
  have hact : A.act.val g = false := ((hA.cgDef g).1 hg).1
  cases h : A.bufV.val g
  · rfl
  · rw [(buf_inv A hA hS g).1 h] at hact; exact absurd hact (by decide)

end Sparkle.IP.PQC.Proof.ArbInv

#print axioms Sparkle.IP.PQC.Proof.ArbInv.grant_origin
#print axioms Sparkle.IP.PQC.Proof.ArbInv.sel_req
#print axioms Sparkle.IP.PQC.Proof.ArbInv.req_of_own
#print axioms Sparkle.IP.PQC.Proof.ArbInv.buf_inv
#print axioms Sparkle.IP.PQC.Proof.ArbInv.clean_at_grant
