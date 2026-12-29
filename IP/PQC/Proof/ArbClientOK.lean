/-
  IP.PQC.Proof.ArbClientOK — the arbiter slice satisfies the common client contract (notes/pqc/shared-sponge.md,
  section 15.5): if the SHARED sponge satisfies `Svc.OK` and `SvcOrdered` (the same clauses as asked of a dedicated
  sponge, IP/PQC/Proof/ClientContract.lean), then every request of client `k = sel g` granted at `g` and answered by
  the sponge's first `done` at `d` is a `ClientOK` window `g+1 .. d` of client `k`'s port (`rdy k`, `ov k`, the
  sponge's `outByte`, `dn k`), with the `ds`/`len` the client held at the grant.
  So "the same contract on both sides" is meaningful: the dedicated side is `svc_clientOK`, the shared side is this.
-/
import IP.PQC.Proof.ClientContract

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ArbClientOK

open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : Sparkle.Core.Domain.DomainConfig} {w : Nat}

theorem acc_mem {α : Type} (p : Nat → Bool) (v : Nat → α) (a : Nat) (x : α) :
    ∀ n, x ∈ acc p v a n → ∃ k, k < n ∧ p (a + k) = true ∧ v (a + k) = x := by
  intro n
  induction n with
  | zero => intro h; simp [acc] at h
  | succ n ih =>
    intro h
    rw [acc_succ, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, hk, h1, h2⟩ := ih h; exact ⟨k, by omega, h1, h2⟩
    · by_cases hp : p (a + n) = true
      · rw [if_pos hp, List.mem_singleton] at h; exact ⟨n, by omega, hp, h.symm⟩
      · rw [if_neg hp] at h; simp at h

theorem mem_acc {α : Type} (p : Nat → Bool) (v : Nat → α) (a k : Nat) (hp : p (a + k) = true) :
    ∀ n, k < n → v (a + k) ∈ acc p v a n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [acc_succ, List.mem_append]
    by_cases hk : k < n
    · exact Or.inl (ih hk)
    · have : k = n := by omega
      subst this; right; rw [if_pos hp]; simp

/-- The port of client `k` of the arbiter. -/
def cPort (A : Arb dom w) (k : BitVec w) : Port :=
  ⟨fun t => (A.cInValid k).val t, fun t => (A.cInByte k).val t, fun t => (A.cInLast k).val t, fun t => A.rdy k t,
   fun t => A.ov k t, fun t => A.S.outByte.val t, fun t => A.dn k t⟩

theorem cPort_ins (A : Arb dom w) (k : BitVec w) (a n : Nat) : (cPort A k).ins a n = A.cIns k a n :=
  acc_congr _ _ _ _ a n (fun j _ => ⟨Bool.and_comm _ _, fun _ => rfl⟩)

/-- THE ARBITER SLICE SATISFIES THE CLIENT CONTRACT (see the header). -/
theorem arb_clientOK (A : Arb dom w) (hA : A.Spec) (hS : A.S.OK) (hO : SvcOrdered A.S)
    (g d : Nat) (hg : A.cg.val g = true) (hclean : A.bufV.val g = false) (hge : g + 1 ≤ d)
    (hd : A.S.done.val d = true) (hfirst : ∀ t, g + 1 ≤ t → t < d → A.S.done.val t = false) :
    ClientOK (cPort A (A.sel.val g)) A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (g + 1) d := by
  have hwin := window hA hS g d hg hfirst
  have hown : ∀ t, g + 1 ≤ t → t ≤ d → A.own_ (A.sel.val g) t = true := by
    intro t h1 h2
    obtain ⟨ha, ho⟩ := hwin (t - (g + 1)) (by omega)
    rw [show g + 1 + (t - (g + 1)) = t by omega] at ha ho
    simp [own_, ha, ho]
  have hact : ∀ t, g + 1 ≤ t → t ≤ d → A.act.val t = true ∧ A.own.val t = A.sel.val g := by
    intro t h1 h2
    have := hwin (t - (g + 1)) (by omega)
    rwa [show g + 1 + (t - (g + 1)) = t by omega] at this
  have hcg : ∀ t, g + 1 ≤ t → t ≤ d → A.cg.val t = false := by
    intro t h1 h2
    cases h : A.cg.val t
    · rfl
    · have := ((hA.cgDef t).1 h).1; rw [(hact t h1 h2).1] at this; exact absurd this (by decide)
  have hstart : A.S.start.val (g + 1) = true := by rw [hA.wStart, hA.stRS]; exact hg
  have hidle : A.S.busy (g + 1) = false := ((inv hA hS (g + 1)).2.1 (by rw [← hA.wStart]; exact hstart)).2
  refine { le := hge, done := ?_, first := ?_, func := ?_, ordered := ?_, doneByte := ?_, afterLast := ?_ }
  · show A.dn _ d = true
    simp [dn, hown d hge (Nat.le_refl d), hd]
  · intro t h1 h2
    show A.dn _ t = false
    simp [dn, hfirst t h1 h2]
  · intro hwf
    rw [cPort_ins] at hwf ⊢
    rw [show d + 1 - (g + 1) = d - g by omega] at hwf ⊢
    exact (transparency hA hS g d hg hclean hge hd hfirst hwf).1
  · intro u h1 h2 hu
    have hov : A.S.outValid.val u = true := by
      simp only [cPort, ov, Bool.and_eq_true] at hu; exact hu.2
    obtain ⟨v, hv1, hv2, hv3⟩ := hO.ordered (g + 1) u hstart hidle h1
      (fun t a b => hfirst t a (by omega)) hov
    -- the sponge accepted the pair flagged last at v: the client had it accepted at a cycle c ≤ v
    have hmem : (A.S.inB.val v, A.S.inL.val v) ∈ A.S.ins (g + 1) (v - g) := by
      have := mem_acc (fun t => A.S.inV.val t && A.S.inReady.val t) (fun t => (A.S.inB.val t, A.S.inL.val t))
        (g + 1) (v - (g + 1)) (by rw [show g + 1 + (v - (g + 1)) = v by omega]; simp only [Bool.and_eq_true] at hv3 ⊢; exact hv3.1) (v - g) (by omega)
      rwa [show g + 1 + (v - (g + 1)) = v by omega] at this
    have hbi := buffer_inv hA hS g d hg hclean hfirst (v - g) (by omega)
    have hmemc : (A.S.inB.val v, A.S.inL.val v) ∈ A.cIns (A.sel.val g) (g + 1) (v - g) := by
      rw [hbi]; exact List.mem_append_left _ hmem
    obtain ⟨c, hc, hp, hvv⟩ := acc_mem _ _ _ _ (v - g) hmemc
    refine ⟨g + 1 + c, by omega, by omega, ?_⟩
    have hL : (A.cInLast (A.sel.val g)).val (g + 1 + c) = true := by
      have := congrArg Prod.snd hvv; simp only at this; rw [this]
      simp only [Bool.and_eq_true] at hv3; exact hv3.2
    simp only [Port.accLast, cPort]
    simp only [Bool.and_eq_true] at hp
    simp [hp.1, hp.2, hL]
  · show A.ov _ d = true
    simp [ov, hown d hge (Nat.le_refl d), hO.doneByte d hd]
  · intro v u h1 h2 h3 hv
    simp only [Port.accLast, cPort, Bool.and_eq_true] at hv
    obtain ⟨⟨hiv, hrv⟩, hlv⟩ := hv
    -- `endR` is set after the accepted last pair and stays set until `d`
    have hpush : A.pushV v = true := by
      simp only [rdy, own_, Bool.and_eq_true, decide_eq_true_eq] at hrv
      obtain ⟨⟨⟨⟨ha, ho⟩, hstd⟩, hend⟩, hsh⟩ := hrv
      simp [pushV, ha, ho, hstd, hend, hsh, hiv]
    have hendT : ∀ t, v + 1 ≤ t → t ≤ d → A.endR.val t = true := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ t ih =>
        rw [hA.endS t, if_neg (by rw [hcg t (by omega) (by omega)]; simp)]
        by_cases htv : t = v
        · subst htv
          have hown' := (hact t (by omega) (by omega)).2
          rw [if_pos (by simp [hpush, hown', hlv])]
        · rw [ih (by omega) (by omega)]; split <;> rfl
    show ((A.cInValid _).val u && A.rdy _ u) = false
    simp [rdy, hendT u (by omega) h3]

end Sparkle.IP.PQC.Proof.ArbClientOK

#print axioms Sparkle.IP.PQC.Proof.ArbClientOK.arb_clientOK
