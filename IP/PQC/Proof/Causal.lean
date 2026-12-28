/-
  IP.PQC.Proof.Causal — causality of Sparkle signal terms, proved compositionally over the ELABORATED terms
  (notes/pqc/shared-sponge.md, section 15).

  `J dom R α a b` : the signals `a` and `b` agree at every cycle `t` with `R t`. A context `R` is a monotone
  (downward closed) predicate on cycles; "the inputs agree up to t" is such a context, and "the output agrees at t"
  is then `J`. The rules:
  * `J_refl`, `J_imp` (a stronger context), and `J_ap` (pointwise application): the walker writes a signal
    `⟨fun t => body⟩` whose body reads other signals only at the same cycle `t` as `ap (.. (ap (pure G) X1) ..) Xn`
    (the generic POINTWISE rule), so it agrees where `X1 .. Xn` agree;
  * `J_reg` : `Signal.register i a` agrees at `t` if `a` agrees at `t - 1` (context shift `Sh`);
  * `J_loop`: `Signal.loop N` agrees where the inputs agree, if the body `N` is causal in the inputs and strictly
    causal in its own state (context `RL R l1 l2`: the inputs agree and the states agree strictly before);
  * `J_memory`, `J_memoryComboRead`, `J_memoryWithInit`: the memory primitives (the contents at `t` depend on the
    write port strictly before `t`).
  No axiom, no `sorry`. The walker (IP/PQC/Proof/CausalWalk.lean) is a meta program that BUILDS the proof term from these
  lemmas by reading the elaborated definitions (`circuit do` = `runCircuitH`, a `Signal.loop` of registers); every
  term it builds is checked by the kernel when the declaration is added (nothing is trusted from the walker). One
  lemma is generated per hardware definition (`#causal_lemma`), and reused at each instance.
-/
import Sparkle

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.Causal

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal

/-! ## 1. The relation and its rules -/

/-- `a` and `b` agree at every cycle `t` with `R t`. -/
def J (dom : DomainConfig) (R : Nat → Prop) (α : Type) (a b : Signal dom α) : Prop :=
  ∀ t, R t → a.val t = b.val t

/-- A context: downward closed. -/
def Mono (R : Nat → Prop) : Prop := ∀ t i, i ≤ t → R t → R i

/-- The context one cycle later (inside a register). -/
def Sh (R : Nat → Prop) : Nat → Prop := fun t => R (t + 1)

/-- The context of a loop body: the outer context and the loop states agree strictly before `t`. -/
def RL (dom : DomainConfig) (R : Nat → Prop) (σ : Type) (l1 l2 : Signal dom σ) : Nat → Prop :=
  fun t => R t ∧ ∀ i, i < t → l1.val i = l2.val i

theorem mono_true : Mono (fun _ => True) := fun _ _ _ _ => trivial

theorem mono_sh (R : Nat → Prop) (h : Mono R) : Mono (Sh R) :=
  fun t i hi hr => h (t + 1) (i + 1) (by omega) hr

theorem mono_RL (dom : DomainConfig) (R : Nat → Prop) (σ : Type) (l1 l2 : Signal dom σ) (h : Mono R) :
    Mono (RL dom R σ l1 l2) :=
  fun t i hi hr => ⟨h t i hi hr.1, fun j hj => hr.2 j (by omega)⟩

theorem imp_sh (R : Nat → Prop) (h : Mono R) : ∀ t, Sh R t → R t :=
  fun t hr => h (t + 1) t (by omega) hr

theorem imp_RL (dom : DomainConfig) (R : Nat → Prop) (σ : Type) (l1 l2 : Signal dom σ) :
    ∀ t, RL dom R σ l1 l2 t → R t :=
  fun t hr => hr.1

theorem imp_trans (R1 R2 R3 : Nat → Prop) (h12 : ∀ t, R1 t → R2 t) (h23 : ∀ t, R2 t → R3 t) :
    ∀ t, R1 t → R3 t :=
  fun t h => h23 t (h12 t h)

theorem J_imp (dom : DomainConfig) (R R' : Nat → Prop) (α : Type) (a b : Signal dom α)
    (h : ∀ t, R' t → R t) (hab : J dom R α a b) : J dom R' α a b :=
  fun t hr => hab t (h t hr)

theorem J_refl (dom : DomainConfig) (R : Nat → Prop) (α : Type) (a : Signal dom α) : J dom R α a a :=
  fun _ _ => rfl

theorem J_atomRL (dom : DomainConfig) (R : Nat → Prop) (σ : Type) (l1 l2 : Signal dom σ) :
    J dom (Sh (RL dom R σ l1 l2)) σ l1 l2 :=
  fun t hr => hr.2 t (Nat.lt_succ_self t)

theorem J_reg (dom : DomainConfig) (R : Nat → Prop) (α : Type) (i : α) (a1 a2 : Signal dom α)
    (h : J dom (Sh R) α a1 a2) : J dom R α (Signal.register i a1) (Signal.register i a2)
  | 0, _ => rfl
  | t + 1, hr => h t hr

theorem J_loop (dom : DomainConfig) (σ : Type) (inst : Inhabited σ) (R : Nat → Prop) (hR : Mono R)
    (N1 N2 : Signal dom σ → Signal dom σ)
    (h : ∀ l1 l2 : Signal dom σ, J dom (RL dom R σ l1 l2) σ (N1 l1) (N2 l2)) :
    J dom R σ (@Signal.loop dom σ inst N1) (@Signal.loop dom σ inst N2) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro hr
    show Signal.loopGo N1 t = Signal.loopGo N2 t
    rw [Signal.loopGo_eq, Signal.loopGo_eq]
    apply h _ _ t
    refine ⟨hr, fun i hi => ?_⟩
    show (if i < t then Signal.loopGo N1 i else default) = (if i < t then Signal.loopGo N2 i else default)
    rw [if_pos hi, if_pos hi]
    exact ih i hi (hR t i (Nat.le_of_lt hi) hr)

theorem memState_congr {dom : DomainConfig} {aw dw : Nat} (init : BitVec aw → BitVec dw)
    (wa1 wa2 : Signal dom (BitVec aw)) (wd1 wd2 : Signal dom (BitVec dw)) (we1 we2 : Signal dom Bool) (n : Nat)
    (h : ∀ i, i < n → wa1.val i = wa2.val i ∧ wd1.val i = wd2.val i ∧ we1.val i = we2.val i) :
    Signal.memState init wa1 wd1 we1 n = Signal.memState init wa2 wd2 we2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext addr
    rw [Signal.memState_succ, Signal.memState_succ, ih (fun i hi => h i (by omega))]
    obtain ⟨h1, h2, h3⟩ := h n (by omega)
    rw [h1, h2, h3]

theorem J_memory (dom : DomainConfig) (aw dw : Nat) (R : Nat → Prop) (hR : Mono R)
    (wa1 wa2 : Signal dom (BitVec aw)) (wd1 wd2 : Signal dom (BitVec dw)) (we1 we2 : Signal dom Bool)
    (ra1 ra2 : Signal dom (BitVec aw))
    (ha : J dom (Sh R) _ wa1 wa2) (hd : J dom (Sh R) _ wd1 wd2) (he : J dom (Sh R) _ we1 we2)
    (hr : J dom (Sh R) _ ra1 ra2) :
    J dom R _ (Signal.memory wa1 wd1 we1 ra1) (Signal.memory wa2 wd2 we2 ra2)
  | 0, _ => rfl
  | n + 1, hn => by
    rw [Signal.memory_val_succ, Signal.memory_val_succ, hr n hn]
    rw [memState_congr _ wa1 wa2 wd1 wd2 we1 we2 n (fun i hi =>
      ⟨ha i (hR _ _ (by omega) hn), hd i (hR _ _ (by omega) hn), he i (hR _ _ (by omega) hn)⟩)]

theorem J_memoryComboRead (dom : DomainConfig) (aw dw : Nat) (R : Nat → Prop) (hR : Mono R)
    (wa1 wa2 : Signal dom (BitVec aw)) (wd1 wd2 : Signal dom (BitVec dw)) (we1 we2 : Signal dom Bool)
    (ra1 ra2 : Signal dom (BitVec aw))
    (ha : J dom (Sh R) _ wa1 wa2) (hd : J dom (Sh R) _ wd1 wd2) (he : J dom (Sh R) _ we1 we2)
    (hr : J dom R _ ra1 ra2) :
    J dom R _ (Signal.memoryComboRead wa1 wd1 we1 ra1) (Signal.memoryComboRead wa2 wd2 we2 ra2) := by
  intro t ht
  rw [Signal.memoryComboRead_val, Signal.memoryComboRead_val, hr t ht]
  rw [memState_congr _ wa1 wa2 wd1 wd2 we1 we2 t (fun i hi =>
    ⟨ha i (hR _ _ (by omega) ht), hd i (hR _ _ (by omega) ht), he i (hR _ _ (by omega) ht)⟩)]

theorem J_memoryWithInit (dom : DomainConfig) (aw dw : Nat) (R : Nat → Prop) (hR : Mono R)
    (init : BitVec aw → BitVec dw)
    (wa1 wa2 : Signal dom (BitVec aw)) (wd1 wd2 : Signal dom (BitVec dw)) (we1 we2 : Signal dom Bool)
    (ra1 ra2 : Signal dom (BitVec aw))
    (ha : J dom (Sh R) _ wa1 wa2) (hd : J dom (Sh R) _ wd1 wd2) (he : J dom (Sh R) _ we1 we2)
    (hr : J dom R _ ra1 ra2) :
    J dom R _ (Signal.memoryWithInit init wa1 wd1 we1 ra1) (Signal.memoryWithInit init wa2 wd2 we2 ra2)
  | 0, h0 => by
    show init (ra1.val 0) = init (ra2.val 0)
    rw [hr 0 h0]
  | n + 1, hn => by
    rw [Signal.memoryWithInit_val_succ, Signal.memoryWithInit_val_succ, hr n (hR _ _ (by omega) hn)]
    rw [memState_congr _ wa1 wa2 wd1 wd2 we1 we2 n (fun i hi =>
      ⟨ha i (hR _ _ (by omega) hn), hd i (hR _ _ (by omega) hn), he i (hR _ _ (by omega) hn)⟩)]


/-- Pointwise application: the building block of the generic pointwise rule (a signal `⟨fun t => G (X1.val t) ..⟩` is
    `ap (.. (ap (pure G) X1) ..) Xn`). -/
theorem J_ap (dom : DomainConfig) (R : Nat → Prop) (α β : Type) (f1 f2 : Signal dom (α → β)) (a1 a2 : Signal dom α)
    (hf : J dom R (α → β) f1 f2) (ha : J dom R α a1 a2) : J dom R β (Signal.ap f1 a1) (Signal.ap f2 a2) := by
  intro t hr
  show f1.val t (a1.val t) = f2.val t (a2.val t)
  rw [hf t hr, ha t hr]

/-- The cycle counter (for pointwise bodies that read the cycle number itself). -/
def tsig (dom : DomainConfig) : Signal dom Nat := ⟨fun t => t⟩

/-- A loop body that agrees whenever its two arguments agree strictly before (with the trivial outer context) is
    strictly causal in the sense of `Sparkle.Verification.LoopProps.StrictlyCausal`. -/
theorem strict_of_J (dom : DomainConfig) (σ : Type) (N : Signal dom σ → Signal dom σ)
    (h : ∀ s1 s2 : Signal dom σ, J dom (RL dom (fun _ => True) σ s1 s2) σ (N s1) (N s2)) :
    ∀ (s1 s2 : Signal dom σ) (t : Nat), (∀ i, i < t → s1.val i = s2.val i) → (N s1).val t = (N s2).val t :=
  fun s1 s2 t hag => h s1 s2 t ⟨trivial, hag⟩

end Sparkle.IP.PQC.Proof.Causal
