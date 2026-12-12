import Sparkle.Gaa.Lower

namespace Sparkle.Gaa.Lower

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa.Examples

/-- Lowering recipe, by hand (stage (b) choice): per rule `r` in schedule order,
`WILL_FIRE_r = guard_r ∧ ⋀_{q earlier, ¬compatible q r} ¬WILL_FIRE_q`; per register
`x`, `x <~ mux WILL_FIRE_r1 v_r1 (mux WILL_FIRE_r2 v_r2 … x)` over the rules writing `x`.
Comparisons are spelled `(BitVec.ult · ·) <$> a <*> b`, not `Signal.ult a b`: the
deep proof of `#verify_elab_deep` cannot see through the `Signal.ult` definition. -/
def gcdSig (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 16) :=
  circuit do
    let a ← Signal.reg 0#8
    let b ← Signal.reg 0#8
    let aS := (a : Signal defaultDomain (BitVec 8))
    let bS := (b : Signal defaultDomain (BitVec 8))
    let wfLoad := load
    let gSubA := ((BitVec.ult · ·) <$> bS <*> aS) &&& ~~~(bS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubA := gSubA &&& ~~~wfLoad
    let gSubB := ((BitVec.ule · ·) <$> aS <*> bS) &&& ~~~(aS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubB := gSubB &&& ~~~wfLoad &&& ~~~wfSubA
    a <~ Signal.mux wfLoad ia (Signal.mux wfSubA (aS - bS) aS)
    b <~ Signal.mux wfLoad ib (Signal.mux wfSubB (bS - aS) bS)
    return aS ++ bS

/-- The loop body `circuit do` produces for `gcdSig` (after `runCircuitH` unfolds). -/
def gcdBody (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (live : Signal defaultDomain (BitVec 8 × BitVec 8 × Unit)) :
    Signal defaultDomain (BitVec 8 × BitVec 8 × Unit) :=
  let aS : Signal defaultDomain (BitVec 8) := Signal.map Prod.fst live
  let bS : Signal defaultDomain (BitVec 8) := Signal.map Prod.fst (Signal.map Prod.snd live)
  let wfLoad := load
  let gSubA := ((BitVec.ult · ·) <$> bS <*> aS) &&& ~~~(bS === (Signal.pure 0#8 : Signal defaultDomain (BitVec 8)))
  let wfSubA := gSubA &&& ~~~wfLoad
  let gSubB := ((BitVec.ule · ·) <$> aS <*> bS) &&& ~~~(aS === (Signal.pure 0#8 : Signal defaultDomain (BitVec 8)))
  let wfSubB := gSubB &&& ~~~wfLoad &&& ~~~wfSubA
  bundle2
    (Signal.register 0#8 (Signal.mux wfLoad ia (Signal.mux wfSubA (aS - bS) aS)))
    (bundle2
      (Signal.register 0#8 (Signal.mux wfLoad ib (Signal.mux wfSubB (bS - aS) bS)))
      (Signal.pure ()))

/-- One cycle of the GCD circuit on values, with the circuit's own comparisons. -/
def gcdNext (ld : Bool) (xa xb a b : BitVec 8) : BitVec 8 × BitVec 8 :=
  let wfSubA := (BitVec.ult b a && !(b == 0#8)) && !ld
  let wfSubB := (BitVec.ule a b && !(a == 0#8)) && !ld && !wfSubA
  (if ld then xa else if wfSubA then a - b else a,
   if ld then xb else if wfSubB then b - a else b)

/-- Explicit recurrence of the GCD circuit's register pair. -/
def gcdRec (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Nat → BitVec 8 × BitVec 8
  | 0 => (0#8, 0#8)
  | t + 1 => gcdNext (load.val t) (ia.val t) (ib.val t) (gcdRec load ia ib t).1 (gcdRec load ia ib t).2

theorem gcdSig_val (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) :
    (gcdSig load ia ib).val t = (gcdRec load ia ib t).1 ++ (gcdRec load ia ib t).2 := by
  unfold gcdSig
  simp only [runCircuitH, packRegister]
  have key : ∀ t, (Signal.loop (gcdBody load ia ib)).val t =
      ((gcdRec load ia ib t).1, (gcdRec load ia ib t).2, ()) :=
    Sparkle.Verification.LoopProps.loop_iterate (gcdBody load ia ib) (0#8, 0#8, ())
      (fun t s =>
        let r := gcdNext (load.val t) (ia.val t) (ib.val t) s.1 s.2.1
        (r.1, r.2, ()))
      (fun t => ((gcdRec load ia ib t).1, (gcdRec load ia ib t).2, ()))
      (fun _ => rfl) (fun _ _ => rfl) rfl (fun t => rfl)
  show ((Signal.loop (gcdBody load ia ib)).val t).1 ++
    ((Signal.loop (gcdBody load ia ib)).val t).2.1 =
    (gcdRec load ia ib t).1 ++ (gcdRec load ia ib t).2
  rw [key]

/-! ## Spec side: closed form of `cycle gcdSched` -/

abbrev ra : Fin gcdΓ.length := ⟨0, by decide⟩
abbrev rb : Fin gcdΓ.length := ⟨1, by decide⟩
abbrev gi0 : Fin gcdΔ.length := ⟨0, by decide⟩
abbrev gi1 : Fin gcdΔ.length := ⟨1, by decide⟩
abbrev gi2 : Fin gcdΔ.length := ⟨2, by decide⟩

def ga (s : St gcdΓ) : BitVec 8 := s ra
def gb (s : St gcdΓ) : BitVec 8 := s rb
def gx0 (x : In gcdΔ) : BitVec 1 := x gi0
def gx1 (x : In gcdΔ) : BitVec 8 := x gi1
def gx2 (x : In gcdΔ) : BitVec 8 := x gi2

/-- What one GCD cycle computes, written with the rules' guards: `load` first,
then `subA`, then `subB`, the first enabled one wins. -/
def gcdSpec (ld : BitVec 1) (xa xb a b : BitVec 8) : BitVec 8 × BitVec 8 :=
  if ld = 1#1 then (xa, xb)
  else if b < a ∧ b ≠ 0#8 then (a - b, b)
  else if a ≤ b ∧ a ≠ 0#8 then (a, b - a)
  else (a, b)

theorem gcd_guard_load (s : St gcdΓ) (x : In gcdΔ) :
    gcdLoad.guardV s x = decide (gx0 x = 1#1) := rfl

theorem gcd_guard_subA (s : St gcdΓ) (x : In gcdΔ) :
    gcdSubA.guardV s x = decide (gb s < ga s ∧ gb s ≠ 0#8) := by
  simp only [gcdSubA, Rule.guardV, Rule.ofList, E.denote, gA, gB, ga, gb]
  by_cases h1 : s rb < s ra <;> by_cases h2 : s rb = 0#8 <;>
    simp only [h1, ite_true, ite_false] <;>
    simp only [h2, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, decide_false] <;> decide

theorem gcd_guard_subB (s : St gcdΓ) (x : In gcdΔ) :
    gcdSubB.guardV s x = decide (ga s ≤ gb s ∧ ga s ≠ 0#8) := by
  simp only [gcdSubB, Rule.guardV, Rule.ofList, E.denote, gA, gB, ga, gb]
  by_cases h1 : s ra ≤ s rb <;> by_cases h2 : s ra = 0#8 <;>
    simp only [h1, ite_true, ite_false] <;>
    simp only [h2, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, decide_false] <;> decide

theorem gcd_fired (s : St gcdΓ) (x : In gcdΔ) :
    fired gcdSched s x =
      if gcdLoad.guardV s x then [gcdLoad]
      else if gcdSubA.guardV s x then [gcdSubA]
      else if gcdSubB.guardV s x then [gcdSubB] else [] := by
  have hLA : compatible gcdLoad gcdSubA = false := by decide
  have hLB : compatible gcdLoad gcdSubB = false := by decide
  have hAB : compatible gcdSubA gcdSubB = false := by decide
  unfold fired gcdSched
  simp only [List.foldl]
  cases h1 : gcdLoad.guardV s x <;> cases h2 : gcdSubA.guardV s x <;>
    cases h3 : gcdSubB.guardV s x <;> simp [h1, h2, h3, hLA, hLB, hAB]

theorem gcd_cycle_a (s : St gcdΓ) (x : In gcdΔ) :
    cycle gcdSched s x ra = (gcdSpec (gx0 x) (gx1 x) (gx2 x) (ga s) (gb s)).1 := by
  have hl : gcdLoad.inW ra = true := by decide
  have ha : gcdSubA.inW ra = true := by decide
  have hb : gcdSubB.inW ra = false := by decide
  unfold cycle
  rw [gcd_fired]
  by_cases h1 : gx0 x = 1#1
  · have g1 : gcdLoad.guardV s x = true := by rw [gcd_guard_load]; exact decide_eq_true h1
    simp only [g1, h1, ite_true, List.find?, hl, gcdSpec]
    rfl
  · have g1 : gcdLoad.guardV s x = false := by rw [gcd_guard_load]; exact decide_eq_false h1
    by_cases h2 : gb s < ga s ∧ gb s ≠ 0#8
    · have g2 : gcdSubA.guardV s x = true := by rw [gcd_guard_subA]; exact decide_eq_true h2
      simp only [g1, g2, eq_false h1, eq_true h2, Bool.false_eq_true, ite_true, ite_false,
        List.find?, ha, gcdSpec]
      rfl
    · have g2 : gcdSubA.guardV s x = false := by rw [gcd_guard_subA]; exact decide_eq_false h2
      by_cases h3 : ga s ≤ gb s ∧ ga s ≠ 0#8
      · have g3 : gcdSubB.guardV s x = true := by rw [gcd_guard_subB]; exact decide_eq_true h3
        simp only [g1, g2, g3, eq_false h1, eq_false h2, eq_true h3, Bool.false_eq_true, ite_true,
          ite_false, List.find?, hb, gcdSpec]
        rfl
      · have g3 : gcdSubB.guardV s x = false := by rw [gcd_guard_subB]; exact decide_eq_false h3
        simp only [g1, g2, g3, eq_false h1, eq_false h2, eq_false h3, Bool.false_eq_true,
          ite_false, List.find?, gcdSpec]
        rfl

theorem gcd_cycle_b (s : St gcdΓ) (x : In gcdΔ) :
    cycle gcdSched s x rb = (gcdSpec (gx0 x) (gx1 x) (gx2 x) (ga s) (gb s)).2 := by
  have hl : gcdLoad.inW rb = true := by decide
  have ha : gcdSubA.inW rb = false := by decide
  have hb : gcdSubB.inW rb = true := by decide
  unfold cycle
  rw [gcd_fired]
  by_cases h1 : gx0 x = 1#1
  · have g1 : gcdLoad.guardV s x = true := by rw [gcd_guard_load]; exact decide_eq_true h1
    simp only [g1, h1, ite_true, List.find?, hl, gcdSpec]
    rfl
  · have g1 : gcdLoad.guardV s x = false := by rw [gcd_guard_load]; exact decide_eq_false h1
    by_cases h2 : gb s < ga s ∧ gb s ≠ 0#8
    · have g2 : gcdSubA.guardV s x = true := by rw [gcd_guard_subA]; exact decide_eq_true h2
      simp only [g1, g2, eq_false h1, eq_true h2, Bool.false_eq_true, ite_true, ite_false,
        List.find?, ha, gcdSpec]
      rfl
    · have g2 : gcdSubA.guardV s x = false := by rw [gcd_guard_subA]; exact decide_eq_false h2
      by_cases h3 : ga s ≤ gb s ∧ ga s ≠ 0#8
      · have g3 : gcdSubB.guardV s x = true := by rw [gcd_guard_subB]; exact decide_eq_true h3
        simp only [g1, g2, g3, eq_false h1, eq_false h2, eq_true h3, Bool.false_eq_true, ite_true,
          ite_false, List.find?, hb, gcdSpec]
        rfl
      · have g3 : gcdSubB.guardV s x = false := by rw [gcd_guard_subB]; exact decide_eq_false h3
        simp only [g1, g2, g3, eq_false h1, eq_false h2, eq_false h3, Bool.false_eq_true,
          ite_false, List.find?, gcdSpec]
        rfl

/-! ## T4 for the GCD -/

theorem gcdNext_eq_spec (ld : Bool) (xa xb a b : BitVec 8) :
    gcdNext ld xa xb a b = gcdSpec (bitOf ld) xa xb a b := by
  cases ld <;>
    simp [gcdNext, gcdSpec, bitOf, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]
  by_cases hb : b = 0#8 <;> by_cases ha : a = 0#8 <;> by_cases h1 : b.toNat < a.toNat <;>
    by_cases h2 : a.toNat ≤ b.toNat <;> simp [h1, h2, ha, hb] <;> first | omega | (by_cases hz : a.toNat = 0 <;> simp [hz]) | (by_cases hz : b.toNat = 0 <;> simp [hz])

theorem append_extract_hi (a b : BitVec 8) : (a ++ b).extractLsb' 8 8 = a := by
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem append_extract_lo (a b : BitVec 8) : (a ++ b).extractLsb' 0 8 = b := by
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append]
  simp [hi]

/-- The per-cycle input valuation of the GCD circuit. -/
def gcdIn (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) : In gcdΔ := fun j =>
  match j with
  | ⟨0, _⟩ => bitOf (load.val t)
  | ⟨1, _⟩ => ia.val t
  | ⟨2, _⟩ => ib.val t

/-- Register tuple of the GCD circuit at cycle `t`, read off its output `a ++ b`. -/
def gcdState (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) : St gcdΓ := fun i =>
  match i with
  | ⟨0, _⟩ => ((gcdSig load ia ib).val t).extractLsb' 8 8
  | ⟨1, _⟩ => ((gcdSig load ia ib).val t).extractLsb' 0 8

theorem gcdΓ_fin (i : Fin gcdΓ.length) : i = ra ∨ i = rb := by
  obtain ⟨k, hk⟩ := i
  have : k = 0 ∨ k = 1 := by simp [gcdΓ] at hk; omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gcdState_a (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) : ga (gcdState load ia ib t) = (gcdRec load ia ib t).1 := by
  show ((gcdSig load ia ib).val t).extractLsb' 8 8 = _
  rw [gcdSig_val, append_extract_hi]

theorem gcdState_b (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) : gb (gcdState load ia ib t) = (gcdRec load ia ib t).2 := by
  show ((gcdSig load ia ib).val t).extractLsb' 0 8 = _
  rw [gcdSig_val, append_extract_lo]

/-- **T4 statement for the GCD.**  As `CounterT4`; the output is `a ++ b` (`gcdOut`). -/
def GcdT4 (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) : Prop :=
    gcdState load ia ib 0 = gcdInit ∧
    (∀ t, gcdState load ia ib (t + 1) =
      cycle gcdSched (gcdState load ia ib t) (gcdIn load ia ib t)) ∧
    (∀ t, fired gcdSched (gcdState load ia ib t) (gcdIn load ia ib t) = [] →
      gcdState load ia ib (t + 1) = gcdState load ia ib t) ∧
    (∀ t, (gcdSig load ia ib).val t =
      gcdOut.denote (gcdState load ia ib t) (gcdIn load ia ib t))

theorem gcd_T4 (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    GcdT4 load ia ib := by
  unfold GcdT4
  have hstep : ∀ t, gcdState load ia ib (t + 1) =
      cycle gcdSched (gcdState load ia ib t) (gcdIn load ia ib t) := by
    intro t
    have hr : gcdRec load ia ib (t + 1) =
        gcdSpec (bitOf (load.val t)) (ia.val t) (ib.val t)
          (gcdRec load ia ib t).1 (gcdRec load ia ib t).2 := by
      show gcdNext _ _ _ _ _ = _
      rw [gcdNext_eq_spec]
    funext i
    rcases gcdΓ_fin i with rfl | rfl
    · rw [gcd_cycle_a]
      show ga (gcdState load ia ib (t + 1)) = _
      rw [gcdState_a, hr, gcdState_a, gcdState_b]
      rfl
    · rw [gcd_cycle_b]
      show gb (gcdState load ia ib (t + 1)) = _
      rw [gcdState_b, hr, gcdState_a, gcdState_b]
      rfl
  refine ⟨?_, hstep, ?_, ?_⟩
  · funext i
    rcases gcdΓ_fin i with rfl | rfl
    · exact (gcdState_a load ia ib 0)
    · exact (gcdState_b load ia ib 0)
  · intro t h
    rw [hstep, fired_nil_hold _ _ _ h]
  · intro t
    show (gcdSig load ia ib).val t = ga (gcdState load ia ib t) ++ gb (gcdState load ia ib t)
    rw [gcdState_a, gcdState_b, gcdSig_val]

end Sparkle.Gaa.Lower
