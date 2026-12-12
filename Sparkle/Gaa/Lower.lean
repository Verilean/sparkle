import Sparkle.Gaa.Examples
import Sparkle.Gaa.Theorems
import Sparkle.Core.CircuitDo
import Sparkle.Verification.LoopProps

namespace Sparkle.Gaa.Lower

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core

def counterSig (inc dec : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let cnt ← Signal.reg 0#8
    let wfUp := inc
    let wfDown := dec &&& ~~~wfUp
    cnt <~ Signal.mux wfUp (cnt + 1#8) (Signal.mux wfDown (cnt - 1#8) cnt)
    return cnt


/-- The loop body `circuit do` produces for `counterSig` (after `runCircuitH` unfolds). -/
def counterBody (inc dec : Signal defaultDomain Bool)
    (live : Signal defaultDomain (BitVec 8 × Unit)) : Signal defaultDomain (BitVec 8 × Unit) :=
  bundle2
    (Signal.register (0#8)
      (inc.mux (Signal.map Prod.fst live + (Signal.pure 1#8 : Signal defaultDomain (BitVec 8)))
        ((dec &&& ~~~inc).mux (Signal.map Prod.fst live - (Signal.pure 1#8 : Signal defaultDomain (BitVec 8)))
          (Signal.map Prod.fst live))))
    (Signal.pure ())

/-- Explicit recurrence of the counter circuit. -/
def counterRec (inc dec : Signal defaultDomain Bool) : Nat → BitVec 8
  | 0 => 0#8
  | t + 1 =>
    if inc.val t then counterRec inc dec t + 1#8
    else if dec.val t && !inc.val t then counterRec inc dec t - 1#8
    else counterRec inc dec t

theorem counterSig_val (inc dec : Signal defaultDomain Bool) (t : Nat) :
    (counterSig inc dec).val t = counterRec inc dec t := by
  unfold counterSig
  simp only [runCircuitH, packRegister]
  have key : ∀ t, (Signal.loop (counterBody inc dec)).val t = (counterRec inc dec t, ()) :=
    Sparkle.Verification.LoopProps.loop_iterate (counterBody inc dec) (0#8, ())
      (fun t s => (if inc.val t then s.1 + 1#8
        else if dec.val t && !inc.val t then s.1 - 1#8 else s.1, ()))
      (fun t => (counterRec inc dec t, ())) (fun _ => rfl) (fun _ _ => rfl) rfl
      (fun t => by simp [counterRec])
  exact congrArg Prod.fst (key t)

/-! ## T4 for the counter -/

open Sparkle.Gaa.Examples

/-- The per-cycle input valuation of the counter: the two Bool signals as 1-bit values. -/
def bitOf (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

def counterIn (inc dec : Signal defaultDomain Bool) (t : Nat) : In counterΔ := fun j =>
  match j with
  | ⟨0, _⟩ => bitOf (inc.val t)
  | ⟨1, _⟩ => bitOf (dec.val t)

/-- Closed form of one counter cycle: `up` has priority over `down`. -/
def counterNext (c : BitVec 8) (inc dec : BitVec 1) : BitVec 8 :=
  if inc = 1#1 then c + 1#8 else if dec = 1#1 then c - 1#8 else c

/-- The only register. -/
abbrev r0 : Fin counterΓ.length := ⟨0, by decide⟩
def cnt0 (s : St counterΓ) : BitVec 8 := s r0
abbrev i0 : Fin counterΔ.length := ⟨0, by decide⟩
abbrev i1 : Fin counterΔ.length := ⟨1, by decide⟩

theorem counter_guard_up (s : St counterΓ) (x : In counterΔ) :
    counterUp.guardV s x = decide (x i0 = 1#1) := rfl

theorem counter_guard_down (s : St counterΓ) (x : In counterΔ) :
    counterDown.guardV s x = decide (x i1 = 1#1) := rfl

theorem counter_body_up (s : St counterΓ) (x : In counterΔ) :
    counterUp.body s x r0 = cnt0 s + 1#8 := rfl

theorem counter_body_down (s : St counterΓ) (x : In counterΔ) :
    counterDown.body s x r0 = cnt0 s - 1#8 := rfl

theorem counter_fired (s : St counterΓ) (x : In counterΔ) :
    fired counterSched s x =
      if counterUp.guardV s x then [counterUp]
      else if counterDown.guardV s x then [counterDown] else [] := by
  have hc : compatible counterUp counterDown = false := by decide
  unfold fired counterSched
  simp only [List.foldl]
  cases h1 : counterUp.guardV s x <;> cases h2 : counterDown.guardV s x <;>
    simp [h1, h2, hc]

theorem counter_cycle (s : St counterΓ) (x : In counterΔ) :
    cycle counterSched s x r0 =
      counterNext (cnt0 s) (x i0) (x i1) := by
  have hwu : counterUp.inW r0 = true := by decide
  have hwd : counterDown.inW r0 = true := by decide
  unfold cycle
  rw [counter_fired]
  by_cases h1 : x i0 = 1#1
  · simp only [counter_guard_up, decide_eq_true_eq, h1, ite_true, List.find?, hwu,
      counter_body_up, counterNext, cnt0]
  · by_cases h2 : x i1 = 1#1
    · simp only [counter_guard_up, counter_guard_down, decide_eq_true_eq, h1, h2, ite_true,
        ite_false, List.find?, hwd, counter_body_down, counterNext, cnt0]
    · simp only [counter_guard_up, counter_guard_down, decide_eq_true_eq, h1, h2, ite_false,
        List.find?, counterNext, cnt0]

/-- Register tuple of the counter circuit at cycle `t`. -/
def counterState (inc dec : Signal defaultDomain Bool) (t : Nat) : St counterΓ :=
  fun i => match i with | ⟨0, _⟩ => (counterSig inc dec).val t

theorem counterΓ_fin (i : Fin counterΓ.length) : i = r0 := by
  obtain ⟨k, hk⟩ := i
  have : k = 0 := by simp [counterΓ] at hk; omega
  subst this; rfl

theorem fired_nil_hold (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ)
    (h : fired sched s x = []) : cycle sched s x = s := by
  funext i
  simp [cycle, h]

/-- **T4 statement for the counter.**  The register tuple of the generated Signal is
the stage (a) `cycle` iterate of `counterSched` from `counterInit`; every register
holds when no rule fires; the output at cycle `t` is the return expression `cntE` on
the state and input of cycle `t`. -/
def CounterT4 (inc dec : Signal defaultDomain Bool) : Prop :=
    counterState inc dec 0 = counterInit ∧
    (∀ t, counterState inc dec (t + 1) =
      cycle counterSched (counterState inc dec t) (counterIn inc dec t)) ∧
    (∀ t, fired counterSched (counterState inc dec t) (counterIn inc dec t) = [] →
      counterState inc dec (t + 1) = counterState inc dec t) ∧
    (∀ t, (counterSig inc dec).val t =
      cntE.denote (counterState inc dec t) (counterIn inc dec t))

theorem counter_T4 (inc dec : Signal defaultDomain Bool) : CounterT4 inc dec := by
  unfold CounterT4
  have hstep : ∀ t, counterState inc dec (t + 1) =
      cycle counterSched (counterState inc dec t) (counterIn inc dec t) := by
    intro t
    funext i
    rw [counterΓ_fin i, counter_cycle]
    show (counterSig inc dec).val (t + 1) = _
    rw [counterSig_val]
    simp only [counterRec, counterNext, counterIn, cnt0, counterState, bitOf, counterSig_val]
    cases inc.val t <;> cases dec.val t <;> simp [i0, i1, r0]
  refine ⟨?_, hstep, ?_, ?_⟩
  · funext i
    rw [counterΓ_fin i]
    show (counterSig inc dec).val 0 = _
    rw [counterSig_val]; rfl
  · intro t h
    rw [hstep, fired_nil_hold _ _ _ h]
  · intro t
    rfl

end Sparkle.Gaa.Lower
