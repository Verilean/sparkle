import Sparkle.Gaa.Invariants
import Sparkle.Gaa.AxiomCheck

namespace Tests.Gaa.InvTest

open Sparkle.Gaa Sparkle.Gaa.Examples

#gaa_assert_axioms trace_inv
#gaa_assert_axioms trace_inv_interval
#gaa_assert_axioms T3_sub
#gaa_assert_axioms gcd_kept
#gaa_assert_axioms gcd_correct
#gaa_assert_axioms gcd_step_decreases
#gaa_assert_axioms gcd_latency

/-- Input stream: load 48 and 18 at cycle 0, then `load` low. -/
def xs (t : Nat) : In gcdΔ := fun j =>
  match j with
  | ⟨0, _⟩ => if t = 0 then 1#1 else 0#1
  | ⟨1, _⟩ => 48#8
  | ⟨2, _⟩ => 18#8

/-- A state from its two register values (forces them, so the run is linear). -/
def mkSt (a b : BitVec 8) : St gcdΓ := fun i =>
  match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨n + 2, h⟩ => absurd h (by simp [gcdΓ])

/-- The register pair at cycle `t`; the `match` forces each cycle once, so the
run is linear (the state as a function of `St` would re-evaluate its history). -/
def runV : Nat → BitVec 8 × BitVec 8
  | 0 => (0#8, 0#8)
  | t + 1 =>
    match runV t with
    | (a, b) =>
      let s' := cycle gcdSched (mkSt a b) (xs t)
      (s' ⟨0, by decide⟩, s' ⟨1, by decide⟩)

def stOf (t : Nat) : St gcdΓ := mkSt (runV t).1 (runV t).2

theorem stOf_zero : stOf 0 = gcdInit := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨n + 2, h⟩ => exact absurd h (by simp [gcdΓ])

/-- The concrete stream is a trace of `gcdSched`, so the theorems apply to it. -/
theorem stOf_trace : IsTrace gcdSched xs stOf := by
  intro t
  funext i
  match i with
  | ⟨0, _⟩ => simp only [stOf, runV, mkSt]
  | ⟨1, _⟩ => simp only [stOf, runV, mkSt]
  | ⟨n + 2, h⟩ => exact absurd h (by simp [gcdΓ])

/-- `(a, b)` at cycle `t`. -/
def ab (t : Nat) : Nat × Nat := (regA (stOf t), regB (stOf t))

-- spec-level run: loaded, then subtract until one register is 0, holding gcd 6
#guard (List.range 12).map ab ==
  [(0,0), (48,18), (30,18), (12,18), (12,6), (6,6), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)]

#eval (List.range 8).map ab

-- the theorems' conclusions on this stream
theorem sample_kept : Nat.gcd (regA (stOf 6)) (regB (stOf 6)) = Nat.gcd 48 18 :=
  gcd_kept xs stOf stOf_trace 0 rfl 6 (by decide)
    (fun u h1 h2 => by simp [xs, inLoad]; omega)

/-- At cycle 6 no sub rule is enabled; one register is 0 and the other is the gcd. -/
theorem sample_correct :
    (regA (stOf 6) = 0 ∨ regB (stOf 6) = 0) ∧ regA (stOf 6) + regB (stOf 6) = Nat.gcd 48 18 :=
  gcd_correct xs stOf stOf_trace 0 rfl 6 (by decide)
    (fun u h1 h2 => by simp [xs, inLoad]; omega) (by decide) (by decide)

#gaa_assert_axioms sample_kept
#gaa_assert_axioms sample_correct
#guard (ab 6).1 + (ab 6).2 == Nat.gcd 48 18

end Tests.Gaa.InvTest
