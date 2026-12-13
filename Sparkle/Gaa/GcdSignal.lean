import Sparkle.Gaa.GenExamples
import Sparkle.Gaa.Invariants

/-!
  Transfer of the GCD invariants (`Invariants.lean`) to the generated Signal `gcdSig`.

  `gcdSys.state x` is the register tuple of the generated loop (`T4`: `state 0 = init`,
  `state (t+1) = cycle gcdSched (state t) (inAt x t)`), `x = InsT.get _ (load, (ia, (ib, ())))` the
  input Signals.  That is `IsTrace gcdSched (inAt x) (gcdSys.state x)`, so each theorem is one
  application of the stage (a) statement.  Inputs are read as Signals: `load.val t`, `ia.val t`,
  `ib.val t` (`inLoad (inAt x t) = bv1 load` at `t`, definitionally).
-/

namespace Sparkle.Gaa.GcdSignal

open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples
open Sparkle.Core.Signal

/-- The input streams of `gcdSig load ia ib`. -/
abbrev ins (load : SigIn 1) (ia ib : SigIn 8) : ∀ j : Fin gcdΔ.length, SigW (gcdΔ.get j) :=
  InsT.get _ (load, (ia, (ib, ())))

variable (load : SigIn 1) (ia ib : SigIn 8)

/-- The register trace of the generated circuit is a stage (a) trace of `gcdSched`. -/
theorem isTrace : IsTrace gcdSched (inAt (ins load ia ib)) (gcdSys.state (ins load ia ib)) :=
  (gcdSig.T4 load ia ib).2.1

/-- `load` is high at `t` (the Signal `load` carries a Bool). -/
def loadAt (t : Nat) : Prop := (SigIn.toSig 1 load).val t = 1#1

/-- The register trace of `gcdSig`. -/
abbrev st := gcdSys.state (ins load ia ib)

theorem inLoad_eq (t : Nat) : inLoad (inAt (ins load ia ib) t) = (SigIn.toSig 1 load).val t := rfl
theorem inA_eq (t : Nat) : inA (inAt (ins load ia ib) t) = (ia.val t).toNat := rfl
theorem inB_eq (t : Nat) : inB (inAt (ins load ia ib) t) = (ib.val t).toNat := rfl

/-- The gcd of the loaded values is kept until the next load (generated register trace). -/
theorem gcd_kept (t0 : Nat) (hload : (SigIn.toSig 1 load).val t0 = 1#1) (t : Nat) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → (SigIn.toSig 1 load).val u ≠ 1#1) :
    Nat.gcd (regA (st load ia ib t)) (regB (st load ia ib t)) =
      Nat.gcd (ia.val t0).toNat (ib.val t0).toNat :=
  Examples.gcd_kept _ _ (isTrace load ia ib) t0 hload t ht hlow

/-- Result: no sub rule enabled at `t` (guards on the register trace and the inputs of `t`) gives
one zero register and the sum equal to the gcd of the loaded values. -/
theorem gcd_correct (t0 : Nat) (hload : (SigIn.toSig 1 load).val t0 = 1#1) (t : Nat) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → (SigIn.toSig 1 load).val u ≠ 1#1)
    (hA : gcdSubA.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false)
    (hB : gcdSubB.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false) :
    (regA (st load ia ib t) = 0 ∨ regB (st load ia ib t) = 0) ∧
      regA (st load ia ib t) + regB (st load ia ib t) =
        Nat.gcd (ia.val t0).toNat (ib.val t0).toNat :=
  Examples.gcd_correct _ _ (isTrace load ia ib) t0 hload t ht hlow hA hB

/-- Latency: `load` at `t0` and quiet for `ia + ib` cycles, then within `ia + ib + 1` cycles the
generated registers hold the gcd. -/
theorem gcd_latency (t0 : Nat) (hload : (SigIn.toSig 1 load).val t0 = 1#1)
    (hlow : ∀ u, t0 < u → u < t0 + 1 + ((ia.val t0).toNat + (ib.val t0).toNat) →
      (SigIn.toSig 1 load).val u ≠ 1#1) :
    ∃ t, t0 < t ∧ t ≤ t0 + 1 + ((ia.val t0).toNat + (ib.val t0).toNat) ∧
      gcdSubA.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false ∧
      gcdSubB.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false ∧
      (regA (st load ia ib t) = 0 ∨ regB (st load ia ib t) = 0) ∧
      regA (st load ia ib t) + regB (st load ia ib t) =
        Nat.gcd (ia.val t0).toNat (ib.val t0).toNat :=
  Examples.gcd_latency _ _ (isTrace load ia ib) t0 hload hlow

end Sparkle.Gaa.GcdSignal
