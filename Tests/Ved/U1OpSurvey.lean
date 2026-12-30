import Tests.Ved.U1OpSurveyCases

/-!
# `#ved_u1` by operation: the pinned table and the coverage check (GitHub #269)

1. The table (`Tests/Ved/U1OpSurveyCases.lean`: `OK` or the refusal stage per case) is pinned with
   `#guard_msgs`.  A case that stops being accepted (a regression) or starts being accepted (the
   table and docs/known-issues/ved-u1-op-survey.md need updating) fails the build.
2. Coverage: every operator of `primitiveRegistry` and every name `Sparkle/Compiler/Elab.lean`
   compares a head constant with (`== ``X`) is exercised by a case or listed in `notSurveyed` with
   its reason.  A new operator or special case added to the compiler fails the build until a case
   (or a reason) is added.  Names that are compared some other way (for example `isSignalPrim n
   "mux"`) are not seen by this scan; the cases cover `mux` and `register`, and the other
   `Signal` primitives are listed in the table document as not surveyed.
-/

namespace Tests.Ved.U1OpSurvey

open Lean Elab Command Term Meta
open Tests.Ved.U1OpSurveyCases

/-- Names the compiler compares with that no survey case exercises, and why. -/
def notSurveyed : List (Name × String) :=
  let structural := "structure of terms (literals, numbers, products, lists, plumbing), not an operator"
  let value := "value-level construct (constant folding, `if` / `match` lowered to a mux); not surveyed"
  [(``OfNat.ofNat, structural), (``OfNat.mk, structural), (``BitVec.ofNat, structural),
   (``BitVec.ofFin, structural), (``BitVec.toNat, structural), (``Fin.mk, structural),
   (``Fin.val, structural), (``Bool.true, structural), (``Bool.false, structural),
   (``Unit.unit, structural), (``PUnit.unit, structural),
   (``Nat.succ, structural), (``Nat.add, structural), (``Nat.sub, structural), (``Nat.mul, structural),
   (``Nat.div, structural), (``Nat.mod, structural), (``Nat.pow, structural), (``Nat.min, structural),
   (``Nat.max, structural),
   (``Prod.fst, structural), (``Prod.snd, structural), (``Prod.mk, structural), (``Prod.rec, structural),
   (``Prod.casesOn, structural), (``List.nil, structural), (``List.cons, structural),
   (``List.toArray, structural), (``Array.mk, structural), (``Array, structural), (``Vector, structural),
   (``Sparkle.Core.Vector.HWVector.get, structural),
   (``Functor.map, structural), (``Seq.seq, structural), (``Pure.pure, structural), (``Bind.bind, structural),
   (``Decidable.decide, structural), (``Decidable.rec, structural), (``Decidable.casesOn, structural),
   (``Sparkle.Core.Signal.Signal.map, structural), (``Sparkle.Core.Signal.Signal.ap, structural),
   (``Sparkle.Core.Signal.Signal.pure, structural), (``Sparkle.Core.Signal.Signal.lit, structural),
   (``Sparkle.Core.Signal.Signal.mk, structural), (``Sparkle.Core.Signal.Signal.val, structural),
   (``Sparkle.Core.Signal.Signal.fst, structural), (``Sparkle.Core.Signal.Signal.snd, structural),
   (``Sparkle.Core.Signal.bundle2, structural),
   (``Sparkle.Core.Signal.Signal.synthAttr, structural), (``Sparkle.Core.Signal.Signal.synthAttrs, structural),
   (``ite, value), (``dite, value), (``bne, value), (``HPow.hPow, value),
   (``BitVec.udiv, "division: no IR operator (refused with an explicit message; c_div)"),
   (``BitVec.umod, "modulo: no IR operator (refused with an explicit message; c_mod)"),
   (``BitVec.sdiv, "signed division: no IR operator (refused with an explicit message)"),
   (``BitVec.smod, "signed modulo: no IR operator (refused with an explicit message)"),
   (``BitVec.srem, "signed remainder: no IR operator (refused with an explicit message)")]

/-- The names after `== ``` in `src`. -/
def comparedNames (src : String) : List Name :=
  ((src.splitOn "== ``").drop 1).filterMap fun piece =>
    let s := String.mk (piece.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'')
    if s.isEmpty then none else some s.toName

/-- info: coverage: every compiler operator is surveyed or listed -/
#guard_msgs in
run_cmd liftTermElabM do
  let src ← IO.FS.readFile "Sparkle/Compiler/Elab.lean"
  let ops := (Sparkle.Compiler.Elab.primitiveRegistry.map (·.1) ++ comparedNames src).eraseDups
  let covered := cases.flatMap (·.ops)
  let listed := notSurveyed.map (·.1)
  let missing := ops.filter fun n => !covered.contains n && !listed.contains n
  unless missing.isEmpty do
    throwError "operators of the compiler with no survey case and no reason in `notSurveyed`: {missing}"
  -- a listed name the compiler no longer mentions is stale (cases may name `Signal.mux` /
  -- `Signal.register`, which the compiler matches by `isSignalPrim`, not by `==`)
  let stale := listed.filter fun n => !ops.contains n
  unless stale.isEmpty do
    throwError "names the compiler no longer compares with (update the cases / `notSurveyed`): {stale}"
  logInfo "coverage: every compiler operator is surveyed or listed"

/--
info: VED U1 SURVEY
TABLE
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY\n{← table}"

end Tests.Ved.U1OpSurvey
