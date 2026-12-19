import Lean

/-!
  GAA: an axiom allowlist that fails the build.

  `#gaa_assert_axioms thm₁ thm₂ …` collects the axioms each theorem depends on
  (`Lean.collectAxioms`) and throws an error if any axiom outside
  `{propext, Classical.choice, Quot.sound}` appears (this includes `sorryAx`).
  `#print axioms` only prints; this command refuses.
-/

namespace Sparkle.Gaa

open Lean Elab Command

/-- The axioms the Lean kernel's standard library may rely on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- One-line message: names joined by `, ` (no pretty-printer line breaks). -/
def names (pre : String) (c : Name) (mid : String) (l : List Name) : String :=
  s!"{pre}{c}{mid}[{", ".intercalate (l.map toString)}]"

/-- `#gaa_assert_axioms thm …`: error unless every axiom of every `thm` is in `allowedAxioms`. -/
syntax (name := gaaAssertAxioms) "#gaa_assert_axioms " ident+ : command

@[command_elab gaaAssertAxioms] def elabGaaAssertAxioms : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let cs ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms cs
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      throwErrorAt id (names "gaa_assert_axioms: " cs " depends on axioms outside the allowlist: " bad.toList)
    logInfoAt id (names "gaa_assert_axioms: " cs " ok, axioms: " axs.toList)

end Sparkle.Gaa
