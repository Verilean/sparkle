import Sparkle.Gaa.MethodsRulesPipe

/-!
  GAA unit E, part 2: the size of the emitted pipeline circuit (`Expr.sizeWithoutSharing` of the elaborated
  `def`): `pipeSig` (from `gaa_circuitP`, no sharing, the numbers of `methods-report.md`) next to
  `pipeRules` (the surface version, emitted through the `rules do` sharing).  A measurement, recorded
  here so that a change of the emission shows up.
-/

namespace Tests.Gaa.MethodsRulesSize
open Lean Elab Command

/-- info: Pipe.pipeSig: 254640 nodes (depth 133); Surface.pipeRules: 197290 nodes (depth 139); Pipe.pipeSig0: 251936 nodes -/
#guard_msgs in
run_cmd do
  let size (n : Name) : CommandElabM (Nat × Nat) := do
    let v := (← getConstInfo n).value!
    return (v.sizeWithoutSharing, v.approxDepth.toNat)
  let (a, da) ← size ``Sparkle.Gaa.Methods.Pipe.pipeSig
  let (b, db) ← size ``Sparkle.Gaa.Methods.Surface.pipeRules
  let (c, _) ← size ``Sparkle.Gaa.Methods.Pipe.pipeSig0
  logInfo m!"Pipe.pipeSig: {a} nodes (depth {da}); Surface.pipeRules: {b} nodes (depth {db}); Pipe.pipeSig0: {c} nodes"

end Tests.Gaa.MethodsRulesSize
