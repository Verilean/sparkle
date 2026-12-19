import Sparkle.Gaa.GenPCmd
import Lean

/-!
  GAA unit B: `#gaa_conflicts NAME`, the compile-time conflict table of a `rules do` system.

  It is computed from the same footprints the circuit is built from: for a `Sys` the relation
  `compatible a b` (stage (a): `a` writes nothing `b` reads or writes), for a `SysP` the port check
  `conflictP` (ports-design §4), both evaluated with `whnf` on the rules of `NAME.sys`.

  One line per ordered pair `(a, b)`, `a ≠ b`, about the serial order `a` then `b`:
  * `conflict-free`: both orders are allowed (`a < b` and `b < a`);
  * `a < b`: `a` and `b` may fire in the same cycle in this serial order (`a` earlier), but not in
    the order `b` then `a`;
  * `conflict`: `a` and `b` may not fire in the same cycle with `a` earlier.
  In the hardware only the pairs `(a, b)` with `a` before `b` in the schedule decide.  The schedule is
  the `schedule [...]` item, or, when that item is omitted, the order of the `rule` items.
-/

namespace Sparkle.Gaa.RulesDo

open Lean Elab Command Term Meta Sparkle.Gaa.Gen

syntax (name := gaaConflicts) "#gaa_conflicts " ident : command

/-- Does `q` earlier than `r` allow both to fire in one cycle (`q` before `r`)? -/
private def allows (isP : Bool) (q r : Expr) : MetaM Bool := do
  if isP then return !(← isTrue (← mkAppM ``conflictP #[q, r]))
  else isTrue (← mkAppM ``compatible #[q, r])

/-- The table lines of the system `NAME.sys`. -/
def conflictTable (nm : Name) (shown : Name) : MetaM (List String) := do
  let sysN := nm ++ `sys
  let some _ := (← getEnv).find? sysN | throwError "#gaa_conflicts: unknown rule system `{nm}` (no `{sysN}`)"
  let s ← whnfD (mkConst sysN)
  let isP := s.isAppOfArity ``SysP.mk 6
  unless isP || s.isAppOfArity ``Sys.mk 6 do
    throwError "#gaa_conflicts: `{sysN}` is not a `Sys.mk`/`SysP.mk` literal after whnf: {s}"
  let rules ← listOf s.getAppArgs[4]!
  let namesE ← whnfD (mkConst (nm ++ `ruleNames))
  let names ← (← listOf namesE).mapM fun e => do
    match (← whnfD e) with
    | .lit (.strVal s) => pure s
    | e => throwError "#gaa_conflicts: bad rule name {e}"
  let mut out := #[
    s!"conflict table of `{shown}` ({if isP then "SysP, port check" else "Sys, compatible"}; {rules.length} rule(s); schedule order: {", ".intercalate names})",
    "line `a, b`: the serial order a then b",
    "  conflict-free: both orders allowed",
    "  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a",
    "  conflict: a and b may not fire in the same cycle with a earlier",
    "schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted"]
  for i in [:rules.length] do
    for j in [:rules.length] do
      if i != j then
        let ab ← allows isP rules[i]! rules[j]!
        let ba ← allows isP rules[j]! rules[i]!
        let res := if ab && ba then "conflict-free" else if ab then s!"{names[i]!} < {names[j]!}" else "conflict"
        out := out.push s!"{names[i]!}, {names[j]!}: {res}"
  return out.toList

@[command_elab gaaConflicts] def elabGaaConflicts : CommandElab := fun stx => do
  let id := stx[1]
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `sys))
  let lines ← liftTermElabM <| conflictTable nm.getPrefix id.getId
  logInfoAt id (String.intercalate "\n" lines)

end Sparkle.Gaa.RulesDo
