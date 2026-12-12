-- Corpus case tamper-axiom: a proof of delay8's statement that rests on an added axiom.
-- `delay8.ved_u1` is the right theorem, but it is applied to a fresh axiom, so the closure of
-- the final term is not inside {propext, Classical.choice, Quot.sound}.  The checker refuses at
-- [audit]; the strict audit has no name exceptions.
import Tools.VedU1Entry

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Tools.VedU1Entry

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

#guard_msgs (drop info) in
#ved_u1 delay8

/-- NEGATIVE test axiom: only here to be refused. -/
axiom ax_fake : delay8.ved_mod = delay8.ved_mod

def modOf (base : Name) : TermElabM Sparkle.IR.AST.Module := do
  let some v := (← getConstInfo (base ++ `ved_mod)).value? | throwError "no value"
  evalModule v

run_cmd liftTermElabM do
  let stx ← `((fun (_ : delay8.ved_mod = delay8.ved_mod) => delay8.ved_u1) ax_fake)
  discard <| checkU1 ``delay8 `ctlTamperAxiom ``delay8 (← modOf ``delay8) (.term stx)
