-- Corpus case tamper-init: the entry's checker is handed another declaration's module.
-- `delay8k` has the same type as `delay8` but starts at 5; its returned module is offered as the
-- artifact for `delay8`'s statement.  The statement is about `delay8`, so the proof of the
-- statement fails: the checker refuses at [proof] and registers nothing.  (The same control, with
-- a pinned message, is in Tests/Ved/U1EntryCheck.lean `ctlArtK`.)
import Tools.VedU1Entry

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Tools.VedU1Entry

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

def delay8k (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 5#8 x

#guard_msgs (drop info) in
#ved_u1 delay8k

def modOf (base : Name) : TermElabM Sparkle.IR.AST.Module := do
  let some v := (← getConstInfo (base ++ `ved_mod)).value? | throwError "no value"
  evalModule v

run_cmd liftTermElabM do
  discard <| checkU1 ``delay8 `ctlTamperInit ``delay8 (← modOf ``delay8k) .generated
