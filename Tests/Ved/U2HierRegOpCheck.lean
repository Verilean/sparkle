import Tools.VedU2HierRegEntry
import Tools.VedComposeConnectGen
import Tests.Ved.ComposeCheckUtil
import Tests.Ved.U1OpSurveyCases
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo

/-!
# A real child instance between two parent registers (GitHub #269, hierarchical form)

`Tests/Ved/U1OpSurvey.lean` covers one module.  Here the operation sits in a CHILD module (a real
instance in the synthesized design), between a parent register that feeds it and a parent register
that takes its output:

    a <~ inp ;  o <~ kid a ;  return o

checked as one unit by the hierarchical entry (`vedU2HierEntryR`, `#ved_u2_hier`, with
`ved.compose.step` / `ved.compose.connect`: a single instance through registers).  Each row has an
INLINE twin, the same logic written in the parent (no instance), run through `#ved_u1`'s entry
(`vedU1EntryS`), so the two routes are compared on the same circuit.

A combinational child is proved by `Tools.VedH3ChildEntry.checkCombChild`: the add-chain or
constant-table script, else the U1 script (`scriptFor`, `checkU1E … .generated`).  So the U1
fixes (one-bit ports, `Signal.sle`, `Signal.lt/le`, constant shifts) reach the child through the
fallback.  A child with its own register reading a parent register is refused at `[conns]`
(`Tools/VedU2HierRegEntry.lean`, kept; not surveyed here).

The table is `OK` or the refusal stage per row (state rolled back), pinned with `#guard_msgs`.
Measured (docs/known-issues/ved-u1-op-survey.md, "Child instances"):
* every child instance row is accepted except `pSle`: a `Bool` child output into a parent register
  leaves `Bool.toNat v = (if v = true then 1#1 else 0#1).toNat` in the port step of the connection
  script (`Tools/VedComposeConnectGen.lean`, the one-bit port line rewrites with `bit_obs`, a `bif`);
* the inline twins of `signExtend` / a constant shift written in `circuit do` are refused at
  `[synthesis]`: there the `Signal.map` is inlined through `runCircuitH` and reaches neither lowering of
  `Sparkle/Compiler/Elab.lean` (`lowerMapUnaryOnWire`); the same operation outside `circuit do` and
  through the child are accepted.
-/

namespace Tests.Ved.U2HierRegOpCheck

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU2HierRegEntry

/-! ## Children (combinational) -/

@[hardware_module]
def kSext (x : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  x.map (BitVec.signExtend 8 ·)

@[hardware_module]
def kAddSext (x : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  (x + (Signal.pure 3#4 : Signal defaultDomain (BitVec 4))).map (BitVec.signExtend 8 ·)

@[hardware_module]
def kAdd (x : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  x + (Signal.pure 3#4 : Signal defaultDomain (BitVec 4))

@[hardware_module]
def kSle (x : Signal defaultDomain (BitVec 4)) : Signal defaultDomain Bool :=
  Signal.sle x (Signal.pure 5#4)

@[hardware_module]
def kShl (x : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  x.map (BitVec.shiftLeft · 1)

@[hardware_module]
def kNot1 (x : Signal defaultDomain (BitVec 1)) : Signal defaultDomain (BitVec 1) :=
  ~~~x

/-! ## Parents: register → child → register, and the inline twins -/

def pSext (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#8
    a <~ inp
    o <~ kSext (a : Signal defaultDomain (BitVec 4))
    return (o : Signal defaultDomain (BitVec 8))
def iSext (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#8
    a <~ inp
    o <~ (a : Signal defaultDomain (BitVec 4)).map (BitVec.signExtend 8 ·)
    return (o : Signal defaultDomain (BitVec 8))

def pAddSext (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#8
    a <~ inp
    o <~ kAddSext (a : Signal defaultDomain (BitVec 4))
    return (o : Signal defaultDomain (BitVec 8))
def iAddSext (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#8
    a <~ inp
    o <~ ((a : Signal defaultDomain (BitVec 4)) + (Signal.pure 3#4 : Signal defaultDomain (BitVec 4))).map
      (BitVec.signExtend 8 ·)
    return (o : Signal defaultDomain (BitVec 8))

def pAdd (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#4
    a <~ inp
    o <~ kAdd (a : Signal defaultDomain (BitVec 4))
    return (o : Signal defaultDomain (BitVec 4))
def iAdd (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#4
    a <~ inp
    o <~ ((a : Signal defaultDomain (BitVec 4)) + (Signal.pure 3#4 : Signal defaultDomain (BitVec 4)))
    return (o : Signal defaultDomain (BitVec 4))

def pSle (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain Bool :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg false
    a <~ inp
    o <~ kSle (a : Signal defaultDomain (BitVec 4))
    return (o : Signal defaultDomain Bool)
def iSle (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain Bool :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg false
    a <~ inp
    o <~ Signal.sle (a : Signal defaultDomain (BitVec 4)) (Signal.pure 5#4)
    return (o : Signal defaultDomain Bool)

def pShl (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#4
    a <~ inp
    o <~ kShl (a : Signal defaultDomain (BitVec 4))
    return (o : Signal defaultDomain (BitVec 4))
def iShl (inp : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let a ← Signal.reg 0#4
    let o ← Signal.reg 0#4
    a <~ inp
    o <~ (a : Signal defaultDomain (BitVec 4)).map (BitVec.shiftLeft · 1)
    return (o : Signal defaultDomain (BitVec 4))

def pNot1 (inp : Signal defaultDomain (BitVec 1)) : Signal defaultDomain (BitVec 1) :=
  circuit do
    let a ← Signal.reg 0#1
    let o ← Signal.reg 0#1
    a <~ inp
    o <~ kNot1 (a : Signal defaultDomain (BitVec 1))
    return (o : Signal defaultDomain (BitVec 1))
def iNot1 (inp : Signal defaultDomain (BitVec 1)) : Signal defaultDomain (BitVec 1) :=
  circuit do
    let a ← Signal.reg 0#1
    let o ← Signal.reg 0#1
    a <~ inp
    o <~ ~~~(a : Signal defaultDomain (BitVec 1))
    return (o : Signal defaultDomain (BitVec 1))

/-! ## The table -/

/-- `OK` or the refusal stage of the hierarchical entry; nothing is left behind. -/
def hierOutcome (decl : Name) : CommandElabM String :=
  withoutModifyingEnv do
    let n0 := (← get).messages.toList.length
    let r ← try
        discard <| vedU2HierEntryR decl
        pure "OK"
      catch e => do
        let msg ← liftTermElabM e.toMessageData.toString
        pure <| match msg.splitOn " [" with
          | _ :: rest :: _ => if msg.startsWith "VED U1 REFUSED" then (rest.splitOn "]").headD "error" else "error"
          | _ => "error"
    modify fun s => { s with messages := (s.messages.toList.take n0).foldl (fun l m => l.add m) {} }
    return r

/-- rows: (parent with the instance, inline twin) -/
def rows : List (Name × Name) :=
  [(``pSext, ``iSext), (``pAddSext, ``iAddSext), (``pAdd, ``iAdd), (``pSle, ``iSle),
   (``pShl, ``iShl), (``pNot1, ``iNot1)]

/--
info: VED U2 HIER SURVEY
pSext hier=OK | iSext inline=synthesis
pAddSext hier=OK | iAddSext inline=synthesis
pAdd hier=OK | iAdd inline=OK
pSle hier=proof | iSle inline=OK
pShl hier=OK | iShl inline=synthesis
pNot1 hier=OK | iNot1 inline=OK

-/
#guard_msgs in
set_option ved.compose.step true in
set_option ved.compose.connect true in
run_cmd do
  let mut out := ""
  for (p, i) in rows do
    let h ← hierOutcome p
    let u ← liftTermElabM (Tests.Ved.U1OpSurveyCases.outcome i)
    out := out ++ s!"{p.componentsRev.head!} hier={h} | {i.componentsRev.head!} inline={u}\n"
  logInfo m!"VED U2 HIER SURVEY\n{out}"

end Tests.Ved.U2HierRegOpCheck
