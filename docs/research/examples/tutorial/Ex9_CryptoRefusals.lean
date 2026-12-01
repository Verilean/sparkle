-- Tutorial example 9: small circuits with the same blockers as refused crypto rows.
--
-- docs/research/CryptoNotProved.md explains why some crypto rows get no theorem from `#ved_u1`.
-- The real rows need minutes and up to 16 GB. This file reproduces two of the blockers in
-- seconds and shows how cost grows for a third. A refusal is NOT a counterexample: it says only
-- that this entry built no theorem.
--
-- Run from the repository root:
--   lake build Tools.VedU2HierRegEntry
--   lake env lean docs/research/examples/tutorial/Ex9_CryptoRefusals.lean ; echo "exit $?"
import Tools.VedU2HierRegEntry
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo

open Lean Elab Command
open Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IR.Reorder Tools.VedU1Contract

/-! ## Helpers (in this file only) -/

/-- `#refuses "PREFIX" in CMD`: run `CMD`, require that it logs an error whose text starts with
`PREFIX`, and drop the messages of `CMD`. For refusals whose full text is too long to pin. -/
elab "#refuses " p:str " in " c:command : command => do
  let saved := (← get).messages
  elabCommand c
  let new := (← get).messages
  let errs := new.toList.filter (·.severity == .error)
  let texts ← errs.mapM (·.toString)
  let hit := texts.any fun t => (t.splitOn "error: ").getLast!.startsWith p.getString
  modify fun s => { s with messages := saved }
  unless hit do
    throwError "no error starting with {p.getString.quote}; got {texts}"

/-- `#ved_undriven f`: for the module `synthesizeCombinational` returns for `f`, list the names a
statement reads that no statement of the (ordered) body writes: the check of `OrderOk` that
fails for instance outputs. -/
elab "#ved_undriven " id:ident : command => do
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverload id
  Command.liftTermElabM do
    let (m, _) ← Sparkle.Compiler.Elab.synthesizeCombinational decl
    let b := Tools.VedU1Entry.orderBody m.body
    let ins := m.inputs.map (·.name)
    let regs := (regsOf b).map (·.1)
    let ws := writesOf b
    let undriven := (b.flatMap fun s => allReads s).filter
      fun n => !(ins.contains n || regs.contains n || ws.contains n)
    let insts := b.filterMap fun s => match s with
      | .inst mn _ _ => some mn | _ => none
    logInfo m!"instances: {insts}; undriven reads: {undriven.eraseDups}"

/-! ## 1. Blocker `order`: an instance output is read

Refused crypto rows: `synth_signCore`, `synth_demoTx` (`Tests/IP/Crypto/EcdsaSignDemoTest.lean`),
`synth_spongeD0`, `synth_spongeDone` (`Tests/IP/Crypto/Keccak256SpongeTest.lean`). Each calls a
`@[hardware_module]` child and reads its outputs. The smallest shape with the same refusal: -/

@[hardware_module]
def incMod (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) := x + 1#8

def twice (a : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  incMod (incMod a)

/--
error: VED U1 REFUSED twice [order]: no arrangement of the body assigns every wire before it is read (combinational cycle, self-read, undriven net or duplicate update)
-/
#guard_msgs (error) in
#ved_u1 twice

-- The message lists four possible causes. For this circuit the failing one is "undriven net":
-- the body reads the second child's output wire `_gen_out`, and no statement of the body writes it (an
-- instance statement writes nothing in the IR semantics `stmtWrites`, which treats
-- instances as open).
/-- info: instances: [incMod, incMod]; undriven reads: [_gen_out] -/
#guard_msgs in
#ved_undriven twice

/-! ## 2. Blocker `proof`, resource limit: the proof script runs out of heartbeats

Refused crypto rows at `proof`: the point-operation circuits and three field-tower rows. The
message of the real row is in CryptoNotProved.md. Here the same stage, with a small circuit and
a small budget (`maxHeartbeats 160`, in thousands of heartbeats): -/

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

/--
error: VED U1 REFUSED delay8 [proof]: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (160) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs (error) in
set_option maxHeartbeats 160 in
set_option ved.u1.proofHeartbeats 0 in
#ved_u1 delay8

-- Without the artificial budget the same circuit is accepted.
#ved_u1 delay8

/-! ## 3. Blocker `proof`, growth: a chain whose proof term triples at every step

`x_{k+1} = x_k * x_k + x_k` uses the previous value three times. As a circuit it has k
adders and k multipliers. Written out as one expression (what the proof script unfolds), its
size grows like `T(k) = 3 T(k-1) + 2`. -/

def treeSize : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * treeSize k + 2

#guard treeSize 10 == 118097
#guard treeSize 11 == 354293
#guard treeSize 12 == 1062881
#guard treeSize 16 == 86093441

def sq10 (a : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  let x1 := a * a + a
  let x2 := x1 * x1 + x1
  let x3 := x2 * x2 + x2
  let x4 := x3 * x3 + x3
  let x5 := x4 * x4 + x4
  let x6 := x5 * x5 + x5
  let x7 := x6 * x6 + x6
  let x8 := x7 * x7 + x7
  let x9 := x8 * x8 + x8
  let x10 := x9 * x9 + x9
  x10

def sq12 (a : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  let x1 := a * a + a
  let x2 := x1 * x1 + x1
  let x3 := x2 * x2 + x2
  let x4 := x3 * x3 + x3
  let x5 := x4 * x4 + x4
  let x6 := x5 * x5 + x5
  let x7 := x6 * x6 + x6
  let x8 := x7 * x7 + x7
  let x9 := x8 * x8 + x8
  let x10 := x9 * x9 + x9
  let x11 := x10 * x10 + x10
  let x12 := x11 * x11 + x11
  x12

-- depth 10: accepted at the default budgets.
#ved_u1 sq10

-- depth 12: refused at `proof`. The first logged error is a failed instance search for a
-- `Decidable` goal over the unfolded expression (the text prints that whole expression, so only
-- the start of the message is pinned). (Depth 11 was already refused on Lean 4.32.1; on 4.36 the
-- instance search is cheaper and depth 11 is accepted at the default budget, so the example uses
-- the depth that is refused on both.)
#refuses "VED U1 REFUSED sq12 [proof]: errors were logged while elaborating the proof; first: failed to synthesize\n  Decidable" in
#ved_u1 sq12

-- Raise only the instance-search heartbeat limit (default 20000) and depth 12 is accepted.
-- So the cause of this refusal is that limit, not a missing lemma.
set_option synthInstance.maxHeartbeats 20000000 in
#ved_u1 sq12

/-! ## 4. Blocker `hier-shape`: a child that is not a leaf

Refused crypto row: `synth_spongeD0` (and `synth_spongeDone`): the sponge instantiates
`wKeccakF`, and `wKeccakF` itself instantiates other modules. The hierarchy entry
`#ved_u2_hier` handles a parent and leaf children only. A baseline that is accepted, and the
smallest shape with the same refusal: -/

@[hardware_module]
def leafMod (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let r ← Signal.reg 0#8
    r <~ r + x
    return r

#verify_elab_deep leafMod

/-- A child that is itself a parent: it instantiates `leafMod`. -/
@[hardware_module]
def midMod (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  leafMod x

@[hardware_module]
def parentLeaf (a : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let p ← Signal.reg 0#8
    let u := leafMod a
    p <~ u
    return (p : Signal defaultDomain (BitVec 8))

-- Accepted: the child is a leaf.
#ved_u2_hier parentLeaf

@[hardware_module]
def parentMid (a : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let p ← Signal.reg 0#8
    let u := midMod a
    p <~ u
    return (p : Signal defaultDomain (BitVec 8))

/--
error: VED U1 REFUSED parentMid [hier-shape]: instance _tmp_inst_midMod_2: child midMod is not a leaf (memory or instance in its body: depth 1 only)
-/
#guard_msgs (error) in
#ved_u2_hier parentMid
