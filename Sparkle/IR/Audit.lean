/-
  IR audit: well-formedness after every optimizer phase, and an
  optimized-vs-unoptimized equivalence check by simulation.

  * `wellFormed` — every referenced name is declared, exactly one driver per
    wire/output, outputs driven, slice ranges inside their operand, operator
    arities, no combinational cycle.
  * `auditModule` — runs `optimizeModuleM` with a hook that re-checks the
    module after EVERY phase and fails loudly (`Except`) on a violation the
    input did not already have, then simulates the unoptimized and the
    optimized module on seeded pseudo-random stimulus and compares every
    output every cycle.
  * `auditDesignIfEnabled` — the hook the elaborator commands call when the
    environment variable `SPARKLE_IR_AUDIT` is set, so the existing IP/test
    designs can be audited without a separate design list.

  Simulation scope (stated, not hidden): modules made of assigns and
  registers (the combinational + sequential core).  A module containing a
  sub-module instance, a memory, `sliceDim` or `index` is reported as
  SKIPPED with the reason — its well-formedness is still checked.
-/
import Sparkle.IR.AST
import Sparkle.IR.Optimize
import Sparkle.IR.Semantics
import Std.Data.HashMap
import Std.Data.HashSet

namespace Sparkle.IR.Audit

open Sparkle.IR.AST
open Sparkle.IR.Optimize (collectExprRefs)
open Std (HashMap)

-- ---------------------------------------------------------------------------
-- Well-formedness
-- ---------------------------------------------------------------------------

/-- The expressions embedded in a statement. -/
def stmtExprs : Stmt → List Expr
  | .assign _ rhs => [rhs]
  | .register _ _ _ input _ => [input]
  | .memory _ _ _ _ wa wd we ra _ _ ew er =>
    [wa, wd, we, ra] ++ ew.flatMap (fun (a, d, e) => [a, d, e]) ++ er.map (·.1)
  | .inst _ _ conns => conns.map (·.2)

/-- Names a statement drives. -/
def stmtDrives : Stmt → List String
  | .assign lhs _ => [lhs]
  | .register out .. => [out]
  | .memory _ _ _ _ _ _ _ _ rd _ _ er => rd :: er.map (·.2)
  | .inst .. => []

/-- Names that are read by NAME rather than through an expression. -/
def stmtNameFields : Stmt → List String
  | .register _ clk (rst, _) .. => [clk, rst]
  | .memory _ _ _ clk .. => [clk]
  | _ => []

partial def exprChecks (modName : String) (wm : HashMap String Nat) : Expr → List String
  | .const _ w =>
    if w == 0 then [s!"{modName}: zero-width constant"] else []
  | .ref _ => []
  | .op o args =>
    let arityOk := match o with
      | .not | .neg => args.length == 1
      | .mux => args.length == 3
      | _ => args.length == 2
    (if arityOk then [] else [s!"{modName}: operator {o} applied to {args.length} operand(s)"])
      ++ args.flatMap (exprChecks modName wm)
  | .concat args => args.flatMap (exprChecks modName wm)
  | .slice e hi lo =>
    let w := Optimize.inferWidth wm e
    (if hi < lo then [s!"{modName}: slice [{hi}:{lo}] has hi < lo"] else [])
      ++ (if w > 0 && hi ≥ w then [s!"{modName}: slice [{hi}:{lo}] exceeds the {w}-bit operand"] else [])
      ++ exprChecks modName wm e
  | .sliceDim e _ _ => exprChecks modName wm e
  | .index a i => exprChecks modName wm a ++ exprChecks modName wm i

/-- Combinational assigns in dependency order, or the names stuck on a cycle.
    Kahn's algorithm over the assigns (registers and inputs are sources). -/
def assignOrder (body : List Stmt) : Array (String × Expr) × List String := Id.run do
  let assigns : Array (String × Expr) := body.foldl (fun acc s =>
    match s with | .assign l r => acc.push (l, r) | _ => acc) #[]
  let mut idxOf : HashMap String Nat := {}
  for ((l, _), i) in assigns.toList.zipIdx do
    unless idxOf.contains l do idxOf := idxOf.insert l i
  let mut pending : Array Nat := Array.replicate assigns.size 0
  let mut users : HashMap Nat (List Nat) := {}
  for ((_, r), i) in assigns.toList.zipIdx do
    let deps := ((collectExprRefs r).filterMap idxOf.get?).eraseDups
    pending := pending.set! i deps.length
    for d in deps do
      users := users.insert d (i :: users.getD d [])
  let mut ready : List Nat := (List.range assigns.size).filter (fun i => pending[i]! == 0)
  let mut order : Array (String × Expr) := #[]
  let mut done := 0
  while !ready.isEmpty do
    match ready with
    | [] => pure ()
    | i :: rest =>
      ready := rest
      order := order.push assigns[i]!
      done := done + 1
      for u in users.getD i [] do
        let n := pending[u]! - 1
        pending := pending.set! u n
        if n == 0 then ready := u :: ready
  let stuck := (List.range assigns.size).filter (fun i => pending[i]! > 0)
    |>.map (fun i => assigns[i]!.1)
  return (order, stuck)

/-- All well-formedness violations of one module (empty = well-formed).
    Primitive (black-box) modules have no body and are not checked. -/
def wellFormed (m : Module) : List String := Id.run do
  if m.isPrimitive then return []
  let n := m.name
  let mut errs : List String := []
  let ports := m.inputs ++ m.outputs ++ m.wires
  let declared : Std.HashSet String := ports.foldl (fun s p => s.insert p.name) {}
  let wm : HashMap String Nat := ports.foldl (fun acc p => acc.insert p.name p.ty.bitWidth) {}
  let inputSet : Std.HashSet String := m.inputs.foldl (fun s p => s.insert p.name) {}
  -- every referenced name is declared
  let mut undeclared : HashMap String Bool := {}
  for s in m.body do
    for r in stmtDrives s ++ stmtNameFields s ++ (stmtExprs s).flatMap collectExprRefs do
      if !declared.contains r && !undeclared.contains r then
        undeclared := undeclared.insert r true
        errs := s!"{n}: undeclared name `{r}`" :: errs
  -- exactly one driver per name; inputs are not driven
  let mut drivers : HashMap String Nat := {}
  for s in m.body do
    for d in stmtDrives s do
      drivers := drivers.insert d (drivers.getD d 0 + 1)
  for (d, c) in drivers.toList do
    if c > 1 then errs := s!"{n}: `{d}` has {c} drivers" :: errs
    if inputSet.contains d then errs := s!"{n}: input `{d}` is driven inside the module" :: errs
  -- an instance connection that names a wire counts as a driver of it
  let instWires : Std.HashSet String := m.body.foldl (fun s st =>
    match st with
    | .inst _ _ conns => conns.foldl (fun s (_, e) => (collectExprRefs e).foldl (·.insert ·) s) s
    | _ => s) {}
  for p in m.outputs do
    if !drivers.contains p.name && !instWires.contains p.name && !inputSet.contains p.name then
      errs := s!"{n}: output `{p.name}` has no driver" :: errs
  -- a wire that is read must have a driver
  let hasInst := m.body.any (fun | .inst .. => true | _ => false)
  let mut noDriver : HashMap String Bool := {}
  for s in m.body do
    for r in (stmtExprs s).flatMap collectExprRefs ++ stmtNameFields s do
      if declared.contains r && !inputSet.contains r && !drivers.contains r
          && !instWires.contains r && !noDriver.contains r then
        noDriver := noDriver.insert r true
        errs := s!"{n}: `{r}` is read but has no driver" :: errs
  let _ := hasInst
  -- widths / arities inside expressions
  for s in m.body do
    for e in stmtExprs s do
      errs := exprChecks n wm e ++ errs
  for s in m.body do
    match s with
    | .register out .. =>
      if wm.getD out 0 == 0 then errs := s!"{n}: register `{out}` has no declared width" :: errs
    | _ => pure ()
  -- combinational cycles
  let (_, stuck) := assignOrder m.body
  unless stuck.isEmpty do
    errs := s!"{n}: combinational cycle through {stuck.take 4}" :: errs
  return errs.eraseDups.reverse

-- ---------------------------------------------------------------------------
-- Simulation
-- ---------------------------------------------------------------------------

/-- Does the expression contain a `sliceDim` or `index` node?  `partial`: the
    recursion through `List.any` is not accepted structurally by every
    supported Lean version. -/
partial def exprHasDim : Expr → Bool
  | .sliceDim .. | .index .. => true
  | .op _ args | .concat args => args.any exprHasDim
  | .slice e .. => exprHasDim e
  | _ => false

/-- Why a module cannot be simulated here (`none` = it can). -/
def simUnsupported (m : Module) : Option String :=
  if m.body.any (fun | .inst .. => true | _ => false) then some "sub-module instance"
  else if m.body.any (fun | .memory .. => true | _ => false) then some "memory"
  else if m.body.any (fun s => (stmtExprs s).any exprHasDim) then some "sliceDim/index"
  else none

/-- SplitMix64 step. -/
def splitmix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Stimulus for input `name` at `cycle`: a function of (seed, cycle, name)
    only, so the unoptimized and optimized module see the same inputs
    whatever their port order is. -/
def stimulus (seed cycle : Nat) (name : String) (width : Nat) : Nat := Id.run do
  let base := splitmix (splitmix (UInt64.ofNat seed) + UInt64.ofNat cycle) + hash name
  let mut v : Nat := 0
  let mut h := base
  for i in [0:(width + 63) / 64] do
    h := splitmix (h + UInt64.ofNat i)
    v := v ||| (h.toNat <<< (64 * i))
  return Semantics.mask width v

/-- Names of the input ports that reset a register of `m`.  The stimulus
    holds them high for the first cycles and rarely afterwards; they must be
    taken from the UNOPTIMIZED module and given to both simulations, since the
    optimizer may delete every register and with it the evidence that an input
    is a reset. -/
def resetInputsOf (m : Module) : Std.HashSet String :=
  m.body.foldl (fun s st =>
    match st with
    | .register _ _ (rst, _) .. => s.insert rst
    | _ => s) {}

/-- Output trace of `cycles` clock cycles, or `none` when the module is
    outside the simulated fragment / has an unevaluable expression. -/
def simulate (m : Module) (seed cycles : Nat)
    (resetInputs : Std.HashSet String := {}) : Option (List (List Nat)) := do
  if (simUnsupported m).isSome then none
  let ports := m.inputs ++ m.outputs ++ m.wires
  let wm : HashMap String Nat := ports.foldl (fun acc p => acc.insert p.name p.ty.bitWidth) {}
  let we : Semantics.WEnv := fun nm => wm.getD nm 0
  let (order, stuck) := assignOrder m.body
  if !stuck.isEmpty then none
  let regs : List (String × String × Expr × Int) := m.body.filterMap fun
    | .register out _ (rst, _) input init => some (out, rst, input, init)
    | _ => none
  let mut state : HashMap String Nat :=
    regs.foldl (fun acc (o, _, _, i) => acc.insert o (Semantics.encodeInit i (we o))) {}
  let mut trace : List (List Nat) := []
  for c in [0:cycles] do
    let mut env : HashMap String Nat := state
    for p in m.inputs do
      let v :=
        if resetInputs.contains p.name then
          (if c < 2 || stimulus seed c p.name 4 == 0 then 1 else 0)
        else stimulus seed c p.name p.ty.bitWidth
      env := env.insert p.name (Semantics.mask p.ty.bitWidth v)
    for (l, r) in order do
      let v ← Semantics.evalExpr we (fun nm => env.getD nm 0) r
      let w := we l
      env := env.insert l (if w == 0 then v else Semantics.mask w v)
    trace := (m.outputs.map (fun p => env.getD p.name 0)) :: trace
    let mut next := state
    for (o, rst, input, init) in regs do
      let vin ← Semantics.evalExpr we (fun nm => env.getD nm 0) input
      let nv := if env.getD rst 0 != 0 then Semantics.encodeInit init (we o)
                else Semantics.mask (we o) vin
      next := next.insert o nv
    state := next
  return trace.reverse

inductive EqResult where
  | equal (cycles runs : Nat)
  | skipped (reason : String)
  | mismatch (detail : String)

def EqResult.isFailure : EqResult → Bool
  | .mismatch _ => true
  | _ => false

def EqResult.render : EqResult → String
  | .equal c r => s!"equivalent ({r} runs x {c} cycles)"
  | .skipped why => s!"simulation skipped ({why})"
  | .mismatch d => s!"MISMATCH {d}"

/-- Compare two modules with the same ports on `runs` seeded runs. -/
def checkEquivalent (a b : Module) (runs : Nat := 4) (cycles : Nat := 48)
    (seed0 : Nat := 1) : EqResult := Id.run do
  if let some why := simUnsupported a then return .skipped why
  if a.outputs.map (·.name) != b.outputs.map (·.name) then
    return .mismatch "output port lists differ"
  let resets := resetInputsOf a
  for r in [0:runs] do
    let seed := seed0 + r
    match simulate a seed cycles resets, simulate b seed cycles resets with
    | some ta, some tb =>
      for ((ra, rb), c) in (ta.zip tb).zipIdx do
        if ra != rb then
          let names : List String := a.outputs.map (·.name)
          let diff := (names.zip (ra.zip rb)).filter (fun p => p.2.1 != p.2.2)
          return .mismatch s!"in `{a.name}` at seed {seed}, cycle {c}: {diff.take 3}"
    | some _, none => return .mismatch s!"in `{a.name}`: optimized module is not simulable"
    | none, _ => return .skipped "unevaluable expression"
  return .equal cycles runs

-- ---------------------------------------------------------------------------
-- Auditing one module / a design
-- ---------------------------------------------------------------------------

/-- Optimize `m` re-checking well-formedness after every phase.  A violation
    that the input module did not already have aborts with the phase name. -/
def optimizeChecked (m : Module) (observableWires : Option (List String) := none) :
    Except String Module :=
  let baseline := wellFormed m
  let hook : String → Module → Except String Unit := fun phase m' =>
    let fresh := (wellFormed m').filter (fun e => !baseline.contains e)
    if fresh.isEmpty then pure ()
    else throw s!"phase `{phase}` of `{m.name}` broke well-formedness: {fresh.take 5}"
  Optimize.optimizeModuleM hook m observableWires

structure ModuleAudit where
  name : String
  preexisting : List String
  failure : Option String
  eq : EqResult

def auditModule (m : Module) (observableWires : Option (List String) := none)
    (runs : Nat := 4) (cycles : Nat := 48) : ModuleAudit :=
  match optimizeChecked m observableWires with
  | .error e => { name := m.name, preexisting := wellFormed m, failure := some e, eq := .skipped "ill-formed" }
  | .ok o =>
    let eq := if m.isPrimitive then .skipped "primitive" else checkEquivalent m o runs cycles
    { name := m.name, preexisting := wellFormed m, failure := none, eq := eq }

def ModuleAudit.failed (a : ModuleAudit) : Bool :=
  a.failure.isSome || a.eq.isFailure

/-- Audit every module of a design. -/
def auditDesign (d : Design) (observableWires : Option (List String) := none) : List ModuleAudit :=
  d.modules.map (auditModule · observableWires)

/-- The hook the elaborator commands call: when `SPARKLE_IR_AUDIT` is set,
    audit the design, print one line per module to stderr, and fail on any
    violation or mismatch.  Does nothing otherwise. -/
def auditDesignIfEnabled (d : Design) (observableWires : Option (List String) := none) :
    IO Unit := do
  if (← IO.getEnv "SPARKLE_IR_AUDIT").isNone then return
  let mut bad := 0
  for a in auditDesign d observableWires do
    let pre := if a.preexisting.isEmpty then "" else s!" [input already ill-formed: {a.preexisting.length}]"
    let line :=
      match a.failure with
      | some e => s!"FAIL {e}"
      | none => a.eq.render
    IO.eprintln s!"[ir-audit] {a.name}: {line}{pre}"
    if a.failed then bad := bad + 1
  -- `SPARKLE_IR_AUDIT=warn` reports without aborting (survey runs over many
  -- designs); any other value aborts on the first failing design.
  if bad > 0 && (← IO.getEnv "SPARKLE_IR_AUDIT") != some "warn" then
    throw (IO.userError s!"ir-audit: {bad} module(s) failed (see [ir-audit] lines)")

end Sparkle.IR.Audit
