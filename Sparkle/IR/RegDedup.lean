/-
  Duplicate-hardware merging by bisimulation (registers included).

  `runCircuitH` evaluates the user's `circuit do` body twice — once
  inside its own `Signal.loop` for the register next-state and once
  outside for the returned value.  A circuit INSTANTIATED inside that
  body (a helper `circuit do`, or `demoPID` inside `closedLoopCircuit`)
  is therefore translated twice by the elaborator, and its registers
  are emitted twice: the outer registers read one copy, the returned
  value reads the other.  Measured: 3 registers for a 2-register
  design, 5 for `closedLoopCircuit`'s 3.  The two copies are
  identical recurrences, so the emitted hardware is genuinely
  doubled.

  The elaborator's expression caches cannot reliably see this: the two
  passes reduce the body differently (an outer register read reaches
  one pass as a `Reg.mk … live` projection and the other as a named
  let wire), so no syntactic key is stable.  This pass merges the
  copies where the question is well-posed — at the IR level — by
  partition refinement: start with every defined node (assigned wire
  or register output) in one class and split classes by the node's
  defining statement with references canonicalised to their classes
  (register: reset, clock, initial value, next-state expression;
  wire: its expression).  The fixpoint is the coarsest bisimulation,
  so two nodes in one class carry equal values at every cycle (by
  induction on cycles: same initial value, same function of
  same-class predecessors).  Merging them is then a sequential-
  equivalence-preserving rewrite — exactly what the wire-level CSE in
  the optimizer does, extended to the cyclic case.  No name is dropped:
  non-representatives become aliases of the representative (module
  outputs are preferred as representatives).

  References to nodes this pass does not classify (module inputs,
  multi-port memory read ports, sub-instance outputs) stay as themselves —
  distinct free symbols — so the analysis is conservative.
-/
import Sparkle.IR.AST
import Sparkle.IR.Optimize

namespace Sparkle.IR.RegDedup

open Sparkle.IR.AST Sparkle.IR.Type Std

/-- Canonical form of an expression under a class map: references to
    classified nodes become their class id, everything else is kept. -/
partial def canonExpr (alias : HashMap String String) (cls : HashMap String Nat) :
    Expr → Expr
  | .ref n =>
    -- an alias `y := x` denotes x: look through alias chains first, so
    -- the two copies' differently-named routes to one wire agree
    let n := Sparkle.IR.Optimize.resolveSubst alias n
    match cls.get? n with
    | some k => .ref s!"#{k}"
    | none => .ref n
  | .op o args => .op o (args.map (canonExpr alias cls))
  | .concat args => .concat (args.map (canonExpr alias cls))
  | .slice e hi lo => .slice (canonExpr alias cls e) hi lo
  | .sliceDim e hi lo => .sliceDim (canonExpr alias cls e) hi lo
  | .index a i => .index (canonExpr alias cls a) (canonExpr alias cls i)
  | e => e

/-- The defining node of a statement, if it defines a single wire. -/
def definedNode : Stmt → Option String
  | .assign lhs _ => some lhs
  | .register out _ _ _ _ => some out
  -- a single-port memory is a node named by its read data: a state node
  -- (the read latch) for a synchronous read, a combinational node
  -- (`contents[ra]`, same cycle) for a combinational read — two copies
  -- with the same write port hold the same contents at every cycle
  -- (both start at 0), so same read address ⇒ same read data either
  -- way (multi-port memories are left alone)
  | .memory _ _ _ _ _ _ _ _ rd _ [] [] => some rd
  | _ => none

/-- The declared type of a node, when it is a FIXED width (`bit` or
    `bitVector n`).  A symbolic width, an array or an undeclared name is
    `none`: such a node is never merged and never looked through. -/
def fixedTy (tys : HashMap String HWType) (n : String) : Option HWType :=
  match tys.get? n with
  | some t@(.bit) => some t
  | some t@(.bitVector _) => some t
  | _ => none

/-- A node's refinement signature: its own current class (so classes
    only ever split), its declared type (`tyKey`: two nodes of different
    widths carry different values even when their defining statements
    agree — a register or wire truncates its input to its own width),
    plus its defining statement with references canonicalised. -/
def sigOf (alias : HashMap String String) (cls : HashMap String Nat) (self : Nat)
    (tyKey : String) : Stmt → String
  | .assign _ rhs => s!"{self}|{tyKey}|A|{repr (canonExpr alias cls rhs)}"
  | .register _ clk (rstN, rk) input init =>
    s!"{self}|{tyKey}|R|{clk}|{rstN}|{repr rk}|{init}|{repr (canonExpr alias cls input)}"
  | .memory _ aw dw clk wa wd we ra _ cr _ _ =>
    -- same write port ⇒ same contents at every cycle (both start at 0);
    -- same read address (and read kind) ⇒ same read data
    s!"{self}|{tyKey}|M|{cr}|{aw}|{dw}|{clk}|{repr (canonExpr alias cls wa)}|{repr (canonExpr alias cls wd)}|{repr (canonExpr alias cls we)}|{repr (canonExpr alias cls ra)}"
  | _ => s!"{self}|{tyKey}|?"

/-- Merge bisimilar nodes.  Internal (`_tmp_*`) non-representatives become
    plain aliases `n := rep` (a duplicate register's output turns into an
    alias of the surviving register); user-named nodes keep their own
    statement is replaced by the alias as well (see below). -/
def mergeDuplicates (m : Module) (attrAware : Bool := false) : Module := Id.run do
  let nodes : List (String × Stmt) := m.body.filterMap fun st =>
    (definedNode st).map fun n => (n, st)
  if nodes.length < 2 then return m
  let tys : HashMap String HWType :=
    (m.inputs ++ m.outputs ++ m.wires).foldl (fun h p => h.insert p.name p.ty) {}
  -- plain aliases `y := x` (x ≠ y): canonical forms look through them —
  -- only when both sides have the SAME fixed width (an assignment to a
  -- narrower wire truncates, so `y` is not `x` there)
  let alias : HashMap String String := m.body.foldl (init := {}) fun h st =>
    match st with
    | .assign y (.ref x) =>
      if x != y && (fixedTy tys x).isSome && fixedTy tys x == fixedTy tys y then
        h.insert y x else h
    | _ => h
  -- `attrAware` (vendor-specific output only): synthesis attributes on a
  -- node (`Module.signalAttributes`) are part of its key, so two nodes with
  -- different attributes are never merged (a `dontTouch` or `asyncReg`
  -- copy must not become an alias of a plain one). The default ignores
  -- attributes, so the merge — and every output built on it — is the same
  -- as for the design without attributes.
  let attrsOf : HashMap String (List Sparkle.IR.SynthAttr.SynthAttr) :=
    m.signalAttributes.foldl (init := {}) fun h (n, as) => h.insert n (h.getD n [] ++ as)
  let attrKey (n : String) : String :=
    if !attrAware then "" else
    match attrsOf.get? n with
    | some as@(_ :: _) => s!"|S{repr as}"
    | _ => ""
  -- a node of unknown or symbolic width gets a key of its own: never merged
  let tyKeyOf (n : String) : String :=
    match fixedTy tys n with
    | some t => s!"T{repr t}{attrKey n}"
    | none => s!"U{n}"
  -- partition refinement from the coarsest partition
  let mut cls : HashMap String Nat := nodes.foldl (fun h (n, _) => h.insert n 0) {}
  let mut nClasses := 1
  for _ in [0:nodes.length + 1] do
    let mut ids : HashMap String Nat := {}
    let mut next : HashMap String Nat := {}
    for (n, st) in nodes do
      let s := sigOf alias cls (cls.getD n 0) (tyKeyOf n) st
      let k := match ids.get? s with
        | some k => k
        | none => ids.size
      ids := ids.insert s k
      next := next.insert n k
    let n' := ids.size
    cls := next
    if n' == nClasses then break
    nClasses := n'
  if nClasses == nodes.length then return m
  -- User-named nodes (`_gen_<binder>`, module outputs — anything not an
  -- elaborator-internal `_tmp_*`) are read BY NAME at runtime (the JIT's
  -- wire table: `_gen_trap_taken`, `_gen_done`), and a plain alias would
  -- be folded away by the optimizer's copy propagation.  They therefore
  -- keep their own defining statement (with references renamed); only
  -- internal nodes are aliased.
  -- The representative is the FIRST member in body order: an alias must
  -- point at an already-defined node, or the body's definition-before-use
  -- order (which the certified chain's `woCheck` requires) would break.
  let mut rep : HashMap Nat String := {}
  for (n, _) in nodes do
    let k := cls.getD n 0
    if !rep.contains k then rep := rep.insert k n
  -- Every non-representative becomes an alias — user-named ones too: the
  -- optimizer's DCE keeps observable/output wires, so a name read at
  -- runtime survives as `_gen_x := rep`, and a name nobody declared
  -- observable was never guaranteed to survive CSE anyway.
  let mut subst : HashMap String String := {}
  for (n, _) in nodes do
    let r := rep.getD (cls.getD n 0) n
    if r != n then subst := subst.insert n r
  if subst.isEmpty then return m
  let rename := Sparkle.IR.Optimize.renameRefs subst
  let body := m.body.map fun st =>
    match definedNode st with
    | some n =>
      match subst.get? n with
      | some r => .assign n (.ref r)
      | none => Sparkle.IR.Optimize.mapStmtExprs rename st
    | none => Sparkle.IR.Optimize.mapStmtExprs rename st
  -- With `attrAware`, a merged node had the same attributes as its
  -- representative (they are part of the key), so its own entry is dropped:
  -- the attributes stay on the surviving register / memory / wire, not on
  -- the alias.
  return { m with
    body := body,
    assertions := m.assertions.map fun (n, e) => (n, rename e),
    signalAttributes := if attrAware then
      m.signalAttributes.filter fun (n, _) => !subst.contains n
    else m.signalAttributes }

def mergeDuplicatesDesign (d : Design) (attrAware : Bool := false) : Design :=
  { d with modules := d.modules.map (mergeDuplicates · attrAware) }

end Sparkle.IR.RegDedup
