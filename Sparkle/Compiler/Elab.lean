/-
  Elaborator & Compiler

  Translates Lean expressions into hardware netlists using metaprogramming.
  This bridges the gap between high-level Signal code and low-level IR.
-/

import Lean
import Sparkle.IR.Builder
import Sparkle.IR.AST
import Sparkle.IR.Type
import Sparkle.IR.Specialize
import Sparkle.Data.BitPack
import Sparkle.Backend.Verilog
import Sparkle.Backend.CSim
import Sparkle.Backend.CudaSim
import Sparkle.Backend.CudaIntra
import Sparkle.IR.Optimize
import Sparkle.IR.Audit
import Sparkle.IR.DumpHook
import Sparkle.IR.Semantics
import Sparkle.IR.ZeroWidth
import Sparkle.IR.RegDedup
import Sparkle.Compiler.DRC
import Sparkle.Compiler.InlineAttr
import Sparkle.Compiler.SynthAttrAttr
import Sparkle.Compiler.ListArgEval
import Sparkle.Core.Signal
import Sparkle.Core.SynthAttr
import Sparkle.Core.Vector
import Sparkle.Core.CircuitMonad
import Sparkle.Display.Mime

namespace Sparkle.Compiler.Elab

open Lean Lean.Elab Lean.Elab.Command Lean.Meta
open Sparkle.IR.Builder
open Sparkle.IR.AST (Operator Port Module Expr Stmt)
open Sparkle.IR.Type
open Sparkle.Backend.Verilog

initialize registerTraceClass `sparkle.compiler

instance : Inhabited Sparkle.IR.AST.Port := ⟨{ name := "default", ty := .bit }⟩


/-- Compiler state tracking variable mappings and context -/
structure CompilerState where
  varMap : Std.HashMap FVarId String := {}  -- Map Lean variables to wire names
  dimVarMap : List (FVarId × DimExpr) := [] -- Retained Nat binders to symbolic dimensions
  clockWire : Option String := none       -- Name of clock wire (if any)
  symbolicMode : Bool := false -- Fail closed even when no binder was retained
  resetWire : Option String := none       -- Name of reset wire (if any)
  -- Expression-keyed memoization for `translateExprToWire`.
  -- When the ρ-generic synthesis splits a multi-output return
  -- into N leaves, each leaf's expression shares the same
  -- sub-structure (the body's `Signal.loop` chain), so caching
  -- by Expr key keeps the cost O(body) instead of O(N × body).
  -- Optional so `CompilerState.default` (used by the test
  -- harness via `{}` literals) stays trivially constructible;
  -- `synthesizeCombinational` populates it before the first
  -- translate call.
  -- Content-addressed expression cache.
  -- Key type: `Lean.ExprStructEq` — Lean stdlib's wrapper that
  -- uses `Expr.equal` (structural equality on the AST,
  -- inclusive of binder names) for BEq, and `Expr.hash` for
  -- Hashable.  Both are pure DAG-content fns, so two
  -- structurally-identical expressions emitted by separate
  -- elaboration paths (e.g. `kvHw a b c d e` re-elaborated
  -- once per register-write) collide on the same key
  -- regardless of pointer identity.
  --
  -- The original cache used `Std.HashMap Lean.Expr String`,
  -- which via `Expr.eqv` / `BEq Expr` was effectively pointer-
  -- equal cache lookup with fast-path-only structural fallback.
  -- That cache hit < 10% on FSM-shape circuits because Lean's
  -- elaborator routinely re-elaborates the same sub-tree into
  -- fresh Expr objects with identical hash but distinct
  -- pointer identity.  Switching to `ExprStructMap` collapses
  -- those duplicates onto the same wire.
  exprCache : Option (IO.Ref (Lean.ExprStructMap String)) := none

/-- Optional per-design audit and dump (environment-variable driven; both are
    no-ops when their variable is unset).  `SPARKLE_IR_AUDIT=1` re-checks IR
    well-formedness after every optimizer phase and compares optimized with
    unoptimized behaviour by simulation (`Sparkle.IR.Audit`); a violation
    aborts the command.  `SPARKLE_IR_DUMP_DIR=dir` writes the optimized
    SystemVerilog of every module (`Sparkle.IR.DumpHook`). -/
def auditOptimized {m : Type → Type} [Monad m] [MonadLiftT IO m]
    (d : Sparkle.IR.AST.Design) (observableWires : Option (List String)) : m Unit := do
  liftM (m := IO) (Sparkle.IR.Audit.auditDesignIfEnabled d observableWires)
  liftM (m := IO) (Sparkle.IR.DumpHook.dumpDesignIfEnabled d observableWires)

/-- Compiler monad: combines CircuitM builder with MetaM -/
abbrev CompilerM := ReaderT CompilerState (StateT CircuitState MetaM)

namespace CompilerM

/-- Get the current compiler state (from ReaderT) -/
def getCompilerState : CompilerM CompilerState :=
  read

end CompilerM

/-- Persistent fvar-to-wire-name map.  Complements
    `CompilerState.varMap` (which is reader-scoped and
    expires at the end of each `withVarMapping` block).
    `Signal.loop`'s lambda binder needs to be resolvable
    for the ENTIRE synth pass — its body's wire references
    are cached by the expression cache and revisited by
    later `splitReturnLeaves` leaves after the original
    `withVarMapping` block has exited.  Without a persistent
    fallback, those revisits resolve the loop fvar through
    the unfolder, which picks the wrong wire. -/
private initialize sparkleFvarWireMap :
    IO.Ref (Std.HashMap Lean.Name String) ← IO.mkRef {}

namespace CompilerM

/-- Lookup a variable mapping.  Consults the reader-scoped
    `varMap` first, then falls back to the persistent
    `sparkleFvarWireMap` IORef. -/
def lookupVar (fvarId : FVarId) : CompilerM (Option String) := do
  let s ← getCompilerState
  match s.varMap.get? fvarId with
  | some w => return some w
  | none =>
    let m ← liftMetaM (sparkleFvarWireMap.get : IO _)
    return m.get? fvarId.name

/-- Lookup a retained symbolic dimension variable. -/
def lookupDimVar (fvarId : FVarId) : CompilerM (Option DimExpr) := do
  let s ← getCompilerState
  return s.dimVarMap.lookup fvarId

/-- Execute an action with a retained Nat binder in scope. -/
def withDimVarMapping {α : Type} (fvarId : FVarId) (dimension : DimExpr)
    (k : CompilerM α) : CompilerM α := do
  let oldState ← getCompilerState
  let newState := { oldState with dimVarMap := (fvarId, dimension) :: oldState.dimVarMap }
  withReader (fun _ => newState) k

/-- Execute an action with an additional variable mapping in scope -/
def withVarMapping {α : Type} (fvarId : FVarId) (wireName : String) (k : CompilerM α) : CompilerM α := do
  let oldState ← getCompilerState
  let newState := { oldState with varMap := oldState.varMap.insert fvarId wireName }
  withReader (fun _ => newState) k

/-- Execute an action with a new local declaration in MetaM scope -/
def withLocalDecl {α : Type} (name : Name) (type : Lean.Expr) (k : Lean.Expr → CompilerM α) : CompilerM α := do
  let ctx ← read
  let s ← get
  let (res, newS) ← liftMetaM <| withLocalDeclD name type fun fvar => do
    (k fvar ctx).run s
  set newS
  return res

/-- Execute an action with a new let declaration in MetaM scope (for logic values) -/
def withLetDecl {α : Type} (name : Name) (type : Lean.Expr) (value : Lean.Expr) (k : Lean.Expr → CompilerM α) : CompilerM α := do
  let ctx ← read
  let s ← get
  let (res, newS) ← liftMetaM <| Lean.Meta.withLetDecl name type value fun fvar => do
    (k fvar ctx).run s
  set newS
  return res

/-- Lift MetaM into CompilerM -/
def liftMetaM {α : Type} (m : MetaM α) : CompilerM α :=
  liftM m

end CompilerM

/-- Wire-width cache: `wireName → bit width`.  Populated by
    `makeWire`, `addInput`, `addOutput`; consumed by `getWireWidth`.
    Avoids the O(n) linear scan that dominated runtime on FSM-
    shape circuits (handleTupleProjections / handleMux call
    getWireWidth in their hot loops, turning a ~5000-wire design
    into an O(n²) walk). -/
private initialize sparkleWireWidthCache :
    IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

namespace CompilerM

/-- Lift CircuitM operations by modifying the circuit state -/
private def legacyCacheWidth? : HWType → Option Nat
  | .bitVector width => some width
  | .bit => some 1
  | .array _ _ => some 8
  | .bitVectorDim _ => none

def makeWire (hint : String) (ty : HWType) (named : Bool := false) : CompilerM String := do
  let cs ← get
  let (name, cs') := CircuitM.makeWire hint ty named cs
  set cs'
  -- Populate the wire-width cache so subsequent `getWireWidth name`
  -- is O(1) instead of an O(n) module.wires scan.
  if let some width := legacyCacheWidth? ty then
    liftMetaM (sparkleWireWidthCache.modify (·.insert name width))
  return name

def freshName (hint : String) (named : Bool := false) : CompilerM String := do
  let cs ← get
  let (name, cs') := CircuitM.freshName hint named cs
  set cs'
  return name

/-- Elaborated (Signal / BitVec) shifts are fixed-width: `x <<< k` keeps the
    width of `x`, which `IR.Semantics` models by masking.  Backends size a
    bare `.op .shl` from its context instead (Verilog-parsed IR relies on
    that, so `x << k` may grow to `width(x) + k`), so state the truncation
    explicitly, as a slice to the shifted operand's width.  `we` gives the
    width of a wire. -/
private partial def fixShlWidths (we : String → Nat) :
    Sparkle.IR.AST.Expr → Sparkle.IR.AST.Expr
  | .op .shl [a, b] =>
    let a' := fixShlWidths we a
    let b' := fixShlWidths we b
    let wa := Sparkle.IR.Semantics.widthOf we a'
    let e := Sparkle.IR.AST.Expr.op .shl [a', b']
    if wa == 0 then e else .slice e (wa - 1) 0
  | .op o args => .op o (args.map (fixShlWidths we))
  | .concat args => .concat (args.map (fixShlWidths we))
  | .slice e hi lo => .slice (fixShlWidths we e) hi lo
  | e => e

def emitAssign (lhs : String) (rhs : Sparkle.IR.AST.Expr) : CompilerM Unit := do
  let cache ← liftMetaM (sparkleWireWidthCache.get : IO _)
  let rhs := fixShlWidths (fun n => cache.getD n 0) rhs
  let cs ← get
  let ((), cs') := CircuitM.emitAssign lhs rhs cs
  set cs'

def addInput (name : String) (ty : HWType) : CompilerM Unit := do
  let cs ← get
  let ((), cs') := CircuitM.addInput name ty cs
  set cs'
  if let some width := legacyCacheWidth? ty then
    liftMetaM (sparkleWireWidthCache.modify (·.insert name width))


def addOutput (name : String) (ty : HWType) : CompilerM Unit := do
  let cs ← get
  let ((), cs') := CircuitM.addOutput name ty cs
  set cs'
  if let some width := legacyCacheWidth? ty then
    liftMetaM (sparkleWireWidthCache.modify (·.insert name width))

/-- Look up the HW width of a wire by name (from wires, inputs, or outputs) -/
def getWireWidth (wireName : String) : CompilerM Nat := do
  -- Hot path: O(1) lookup via the per-synth wire-width cache,
  -- populated by `makeWire` and `addInput` / `addOutput`.  The
  -- old implementation scanned `cs.module.wires ++ inputs ++
  -- outputs` linearly, which is O(n) per call and O(n^2)
  -- overall on FSM-shape circuits with thousands of wires.
  let cache ← liftMetaM (sparkleWireWidthCache.get : IO _)
  match cache.get? wireName with
  | some w => return w
  | none =>
    -- Fallback: linear scan of the module's ports.  This only
    -- happens for wires that bypass the cache-populating helpers
    -- (e.g. external bindings, or `clk`/`rst` ports added without
    -- going through our IO.Ref-tracked path).
    let cs ← get
    let allPorts := cs.module.wires ++ cs.module.inputs ++ cs.module.outputs
    match allPorts.find? (fun p => p.name == wireName) with
    | some p =>
      let w ← match legacyCacheWidth? p.ty with
        | some width => pure width
        | none => liftMetaM $ throwError
            s!"Wire '{wireName}' has a symbolic width; this operation requires a concrete width"
      liftMetaM (sparkleWireWidthCache.modify (·.insert wireName w))
      return w
    | none => liftMetaM $ throwError
        s!"getWireWidth: wire '{wireName}' is not declared as a wire, input or output of the module being built"

def emitRegister (hint : String) (clk : String) (rst : String)
    (input : Sparkle.IR.AST.Expr) (initVal : Nat) (ty : HWType)
    (named : Bool := false)
    (resetKind : Sparkle.IR.Type.ResetKind := .asynchronous)
    : CompilerM String := do
  let cs ← get
  let (name, cs') := CircuitM.emitRegister hint clk rst input initVal ty
                       (named := named) (resetKind := resetKind) cs
  set cs'
  -- Register the output wire width so downstream `getWireWidth`
  -- lookups hit the cache instead of falling back to a linear
  -- scan over `module.wires` (which dominates wall time when
  -- the wire list grows into the thousands — Issue #67).
  if let some width := legacyCacheWidth? ty then
    liftMetaM (sparkleWireWidthCache.modify (·.insert name width))
  return name

/-- Look up a wire width without forcing retained dimensions to concrete Nats. -/
def getWireWidthDim (wireName : String) : CompilerM DimExpr := do
  let cs ← get
  let allPorts := cs.module.wires ++ cs.module.inputs ++ cs.module.outputs
  match allPorts.find? (fun p => p.name == wireName) with
  | some port => return port.ty.bitWidthDim
  | none => liftMetaM $ throwError s!"Cannot determine hardware width for wire '{wireName}'"


def emitMemory (hint : String) (addrWidth dataWidth : Nat) (clk : String)
    (writeAddr writeData writeEnable readAddr : Sparkle.IR.AST.Expr) (named : Bool := false) : CompilerM String := do
  let cs ← get
  let (name, cs') := CircuitM.emitMemory hint addrWidth dataWidth clk writeAddr writeData writeEnable readAddr named cs
  set cs'
  liftMetaM (sparkleWireWidthCache.modify (·.insert name dataWidth))
  return name

def emitMemoryComboRead (hint : String) (addrWidth dataWidth : Nat) (clk : String)
    (writeAddr writeData writeEnable readAddr : Sparkle.IR.AST.Expr) (named : Bool := false) : CompilerM String := do
  let cs ← get
  let (name, cs') := CircuitM.emitMemoryComboRead hint addrWidth dataWidth clk writeAddr writeData writeEnable readAddr named cs
  set cs'
  liftMetaM (sparkleWireWidthCache.modify (·.insert name dataWidth))
  return name

def emitInstance (moduleName : String) (instName : String) (connections : List (String × Sparkle.IR.AST.Expr)) : CompilerM Unit := do
  let cs ← get
  let ((), cs') := CircuitM.emitInstance moduleName instName connections cs
  set cs'

def addModuleToDesign (m : Sparkle.IR.AST.Module) : CompilerM Unit := do
  let cs ← get
  let ((), cs') := CircuitM.addModuleToDesign m cs
  set cs'

/-- Add a retained parameter, rejecting duplicate module declarations. -/
def addParameter (name : String) (defaultValue : Nat) : CompilerM Unit := do
  let cs ← get
  if cs.module.parameters.any (fun parameter => parameter.name == name) then
    liftMetaM $ throwError s!"Duplicate retained hardware parameter '{name}'"
  let ((), cs') := CircuitM.addParameter name defaultValue cs
  set cs'

end CompilerM

/--
  Primitive Registry: Maps Lean function names to IR operators
-/
def primitiveRegistry : List (Name × Sparkle.IR.AST.Operator) :=
  [
    -- Logical operations
    (``BitVec.and, .and),
    (``HAnd.hAnd, .and),
    (``BitVec.or, .or),
    (``HOr.hOr, .or),
    (``BitVec.xor, .xor),
    (``HXor.hXor, .xor),
    -- Arithmetic operations
    (``BitVec.add, .add),
    (``HAdd.hAdd, .add),
    (``BitVec.sub, .sub),
    (``HSub.hSub, .sub),
    (``BitVec.mul, .mul),
    (``HMul.hMul, .mul),
    -- Comparison operations (unsigned)
    (``BitVec.ult, .lt_u),
    (``BitVec.ule, .le_u),
    (``LT.lt, .lt_u),
    (``LE.le, .le_u),
    (``BEq.beq, .eq),
    -- Comparison operations (signed)
    (``BitVec.slt, .lt_s),
    (``BitVec.sle, .le_s),
    -- Shift operations (BitVec × BitVec via typeclass operators <<<, >>>)
    (``HShiftLeft.hShiftLeft, .shl),
    (``ShiftLeft.shiftLeft, .shl),
    (``HShiftRight.hShiftRight, .shr),
    (``ShiftRight.shiftRight, .shr),
    -- Negation (unary: -x)
    (``Neg.neg, .neg),
    (``BitVec.neg, .neg),
    -- Bitwise NOT (unary: ~~~x)
    (``Complement.complement, .not),
    (``BitVec.not, .not),
    -- Arithmetic shift right (BitVec × BitVec wrapper for sshiftRight)
    (``Sparkle.Core.Signal.ashr, .asr),
    -- Boolean operations (for Signal dom Bool combinators)
    (``Bool.not, .not),
    (``not, .not),
    (``Bool.and, .and),
    (``Bool.or, .or),
    (``Bool.xor, .xor)
  ]

def isPrimitive (name : Name) : Bool :=
  primitiveRegistry.any (fun (n, _) => n == name)

def getOperator (name : Name) : Option Operator :=
  primitiveRegistry.lookup name

/-- A lambda body `op … p` whose LAST argument is the lambda parameter itself
    (`.bvar 0`) and whose other arguments do not mention it.  A map shortcut
    that applies `op` to the operand's wire (`~~~x`, `-x`, `extractLsb' s l x`,
    `zeroExtend w x`, `setWidth w x`) may only take such a body:
    `!(c == 0#7)`, `extractLsb' 0 4 (~~~x)` or `zeroExtend 16 (~~~x)` have the
    same head but a compound operand, and a constant body has none; lowering
    them on the wire would drop the inner term (GitHub #269 follow-up, the
    nested-map counterexample). -/
def isUnaryOfParam (body : Lean.Expr) : Bool :=
  let args := body.getAppArgs
  args.back? == some (.bvar 0) && args.pop.all (!·.hasLooseBVars)

partial def inferHWType (type : Lean.Expr) : MetaM (Option HWType) := do
  -- Use `.all` transparency so reducible defs like `HList`
  -- (which unfolds to a nested `Prod`/`Unit` chain via
  -- pattern-match) are reduced past their match head.
  let type ← withTransparency TransparencyMode.all $ whnf type
  match type with
  | .app (.const ``BitVec _) width =>
    -- Width can be direct literal or OfNat wrapper
    let w ← extractWidth width
    return some (if w == 1 then .bit else .bitVector w)
  | .const ``Bool _ =>
    return some .bit
  | .const ``Unit _ =>
    -- `Unit` / `PUnit` are the terminator of an `HList` Prod
    -- chain; they carry no bits.  Returning `.bitVector 0`
    -- lets `Prod` chains ending in `Unit` keep accumulating
    -- widths correctly.
    return some (.bitVector 0)
  | .const ``PUnit _ =>
    return some (.bitVector 0)
  | .app (.app (.const ``Prod _) ty1) ty2 =>
    -- Product type: concatenate the two types.  Zero-width
    -- components (from a `Unit`/`PUnit` terminator at the end
    -- of an `HList` chain) are handled by the bitVector match
    -- arm — `bitVector 0 + bitVector w = bitVector w`.
    match ← inferHWType ty1, ← inferHWType ty2 with
    | some (.bitVector w1), some (.bitVector w2) => return some (.bitVector (w1 + w2))
    | some .bit, some (.bitVector w2) => return some (.bitVector (1 + w2))
    | some (.bitVector w1), some .bit => return some (.bitVector (w1 + 1))
    | some .bit, some .bit => return some (.bitVector 2)
    | _, _ => return none
  | .app (.app (.const ``Sparkle.Core.Vector.HWVector _) elemType) size =>
    -- HWVector α n: extract element type and size
    let n ← extractWidth size
    match ← inferHWType elemType with
    | some hwElemType => return some (.array n hwElemType)
    | none => return none
  | _ =>
    -- User structure type (e.g. KvHwOut dom).  If the type is
    -- a constant application to a structure whose fields are all
    -- `Signal dom <hw type>`, treat the whole struct as the
    -- concatenation of its field HW widths.  This lets
    -- @[hardware_module] defs with user-defined output records
    -- (Ethernet.RxOut, MemcachedHW.KvHwOut) be inferred without
    -- a manual `Wireable` instance.
    let env ← getEnv
    let fn := type.getAppFn
    match fn with
    | .const structName _ =>
      if let some _ := env.find? structName then
        if isStructure env structName then
          let fields := getStructureFieldsFlattened env structName
          let typeArgs := type.getAppArgs
          let mut totalW : Nat := 0
          let mut allOk := true
          for fieldName in fields do
            let projName := structName ++ fieldName
            match env.find? projName with
            | none => allOk := false; break
            | some _ =>
              let projExpr := mkAppN (.const projName []) typeArgs
              let fieldType ← inferType projExpr
              -- field type is `<struct> → α`; we want the codomain
              let codomain ← match fieldType with
                | .forallE _ _ body _ => pure body
                | _ => pure fieldType
              -- codomain is typically `Signal dom α`; strip Signal.
              let codomain ← whnf codomain
              let inner := match codomain with
                | .app (.app sf _) a =>
                  match sf with
                  | .const sname _ =>
                    if sname.toString.endsWith "Signal" then a else codomain
                  | _ => codomain
                | _ => codomain
              match ← inferHWType inner with
              | some (.bitVector w) => totalW := totalW + w
              | some .bit => totalW := totalW + 1
              | _ => allOk := false; break
          if allOk && totalW > 0 then
            return some (.bitVector totalW)
      return none
    | _ => return none
where
  extractWidth (e : Lean.Expr) : MetaM Nat := do
    let e ← whnf e
    match e with
    | .lit (.natVal n) => return n
    | .app _ _ =>
      let fnConst := e.getAppFn
      let args := e.getAppArgs
      if fnConst.isConstOf ``OfNat.ofNat && args.size >= 2 then
        -- OfNat.ofNat Type n inst -> extract n
        extractWidth args[1]!
      -- Closed Nat arithmetic: widths of width-generic IP (`BitVec (w + f)`,
      -- `BitVec (W + 1)`, …) reach here as `Nat.succ`/`Nat.add`/… applications
      -- after `whnf` — `whnf` only exposes the head.  Evaluate structurally.
      --
      -- ⚠ Previously these fell into the silent `return 8` default below,
      -- which MISCOMPILES: a 49-bit signal gets an 8-bit wire and the mux
      -- feeding a 49-bit register truncates to zero.  Caught by iverilog
      -- simulation of the emitted `IP/Control/DividerQ` RTL (the divisor
      -- register never latched); invisible to every Lean-side test.
      else if fnConst.isConstOf ``Nat.succ && args.size == 1 then
        return (← extractWidth args[0]!) + 1
      else if fnConst.isConstOf ``Nat.add && args.size == 2 then
        return (← extractWidth args[0]!) + (← extractWidth args[1]!)
      else if fnConst.isConstOf ``Nat.sub && args.size == 2 then
        return (← extractWidth args[0]!) - (← extractWidth args[1]!)
      else if fnConst.isConstOf ``Nat.mul && args.size == 2 then
        return (← extractWidth args[0]!) * (← extractWidth args[1]!)
      else if fnConst.isConstOf ``Nat.pow && args.size == 2 then
        return (← extractWidth args[0]!) ^ (← extractWidth args[1]!)
      else if fnConst.isConstOf ``Nat.mod && args.size == 2 then
        return (← extractWidth args[0]!) % (← extractWidth args[1]!)
      else if fnConst.isConstOf ``Nat.div && args.size == 2 then
        return (← extractWidth args[0]!) / (← extractWidth args[1]!)
      else if (fnConst.isConstOf ``HAdd.hAdd || fnConst.isConstOf ``HSub.hSub ||
               fnConst.isConstOf ``HMul.hMul || fnConst.isConstOf ``HPow.hPow)
              && args.size >= 6 then
        let a ← extractWidth args[4]!
        let b ← extractWidth args[5]!
        if fnConst.isConstOf ``HAdd.hAdd then return a + b
        else if fnConst.isConstOf ``HSub.hSub then return a - b
        else if fnConst.isConstOf ``HMul.hMul then return a * b
        else return a ^ b
      else
        widthStuck e
    | _ => widthStuck e
  /-- The width did not reduce at default transparency: retry once at `.all`
      (so an `@[irreducible]` constant still resolves), otherwise refuse.  A
      guessed 8 would silently build a wrong-width port. -/
  widthStuck (e : Lean.Expr) : MetaM Nat := do
    let e' ← withTransparency TransparencyMode.all $ whnf e
    if e' != e then extractWidth e'
    else throwError
      "cannot determine the width of `{e}`: it is neither a literal nor closed Nat \
       arithmetic.  Write the width as a numeric literal, use a reducible constant, or \
       synthesise through the parameterized API so the binder is retained."

/-- Preserve a retained top-level Nat binder as a closed symbolic dimension. -/
partial def extractDimExpr (expr : Lean.Expr) : CompilerM DimExpr := do
  let expr ← CompilerM.liftMetaM (whnf expr)
  match expr with
  | .lit (.natVal value) => return .literal value
  | .fvar fvarId =>
    match ← CompilerM.lookupDimVar fvarId with
    | some dimension => return dimension
    | none =>
      let declaration ← CompilerM.liftMetaM fvarId.getDecl
      CompilerM.liftMetaM $ throwError
        (s!"Symbolic Nat binder '{declaration.userName}' is used as a hardware dimension " ++
         "but was not retained as a module parameter.\n" ++
         "Use the parameterized synthesis API and provide a default for this binder.")
  | _ =>
    let fn := expr.getAppFn
    let args := expr.getAppArgs
    match fn with
    | .const name _ =>
      let binary (constructor : DimExpr → DimExpr → DimExpr) : CompilerM DimExpr := do
        if args.size < 2 then
          CompilerM.liftMetaM $ throwError s!"Malformed symbolic dimension operation {name}"
        let lhs ← extractDimExpr args[args.size - 2]!
        let rhs ← extractDimExpr args[args.size - 1]!
        return constructor lhs rhs
      if name == ``Nat.add then binary DimExpr.mkAdd
      else if name == ``Nat.sub then binary DimExpr.mkSub
      else if name == ``Nat.mul then binary DimExpr.mkMul
      else if name == ``Nat.div then binary .div
      else if name == ``Nat.mod then binary .mod
      else if name == ``Nat.pow then binary .pow
      else if name == ``Nat.min then binary .min
      else if name == ``Nat.max then binary .max
      else if name == ``Nat.succ && !args.isEmpty then
        return DimExpr.mkAdd (← extractDimExpr args.back!) (.literal 1)
      else if name == ``OfNat.ofNat && args.size >= 2 then
        extractDimExpr args[1]!
      else if (name == ``HAdd.hAdd || name == ``HSub.hSub ||
               name == ``HMul.hMul || name == ``HPow.hPow ||
               name == ``HMod.hMod || name == ``HDiv.hDiv) && args.size >= 6 then
        let lhs ← extractDimExpr args[4]!
        let rhs ← extractDimExpr args[5]!
        if name == ``HAdd.hAdd then return DimExpr.mkAdd lhs rhs
        else if name == ``HSub.hSub then return DimExpr.mkSub lhs rhs
        else if name == ``HMul.hMul then return DimExpr.mkMul lhs rhs
        else if name == ``HPow.hPow then return .pow lhs rhs
        else if name == ``HMod.hMod then return .mod lhs rhs
        else return .div lhs rhs
      else
        let rendered ← CompilerM.liftMetaM (ppExpr expr)
        CompilerM.liftMetaM $ throwError
          (s!"Unsupported symbolic hardware dimension '{rendered}'.\n" ++
           "Supported operations: retained parameters, literals, +, -, *, /, %, ^, min, and max.")
    | _ =>
      let rendered ← CompilerM.liftMetaM (ppExpr expr)
      CompilerM.liftMetaM $ throwError s!"Unsupported symbolic hardware dimension '{rendered}'"

/-- Infer hardware types with retained dimensions when parameter synthesis is active.
    The established concrete inference path remains untouched for ordinary APIs. -/
partial def inferHWTypeWithDimensions (type : Lean.Expr) : CompilerM (Option HWType) := do
  let state ← CompilerM.getCompilerState
  if !state.symbolicMode then
    return ← CompilerM.liftMetaM (inferHWType type)
  let type ← CompilerM.liftMetaM
    (withTransparency TransparencyMode.all $ whnf type)
  match type with
  | .app (.const ``BitVec _) width =>
    return some (hwTypeFromDim (← extractDimExpr width))
  | .const ``Bool _ => return some .bit
  | .const ``Unit _ | .const ``PUnit _ => return some (.bitVector 0)
  | .app (.app (.const ``Prod _) lhsType) rhsType =>
    match ← inferHWTypeWithDimensions lhsType, ← inferHWTypeWithDimensions rhsType with
    | some lhs, some rhs =>
      return some (hwTypeFromDim (DimExpr.mkAdd lhs.bitWidthDim rhs.bitWidthDim))
    | _, _ => return none
  | .app (.app (.const ``Sparkle.Core.Vector.HWVector _) _) _ =>
    CompilerM.liftMetaM $ throwError
      "Parameterized HWVector/array dimensions are not supported by native symbolic-width synthesis"
  | _ =>
    let rendered ← CompilerM.liftMetaM (ppExpr type)
    CompilerM.liftMetaM $ throwError
      s!"Parameterized synthesis currently supports packed BitVec/Bool/Prod payloads; unsupported type '{rendered}'"


/-- Extract `ResetKind` from a `Signal dom α` expression.

    We `whnf`-reduce the `dom` argument and then use Lean's
    `evalExpr` to evaluate it as a `DomainConfig`, reading the
    `resetKind` field directly.  Falls back to `.asynchronous`
    (the historical default) if the expression doesn't reduce
    to a literal `DomainConfig`. -/
def inferResetKindFromSignal (signalType : Lean.Expr) :
    CompilerM Sparkle.IR.Type.ResetKind := do
  let signalType ← CompilerM.liftMetaM (whnf signalType)
  match signalType with
  | .app (.app _signalConstr dom) _innerType =>
    -- Try to evaluate `(dom : DomainConfig).resetKind`.  If anything
    -- about the expression resists reduction (e.g. a metavariable
    -- in scope), fall back to async — it's what the codegen used
    -- before this field existed, so the default is conservative.
    try
      let domType :=
        Lean.Expr.const ``Sparkle.Core.Domain.DomainConfig []
      let dom' ← CompilerM.liftMetaM (whnf dom)
      let _ : Lean.Expr := domType        -- force domType into scope
      let kindExpr := Lean.mkApp
        (Lean.Expr.const ``Sparkle.Core.Domain.DomainConfig.resetKind [])
        dom'
      let kindReduced ← CompilerM.liftMetaM (whnf kindExpr)
      match kindReduced with
      | .const ``Sparkle.IR.Type.ResetKind.synchronous _ =>
        return .synchronous
      | .const ``Sparkle.IR.Type.ResetKind.asynchronous _ =>
        return .asynchronous
      | _ =>
        return .asynchronous
    catch _ =>
      return .asynchronous
  | _ =>
    return .asynchronous

private initialize sparkleHWInferCalls : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleHWInferMs    : IO.Ref Nat ← IO.mkRef 0

def inferHWTypeFromSignal (signalType : Lean.Expr) : CompilerM HWType := do
  let signalType ← CompilerM.liftMetaM (whnf signalType)
  match signalType with
  | .app (.app signalConstr _dom) innerType =>
    match signalConstr with
    | .const name _ =>
      if name.toString.endsWith "Signal" then
        match ← inferHWTypeWithDimensions innerType with
        | some hwType => return hwType
        | none => CompilerM.liftMetaM $ throwError s!"Cannot infer hardware type from {innerType}"
      else
        match ← inferHWTypeWithDimensions signalType with
        | some hwType => return hwType
        | none => CompilerM.liftMetaM $ throwError s!"Cannot infer hardware type from {signalType}"
    | _ =>
      match ← inferHWTypeWithDimensions signalType with
      | some hwType => return hwType
      | none => CompilerM.liftMetaM $ throwError s!"Cannot infer hardware type from {signalType}"
  | _ =>
    match ← inferHWTypeWithDimensions signalType with
    | some hwType => return hwType
    | none => CompilerM.liftMetaM $ throwError s!"Cannot infer hardware type from {signalType}"

/-- Syntactically identify Signal binders so symbolic-width diagnostics are not
    swallowed by the fallback path for erased configuration arguments. -/
def isSignalBinderType (type : Lean.Expr) : CompilerM Bool := do
  let type ← CompilerM.liftMetaM (whnf type)
  match type.getAppFn with
  | .const name _ => return name.toString.endsWith "Signal"
  | _ => return false

/-- Helper to extract a Nat literal or OfNat.ofNat wrap. -/
partial def extractNat (e : Lean.Expr) : CompilerM Nat := do
  let e ← CompilerM.liftMetaM (whnf e)
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``OfNat.ofNat && args.size >= 2 then
       -- Usually a raw literal, but width arithmetic can leave a closed
       -- term here — recurse instead of insisting on `.lit`.
       extractNat args[1]!
    else if name == ``Fin.mk && args.size >= 2 then
       extractNat args[1]!
    -- Closed Nat arithmetic.  Width expressions of width-generic IP
    -- (`BitVec (w + f)`, `extractLsb' (w - 1) 1`, `BitVec.ofNat (W + 1) …`)
    -- reach this point as `Nat.succ`/`Nat.add`/… applications after `whnf`,
    -- not as literals — `whnf` only exposes the head.  Evaluate them
    -- structurally.  (Previously a hard error "Expected Nat literal, got
    -- constant: Nat.succ", which made any width-generic module fail to
    -- synthesize once instantiated; see IP/Control/DividerQ.lean.)
    else if name == ``Nat.succ && args.size == 1 then
       return (← extractNat args[0]!) + 1
    else if name == ``Nat.add && args.size == 2 then
       return (← extractNat args[0]!) + (← extractNat args[1]!)
    else if name == ``Nat.sub && args.size == 2 then
       return (← extractNat args[0]!) - (← extractNat args[1]!)
    else if name == ``Nat.mul && args.size == 2 then
       return (← extractNat args[0]!) * (← extractNat args[1]!)
    else if name == ``Nat.pow && args.size == 2 then
       return (← extractNat args[0]!) ^ (← extractNat args[1]!)
    else if name == ``Nat.mod && args.size == 2 then
       return (← extractNat args[0]!) % (← extractNat args[1]!)
    else if name == ``Nat.div && args.size == 2 then
       return (← extractNat args[0]!) / (← extractNat args[1]!)
    else if (name == ``HAdd.hAdd || name == ``HSub.hSub || name == ``HMul.hMul ||
             name == ``HPow.hPow || name == ``HMod.hMod || name == ``HDiv.hDiv)
            && args.size >= 6 then
       -- Heterogeneous wrappers, in case `whnf` left the instance unpeeled.
       let a ← extractNat args[4]!
       let b ← extractNat args[5]!
       if name == ``HAdd.hAdd then return a + b
       else if name == ``HSub.hSub then return a - b
       else if name == ``HMul.hMul then return a * b
       else if name == ``HPow.hPow then return a ^ b
       else if name == ``HMod.hMod then return a % b
       else return a / b
    else
       CompilerM.liftMetaM $ throwError s!"Expected Nat literal, got constant: {name}"
  | .lit (.natVal n) => return n
  | _ => CompilerM.liftMetaM $ throwError s!"Expected Nat, got: {e}"

/-- Build a concrete or symbolic IR slice without freezing either bound. -/
def makeSliceExpr (source : Sparkle.IR.AST.Expr) (hi lo : DimExpr) :
    Sparkle.IR.AST.Expr :=
  match hi.toNat?, lo.toNat? with
  | some hiValue, some loValue => .slice source hiValue loValue
  | _, _ => .sliceDim source hi lo

def makeSliceFromStartLength (source : Sparkle.IR.AST.Expr)
    (start length : DimExpr) : Sparkle.IR.AST.Expr :=
  let hi := DimExpr.mkSub (DimExpr.mkAdd start length) (.literal 1)
  makeSliceExpr source hi start

/-- Lower unsigned extension/truncation while retaining parameter expressions.
    SystemVerilog assignment performs both operations correctly for symbolic
    vector widths; the established concat/slice lowering remains for concrete IR. -/
def lowerZeroExtendWire (hint sourceWire : String) (targetWidth : DimExpr)
    (isNamed : Bool := false) : CompilerM String := do
  let sourceWidth ← CompilerM.getWireWidthDim sourceWire
  let resultWire ← CompilerM.makeWire hint (hwTypeFromDim targetWidth) (named := isNamed)
  match targetWidth.toNat?, sourceWidth.toNat? with
  | some target, some source =>
    if target > source then
      let padWidth := target - source
      let padWire ← CompilerM.makeWire "zext_pad" (.bitVector padWidth)
      CompilerM.emitAssign padWire (.const 0 padWidth)
      CompilerM.emitAssign resultWire (.concat [.ref padWire, .ref sourceWire])
    else
      let hi := if target == 0 then 0 else target - 1
      CompilerM.emitAssign resultWire (.slice (.ref sourceWire) hi 0)
  | _, _ =>
    CompilerM.emitAssign resultWire (.ref sourceWire)
  return resultWire

def extractBitVecLiteral (expr : Lean.Expr) : CompilerM (Nat × Nat) := do
  let expr ← CompilerM.liftMetaM (whnf expr)
  let fn := expr.getAppFn
  let args := expr.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``BitVec.ofNat && args.size >= 3 then
      let w ← extractNat args[0]!
      let v ← extractNat args[2]!
      return (v, w)
    else if name == ``BitVec.ofFin && args.size >= 2 then
      let w ← extractNat args[0]!
      let v ← extractNat args[1]!
      return (v, w)
    else if name == ``Bool.false then
      return (0, 1)
    else if name == ``Bool.true then
      return (1, 1)
    else
      CompilerM.liftMetaM $ throwError s!"Expected BitVec literal, got application of {name}"
  | _ =>
    CompilerM.liftMetaM $ throwError s!"Expected BitVec literal, got: {expr}"

/-- Extract a Nat literal from an expression -/
def extractNatLiteral (expr : Lean.Expr) : CompilerM (Nat × Unit) := do
  let n ← extractNat expr
  return (n, ())

/-- Extract values from a List (BitVec n) expression into an array of (value, width) pairs -/
partial def extractBitVecList (expr : Lean.Expr) : CompilerM (Array (Nat × Nat)) := do
  let expr ← CompilerM.liftMetaM (whnf expr)
  let fn := expr.getAppFn
  let args := expr.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``List.cons && args.size >= 3 then
      let head := args[1]!
      let tail := args[2]!
      let (val, width) ← extractBitVecLiteral head
      let rest ← extractBitVecList tail
      return #[(val, width)] ++ rest
    else if name == ``List.nil then
      return #[]
    else
      CompilerM.liftMetaM $ throwError s!"Expected List.cons or List.nil, got: {name}"
  | _ =>
    CompilerM.liftMetaM $ throwError s!"Expected List expression, got: {expr}"

/-- Extract values from an Array (BitVec n) expression -/
def extractBitVecArray (expr : Lean.Expr) : CompilerM (Array (Nat × Nat)) := do
  let expr ← CompilerM.liftMetaM (Lean.Meta.reduce expr (skipTypes := true) (skipProofs := true))
  let fn := expr.getAppFn
  let args := expr.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``Array.mk && args.size >= 2 then
      extractBitVecList args[1]!
    else if name == ``List.toArray && args.size >= 2 then
      extractBitVecList args[1]!
    else
      CompilerM.liftMetaM $ throwError s!"Expected Array.mk, got: {name} with {args.size} args"
  | _ =>
    CompilerM.liftMetaM $ throwError s!"Expected Array expression, got: {expr}"

/-- Global call counters for `translateExprToWire` profiling.
    Populated only when `SPARKLE_PROFILE=1`. -/
private initialize sparkleCallCounter : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleCacheHits   : IO.Ref Nat ← IO.mkRef 0
/-- Nested-synth depth counter.  `synthesizeCombinational` only
    resets the per-synth caches when entering at depth 0 (the
    outermost user-triggered `#synthesizeVerilog`).  When the
    parent synth recursively invokes child synths (via
    `@[hardware_module]` sub-module instances), the child must
    NOT clobber the parent's caches — doing so makes the parent
    re-walk every previously-translated expression after the
    child returns, which trivially turns sub-module-instance
    synth into an O(n²) walk. -/
private initialize sparkleSynthDepth : IO.Ref Nat ← IO.mkRef 0

/-- Set of fvar names currently being zeta-reduced.  If we see
    the same fvar twice on the stack, the fvar's value contains
    a reference back to itself — typical of Signal.loop bodies
    that bind the loop state to an fvar whose definition then
    transitively references that fvar through the loop's
    memoize chain.  Use this to detect and abort cleanly. -/
private initialize sparkleFvarZetaVisited : IO.Ref (Std.HashSet Lean.Name) ← IO.mkRef {}

/-- Map from `let`-bound HW fvar names back to their defining
    expressions.  Populated by the HW-let branch of
    handleDefinitionUnfold when it sees `let engine := kvHw …`,
    consumed by the multi-output sub-module projection shortcut
    so `engine.replyValid` can recover the underlying `kvHw …`
    call and instantiate it as a sub-module. -/
private initialize sparkleFvarValueMap : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}

/-- Key of the canonical-expression caches below.

    The key IS the canonical expression (`canonHardwareExpr`): equality is
    alpha-equivalence of the whole expression (`Expr.eqv`), and `Expr.hash`
    only selects the hash bucket.  The caches used to be keyed by
    `toString (Expr.hash e)`, i.e. by the 32-bit hash alone, so two different
    hardware expressions whose hashes collide were treated as one and the
    second let/loop/instance silently reused the first one's wire
    (issue #228).  Now a bucket collision costs a comparison, never a wrong
    merge. -/
structure CanonKey where
  expr : Lean.Expr

instance : BEq CanonKey := ⟨fun a b => a.expr.eqv b.expr⟩
instance : Hashable CanonKey := ⟨fun k => k.expr.hash⟩

/-- Hardware-`let` wire cache, keyed by the value's structure PLUS the wires its
    free variables denote.  See the `.letE` handler for why the plain
    expression cache is insufficient (intermediate bindings are re-instantiated
    with fresh fvars once per consumer of a `circuit do` body).  Reset per
    top-level synth alongside the other caches. -/
private initialize sparkleLetWireCache : IO.Ref (Std.HashMap CanonKey String) ← IO.mkRef {}

/-- `Signal.loop` expression cache, keyed like `sparkleLetWireCache` (the loop
    lambda's structure plus the wires its free variables denote).

    `runCircuitH` evaluates the user's body TWICE — once inside its own
    `Signal.loop` for the register next-state, once outside for the returned
    value — and `@[reducible]` unfolding zeta-reduces its `let`s, so a NESTED
    circuit's `Signal.loop` reaches the loop handler as a bare expression in
    each pass, and the hardware-`let` cache never sees it.  Without this
    cache every nested `circuit do` was emitted twice (measured: 3 registers
    for a 2-register design, 5 for `closedLoopCircuit`'s 3), the second copy
    read only by the returned value.  The two passes differ only in how they
    name the enclosing loop's live signal — the loop binder's fvar versus the
    `let stateLoop := Signal.loop …` binder — which `sparkleWireCanon`
    identifies, so the canonical keys coincide and the second pass reuses
    the first pass's wire.  Reset per synth alongside the other caches. -/
private initialize sparkleLoopWireCache : IO.Ref (Std.HashMap CanonKey String) ← IO.mkRef {}

/-- Wire aliases for canonical-key purposes: a `Signal.loop`'s result wire
    is the same hardware as the loop wire its body binder denotes
    (`assign loopWire = resultWire`), so keys built from either name must
    agree.  Maps `resultWire ↦ loopWire`. -/
private initialize sparkleWireCanon : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- Options key: duplicate merging (`RegDedup.mergeDuplicates`) keeps
    copies with different synthesis attributes apart.  Absent (false) in the
    default synthesis, so generic output does not depend on attributes.
    `synthesizeHierarchicalFor` sets it for one vendor synthesis (and clears
    it for `.generic`) with `withOptions`; every nested
    `synthesizeCombinational` (sub-modules, their sub-modules) reads it from
    its own Meta context, so a synthesis cannot see the mode of another one.
    Not a registered option: `set_option` cannot turn it on for the default
    commands. -/
def dedupAttrAwareKey : Lean.Name := `sparkle.internal.dedupAttrAware

/-- Whether this synthesis merges duplicates attribute-aware. -/
def dedupAttrAware : MetaM Bool :=
  return (← getOptions).getBool dedupAttrAwareKey false

/-- Cache of previously-synthesised sub-modules.  Without this,
    the multi-output sub-module projection shortcut would re-
    invoke `synthesizeCombinational` once per `<call>.<field>`
    access (multiple fields per sub-module instance × multiple
    instances per design).  Cleared at the top of each
    `synthesizeCombinational` invocation. -/
private initialize sparkleSubModuleCache :
    IO.Ref (Std.HashMap Lean.Name (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design)) ←
    IO.mkRef {}

/-- Per-call output port wire mapping.  Keyed by
    `(canonical call expression, field name)`, returns the wire bound
    to that field of the sub-module instance.  Populated by the
    multi-output sub-module instance emitter (handleDefinitionUnfold
    line 2249); consumed by the projection handler when a struct-
    typed sub-module call result is projected (`engine.replyValid`).

    The key is the canonical expression itself (`CanonKey`: alpha-
    equivalence, hash only as bucket) rather than pointer identity — Lean
    re-elaborates structurally equal expressions into distinct objects — and
    rather than the bare 32-bit hash, which can merge different calls
    (issue #228). -/
private initialize sparkleSubInstanceOutputs :
    IO.Ref (Std.HashMap (CanonKey × String) String) ← IO.mkRef {}

/-- Idempotency cache for SINGLE-output sub-module instances
    (Issue #107).  The synth elaborator walks a `circuit do` body
    once per register next-state leaf plus once for the output
    leaf; a `let t := toggle en` binding is re-translated on every
    pass because named translations bypass the structural
    `exprCache` (see `cacheable` in `translateExprToWire`), so
    each pass emitted a fresh instance — E = I · (D + 1) instead
    of I.  The multi-output path has its own guard keyed on
    `sparkleSubInstanceOutputs`; this covers the scalar path.

    Key: `parent module name # child module name # port
    connections (canonical wire names)`.  The connection wires
    make the key fine enough to keep `toggle e0` / `toggle e1`
    distinct (keying on name + arity alone would FOLD distinct
    instances — a miscompile, not a cleanup).  The parent module
    name scopes the cached output wire to the module that
    actually declared it.  Folding same-key instances is sound:
    two structurally identical calls denote the same signal in
    Sparkle's pure semantics, stateful or not (same module, same
    inputs, same reset ⇒ same state trajectory).

    Value: the instance's output wire.  Cleared at depth 0 with
    the other per-synth caches. -/
private initialize sparkleSingleOutInstanceCache :
    IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- Type-of-Expr cache.  `Lean.Meta.inferType` is the dominant
    cost in handleTupleProjections / handleApplicative / handleMux
    (typeclass-instance search fires per call); the same `e` is
    revisited many times when ρ-generic returns push the same
    sub-expression through multiple projections.  Memoising the
    inferred type by Expr identity collapses the hottest path. -/
private initialize sparkleTypeCache : IO.Ref (Std.HashMap Lean.Expr Lean.Expr) ← IO.mkRef {}

/-- Memoised `Lean.Meta.inferType`.  Pure compiler-side cache;
    correctness relies on the cache being scoped per `synth*`
    invocation (we reset it at the start of `synthesizeCombinational`). -/
private initialize sparkleTypeCacheHits : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleTypeCacheMiss : IO.Ref Nat ← IO.mkRef 0

/-- Counters for the Lean.Meta operations the compiler issues
    *directly*.  When SPARKLE_PROFILE=1 the tick log reports
    each total — gives a direct read on which Meta call is
    the actual hot spot rather than guessing from handler
    inclusive times. -/
private initialize sparkleWhnfCalls       : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleInferCalls      : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleUnfoldDefCalls  : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleWhnfMs          : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleInferMs         : IO.Ref Nat ← IO.mkRef 0
private initialize sparkleUnfoldDefMs     : IO.Ref Nat ← IO.mkRef 0

/-- Wrap a MetaM `whnf` with counters. -/
def countedWhnf (e : Lean.Expr) : CompilerM Lean.Expr := do
  let t0 ← CompilerM.liftMetaM IO.monoMsNow
  let r ← CompilerM.liftMetaM (Lean.Meta.whnf e)
  let t1 ← CompilerM.liftMetaM IO.monoMsNow
  CompilerM.liftMetaM (sparkleWhnfCalls.modify (· + 1))
  CompilerM.liftMetaM (sparkleWhnfMs.modify (· + (t1 - t0)))
  return r

/-- Wrap `Lean.Meta.unfoldDefinition?` with counters. -/
def countedUnfoldDefinition? (e : Lean.Expr) : CompilerM (Option Lean.Expr) := do
  let t0 ← CompilerM.liftMetaM IO.monoMsNow
  let r ← CompilerM.liftMetaM (Lean.Meta.unfoldDefinition? e)
  let t1 ← CompilerM.liftMetaM IO.monoMsNow
  CompilerM.liftMetaM (sparkleUnfoldDefCalls.modify (· + 1))
  CompilerM.liftMetaM (sparkleUnfoldDefMs.modify (· + (t1 - t0)))
  return r

def cachedInferType (e : Lean.Expr) : CompilerM Lean.Expr := do
  let cache ← CompilerM.liftMetaM sparkleTypeCache.get
  match cache.get? e with
  | some ty =>
    CompilerM.liftMetaM (sparkleTypeCacheHits.modify (· + 1))
    return ty
  | none =>
    CompilerM.liftMetaM (sparkleTypeCacheMiss.modify (· + 1))
    let t0 ← CompilerM.liftMetaM IO.monoMsNow
    let ty ← CompilerM.liftMetaM (Lean.Meta.inferType e)
    let t1 ← CompilerM.liftMetaM IO.monoMsNow
    CompilerM.liftMetaM (sparkleInferCalls.modify (· + 1))
    CompilerM.liftMetaM (sparkleInferMs.modify (· + (t1 - t0)))
    CompilerM.liftMetaM (sparkleTypeCache.modify (·.insert e ty))
    return ty

/-- Per-handler invocation counters + cumulative ms.  Index is
    fixed by `sparkleProfHandlerNames` below. -/
private initialize sparkleHandlerCalls : IO.Ref (Array Nat) ← IO.mkRef (Array.replicate 11 0)
private initialize sparkleHandlerMs    : IO.Ref (Array Nat) ← IO.mkRef (Array.replicate 11 0)

private def sparkleProfHandlerNames : Array String :=
  #["handleErrorPatterns", "handleCircuitMonad", "handleTupleProjections",
    "handleApplicative", "handleBitVecOps", "handleRegister",
    "handleMux", "handleMemory", "handleLoop", "handleDefinitionUnfold",
    "fallback"]

/-- Wrap a handler call: bump the per-handler counter + ms when
    SPARKLE_PROFILE=1, otherwise just delegate.  `idx` matches
    `sparkleProfHandlerNames`. -/
private def profHandler {α} (_idx : Nat) (k : CompilerM α) : CompilerM α := do
  -- Profile disabled by default; the wrapper inlines to just `k`
  -- when SPARKLE_PROFILE is unset.  We avoid checking the env on
  -- every handler call (that itself shows up in the hot loop) by
  -- relying on the IO.Ref counters being cheap when nobody reads
  -- them.  `tInit ms`-tracking still happens unconditionally but
  -- is a single `IO.monoMsNow` pair around `k` — comparable to a
  -- handful of arithmetic ops on x86_64.
  let t0 ← CompilerM.liftMetaM IO.monoMsNow
  let r ← k
  let t1 ← CompilerM.liftMetaM IO.monoMsNow
  CompilerM.liftMetaM (sparkleHandlerCalls.modify (fun arr =>
    arr.setIfInBounds _idx ((arr.getD _idx 0) + 1)))
  CompilerM.liftMetaM (sparkleHandlerMs.modify (fun arr =>
    arr.setIfInBounds _idx ((arr.getD _idx 0) + (t1 - t0))))
  return r

/-- Canonical, pass-stable key for a hardware-denoting expression: abstract
    every free variable to a constant named after the WIRE it denotes (wire
    names are stable within a module synth — they are what the emitted
    Verilog/C refers to).  The abstracted expression itself is the cache key
    (`CanonKey`; `canonHardwareKey`) — never its bare hash (issue #228).

    Using the raw expression does not work: fvars are fresh per
    traversal, so two occurrences denoting the same hardware differ
    (measured 2079038327 vs 1490760256 for two `let num` occurrences whose
    fvars both mapped to `_gen_pS`, `_gen_y`).  After abstraction the key is
    equal exactly when the denoted hardware is the same — which also makes it
    the correct INSTANCE identity for multi-output sub-modules: calls with
    different argument wires get different keys (issue #120), while repeated
    projections of one `let engine := …` binder share one key (issue #71). -/
partial def canonHardwareExpr (value : Lean.Expr) : CompilerM Lean.Expr := do
  let canon ← CompilerM.liftMetaM (sparkleWireCanon.get : IO _)
  let canonOf (w : String) : String := Id.run do
    let mut w := w
    -- a loop's result wire and its loop wire are one piece of hardware
    for _ in [0:8] do
      match canon.get? w with
      | some w' => w := w'
      | none => break
    return w
  -- Logic `let`s (`runCircuitH`'s `idRead`/`idLift`, a `circuit do`'s
  -- non-hardware bindings) are opened as let-bound fvars, FRESH per
  -- traversal, with no wire.  Left in the key they would make the two
  -- evaluations of one body hash differently; substitute their values.
  let mut value := value
  for _ in [0:16] do
    let mut repl : Std.HashMap Lean.Name Lean.Expr := {}
    for fv in (Lean.collectFVars {} value).fvarIds do
      if (← CompilerM.lookupVar fv).isSome then continue
      if let some decl ← CompilerM.liftMetaM fv.findDecl? then
        if let some v := decl.value? then repl := repl.insert fv.name v
    if repl.isEmpty then break
    value := value.replace fun sub =>
      match sub with
      | .fvar fid => repl.get? fid.name
      | _ => none
  -- An enclosing loop's live signal reaches the two evaluations of a body
  -- as the loop binder's fvar (mapped to the loop wire) in one and as the
  -- `Signal.loop …` expression itself (zeta-reduced `stateLoop`) in the
  -- other.  Every already-translated `Signal.loop` sub-expression is
  -- therefore replaced by the wire it denotes, canonicalised — the key
  -- then agrees with the fvar form.  (Proper sub-expressions only; the
  -- loop handler keys the loop expression itself.)
  let loops : Array Lean.Expr := Id.run do
    let mut acc : Array Lean.Expr := #[]
    let mut seen : Std.HashSet Lean.Expr := {}
    let mut work : List Lean.Expr := [value]
    let mut fuel := 200000
    while fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | e :: rest =>
        work := rest
        if seen.contains e then continue
        seen := seen.insert e
        if e != value && e.isAppOf ``Sparkle.Core.Signal.Signal.loop
            && e.getAppNumArgs ≥ 1 then
          acc := acc.push e
          continue
        match e with
        | .app f a => work := f :: a :: work
        | .lam _ t b _ | .forallE _ t b _ => work := t :: b :: work
        | .letE _ t v b _ => work := t :: v :: b :: work
        | .mdata _ b | .proj _ _ b => work := b :: work
        | _ => pure ()
    return acc
  if !loops.isEmpty then
    let cache ← CompilerM.liftMetaM (sparkleLoopWireCache.get : IO _)
    let mut loopRepl : Std.HashMap Lean.Expr Lean.Expr := {}
    for l in loops do
      let k : CanonKey := ⟨← canonHardwareExpr l⟩
      if let some w := cache.get? k then
        loopRepl := loopRepl.insert l
          (Lean.mkConst (Lean.Name.mkSimple s!"«wire:{canonOf w}»"))
    if !loopRepl.isEmpty then
      value := value.replace fun sub => loopRepl.get? sub
  let mut repl : Std.HashMap Lean.Name Lean.Expr := {}
  for fv in (Lean.collectFVars {} value).fvarIds do
    let w := canonOf ((← CompilerM.lookupVar fv).getD s!"?{fv.name}")
    repl := repl.insert fv.name (Lean.mkConst (Lean.Name.mkSimple s!"«wire:{w}»"))
  return value.replace fun sub =>
    match sub with
    | .fvar fid => repl.get? fid.name
    | _ => none

/-- `fun x y => g … y x`: the two-parameter lambda applies its head to the
    parameters in swapped order (last application args are `bvar 0, bvar 1`).
    The wire-level lowering below takes the head operator from the lambda body
    and applies it to `[a, b]`; without this check the parameter order was
    ignored (`(fun x y => y ++ x) <$> a <*> b` lowered as `a ++ b`). -/
def lamSwapsArgs : Lean.Expr → Bool
  | .lam _ _ (.lam _ _ body _) _ =>
    let bargs := body.getAppArgs
    bargs.size >= 2 && bargs[bargs.size-2]! == .bvar 0 && bargs[bargs.size-1]! == .bvar 1
  | _ => false

/-- Operators whose result does not depend on operand order; for these the
    original `[a, b]` operand order is kept so emitted output is unchanged. -/
def isCommutativeOp : Operator → Bool
  | .and | .or | .xor | .add | .mul | .eq => true
  | _ => false

/-- Arity of the operand block of the overloaded (type-class) operators whose
    meaning depends on an instance argument.  All other registry heads
    (`BitVec.add`, `Bool.and`, `BitVec.sshiftRight`, …) are fixed constants. -/
def overloadedOpArity? (nm : Name) : Option Nat :=
  if nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor
      || nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul
      || nm == ``HAppend.hAppend || nm == ``HShiftLeft.hShiftLeft
      || nm == ``HShiftRight.hShiftRight || nm == ``ShiftLeft.shiftLeft
      || nm == ``ShiftRight.shiftRight || nm == ``BEq.beq
      || nm == ``LT.lt || nm == ``LE.le || nm == ``HDiv.hDiv || nm == ``HMod.hMod then some 2
  else if nm == ``Neg.neg || nm == ``Complement.complement then some 1
  else none

/-- The FIXED meaning of an overloaded operator on operands `xs` (fresh
    fvars): a term built only from non-overloaded constants. -/
def canonicalStdOp (nm : Name) (xs : Array Lean.Expr) : MetaM (Option Lean.Expr) := do
  let a := xs[0]!
  let ty ← whnfR (← inferType a)
  let isBV := ty.isAppOf ``BitVec
  let isBool := ty.isConstOf ``Bool
  let mk (c : Name) (as : Array Lean.Expr := xs) : MetaM (Option Lean.Expr) :=
    try return some (← mkAppM c as) catch _ => return none
  let natOf (x : Lean.Expr) : MetaM Lean.Expr := mkAppM ``BitVec.toNat #[x]
  if nm == ``HAnd.hAnd then (if isBV then mk ``BitVec.and else if isBool then mk ``and else pure none)
  else if nm == ``HOr.hOr then (if isBV then mk ``BitVec.or else if isBool then mk ``or else pure none)
  else if nm == ``HXor.hXor then (if isBV then mk ``BitVec.xor else if isBool then mk ``xor else pure none)
  else if nm == ``HAdd.hAdd then (if isBV then mk ``BitVec.add else pure none)
  else if nm == ``HSub.hSub then (if isBV then mk ``BitVec.sub else pure none)
  else if nm == ``HMul.hMul then (if isBV then mk ``BitVec.mul else pure none)
  else if nm == ``HAppend.hAppend then (if isBV then mk ``BitVec.append else pure none)
  else if nm == ``HDiv.hDiv then (if isBV then mk ``BitVec.udiv else pure none)
  else if nm == ``HMod.hMod then (if isBV then mk ``BitVec.umod else pure none)
  else if nm == ``Neg.neg then (if isBV then mk ``BitVec.neg else pure none)
  else if nm == ``Complement.complement then
    (if isBV then mk ``BitVec.not else if isBool then mk ``not else pure none)
  else if nm == ``HShiftLeft.hShiftLeft || nm == ``ShiftLeft.shiftLeft then
    (if isBV && xs.size == 2 then do let n ← natOf xs[1]!; mk ``BitVec.shiftLeft #[xs[0]!, n] else pure none)
  else if nm == ``HShiftRight.hShiftRight || nm == ``ShiftRight.shiftRight then
    (if isBV && xs.size == 2 then do let n ← natOf xs[1]!; mk ``BitVec.ushiftRight #[xs[0]!, n] else pure none)
  else if nm == ``LT.lt then
    (if isBV && xs.size == 2 then
      try return some (← mkAppM ``LT.lt #[← natOf xs[0]!, ← natOf xs[1]!]) catch _ => pure none
     else pure none)
  else if nm == ``LE.le then
    (if isBV && xs.size == 2 then
      try return some (← mkAppM ``LE.le #[← natOf xs[0]!, ← natOf xs[1]!]) catch _ => pure none
     else pure none)
  else if nm == ``BEq.beq then
    -- `a == b` on BitVec / Bool is `decide (a = b)` via the core decidable-equality instances
    try
      if isBV then
        let d ← mkAppM ``instDecidableEqBitVec xs
        return some (mkApp2 (mkConst ``Decidable.decide) (← mkEq xs[0]! xs[1]!) d)
      else if isBool then
        let d ← mkAppM ``instDecidableEqBool xs
        return some (mkApp2 (mkConst ``Decidable.decide) (← mkEq xs[0]! xs[1]!) d)
      else return none
    catch _ => return none
  else return none

/-- `none` when the application `fn args` is acceptable: either `fn` is not
    an overloaded operator, or its instance/type arguments are closed and the
    application on fresh operands is definitionally equal, at `instances`
    transparency, to the fixed meaning.  `some msg` for a non-standard
    instance (the caller refuses).  Operands are replaced by fresh fvars, so
    nothing is unfolded at the operand widths. -/
def nonStandardOpMsg? (fn : Lean.Expr) (args : Array Lean.Expr) : MetaM (Option String) := do
  let .const nm _ := fn | return none
  let some k := overloadedOpArity? nm | return none
  let bad := some s!"non-standard instance for {nm}"
  if args.size < k then return bad
  let others := args.extract 0 (args.size - k)
  if others.any (·.hasLooseBVars) then return bad
  withNewMCtxDepth do
    let head := mkAppN fn others
    let ty ← inferType head
    forallBoundedTelescope ty (some k) fun xs _ => do
      if xs.size != k then return bad
      let app := mkAppN head xs
      match ← canonicalStdOp nm xs with
      | none => return bad
      | some canon =>
        if ← withTransparency .instances (isDefEq app canon) then return none else return bad

def throwNonStandard (msg : String) (f : Lean.Expr) : MetaM α :=
  throwError "Unsupported 2-argument lambda in `<$> … <*> …`: {msg} (the operator \
    must use the standard instance; lambda: {f})"

/-- Check that the lambda body of `f` (`exact` shape, or the outer/inner
    operators of `!(x OP y)`) uses only standard operators. -/
def checkLamBodyStd (f : Lean.Expr) (inner : Bool := false) : MetaM Unit := do
  let .lam _ _ (.lam _ _ body _) _ := f | return
  let chk (e : Lean.Expr) : MetaM Unit := do
    if let some m ← nonStandardOpMsg? e.getAppFn e.getAppArgs then throwNonStandard m f
  chk body
  if inner then
    let nargs := body.getAppArgs
    if nargs.size >= 1 then chk nargs[nargs.size-1]!

/-- Shape of the function argument of a 2-argument `Seq.seq`/`Signal.ap`
    lowering.  The "head operator applied to the two wires" shortcut is only
    sound for `exact`: `fun x y => op … x y` / `op … y x` where the last two
    arguments are the two parameters and every other argument is closed
    (types, instances, widths). -/
inductive Lam2Shape where
  | exact (swapped : Bool)
  | general
  | notLam2

def lam2Shape : Lean.Expr → Lam2Shape
  | .lam _ _ (.lam _ _ body _) _ =>
    let bargs := body.getAppArgs
    match body.getAppFn with
    | .const _ _ =>
      if bargs.size >= 2 then
        let p := bargs[bargs.size-2]!
        let q := bargs[bargs.size-1]!
        let others := bargs.extract 0 (bargs.size-2)
        if others.all (fun a => !a.hasLooseBVars) then
          if p == .bvar 1 && q == .bvar 0 then .exact false
          else if p == .bvar 0 && q == .bvar 1 then .exact true
          else if body.getAppFn.isConstOf ``BitVec.sshiftRight then
            -- `fun x y => BitVec.sshiftRight n x y.toNat`: the shift amount
            -- is the second wire (handled as `asr`).
            let isToNat (a : Lean.Expr) (i : Nat) :=
              a.getAppFn.isConstOf ``BitVec.toNat && a.getAppNumArgs == 2
                && a.appArg! == .bvar i
            if p == .bvar 1 && isToNat q 0 then .exact false
            else if p == .bvar 0 && isToNat q 1 then .exact true
            else .general
          else .general
        else .general
      else .general
    | _ => .general
  | _ => .notLam2

/-- For `!(x OP y)` bodies: the inner operands must be the two distinct
    parameters; `some true` when they are `y, x`. -/
def bvarPair? (iargs : Array Lean.Expr) : Option Bool :=
  if iargs.size < 2 then none
  else
    let p := iargs[iargs.size-2]!
    let q := iargs[iargs.size-1]!
    if p == .bvar 1 && q == .bvar 0 then some false
    else if p == .bvar 0 && q == .bvar 1 then some true
    else none

/-- The operator levels of `f = fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ`: exactly `n` binders, one
    operator constant `op` at every level, each level's right operand the next parameter in order,
    the innermost left operand `x₁`, nothing else mentioning a parameter.  Only for such a body is
    the left fold of the `n` wires by `op` the same function (GitHub #269 follow-up, the n-ary
    `Signal.ap` counterexample: `x - (y - z)`, `(y - x) - z`, `(x - y) - y`, `(x + y) - z` were all
    lowered as `(a - b) - c`).  `none` for any other body. -/
def leftFoldLevels? (f : Lean.Expr) (n : Nat) : Option (Name × List Lean.Expr) := do
  let rec strip : Nat → Lean.Expr → Option Lean.Expr
    | 0, b => some b
    | k + 1, .lam _ _ b _ => strip k b
    | _, _ => none
  let body ← strip n f
  let .const op _ := body.getAppFn | none
  -- `go k e`: `e` is the fold of `x₁ … x_k` (`x_i` is `.bvar (n - i)`); its operator levels
  let rec go : Nat → Lean.Expr → Option (List Lean.Expr)
    | 0, _ => none
    | 1, e => if e == .bvar (n - 1) then some [] else none
    | k + 1, e => do
      guard (e.getAppFn.isConstOf op)
      let args := e.getAppArgs
      guard (args.size ≥ 2 && args[args.size - 1]! == .bvar (n - (k + 1)))
      guard ((args.extract 0 (args.size - 2)).all (!·.hasLooseBVars))
      let inner ← go k args[args.size - 2]!
      some (e :: inner)
  let levels ← go n body
  some (op, levels)

/-- Lower a non-`exact` 2-parameter lambda body over the two input wires
    (`bvar 1` = first parameter → `wa`, `bvar 0` → `wb`).  Supports
    parameters, BitVec literals, `++`, `& | ^ + - *`, `==`, `~~~`, `-x`.
    Anything else is refused: the head-operator shortcut would silently
    miscompile it. -/
def lowerLam2General (f : Lean.Expr) (wa wb : String) :
    CompilerM (Option Sparkle.IR.AST.Expr) := do
  let .lam _ _ (.lam _ _ body _) _ := f | return none
  let rec go (fuel : Nat) (e : Lean.Expr) : CompilerM (Option Sparkle.IR.AST.Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
    match e with
    | .bvar 1 => return some (.ref wa)
    | .bvar 0 => return some (.ref wb)
    | .mdata _ b => go fuel b
    | .app .. =>
      let args := e.getAppArgs
      let .const nm _ := e.getAppFn | return none
      if let some m ← CompilerM.liftMetaM (nonStandardOpMsg? e.getAppFn args) then
        CompilerM.liftMetaM (throwNonStandard m f)
      if nm == ``OfNat.ofNat || nm == ``BitVec.ofNat then
        if e.hasLooseBVars then return none
        try
          let (v, w) ← extractBitVecLiteral e
          return some (.const (Int.ofNat v) w)
        catch _ => return none
      else if (nm == ``HAppend.hAppend || nm == ``BitVec.append) && args.size >= 2 then
        match (← go fuel args[args.size-2]!), (← go fuel args[args.size-1]!) with
        | some x, some y => return some (.concat [x, y])
        | _, _ => return none
      else if nm == ``Decidable.decide && args.size == 2 then
        -- `decide (x < y)` / `decide (x ≤ y)` (the bodies of `Signal.lt` / `Signal.le`): the value
        -- of `decide` does not depend on the `Decidable` instance; the order's instance must be
        -- the standard one on `BitVec` (anything else is refused, as for the other operators)
        let p := args[0]!
        let .const pn _ := p.getAppFn | return none
        unless pn == ``LT.lt || pn == ``LE.le do return none
        let pargs := p.getAppArgs
        if let some m ← CompilerM.liftMetaM (nonStandardOpMsg? p.getAppFn pargs) then
          CompilerM.liftMetaM (throwNonStandard m f)
        let some op := getOperator pn | return none
        if pargs.size < 2 then return none
        match (← go fuel pargs[pargs.size-2]!), (← go fuel pargs[pargs.size-1]!) with
        | some x, some y => return some (.op op [x, y])
        | _, _ => return none
      else match getOperator nm with
        | some op =>
          if op == .not || op == .neg then
            if args.size < 1 then return none
            match (← go fuel args[args.size-1]!) with
            | some x => return some (.op op [x])
            | none => return none
          else if op == .and || op == .or || op == .xor || op == .add || op == .sub
              || op == .mul || op == .eq then
            if args.size < 2 then return none
            match (← go fuel args[args.size-2]!), (← go fuel args[args.size-1]!) with
            | some x, some y => return some (.op op [x, y])
            | _, _ => return none
          else return none
        | none => return none
    | _ => return none
  go 64 body

/-- The unary `Signal.map` / `<$>` bodies lowered on the operand's wire: `BitVec.signExtend w`
    (the MSB replicated by a concatenation), `BitVec.sshiftRight · n` (`asr`), `BitVec.shiftLeft · n` /
    `BitVec.ushiftRight · n` (`shl` / `shr`), the amount `n` a constant wire of the operand's width. -/
def isMapUnaryOnWire (opName : Name) : Bool :=
  opName == ``BitVec.signExtend || opName == ``BitVec.sshiftRight
    || opName == ``BitVec.shiftLeft || opName == ``BitVec.ushiftRight

/-- `isMapUnaryOnWire`'s lowering (`bodyArgs`: the lambda body's arguments, `wireS`: the operand's
    wire).  The body must be the operation applied to the lambda PARAMETER itself (`.bvar 0`), every other
    argument closed: `signExtend w x`, `sshiftRight x n`, `shiftLeft x n`, `ushiftRight x n`.  Any other
    body (`signExtend 16 (~~~x)`, a constant body) is refused, never lowered on `wireS` (that would drop
    the inner operation); so is a shift amount that does not fit the operand's width (the amount is a
    constant wire of that width). -/
def lowerMapUnaryOnWire (opName : Name) (bodyArgs : Array Lean.Expr) (wireS hint : String)
    (isNamed : Bool) : CompilerM (Option String) := do
  -- `[implicit width, a, b]`: the operand position `iArg` must be the parameter, the others closed
  let shapeOk (iArg : Nat) : Bool :=
    bodyArgs.size == 3 && bodyArgs[iArg]! == .bvar 0 &&
      (List.range 3).all fun k => k == iArg || !bodyArgs[k]!.hasLooseBVars
  let refuseShape : CompilerM (Option String) :=
    CompilerM.liftMetaM $ throwError
      s!"`{opName}` in a map: the body must be `{opName}` applied to the lambda parameter itself, the \
        other arguments constant (got the arguments {bodyArgs}); write the inner operation as its own \
        `Signal` step"
  let amountOk (amt w : Nat) : CompilerM Unit := do
    unless amt < 2 ^ w do
      CompilerM.liftMetaM $ throwError
        s!"constant shift amount {amt} does not fit the {w}-bit operand's width (`{opName}` in a map)"
  if opName == ``BitVec.signExtend then
    -- `@signExtend w v x`
    unless shapeOk 2 do return ← refuseShape
    let targetWidth ← extractNat bodyArgs[1]!
    let srcWidth ← CompilerM.getWireWidth wireS
    let resWire ← CompilerM.makeWire hint (.bitVector targetWidth) (named := isNamed)
    if targetWidth ≤ srcWidth then
      -- no extension: the low `targetWidth` bits (`signExtend_eq_setWidth_of_le`)
      if targetWidth == srcWidth then CompilerM.emitAssign resWire (.ref wireS)
      else CompilerM.emitAssign resWire (.slice (.ref wireS) (targetWidth - 1) 0)
    else
      -- MSB = signal[srcWidth-1 : srcWidth-1], replicated, then {ext, original}
      let extBits := targetWidth - srcWidth
      let msbWire ← CompilerM.makeWire "sext_msb" (.bitVector 1)
      CompilerM.emitAssign msbWire (.slice (.ref wireS) (srcWidth - 1) (srcWidth - 1))
      let extWire ← CompilerM.makeWire "sext_ext" (.bitVector extBits)
      CompilerM.emitAssign extWire (.concat (List.replicate extBits (.ref msbWire)))
      CompilerM.emitAssign resWire (.concat [.ref extWire, .ref wireS])
    return some resWire
  if opName == ``BitVec.sshiftRight || opName == ``BitVec.shiftLeft || opName == ``BitVec.ushiftRight then
    -- `@op w x n`
    unless shapeOk 1 do return ← refuseShape
    let shiftAmt ← extractNat bodyArgs[2]!
    let srcWidth ← CompilerM.getWireWidth wireS
    amountOk shiftAmt srcWidth
    let resWire ← CompilerM.makeWire hint (.bitVector srcWidth) (named := isNamed)
    let shiftWire ← CompilerM.makeWire (if opName == ``BitVec.sshiftRight then "ashr_amt" else "shift_amt")
      (.bitVector srcWidth)
    CompilerM.emitAssign shiftWire (.const shiftAmt srcWidth)
    let op := if opName == ``BitVec.sshiftRight then Operator.asr
      else if opName == ``BitVec.shiftLeft then Operator.shl else Operator.shr
    CompilerM.emitAssign resWire (.op op [.ref wireS, .ref shiftWire])
    return some resWire
  return none

/-- Unsigned division / remainder of two `w`-bit wires as a combinational restoring divider (the IR
    has no divider operator): one stage per dividend bit, MSB first, each a shift-in of the bit, a
    comparison with the divisor, a subtraction and a select, on `w + 1` bits.  The quotient is the stage
    comparisons; a zero divisor gives Lean's values (`x / 0 = 0` by a select on `divisor = 0`; the
    remainder is `x` without one: every stage subtracts 0).  Size: `w` stages of a `(w+1)`-bit
    subtractor, comparator and `w`-bit mux. -/
def lowerUDivRem (wa wb hint : String) (w : Nat) (rem isNamed : Bool) : CompilerM String := do
  let zb ← CompilerM.makeWire "div_zb" (.bitVector (w + 1))
  CompilerM.emitAssign zb (.concat [.const 0 1, .ref wb])
  let mut r : Sparkle.IR.AST.Expr := .const 0 w
  let mut qbits : List Sparkle.IR.AST.Expr := []
  for i in (List.range w).reverse do
    let rs ← CompilerM.makeWire "div_rs" (.bitVector (w + 1))
    CompilerM.emitAssign rs (.concat [r, .slice (.ref wa) i i])
    let ge ← CompilerM.makeWire "div_ge" (.bitVector 1)
    CompilerM.emitAssign ge (.op .le_u [.ref zb, .ref rs])
    let df ← CompilerM.makeWire "div_df" (.bitVector (w + 1))
    CompilerM.emitAssign df (.op .sub [.ref rs, .ref zb])
    let rn ← CompilerM.makeWire "div_r" (.bitVector w)
    CompilerM.emitAssign rn (.op .mux [.ref ge, .slice (.ref df) (w - 1) 0, .slice (.ref rs) (w - 1) 0])
    r := .ref rn
    qbits := qbits ++ [.ref ge]
  let resWire ← CompilerM.makeWire hint (.bitVector w) (named := isNamed)
  if rem then
    CompilerM.emitAssign resWire r
  else
    let q ← CompilerM.makeWire "div_q" (.bitVector w)
    CompilerM.emitAssign q (.concat qbits)
    let bz ← CompilerM.makeWire "div_bz" (.bitVector 1)
    CompilerM.emitAssign bz (.op .eq [.ref wb, .const 0 w])
    CompilerM.emitAssign resWire (.op .mux [.ref bz, .const 0 w, .ref q])
  return resWire

/-- Handle a 2-parameter lambda whose body is NOT the exact `op … x y` shape
    by lowering the whole body over the two wires; refuse (compile error)
    when it is outside the supported fragment.  Returns `none` for the exact
    / non-lambda shapes, which keep the head-operator path. -/
def lowerNonExactLam2 (e f : Lean.Expr) (wa wb hint : String) (isNamed : Bool) :
    CompilerM (Option String) := do
  match lam2Shape f with
  | .exact _ =>
    CompilerM.liftMetaM (checkLamBodyStd f)
    return none
  | .notLam2 => return none
  | .general =>
    match (← lowerLam2General f wa wb) with
    | some ir =>
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire ir
      return some resWire
    | none =>
      CompilerM.liftMetaM $ throwError
        "Unsupported 2-argument lambda in `<$> … <*> …`: the body is not a single \
         binary operator applied to the two parameters, and it uses constructs the \
         wire lowering cannot translate (supported: parameters, BitVec literals, \
         ++, &&&, |||, ^^^, +, -, *, ==, ~~~, unary -, decide (x < y), decide (x ≤ y)). Lambda: {f}"

def canonHardwareKey (value : Lean.Expr) : CompilerM CanonKey := do
  return ⟨← canonHardwareExpr value⟩

/-- The Sparkle `Signal` primitives the lowering recognises by name.  Matching
    the exact constant (not a `.mux` / `.register` suffix) keeps a user def such
    as `Mine.mux` compiled from its body instead of being taken for the primitive. -/
def isSignalPrim (n : Lean.Name) (prim : String) : Bool :=
  n == Lean.Name.str `Sparkle.Core.Signal.Signal prim

/-- `Sparkle.IP.BitNet.SignalHelpers.lutMuxTree` (IP is not imported here). -/
def lutMuxTreeName : Lean.Name := `Sparkle.IP.BitNet.SignalHelpers.lutMuxTree

/-- Output-port wire named `port` of the sub-module instance that was emitted
    for the call `call`.  The instance is keyed by the call actually translated,
    which can sit behind transparent wrappers (`id (m x)`), so unfold the head
    step by step until a key hits the port map.  `none` when no emitted
    instance has that port (the caller must refuse, never guess a slice). -/
def instancePortOfCall (call : Lean.Expr) (port : String) : CompilerM (Option String) := do
  let mut cur := call
  for _ in [0:8] do
    let portMap ← CompilerM.liftMetaM (sparkleSubInstanceOutputs.get : IO _)
    let key ← canonHardwareKey cur
    if let some w := portMap.get? (key, port) then return some w
    match ← CompilerM.liftMetaM (Lean.Meta.unfoldDefinition? cur) with
    | some next => cur := next.headBeta
    | none => break
  return none

/-- One structure-projection step: raw `.proj S i x`, or an application of a
    projection function (`Wide.toTwoOut w`).  Returns `(S, i, x)`. -/
def projStep? (env : Lean.Environment) : Lean.Expr → Option (Lean.Name × Nat × Lean.Expr)
  | .proj s i x => some (s, i, x)
  | e => match e.getAppFn.constName? with
    | some c => match env.getProjectionFnInfo? c, env.getProjectionStructureName? c with
      | some info, some s =>
        if e.getAppNumArgs == info.numParams + 1 then some (s, info.i, e.appArg!) else none
      | _, _ => none
    | none => none

/-- Slice guard for `Prod.fst/snd` and `Signal.fst/snd`: the emitted wire's width must equal
    the width derived from the Prod type.  A mismatch means an upstream wire has the wrong
    width, so refuse instead of clamping the slice onto it. -/
def checkProjWireWidth (what wireName : String) (wireWidth typeTotal : Nat) : CompilerM Unit := do
  if wireWidth != typeTotal then
    CompilerM.liftMetaM $ throwError
      s!"{what}: wire '{wireName}' is {wireWidth} bits wide but its Prod type is {typeTotal} bits; refusing to clamp the slice"

/-- `(hi, lo)` of field `idx` in a genuine packed two-field product held in a
    wire of width `wireW` (field 0 high, field 1 low).  Throws unless the
    record has exactly two fields, both widths are known, and they add up to
    `wireW`: a wider record or a port placeholder must not be sliced. -/
def packedFieldSlice (sName : Lean.Name) (idx : Nat) (eStruct : Lean.Expr)
    (wireW : Nat) : CompilerM (Nat × Nat) := do
  let fail (why : String) : CompilerM (Nat × Nat) := CompilerM.liftMetaM $ throwError
    s!"Cannot project field {idx} of `{sName}` by bit-slicing: {why}.  Call the \
       `@[hardware_module]` def (or the plain def) directly, e.g. `let m := f …; m.field`, \
       so the sub-module's named output port is used."
  let env ← CompilerM.liftMetaM Lean.getEnv
  let numFields ← match env.find? sName with
    | some (.inductInfo iv) => match iv.ctors with
      | [c] => match env.find? c with
        | some (.ctorInfo ci) => pure ci.numFields
        | _ => CompilerM.liftMetaM $ throwError s!"packedFieldSlice: constructor `{c}` of `{sName}` is not in the environment"
      | _ => CompilerM.liftMetaM $ throwError s!"packedFieldSlice: `{sName}` does not have exactly one constructor"
    | _ => CompilerM.liftMetaM $ throwError s!"packedFieldSlice: `{sName}` is not an inductive type in the environment"
  if numFields != 2 then
    return ← fail s!"the packed-product slice only covers 2-field bundles, this record has {numFields} fields"
  let mut ws : Array Nat := #[]
  for i in [0:2] do
    let ty ← CompilerM.liftMetaM (Lean.Meta.inferType (Lean.Expr.proj sName i eStruct))
    match (← inferHWTypeFromSignal ty).bitWidth? with
    | some w => ws := ws.push w
    | none => return ← fail s!"the width of field {i} is not known"
  if ws[0]! + ws[1]! != wireW then
    return ← fail s!"the field widths {ws[0]!}+{ws[1]!} do not add up to the record's wire width {wireW}"
  let lo := if idx == 0 then ws[1]! else 0
  return (lo + ws[idx]! - 1, lo)

/-- The fix hint for a "not inlinable" failure, chosen from the constant the
    inner failure names ("Cannot instantiate X: …").  Falls back to the list
    of common sim-pass/synth-fail patterns when the cause is not recognised. -/
def synthFailHint (innerMsg : String) : String :=
  let culprit := ((innerMsg.splitOn "Cannot instantiate ")[1]?).map
    (fun s => (s.splitOn ":").headD s)
  let boolConst := "`sig.map (fun _ => true)` / `(fun _ => false)` lifts a Bool constant the\n    synth elaborator has no rule for: use `Signal.pure true`, or drop the\n    redundant `&& true`."
  let iteConst := "`sig.map (fun b => if b then C1 else C2)` for BitVec constants: use\n    `Signal.mux sig (Signal.pure C1) (Signal.pure C2)`."
  let boolNot := "`(· != ·) <$> a <*> b` or `Bool.not <$> sig`: use\n    `(fun a b => !(a == b)) <$> a <*> b` and `(fun b => !b) <$> sig`."
  let more := "\n  (catalogue of such patterns: docs/known-issues/KnownIssues.md; run\n  `#check_synthesizable` on the definition for a lint)"
  match culprit with
  | some c =>
    if c == "Bool.true" || c == "Bool.false" then s!"\n\nLikely cause:\n  · {boolConst}{more}"
    else if c == "ite" || c == "dite" || c == "cond" || c == "Bool.rec" then
      s!"\n\nLikely cause:\n  · {iteConst}{more}"
    else if c == "bne" || c == "Bool.not" || c == "not" then s!"\n\nLikely cause:\n  · {boolNot}{more}"
    else s!"\n\nCommon causes (sim-pass but synth-fail patterns):\n  · {boolConst}\n  · {iteConst}\n  · {boolNot}{more}"
  | none => s!"\n\nCommon causes (sim-pass but synth-fail patterns):\n  · {boolConst}\n  · {iteConst}\n  · {boolNot}{more}"

/-- Refuse, with the fix, a top-level output whose payload has no hardware
    port layout (`Vector`, `Array`).  Without this the leaf splitter treats
    the container as a one-field record and fails with an internal message
    ("incorrect number of universe levels Vector.toArray"). -/
def checkOutputPayload (declName : Name) (body : Lean.Expr) : MetaM Unit := do
  let ty ← whnf (← inferType body)
  if ty.isAppOf ``Sparkle.Core.Signal.Signal && ty.getAppNumArgs == 2 then
    let payload := ty.appArg!
    match payload.getAppFn with
    | .const n _ =>
      if n == ``Vector || n == ``Array then
        throwError m!"Cannot synthesize {declName}: its output is a Signal of `{n}` ({payload}), which has no hardware port layout.\n  fix: return one Signal per element as a tuple or a structure of Signals (one output port each), or pack the elements into one BitVec with `++`."
    | _ => pure ()

mutual
  /-- Caching shim around `translateExprToWireImpl`.  All early-
      intercept handlers (Signal HAdd/HSub/etc., OfNat literals,
      ...) currently `return` straight from the inner impl, which
      means they never write back to the cache.  Wrapping here
      means **every** successful translate caches its result —
      so subsequent identical sub-trees become a HashMap lookup
      instead of a full re-walk through ~10 handlers + Meta. -/
  partial def translateExprToWire (e : Lean.Expr) (hint : String := "wire") (isTopLevel : Bool := false) (isNamed : Bool := false) : CompilerM String := do
    let cacheRef? := (← CompilerM.getCompilerState).exprCache
    -- Cache only when there's no fresh wire name to emit
    -- (`isNamed` would force a specific user-facing name) and
    -- when the expression isn't a free variable (those resolve
    -- against the lexically-scoped varMap, not by Expr identity).
    let cacheable := !isNamed && !e.isFVar && !isTopLevel
    if cacheable then
      if let some ref := cacheRef? then
        -- Lookup: don't bind `cache` to a let — that creates
        -- a second reference that survives until the end of
        -- the function, forcing `ref.modify` below to
        -- copy-on-write the entire HashMap (O(n) per insert,
        -- O(n²) overall on FSM-shape circuits).  Use the
        -- short-lived expression form so the read result is
        -- dropped immediately on cache miss.
        let lookupResult ← CompilerM.liftMetaM do
          let cache ← (ref.get : IO _)
          match cache.get? ⟨e⟩ with
          | some w => return some w
          | none =>
            let eStripped := e.consumeMData
            if !(eStripped == e) then
              return cache.get? ⟨eStripped⟩
            else
              return none
        match lookupResult with
        | some w =>
          CompilerM.liftMetaM (sparkleCacheHits.modify (· + 1))
          return w
        | none => pure ()
    let r ← translateExprToWireImpl e hint isTopLevel isNamed
    if cacheable then
      if let some ref := cacheRef? then
        CompilerM.liftMetaM (ref.modify (·.insert ⟨e⟩ r))
    return r

  partial def translateExprToWireImpl (e : Lean.Expr) (hint : String := "wire") (isTopLevel : Bool := false) (isNamed : Bool := false) : CompilerM String := do
    trace[sparkle.compiler] "translateExprToWire hint={hint} isTopLevel={isTopLevel}"
    let callN ← CompilerM.liftMetaM (sparkleCallCounter.modifyGet fun n => (n + 1, n + 1))
    -- Infinite-loop / runaway-walk backstop.  If the elaborator
    -- ever exceeds 500k recursive translate calls on a single
    -- top-level synth attempt, abort with a diagnostic rather
    -- than hanging silently.  Tunable via SPARKLE_TRANSLATE_LIMIT.
    let limit ← CompilerM.liftMetaM do
      let envS ← IO.getEnv "SPARKLE_TRANSLATE_LIMIT"
      -- Default raised from 500_000 to 32_000_000 after empirical
      -- observation that legitimate large IPs (memcached server
      -- top-level with kvHw sub-module + 8-register FSM + 37-entry
      -- response mux) need ~1-10M recursive translate calls.
      -- The lower cap was creating false "hang" diagnoses.
      return envS.bind String.toNat? |>.getD 32_000_000
    if callN > limit then
      CompilerM.liftMetaM $ throwError
        s!"Sparkle synth elaborator exceeded {limit} recursive translateExprToWire calls (likely runaway inline loop on hint={hint}).\n\nSet SPARKLE_TRANSLATE_LIMIT to raise the cap, or set `set_option trace.sparkle.compiler true` and grep for the deepest cycle to find the offending sub-expression."
    if callN % 10000 == 0 then
      CompilerM.liftMetaM do
        if (← IO.getEnv "SPARKLE_PROFILE").isSome then
          let hits ← sparkleCacheHits.get
          let calls ← sparkleHandlerCalls.get
          let msArr ← sparkleHandlerMs.get
          let typeHits ← sparkleTypeCacheHits.get
          let typeMiss ← sparkleTypeCacheMiss.get
          let wCalls ← sparkleWhnfCalls.get
          let wMs    ← sparkleWhnfMs.get
          let iCalls ← sparkleInferCalls.get
          let iMs    ← sparkleInferMs.get
          let uCalls ← sparkleUnfoldDefCalls.get
          let uMs    ← sparkleUnfoldDefMs.get
          let mut tickLines : Array String :=
            #[s!"[profile] tick {callN} (cache hits {hits}, typeCache hits={typeHits} miss={typeMiss})",
              s!"  Meta whnf:       {wCalls} calls / {wMs} ms",
              s!"  Meta inferType:  {iCalls} calls / {iMs} ms",
              s!"  Meta unfoldDef?: {uCalls} calls / {uMs} ms"]
          for h in [:sparkleProfHandlerNames.size] do
            let n := calls.getD h 0
            let m := msArr.getD h 0
            if n > 0 then
              tickLines := tickLines.push s!"  {sparkleProfHandlerNames.getD h "?"}: {n} calls / {m} ms"
          let body := String.intercalate "\n" tickLines.toList
          IO.eprintln body
          (← IO.getStderr).flush
          let fh ← IO.FS.Handle.mk "/tmp/sparkle-profile.log" .append
          fh.putStrLn body
          fh.flush
    -- Cache lookup is now handled by the `translateExprToWire`
    -- wrapper above; this impl runs only on misses.
    -- 0. Handle free variables first (before any whnf)
    if let .fvar fvarId := e then
      match ← CompilerM.lookupVar fvarId with
      | some wireName => return wireName
      | none =>
        -- Check if this is a non-HW fvar (typeclass instance, config, etc.)
        -- with a value in the local context that we can inline (zeta-reduce)
        let inlinedVal ← CompilerM.liftMetaM do
          let lctx ← getLCtx
          match lctx.find? fvarId with
          | some decl => return decl.value?
          | none => return none
        match inlinedVal with
        | some val =>
          -- Cycle break: if we're already zeta-reducing this same
          -- fvar deeper in the stack, the value we'd unfold is
          -- the very expression we're inside (= circular let
          -- binding loop produced by Signal.loop's memoize
          -- chain).  Throw rather than recurse.
          let visited ← CompilerM.liftMetaM (sparkleFvarZetaVisited.get : IO _)
          if visited.contains fvarId.name then
            CompilerM.liftMetaM $ throwError
              s!"Sparkle synth: circular zeta-reduction on fvar {fvarId.name} (hint={hint}). \
                 This usually means a `Signal.loop` register is being walked twice via \
                 its memoize chain. Common cause: an FSM where a register read feeds a \
                 register write through `Signal.memoize` and a sub-`circuit do` (e.g. \
                 nested kvHw inside memcachedServer)."
          CompilerM.liftMetaM (sparkleFvarZetaVisited.modify (·.insert fvarId.name))
          let r ← translateExprToWire val hint isTopLevel isNamed
          CompilerM.liftMetaM (sparkleFvarZetaVisited.modify (·.erase fvarId.name))
          return r
        | none =>
          -- Try full reduction for type-level fvars (Nat widths, erased params).
          -- Same cycle-break as above: track which fvars we're currently
          -- reducing to avoid infinite zeta loops.
          let visited ← CompilerM.liftMetaM (sparkleFvarZetaVisited.get : IO _)
          if visited.contains fvarId.name then
            CompilerM.liftMetaM $ throwError
              s!"Sparkle synth: circular reduction on fvar {fvarId.name} (hint={hint})."
          CompilerM.liftMetaM (sparkleFvarZetaVisited.modify (·.insert fvarId.name))
          let reduced ← CompilerM.liftMetaM (try Lean.Meta.reduce e catch _ => pure e)
          CompilerM.liftMetaM (sparkleFvarZetaVisited.modify (·.erase fvarId.name))
          if reduced != e then
            return ← translateExprToWire reduced hint isTopLevel isNamed
          let ty ← CompilerM.liftMetaM (try Lean.Meta.inferType e catch _ => pure (.const `unknown []))
          let tyPP ← CompilerM.liftMetaM (try ppExpr ty catch _ => pure s!"{ty}")
          let userName ← CompilerM.liftMetaM do
            let lctx ← getLCtx
            match lctx.find? fvarId with
            | some decl => return s!"{decl.userName}"
            | none => return "not_in_lctx"
          let st ← CompilerM.getCompilerState
          let known := st.varMap.toList.map (fun (k,_) => k.name)
          CompilerM.liftMetaM $ throwError s!"Unbound variable: {fvarId.name} (userName={userName})\n  type: {tyPP}\n  hint: {hint}\n  known: {known}"

    let fn := e.getAppFn
    let args := e.getAppArgs


    -- 0. Early interception for Signal operators (before WHNF)
    -- When HAdd/HSub/HMul/HAnd/HOr/HXor/HShiftLeft/HShiftRight/HAppend instances
    -- are applied to Signals (or mixed Signal/BitVec), intercept before WHNF
    -- to avoid OfNat.ofNat expansion failures and domain metavariable stalls.
    if let .const instName _ := fn then
      -- General binary operator interception
      let binOp? : Option Operator := match instName with
        | ``HAdd.hAdd => some .add
        | ``HSub.hSub => some .sub
        | ``HMul.hMul => some .mul
        | ``HAnd.hAnd => some .and
        | ``HOr.hOr   => some .or
        | ``HXor.hXor => some .xor
        | ``HShiftLeft.hShiftLeft => some .shl
        | ``HShiftRight.hShiftRight => some .shr
        | _ => none
      if let some op := binOp? then
        if args.size >= 2 then
          let arg1 := args[args.size - 2]!
          let arg2 := args[args.size - 1]!
          let type1 ← CompilerM.liftMetaM (Lean.Meta.inferType arg1)
          let type2 ← CompilerM.liftMetaM (Lean.Meta.inferType arg2)
          let isSignal1 := type1.isAppOf ``Sparkle.Core.Signal.Signal
          let isSignal2 := type2.isAppOf ``Sparkle.Core.Signal.Signal
          if isSignal1 || isSignal2 then
            let exprType ← cachedInferType e
            let hwType ← inferHWTypeFromSignal exprType
            let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
            -- For mixed Signal/BitVec: use extractBitVecLiteral for the constant arg
            let wireA ← if isSignal1 then
              translateExprToWire arg1 "op_a" (isTopLevel := false)
            else
              let (cVal, cWidth) ← extractBitVecLiteral arg1
              let constWire ← CompilerM.makeWire "op_const" (.bitVector cWidth)
              CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
              pure constWire
            let wireB ← if isSignal2 then
              translateExprToWire arg2 "op_b" (isTopLevel := false)
            else
              let (cVal, cWidth) ← extractBitVecLiteral arg2
              let constWire ← CompilerM.makeWire "op_const" (.bitVector cWidth)
              CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
              pure constWire
            CompilerM.emitAssign resWire (.op op [.ref wireA, .ref wireB])
            return resWire

      -- HAppend (concat) — separate because it uses .concat not .op
      if instName == ``HAppend.hAppend && args.size >= 2 then
        let arg1 := args[args.size - 2]!
        let arg2 := args[args.size - 1]!
        let type1 ← CompilerM.liftMetaM (Lean.Meta.inferType arg1)
        let type2 ← CompilerM.liftMetaM (Lean.Meta.inferType arg2)
        let isSignal1 := type1.isAppOf ``Sparkle.Core.Signal.Signal
        let isSignal2 := type2.isAppOf ``Sparkle.Core.Signal.Signal
        -- Both Signal case: translate directly to concat
        if isSignal1 && isSignal2 then
          let exprType ← cachedInferType e
          let hwType ← inferHWTypeFromSignal exprType
          let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
          let wireA ← translateExprToWire arg1 "concat_hi" (isTopLevel := false)
          let wireB ← translateExprToWire arg2 "concat_lo" (isTopLevel := false)
          CompilerM.emitAssign resWire (.concat [.ref wireA, .ref wireB])
          return resWire
        -- Mixed case: one is Signal, one is BitVec constant
        if isSignal1 != isSignal2 then
          let exprType ← cachedInferType e
          let hwType ← inferHWTypeFromSignal exprType
          let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
          if isSignal1 then
            -- Signal ++ BitVec: arg1 is signal, arg2 is constant
            let wireA ← translateExprToWire arg1 "concat_hi" (isTopLevel := false)
            let (cVal, cWidth) ← extractBitVecLiteral arg2
            let constWire ← CompilerM.makeWire "concat_const" (.bitVector cWidth)
            CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
            CompilerM.emitAssign resWire (.concat [.ref wireA, .ref constWire])
          else
            -- BitVec ++ Signal: arg1 is constant, arg2 is signal
            let (cVal, cWidth) ← extractBitVecLiteral arg1
            let constWire ← CompilerM.makeWire "concat_const" (.bitVector cWidth)
            CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
            let wireB ← translateExprToWire arg2 "concat_lo" (isTopLevel := false)
            CompilerM.emitAssign resWire (.concat [.ref constWire, .ref wireB])
          return resWire

    -- 1. High-priority Signal Recognition (Avoid premature unfolding)
    if let .const name _ := fn then
        -- OfNat.ofNat: numeric literal (e.g., 0#4, 0xFFFFF#20, 35)
        -- Must be checked BEFORE `.endsWith ".ofNat"` which would take args.back! (the instance)
        if name == ``OfNat.ofNat && args.size >= 3 then
          let type ← CompilerM.liftMetaM (whnf args[0]!)
          if let .app (.const ``BitVec _) widthExpr := type then
            let w ← extractNat widthExpr
            let v ← extractNat args[1]!
            let resWire ← CompilerM.makeWire hint (if w == 1 then .bit else .bitVector w) (named := isNamed)
            CompilerM.emitAssign resWire (.const v w)
            return resWire

        -- Bool constants
        if name == ``Bool.true then
          let resWire ← CompilerM.makeWire hint .bit (named := isNamed)
          CompilerM.emitAssign resWire (.const 1 1)
          return resWire
        if name == ``Bool.false then
          let resWire ← CompilerM.makeWire hint .bit (named := isNamed)
          CompilerM.emitAssign resWire (.const 0 1)
          return resWire

        -- OfNat.mk: unwrap the constructor to its value
        if name == ``OfNat.mk && args.size >= 1 then
          return ← translateExprToWire args.back! hint (isNamed := isNamed)

        -- Signal wrappers & identity casts
        -- Note: exclude OfNat.ofNat from .endsWith ".ofNat" (already handled above)
        if name == ``Sparkle.Core.Signal.Signal.mk || name == ``Sparkle.Core.Signal.Signal.val ||
           name == ``BitVec.ofFin || name == ``Fin.mk || name == ``BitVec.ofNat || name == ``BitVec.toNat ||
           name.toString.endsWith ".ofFin" ||
           (name.toString.endsWith ".ofNat" && name != ``OfNat.ofNat) ||
           name.toString.endsWith ".toNat" then
          if args.size >= 1 then
            let payload := if name == ``Fin.mk && args.size >= 2 then args[args.size-2]! else args.back!
            return ← translateExprToWire payload hint (isNamed := isNamed)

        -- Signal.pure / Signal.lit (constant signals)
        if (name == ``Sparkle.Core.Signal.Signal.pure || name == ``Sparkle.Core.Signal.Signal.lit) && args.size >= 1 then
           let constValue := args[args.size-1]!
           -- Check for Bool constants first
           let constReduced ← CompilerM.liftMetaM (whnf constValue)
           if let .const boolName _ := constReduced then
             if boolName == ``Bool.true then
               let resWire ← CompilerM.makeWire hint .bit (named := isNamed)
               CompilerM.emitAssign resWire (.const 1 1)
               return resWire
             if boolName == ``Bool.false then
               let resWire ← CompilerM.makeWire hint .bit (named := isNamed)
               CompilerM.emitAssign resWire (.const 0 1)
               return resWire
             -- `Signal.pure ()` — the `Unit`/`PUnit` terminator
             -- of an `HList` Prod chain.  Zero-width constant
             -- (no actual wire emitted).  Used by
             -- `packRegister []` to close out the chain.
             if boolName == ``Unit.unit || boolName == ``PUnit.unit then
               let resWire ← CompilerM.makeWire hint (.bitVector 0) (named := isNamed)
               CompilerM.emitAssign resWire (.const 0 0)
               return resWire
           -- Check if argument is an fvar with wire mapping (let-bound constant)
           if let .fvar fvarId := constValue then
             match ← CompilerM.lookupVar fvarId with
             | some wireName => return wireName
             | none => pure ()
           -- Try to extract the BitVec literal value
           let (value, width) ← try
             extractBitVecLiteral constValue
           catch _ =>
             -- If not a BitVec literal, try to reduce and check again
             let reduced ← CompilerM.liftMetaM (reduce constValue)
             try
               extractBitVecLiteral reduced
             catch _ =>
               -- Last resort: try translateExprToWire (handles OfNat.ofNat, etc.)
               return ← translateExprToWire constValue hint (isNamed := isNamed)
           let resWire ← CompilerM.makeWire hint (.bitVector width) (named := isNamed)
           CompilerM.emitAssign resWire (.const value width)
           return resWire

        -- bundle2
        if name == ``Sparkle.Core.Signal.bundle2 && args.size >= 2 then
           let wireA ← translateExprToWire args[args.size-2]! "a"
           let wireB ← translateExprToWire args[args.size-1]! "b"
           let exprType ← cachedInferType e
           let hwType ← inferHWTypeFromSignal exprType
           let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
           CompilerM.emitAssign resWire (.concat [.ref wireA, .ref wireB])
           return resWire

        -- map Prod.fst/snd
        if name == ``Sparkle.Core.Signal.Signal.map && args.size >= 2 then
           let f := args[args.size-2]!
           let s := args[args.size-1]!
           let fFn := f.getAppFn
           if fFn.isConstOf ``Prod.fst then
               let wireS ← translateExprToWire s "s" (isTopLevel := false)
               let wireWidth ← CompilerM.getWireWidth wireS
               let exprType ← cachedInferType e
               let hwType ← inferHWTypeFromSignal exprType
               let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
               let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
               let sType ← cachedInferType s
               let sHWType ← inferHWTypeFromSignal sType
               let typeTotal := match sHWType with | .bitVector w => w | .bit => 1 | _ => 8
               -- Issue #67 step 2: clamp slice to wire's
               -- declared width (see the matching comment in
               -- `handleTupleProjections`).
               checkProjWireWidth "Signal.map Prod.fst" wireS wireWidth typeTotal
               let totalWidth := wireWidth
               let lo : Nat := if totalWidth ≥ width then totalWidth - width else 0
               let hi : Nat := if totalWidth ≥ 1 then totalWidth - 1 else 0
               CompilerM.emitAssign resWire (.slice (.ref wireS) hi lo)
               return resWire
           if fFn.isConstOf ``Prod.snd then
               let wireS ← translateExprToWire s "s" (isTopLevel := false)
               let wireWidth ← CompilerM.getWireWidth wireS
               let exprType ← cachedInferType e
               let hwType ← inferHWTypeFromSignal exprType
               let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
               let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
               let sTypeSnd ← cachedInferType s
               let sHWTypeSnd ← inferHWTypeFromSignal sTypeSnd
               let typeTotalSnd := match sHWTypeSnd with | .bitVector w => w | .bit => 1 | _ => 8
               checkProjWireWidth "Signal.map Prod.snd" wireS wireWidth typeTotalSnd
               let actualWidth := width
               let hi : Nat := if actualWidth ≥ 1 then actualWidth - 1 else 0
               CompilerM.emitAssign resWire (.slice (.ref wireS) hi 0)
               return resWire

           -- Handle lambda functions in Signal.map (extractLsb', unary primitives)
           if let .lam _ _ body _ := f then
             let bodyFn := body.getAppFn
             if let .const opName _ := bodyFn then
               -- BitVec.extractLsb' → slice
               if opName == ``BitVec.extractLsb' && isUnaryOfParam body then
                 let bodyArgs := body.getAppArgs
                 if bodyArgs.size >= 4 then
                   let start ← extractDimExpr bodyArgs[bodyArgs.size - 3]!
                   let len ← extractDimExpr bodyArgs[bodyArgs.size - 2]!
                   let wireS ← translateExprToWire s "s" (isTopLevel := false)
                   let resWire ← CompilerM.makeWire hint (hwTypeFromDim len) (named := isNamed)
                   CompilerM.emitAssign resWire
                     (makeSliceFromStartLength (.ref wireS) start len)
                   return resWire
               -- Unsigned extension/truncation with a retained target width.
               if (opName == ``BitVec.zeroExtend || opName == ``BitVec.setWidth) && isUnaryOfParam body then
                 let bodyArgs := body.getAppArgs
                 if bodyArgs.size >= 2 then
                   let targetWidth ← extractDimExpr bodyArgs[bodyArgs.size - 2]!
                   let wireS ← translateExprToWire s "s" (isTopLevel := false)
                   return ← lowerZeroExtendWire hint wireS targetWidth (isNamed := isNamed)

               -- sign extension, shifts by a constant (`lowerMapUnaryOnWire`, shared with `<$>`)
               if isMapUnaryOnWire opName then
                 let wireS ← translateExprToWire s "s" (isTopLevel := false)
                 if let some w ← lowerMapUnaryOnWire opName body.getAppArgs wireS hint isNamed then
                   return w
               -- Unary primitives (neg, not, etc.).  ONLY take
               -- this shortcut when the body is genuinely
               -- `op p` — single primitive applied to the
               -- lambda parameter.  Composite-body lambdas
               -- (e.g. `fun p => 0x4000 ||| ((0#8) ++ p)`,
               -- where the head is `HOr.hOr` but the body
               -- mixes a constant and a nested op) fall
               -- through to the composite-body path below
               -- (Issue #73).
               if let some op := getOperator opName then
                 let isUnary := (op == .not || op == .neg) && isUnaryOfParam body
                 if isUnary then
                   let wireS ← translateExprToWire s "s" (isTopLevel := false)
                   let exprType ← cachedInferType e
                   let hwType ← inferHWTypeFromSignal exprType
                   let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                   CompilerM.emitAssign resWire (.op op [.ref wireS])
                   return resWire

           -- Composite-body lambda fallback (Issue #73).
           -- Pattern-match on common composite shapes built
           -- from primitives + the lambda parameter + literals.
           -- This handles `proto.map (fun p => 0x4000 ||| ((0#8) ++ p))`
           -- and similar shallow trees.
           --
           -- General strategy: walk `body` recursively, emitting
           -- IR ops as we go.  Literals become `.const`, `p`
           -- becomes `.ref wireS`, primitive op apps become
           -- `.op` / `.concat`.
           if let .lam binderName binderType lamBody _ := f then
             let wireS ← translateExprToWire s "s" (isTopLevel := false)
             let srcWidth ← CompilerM.getWireWidth wireS
             let exprType ← cachedInferType e
             let hwType ← inferHWTypeFromSignal exprType
             let dstWidth := match hwType with
               | .bitVector w => w | .bit => 1 | _ => 8
             -- Bind `p` to wireS in varMap so a recursive
             -- walker can resolve it.  We then run a small
             -- bespoke body translator (not the main
             -- handler chain, which expects Signal-typed
             -- intermediates) that returns an IR `Expr`.
             let res? ← CompilerM.withLocalDecl binderName binderType fun fvar => do
               let fvarId := fvar.fvarId!
               CompilerM.withVarMapping fvarId wireS do
                 let body' := lamBody.instantiate1 fvar
                 -- Inline mini-translator: turn `body'` into an
                 -- IR `Expr`.  Recognises: fvar (= wireS),
                 -- BitVec literals, HOr/HAnd/HXor/HAdd/HSub,
                 -- HAppend.hAppend, and `BitVec.extractLsb'`.
                 let rec toIR (e : Lean.Expr) : CompilerM (Option Sparkle.IR.AST.Expr) := do
                   if e.isFVar then
                     if e.fvarId! == fvarId then
                       return some (.ref wireS)
                     else
                       return none
                   let fn := e.getAppFn
                   let args := e.getAppArgs
                   if let .const opNm lvls := fn then
                     -- Only the standard BitVec/Bool instances of the
                     -- overloaded operators (`==`, `!=`, `~~~`, `-`, `+`, …)
                     -- have the meaning the IR gives them; refuse others.
                     -- `bne a b` is checked as `a == b` with the same
                     -- `BEq` instance (same argument layout).
                     let chkFn := if opNm == ``bne then Lean.mkConst ``BEq.beq lvls else fn
                     if let some m ← CompilerM.liftMetaM (nonStandardOpMsg? chkFn args) then
                       CompilerM.liftMetaM <| throwError
                         "Unsupported lambda in unary `<$>`/`Signal.map`: {m} (the operator \
                          must use the standard instance; lambda: {f})"
                     -- BitVec literal (`OfNat.ofNat n k` or
                     -- `BitVec.ofNat w n`).
                     if opNm == ``OfNat.ofNat ∨ opNm == ``BitVec.ofNat then
                       let valOpt ← try
                           let (v, w) ← extractBitVecLiteral e
                           pure (some (Sparkle.IR.AST.Expr.const (Int.ofNat v) w))
                         catch _ => pure none
                       return valOpt
                     -- HAppend / BitVec.append → concat
                     if (opNm == ``HAppend.hAppend ∨ opNm == ``BitVec.append) ∧ args.size ≥ 2 then
                       let a := args[args.size - 2]!
                       let b := args[args.size - 1]!
                       match (← toIR a), (← toIR b) with
                       | some ea, some eb => return some (.concat [ea, eb])
                       | _, _ => return none
                     -- Bool literals.
                     if opNm == ``Bool.true ∧ args.isEmpty then
                       return some (.const 1 1)
                     if opNm == ``Bool.false ∧ args.isEmpty then
                       return some (.const 0 1)
                     -- `a != b` is `!(a == b)`.
                     if opNm == ``bne ∧ args.size ≥ 4 then
                       match (← toIR args[args.size - 2]!), (← toIR args[args.size - 1]!) with
                       | some ea, some eb => return some (.op .not [.op .eq [ea, eb]])
                       | _, _ => return none
                     -- `extractLsb' s l t`, `zeroExtend w t`, `setWidth w t` over a compound (or
                     -- constant) `t`, the bodies the shortcuts above no longer take: `t` goes to
                     -- its own wire (width: the implicit argument), then the slice / the zero
                     -- padding of that wire.  A slice reaching past `t`'s width (Lean pads it with
                     -- zeros) is refused with that reason.
                     if opNm == ``BitVec.extractLsb' ∧ args.size == 4 then
                       match (← toIR args[3]!) with
                       | some ea =>
                         let w ← extractNat args[0]!
                         let st ← extractNat args[1]!
                         let len ← extractNat args[2]!
                         if st + len > w then
                           CompilerM.liftMetaM <| throwError
                             "`extractLsb' {st} {len}` of a {w}-bit term in a map body reaches past the \
                              term's width (Lean pads with zeros); not lowered (lambda: {f})"
                         if len == 0 then return none
                         let inner ← CompilerM.makeWire "map_inner" (.bitVector w)
                         CompilerM.emitAssign inner ea
                         return some (.slice (.ref inner) (st + len - 1) st)
                       | none => return none
                     if (opNm == ``BitVec.zeroExtend ∨ opNm == ``BitVec.setWidth) ∧ args.size == 3 then
                       match (← toIR args[2]!) with
                       | some ea =>
                         let w ← extractNat args[0]!
                         let w' ← extractNat args[1]!
                         if w == 0 ∨ w' == 0 then return none
                         let inner ← CompilerM.makeWire "map_inner" (.bitVector w)
                         CompilerM.emitAssign inner ea
                         if w' > w then return some (.concat [.const 0 (w' - w), .ref inner])
                         if w' == w then return some (.ref inner)
                         return some (.slice (.ref inner) (w' - 1) 0)
                       | none => return none
                     -- Unary primitive (`!x`, `~~~x`, `-x`) over a compound term.
                     if let some op := getOperator opNm then
                       if (op == .not || op == .neg) && args.size ≥ 1 then
                         match (← toIR args[args.size - 1]!) with
                         | some ea => return some (.op op [ea])
                         | none => return none
                     -- Binary primitive op (HOr / HAnd / ...).
                     if let some op := getOperator opNm then
                       if args.size ≥ 2 then
                         let a := args[args.size - 2]!
                         let b := args[args.size - 1]!
                         match (← toIR a), (← toIR b) with
                         | some ea, some eb => return some (.op op [ea, eb])
                         | _, _ => return none
                   return none
                 toIR body'
             match res? with
             | some irExpr =>
               let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
               CompilerM.emitAssign resWire irExpr
               let _ := dstWidth; let _ := srcWidth
               return resWire
             | none => pure ()

        -- Detect if-then-else and match expressions that cannot be synthesized
        if name == ``ite || name == ``dite then
          let exprStr ← CompilerM.liftMetaM (ppExpr e)
          CompilerM.liftMetaM $ throwError
            "if-then-else expressions cannot be synthesized to hardware.\n\n\
            Expression: {exprStr}\n\n\
            Use Signal.mux instead:\n\
            ❌ WRONG: if cond then a else b\n\
            ✓ RIGHT:  Signal.mux cond a b\n\n\
            See Tests/TestConditionals.lean for examples."

        if name == ``Decidable.rec || name == ``Decidable.casesOn then
          CompilerM.liftMetaM $ throwError
            "Decidable.rec (from if-then-else) cannot be synthesized.\n\n\
            Use Signal.mux for hardware multiplexers:\n\
            ✓ Signal.mux (cond : Signal d Bool) (ifTrue ifFalse : Signal d α) : Signal d α\n\n\
            See Tests/TestConditionals.lean for examples."

        -- Note: unbundle pattern matching detection removed (see comment in translateExprToWireApp)

        -- Handle recursors by forcing reduction (use reduce for full beta reduction)
        if name == ``Prod.rec || name == ``Prod.casesOn then
          let e' ← CompilerM.liftMetaM (withTransparency TransparencyMode.all $ reduce e)

          -- Check if the result is: fvar proj1 proj2 (tuple destructuring continuation pattern)
          let handled ← match e' with
          | .app (.app cont arg1) arg2 =>
            if arg1.isProj && arg2.isProj then do
              -- Pattern: continuation applied to two projections
              -- Extract the base of the projections and the continuation
              let baseExpr := match arg1 with
                | .proj _ _ base => base
                | _ => arg1

              -- Translate the base expression to get the tuple wire
              let tupleWire ← translateExprToWire baseExpr "tuple" (isTopLevel := false)

              -- Infer component types from the continuation lambda types
              let (ty1, ty2) ← match cont with
                | .lam _ t1 (.lam _ t2 _ _) _ => pure (t1, t2)
                | .lam _ _ _ _ =>
                  CompilerM.liftMetaM $ throwError
                    "Expected a two-binder continuation in Prod.rec, found a single lambda: the type of the second component is not known"
                | _ => CompilerM.liftMetaM $ throwError "Expected lambda in Prod.rec continuation"

              let hwType1 ← inferHWTypeFromSignal ty1
              let hwType2 ← inferHWTypeFromSignal ty2
              let width1 := match hwType1 with | .bitVector w => w | .bit => 1 | _ => 8
              let width2 := match hwType2 with | .bitVector w => w | .bit => 1 | _ => 8

              -- Extract the two components
              let wire1 ← CompilerM.makeWire (hint ++ "_fst") hwType1
              let wire2 ← CompilerM.makeWire (hint ++ "_snd") hwType2
              CompilerM.emitAssign wire1 (.slice (.ref tupleWire) (width1 + width2 - 1) width2)
              CompilerM.emitAssign wire2 (.slice (.ref tupleWire) (width2 - 1) 0)

              -- Now we need to apply the continuation with these wires
              -- The continuation should be a lambda (or nested lambdas)
              let result ← match cont with
              | .lam n1 ty1 body1 _ =>
                -- Single lambda - check if body is another lambda
                match body1 with
                | .lam n2 ty2 body2 _ =>
                  -- Nested lambdas: substitute both parameters
                  CompilerM.withLocalDecl n1 ty1 fun fvar1 => do
                    CompilerM.withVarMapping fvar1.fvarId! wire1 do
                      let body1Inst := body2.instantiate1 fvar1
                      CompilerM.withLocalDecl n2 ty2 fun fvar2 => do
                        CompilerM.withVarMapping fvar2.fvarId! wire2 do
                          let body2Inst := body1Inst.instantiate1 fvar2
                          translateExprToWire body2Inst hint isTopLevel isNamed
                | _ =>
                  -- Single lambda body - substitute just the first parameter
                  CompilerM.withLocalDecl n1 ty1 fun fvar1 => do
                    CompilerM.withVarMapping fvar1.fvarId! wire1 do
                      let bodyInst := body1.instantiate1 fvar1
                      translateExprToWire bodyInst hint isTopLevel isNamed
              | .fvar contId =>
                -- The continuation is an fvar - check if it has a value in the local context
                let contValue? ← CompilerM.liftMetaM do
                  let lctx ← getLCtx
                  match lctx.find? contId with
                  | some decl => return decl.value?
                  | none => return none

                match contValue? with
                | some contExpr =>
                  -- The fvar has a value - it should be a lambda
                  match contExpr with
                  | .lam n1 ty1 (.lam n2 ty2 body _) _ =>
                    CompilerM.withLocalDecl n1 ty1 fun fvar1 => do
                      CompilerM.withVarMapping fvar1.fvarId! wire1 do
                        let body1 := body.instantiate1 fvar1
                        CompilerM.withLocalDecl n2 ty2 fun fvar2 => do
                          CompilerM.withVarMapping fvar2.fvarId! wire2 do
                            let body2 := body1.instantiate1 fvar2
                            translateExprToWire body2 hint isTopLevel isNamed
                  | _ =>
                    CompilerM.liftMetaM $ throwError s!"Expected nested lambda in continuation, got: {contExpr}"
                | none =>
                  CompilerM.liftMetaM $ throwError s!"Continuation fvar {contId.name} has no value in context"
              | _ =>
                CompilerM.liftMetaM $ throwError s!"Unexpected continuation type: {cont}"
              pure (some result)
            else if e' != e then do
              let result ← translateExprToWire e' hint (isTopLevel := false) (isNamed := isNamed)
              pure (some result)
            else
              pure none
          | _ =>
            if e' != e then do
              let result ← translateExprToWire e' hint (isTopLevel := false) (isNamed := isNamed)
              pure (some result)
            else
              pure none

          -- If we successfully handled it, return the result
          match handled with
          | some wire => return wire
          | none => pure ()

        -- Handle Seq.seq and Functor.map which might appear if Signal.ap reduces
        if name == ``Seq.seq && args.size >= 2 then
            let sf := args[args.size-2]!
            let b := args[args.size-1]!
            let sfFn := sf.getAppFn
            if sfFn.isConstOf ``Functor.map && sf.getAppArgs.size >= 2 then
                let fmapArgs := sf.getAppArgs
                let f := fmapArgs[fmapArgs.size-2]!
                let a := fmapArgs[fmapArgs.size-1]!
                let wireA ← translateExprToWire a "a" (isTopLevel := false)
                let wireB ← translateExprToWire b "b" (isTopLevel := false)
                -- COMPOUND-body special case: `fun x y => !(x OP y)`.
                -- `getPrimitiveNameFromLambda` returns just the outer
                -- `not`, losing the inner `OP`, so the fast path below
                -- would emit `.op .not [a,b]` — a unary op with two
                -- args, rendered by the backends as
                -- `/* ERROR: not requires 1 argument */`.  This is the
                -- bit-serial engines' `busy = !(isIdle || isFinish)`.
                -- Emit the correct nested `not (a OP b)` instead.
                if let some (innerOp, innerSw) := (
                    match f with
                    | .lam _ _ (.lam _ _ notBody _) _ =>
                      let nfn := notBody.getAppFn
                      let nargs := notBody.getAppArgs
                      if (nfn.isConstOf ``not || nfn.isConstOf ``Bool.not
                          || nfn.isConstOf ``Complement.complement
                          || nfn.isConstOf ``BitVec.not) && nargs.size >= 1 then
                        let inner := nargs[nargs.size-1]!
                        match inner.getAppFn with
                        | .const iname _ =>
                          let iargs := inner.getAppArgs
                          match bvarPair? iargs with
                          | some sw => (getOperator iname).map (·, sw)
                          | none => none
                        | _ => none
                      else none
                    | _ => none) then
                  CompilerM.liftMetaM (checkLamBodyStd f (inner := true))
                  let exprType ← cachedInferType e
                  let hwType ← inferHWTypeFromSignal exprType
                  let innerWire ← CompilerM.makeWire s!"{hint}_inner" hwType (named := false)
                  let (il, ir) := if innerSw && !isCommutativeOp innerOp then (wireB, wireA) else (wireA, wireB)
                  CompilerM.emitAssign innerWire (.op innerOp [.ref il, .ref ir])
                  let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                  CompilerM.emitAssign resWire (.op .not [.ref innerWire])
                  return resWire
                -- Non-exact bodies: lower the whole body or refuse
                if let some w ← lowerNonExactLam2 e f wireA wireB hint isNamed then
                  return w
                -- Get op name from lambda body
                let opName ← getPrimitiveNameFromLambda f
                let swapped := match lam2Shape f with | .exact s => s | _ => lamSwapsArgs f
                match getOperator opName with
                | some op =>
                   -- Infer result type from the expression type
                   let exprType ← cachedInferType e
                   let hwType ← inferHWTypeFromSignal exprType
                   let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                   let (wl, wr) := if swapped && !isCommutativeOp op then (wireB, wireA) else (wireA, wireB)
                   CompilerM.emitAssign resWire (.op op [.ref wl, .ref wr])
                   return resWire
                | none =>
                   let (wireA, wireB) := if swapped then (wireB, wireA) else (wireA, wireB)
                   -- Special: BitVec.append / HAppend → concat
                   if opName == ``HAppend.hAppend || opName == ``BitVec.append then
                     let exprType ← cachedInferType e
                     let hwType ← inferHWTypeFromSignal exprType
                     let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                     CompilerM.emitAssign resWire (.concat [.ref wireA, .ref wireB])
                     return resWire
                   -- Special: BitVec.sshiftRight → asr
                   if opName == ``BitVec.sshiftRight then
                     let exprType ← cachedInferType e
                     let hwType ← inferHWTypeFromSignal exprType
                     let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                     CompilerM.emitAssign resWire (.op .asr [.ref wireA, .ref wireB])
                     return resWire
                   pure ()

        if name == ``Functor.map && args.size >= 2 then
             let f := args[args.size-2]!
             let a := args[args.size-1]!

             -- Try to extract lambda body for partial application detection
             match f with
             | .lam _ _ body _ =>
               let bodyApp := body
               let bodyFn := bodyApp.getAppFn

               -- Check if it's a primitive operation
               if let .const opName _ := bodyFn then
                 -- Special: BitVec.extractLsb' → slice (unary on signal, start/len are constants)
                 if opName == ``BitVec.extractLsb' && isUnaryOfParam bodyApp then
                   let bodyArgs := bodyApp.getAppArgs
                   if bodyArgs.size >= 4 then
                     let start ← extractDimExpr bodyArgs[bodyArgs.size - 3]!
                     let len ← extractDimExpr bodyArgs[bodyArgs.size - 2]!
                     let wireA ← translateExprToWire a "a" (isTopLevel := false)
                     let resWire ← CompilerM.makeWire hint (hwTypeFromDim len) (named := isNamed)
                     CompilerM.emitAssign resWire
                       (makeSliceFromStartLength (.ref wireA) start len)
                     return resWire

                 -- sign extension, shifts by a constant (`lowerMapUnaryOnWire`, as for `Signal.map`)
                 if isMapUnaryOnWire opName then
                   let wireA ← translateExprToWire a "a" (isTopLevel := false)
                   if let some w ← lowerMapUnaryOnWire opName bodyApp.getAppArgs wireA hint isNamed then
                     return w

                 -- Simple unary map: NOT, NEG (may have extra typeclass/type args)
                 -- Unsigned extension/truncation with a retained target width.
                 if (opName == ``BitVec.zeroExtend || opName == ``BitVec.setWidth) && isUnaryOfParam bodyApp then
                   let bodyArgs := bodyApp.getAppArgs
                   if bodyArgs.size >= 2 then
                     let targetWidth ← extractDimExpr bodyArgs[bodyArgs.size - 2]!
                     let wireA ← translateExprToWire a "a" (isTopLevel := false)
                     return ← lowerZeroExtendWire hint wireA targetWidth (isNamed := isNamed)

                 if let some op := getOperator opName then
                   if (op == .not || op == .neg) && isUnaryOfParam bodyApp then
                     let wireA ← translateExprToWire a "a" (isTopLevel := false)
                     let exprType ← cachedInferType e
                     let hwType ← inferHWTypeFromSignal exprType
                     let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                     CompilerM.emitAssign resWire (.op op [.ref wireA])
                     return resWire

                 -- Binary operation in lambda with one constant and one bvar:
                 -- e.g., (fun d => (0#24 ++ d)) <$> sig  or  (fun x => x + 1#8) <$> sig
                 let bodyArgs := bodyApp.getAppArgs
                 if bodyArgs.size >= 2 then
                   let arg1 := bodyArgs[bodyArgs.size - 2]!
                   let arg2 := bodyArgs[bodyArgs.size - 1]!
                   let arg1HasBVar := arg1.hasLooseBVars
                   let arg2HasBVar := arg2.hasLooseBVars
                   -- Exactly one argument is the lambda parameter ITSELF (`x + 1#8`, not
                   -- `(~~~x) + 1#8`: its operand would be dropped), nothing else mentions it
                   let paramArg := if arg1HasBVar then arg1 else arg2
                   let restClosed := (bodyArgs.extract 0 (bodyArgs.size - 2)).all (!·.hasLooseBVars)
                   if arg1HasBVar != arg2HasBVar && paramArg == .bvar 0 && restClosed then
                     let wireA ← translateExprToWire a "a" (isTopLevel := false)
                     -- Check for concat (HAppend.hAppend / BitVec.append)
                     if opName == ``HAppend.hAppend || opName == ``BitVec.append then
                       let exprType ← cachedInferType e
                       let hwType ← inferHWTypeFromSignal exprType
                       if arg1HasBVar then
                         -- (fun d => d ++ const) — signal is high bits
                         let (cVal, cWidth) ← extractBitVecLiteral arg2
                         let constWire ← CompilerM.makeWire "lambda_const" (.bitVector cWidth)
                         CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
                         let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                         CompilerM.emitAssign resWire (.concat [.ref wireA, .ref constWire])
                         return resWire
                       else
                         -- (fun d => const ++ d) — signal is low bits
                         let (cVal, cWidth) ← extractBitVecLiteral arg1
                         let constWire ← CompilerM.makeWire "lambda_const" (.bitVector cWidth)
                         CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
                         let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                         CompilerM.emitAssign resWire (.concat [.ref constWire, .ref wireA])
                         return resWire
                     -- Other binary primitives (add, sub, and, or, xor, etc.)
                     -- (NOT/NEG are unary: their leading args are type/instance.)
                     if let some op := (getOperator opName).filter (fun o => o != .not && o != .neg) then
                       let exprType ← cachedInferType e
                       let hwType ← inferHWTypeFromSignal exprType
                       if arg1HasBVar then
                         -- (fun x => x + const)
                         let (cVal, cWidth) ← extractBitVecLiteral arg2
                         let constWire ← CompilerM.makeWire "lambda_const" (.bitVector cWidth)
                         CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
                         let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                         CompilerM.emitAssign resWire (.op op [.ref wireA, .ref constWire])
                         return resWire
                       else
                         -- (fun x => const + x)
                         let (cVal, cWidth) ← extractBitVecLiteral arg1
                         let constWire ← CompilerM.makeWire "lambda_const" (.bitVector cWidth)
                         CompilerM.emitAssign constWire (.const (Int.ofNat cVal) cWidth)
                         let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                         CompilerM.emitAssign resWire (.op op [.ref constWire, .ref wireA])
                         return resWire

                 -- Remaining unary primitives (NOT/NEG in another argument layout)
                 if let some op := getOperator opName then
                   -- Only a unary operator, and only `op x` with the lambda parameter itself as
                   -- the operand: a compound operand (`!(c == 0#7)`), a constant body, or a
                   -- binary operator whose other operand is not a literal is not `op wire`;
                   -- leave it to the Signal.map body lowering.
                   if (op == .not || op == .neg) && isUnaryOfParam bodyApp then
                     let wireA ← translateExprToWire a "a" (isTopLevel := false)
                     let exprType ← cachedInferType e
                     let hwType ← inferHWTypeFromSignal exprType
                     let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
                     CompilerM.emitAssign resWire (.op op [.ref wireA])
                     return resWire
             | _ => pure ()


    -- Check if expression contains any of our mapped fvars (skip whnf if so)
    let varMap ← CompilerM.getCompilerState
    let hasMappedFvar := e.find? (fun sub =>
      match sub with
      | .fvar fid => varMap.varMap.contains fid
      | _ => false
    ) |>.isSome

    -- 2. Fallback to normal reduction (only if no mapped fvars)
    --    Exception: lambda applications (beta-redexes) are always reduced with
    --    reducible transparency, which beta-reduces without unfolding Signal
    --    primitives (mux, register, memory). This handles local function inlining
    --    (e.g., `let f := fun x => ... Signal.mux ...; f arg`).
    let isBetaRedex := e.isApp && e.getAppFn.isLambda
    let e ← if !hasMappedFvar || isBetaRedex then
              CompilerM.liftMetaM (withTransparency TransparencyMode.reducible $ whnf e)
            else pure e
    let fn := e.getAppFn


    match e with
    | .app .. =>
      if let .const _ _ := fn then
         translateExprToWireApp e hint isNamed
      else
         -- Manual Zeta Reduction: Check if head is a local definition (let-bound)
         let zetaE ← if let .fvar fvarId := fn then
             CompilerM.liftMetaM do
                let lctx ← getLCtx
                match lctx.find? fvarId with
                | some decl =>
                   match decl.value? with
                   | some val =>
                      return some (e.replaceFVarId fvarId val)
                   | none =>
                      return none
                | none => return none
           else pure none

         match zetaE with
         | some e' => translateExprToWire e' hint (isTopLevel := isTopLevel) (isNamed := isNamed)
         | none =>
            -- Fallback to general reduction (use default transparency to preserve
            -- Signal.pure and mixed operator instance structure)
            let e' ← CompilerM.liftMetaM (withTransparency TransparencyMode.default $ whnf e)
            if e' != e then translateExprToWire e' hint (isTopLevel := isTopLevel) (isNamed := isNamed)
            else translateExprToWireApp e hint isNamed

    | .proj sName idx eStruct => do
      -- A raw `.proj` of a `@[hardware_module]` call (e.g. `r <~ m.done`) must use the
      -- sub-module's port map; the packed-product slice below would read its first port.
      let mut recArg := eStruct
      if recArg.isFVar then
        let fvarMap ← CompilerM.liftMetaM (sparkleFvarValueMap.get : IO _)
        match fvarMap.get? recArg.fvarId!.name with
        | some v => recArg := v
        | none =>
          if let some v ← CompilerM.liftMetaM (do
              return (← getLCtx).find? recArg.fvarId! >>= (·.value?)) then
            recArg := v
      if let some recName := recArg.getAppFn.constName? then
        let env ← CompilerM.liftMetaM getEnv
        let fields := Lean.getStructureFields env sName
        if Sparkle.Compiler.isHardwareModule env recName ∧ idx < fields.size then
          let projApp ← CompilerM.liftMetaM (Lean.Meta.mkProjection eStruct fields[idx]!)
          return ← translateExprToWire projApp hint (isTopLevel := isTopLevel) (isNamed := isNamed)
      -- Try iota reduction first: if `eStruct` reduces to a
      -- `Prod.mk a b`, replace `.proj idx (Prod.mk a b)` with
      -- the chosen component.  Without this, value-level Prods
      -- (e.g. `Reg.liveRead r` unfolds to `r.1` = `.proj 0 r`,
      -- and `r` is constructed via `Reg.mk live slot` which
      -- reduces to `Prod.mk live slot`) get slice-translated
      -- as if they were packed Signal-Prods, producing phantom
      -- bit ranges like `[15:8]` on an 8-bit register.
      let eReduced ← CompilerM.liftMetaM
        (withTransparency TransparencyMode.all $ whnf eStruct)
      if eReduced.isAppOf ``Prod.mk then
        let mkArgs := eReduced.getAppArgs
        if mkArgs.size >= 4 then
          let chosen := if idx == 0 then mkArgs[2]! else mkArgs[3]!
          return ← translateExprToWire chosen hint (isTopLevel := isTopLevel) (isNamed := isNamed)
      -- Same iota reduction for any other single-constructor structure
      -- (`KeccakFOut`, `RxOut`, …).  Taking field `idx` off the constructor
      -- application is exact for a record of any width; the bit-slice
      -- fallback below is not (see the note there).
      --
      -- Restricted to `idx ≥ 2`, i.e. exactly the cases the slice gets
      -- WRONG.  Fields 0 and 1 keep the old path: they were already correct,
      -- and routing them through here inlines the field's whole expression
      -- instead of emitting a slice, which blows the heartbeat budget on the
      -- BLS12-381 Fp12/G2 records.
      if idx >= 2 then
        if let some ctorName := eReduced.getAppFn.constName? then
          if let some (.ctorInfo ci) := (← CompilerM.liftMetaM Lean.getEnv).find? ctorName then
            let ctorArgs := eReduced.getAppArgs
            if ci.numFields > 0 ∧ ctorArgs.size == ci.numParams + ci.numFields
               ∧ idx < ci.numFields then
              return ← translateExprToWire ctorArgs[ci.numParams + idx]! hint
                (isTopLevel := isTopLevel) (isNamed := isNamed)
      -- The slice arithmetic below is only valid for a TWO-field
      -- packed product (`bundle2`): field 0 occupies the high half,
      -- field 1 the low half.  For a wider record `(1 - idx)`
      -- underflows in `Nat` — every field from index 1 up collapses to
      -- `lo = 0`, i.e. the LOW bits of the FIRST field.
      --
      -- That is a silently wrong wire, not a synthesis error.  It cost
      -- a long hunt via the Keccak sponge: `kfDonePrev <~ kf.done`
      -- (field 26 of 27 in `KeccakFOut`) lowered to `lane0 & 1`, so the
      -- sponge's `done` tracked a data bit, pulsed early, and the test
      -- read a mid-permutation digest.  It only became reachable when
      -- the elaborator stopped re-instantiating the sub-module per
      -- projection — before that, each projection got its own instance
      -- and the multi-output port map handled the lookup.
      --
      -- Refuse the guess instead: a >2-field record must be projected
      -- through the multi-output sub-module port map.
      -- A field of an `extends` record read through its parent chain
      -- (`w.done` is `.proj TwoOut 1 (.proj Wide 0 w)`): the instance's ports
      -- carry the flattened path (`toTwoOut_done`), so resolve by that name.
      let env0 ← CompilerM.liftMetaM getEnv
      if (projStep? env0 eStruct).isSome then
        let env := env0
        let mut cur := eStruct
        let mut path : List String := [(Lean.getStructureFields env sName)[idx]!.toString]
        while true do
          let some (pS, pI, inner) := projStep? env cur | break
          let pFields := Lean.getStructureFields env pS
          unless pI < pFields.size ∧ (Lean.isSubobjectField? env pS pFields[pI]!).isSome do break
          path := pFields[pI]!.toString :: path
          cur := inner
        if cur.isFVar then
          let fvarMap ← CompilerM.liftMetaM (sparkleFvarValueMap.get : IO _)
          if let some v := fvarMap.get? cur.fvarId!.name then cur := v
          else if let some v ← CompilerM.liftMetaM (do
              return (← getLCtx).find? cur.fvarId! >>= (·.value?)) then cur := v
        if path.length > 1 ∧ cur.getAppFn.isConst then
          let _ ← translateExprToWire cur "sub_call"
          match ← instancePortOfCall cur ("_".intercalate path) with
          | some w => return w
          | none => CompilerM.liftMetaM $ throwError
              s!"Cannot resolve field `{"_".intercalate path}` of an `extends` record: the \
                 sub-module instance has no such output port.  Read the field from the \
                 `@[hardware_module]` call result directly."
      -- The packed slice below is only exact for a genuine two-field product
      -- (`bundle2`/`Prod`) in one wire.  A call to a sub-module (even behind a
      -- non-constant head such as `id`) is read through the port map of the
      -- instance that was actually emitted.
      let wireS ← translateExprToWire eStruct "s"
      let fields := Lean.getStructureFields (← CompilerM.liftMetaM getEnv) sName
      if idx < fields.size then
        if let some w ← instancePortOfCall recArg fields[idx]!.toString then
          return w
      let (hi, lo) ← packedFieldSlice sName idx eStruct (← CompilerM.getWireWidth wireS)
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire (.slice (.ref wireS) hi lo)
      return resWire

    | .lit (.natVal n) => do
      -- Infer result type from the expression type
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
      let wire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign wire (.const (Int.ofNat n) width)
      return wire

    | .fvar fvarId => do
      match ← CompilerM.lookupVar fvarId with
      | some wireName => return wireName
      | none =>
        let st ← CompilerM.getCompilerState
        let known := st.varMap.toList.map (fun (k,_) => k.name)
        CompilerM.liftMetaM $ throwError s!"Unbound variable: {fvarId.name}. Known: {known}"

    | .letE name type value body _ => do
      -- For any let binding, just use normal let handling
      let isHW ← try
        let _ ← inferHWTypeFromSignal type
        pure true
      catch _ =>
        pure false

      if isHW then
        -- Hardware let: translate value to wire.
        --
        -- NOTE ON #108: PR #108 solved this same problem by keying the
        -- `let` cache on the RAW `value` via `exprCache`.  That is kept
        -- here in the weaker-key form only as history: `canonKey` below
        -- subsumes it, because it survives an INTERMEDIATE binding.  Adding
        -- one `let num := y` between the module inputs and the engine takes
        -- a single `dividerQ` to FOUR under the raw-value key (7 → 27
        -- registers, measured) — the fvars are fresh per traversal, so the
        -- raw values are structurally different while the hardware is the
        -- same.  #108's instance-level caches (single-output guard + the IR
        -- CSE pass) are taken as-is; only this hunk differs.
        -- `isNamed := true` gives the wire the binder's readable name, but it
        -- also makes `translateExprToWire` bypass the expression cache in BOTH
        -- directions.  That matters because `runCircuitH` calls the user's
        -- `body` TWICE (once inside `Signal.loop` for the register next-state,
        -- once outside for the return value), so every `let e := <engine> …`
        -- in a `circuit do` was translated twice — emitting a SECOND COPY of
        -- the engine's registers each time, and once more per additional use
        -- of a projection.  Measured on `IP/Control/Observer.tvKalman`: one
        -- 6-register `dividerQ` engine became ELEVEN (76 registers instead of
        -- 16).  The two copies were structurally identical (same `Expr.hash`),
        -- so the cache would have collapsed them had `isNamed` not opted out.
        --
        -- Consult the cache first, and only fall back to a fresh named
        -- translation on a miss.  A cache hit returns the existing wire; it
        -- loses the pretty binder name for that occurrence, which is a
        -- cosmetic price for not duplicating hardware.
        -- Canonical cache key: the value with every already-translated fvar
        -- replaced by the WIRE it denotes.
        --
        -- Keying on `value` itself is not enough.  As soon as an intermediate
        -- binding sits between the module inputs and the engine —
        --     let num := y            -- ANY intermediate `let`, even an alias
        --     let e   := dividerQ … num …
        -- — the engine's `value` embeds `num`'s fvar, and each consumer of the
        -- `circuit do` body (every register write, plus the returned output)
        -- re-instantiates that binder with a FRESH fvar.  So the `value`s are
        -- structurally different per consumer and the cache never hits, while
        -- the hardware they denote is identical.  Measured: adding the single
        -- line `let num := y` to an otherwise-identical circuit took one
        -- `dividerQ` engine to FOUR (7 → 27 registers).
        --
        -- Wire names are stable within a module (they are what the emitted
        -- Verilog refers to), so substituting fvar → wire yields a key that is
        -- equal exactly when the denoted hardware is the same.
        let canonKey ← canonHardwareKey value
        let cachedValue? ← do
          if value.isFVar then pure none
          else CompilerM.liftMetaM do
            let m ← (sparkleLetWireCache.get : IO _)
            pure (m.get? canonKey)
        let valueWire ←
          match cachedValue? with
          | some w =>
            -- Cache hit: the hardware already exists, so do NOT translate
            -- again.  But emit an alias wire carrying this binder's name and
            -- return that.
            --
            -- Returning `w` directly (the original behaviour) silently drops
            -- the binder's name, which is only cosmetic until something reads
            -- a wire BY NAME at runtime.  The RV32 SoC does: `trap_taken` and
            -- `early_trap_taken` are the same expression, so the cache
            -- collapsed them onto the `early_` wire and `_gen_trap_taken`
            -- vanished from the emitted C — `JIT.resolveWires` then failed at
            -- run time on a name `SoCOutput.wireNames` still lists.
            --
            -- An alias costs one `assign` (which the backend's copy
            -- propagation folds away wherever the name is not needed) and
            -- keeps both names addressable.  The sharing — the whole point of
            -- the cache — is untouched: one instance, two names.
            let ty ← inferHWTypeFromSignal type
            let aliasW ← CompilerM.makeWire name.toString ty (named := true)
            CompilerM.emitAssign aliasW (.ref w)
            pure aliasW
          | none => translateExprToWire value name.toString
                      (isTopLevel := false) (isNamed := true)
        if !value.isFVar then
          CompilerM.liftMetaM
            (sparkleLetWireCache.modify (·.insert canonKey valueWire))
        CompilerM.withLocalDecl name type fun fvar => do
          let fvarId := fvar.fvarId!
          -- Also remember (fvar → defining expression) for
          -- downstream handlers that need to recover the original
          -- expression (e.g. struct-projection on a sub-module
          -- call result).  Done as a side-effect on a global map
          -- to avoid signature changes across the elaborator.
          CompilerM.liftMetaM (sparkleFvarValueMap.modify (·.insert fvarId.name value))
          CompilerM.withVarMapping fvarId valueWire do
            let bodyInst := body.instantiate1 fvar
            translateExprToWire bodyInst hint isTopLevel isNamed
      else
        -- Logic let: add to context for reduction (zeta)
        -- This allows let-bound values to be inlined when referenced
        CompilerM.withLetDecl name type value fun fvar => do
          let bodyInst := body.instantiate1 fvar
          translateExprToWire bodyInst hint isTopLevel isNamed

    | .lam binderName binderType body _ => do
      let isHWArg ← try
        let _ ← inferHWTypeFromSignal binderType
        pure true
      catch _ => pure false

      if isHWArg then
          let hwType ← inferHWTypeFromSignal binderType
          -- Reuse an existing input port if one already exists with
          -- this binder name — this matters for the multi-output
          -- record-return path where `splitReturnLeaves` emits one
          -- lambda per leaf sharing the same parameter binders.
          -- Without dedup, a 6-leaf 4-param function would emit
          -- 24 input ports instead of 4.
          let cs ← get
          let existingInput? :=
            if isTopLevel then
              cs.module.inputs.find? (fun p => p.name == "_gen_" ++ binderName.toString)
            else
              none
          let paramWire ←
            match existingInput? with
            | some p => pure p.name
            | none =>
              let w ← CompilerM.makeWire binderName.toString hwType (named := true)
              if isTopLevel then
                CompilerM.addInput w hwType
              pure w

          -- Process the lambda body within a proper local context
          CompilerM.withLocalDecl binderName binderType fun fvar => do
            let fvarId := fvar.fvarId!
            CompilerM.withVarMapping fvarId paramWire do
              let bodyInst := body.instantiate1 fvar
              -- Nested lambdas are also top-level if they're part of the function signature
              translateExprToWire bodyInst hint isTopLevel isNamed
      else
          -- Logic argument (e.g. config): add to context but no wire/input
          CompilerM.withLocalDecl binderName binderType fun fvar => do
            let bodyInst := body.instantiate1 fvar
            translateExprToWire bodyInst hint isTopLevel isNamed


    | _ =>
      -- App / Const fall-through.  Caching is handled by the
      -- `translateExprToWire` wrapper at the top of this mutual
      -- block — no need to duplicate the insert here.
      translateExprToWireApp e hint isNamed

  -- ===========================================================================
  -- Handler functions: each handles a category of expressions in translateExprToWireApp.
  -- Returns `some wireName` if handled, `none` if not applicable.
  -- ===========================================================================

  /-- Detect unsynthesizable patterns (if-then-else, Decidable) and throw errors -/
  partial def handleErrorPatterns (_e : Lean.Expr) (name : Name) (_args : Array Lean.Expr) (_hint : String) (_isNamed : Bool) : CompilerM Unit := do
    if name == ``ite || name == ``dite then
      let exprStr ← CompilerM.liftMetaM (ppExpr _e)
      CompilerM.liftMetaM $ throwError
        "if-then-else expressions cannot be synthesized to hardware.\n\n\
        Expression: {exprStr}\n\n\
        Use Signal.mux instead:\n\
        ❌ WRONG: if cond then a else b\n\
        ✓ RIGHT:  Signal.mux cond a b\n\n\
        See Tests/TestConditionals.lean for examples."
    if name == ``Decidable.rec || name == ``Decidable.casesOn then
      CompilerM.liftMetaM $ throwError
        "Decidable.rec (from if-then-else) cannot be synthesized.\n\n\
        Use Signal.mux for hardware multiplexers:\n\
        ✓ Signal.mux (cond : Signal d Bool) (ifTrue ifFalse : Signal d α) : Signal d α\n\n\
        See Tests/TestConditionals.lean for examples."

  /-- Handle Signal.fst, Signal.snd, Signal.map Prod.fst/Prod.snd -/
  partial def handleTupleProjections (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- Fast-path: most callers of handleTupleProjections hit a
    -- name that doesn't match any of the patterns below.  Bail
    -- out before calling `Lean.Meta.inferType` (which kicks off
    -- typeclass search / whnf and shows up as 75 ms / call on
    -- Ethernet's rxFramer body, dwarfing every other handler).
    -- The actual handler arms re-check the name as before.
    let isTupleName :=
      name == ``Sparkle.Core.Signal.Signal.fst ||
      name == ``Sparkle.Core.Signal.Signal.snd ||
      name == ``Sparkle.Core.Signal.bundle2 ||
      name == ``Sparkle.Core.Signal.Signal.map
    unless isTupleName do
      return none
    -- Signal.fst (new readable syntax)
    if name == ``Sparkle.Core.Signal.Signal.fst && args.size >= 1 then
      trace[sparkle.compiler] "→ tuple projection (fst)"
      let s := args[args.size-1]!
      let wireS ← translateExprToWire s "s" (isTopLevel := false)
      -- Slice index calc: prefer the WIRE'S declared width.
      -- The expression-type-derived total can drift from the
      -- realised concat width when the elaborator partially
      -- unfolds a `bundle2` chain (Issue #67 step 2), so always
      -- clamp to whichever is smaller — that's the bit-range
      -- the wire actually carries.
      let wireWidth ← CompilerM.getWireWidth wireS
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
      let sType ← cachedInferType s
      let sHWType ← inferHWTypeFromSignal sType
      let typeTotal := match sHWType with | .bitVector w => w | .bit => 1 | _ => 8
      checkProjWireWidth "Signal.fst" wireS wireWidth typeTotal
      let totalWidth := wireWidth
      let lo : Nat := if totalWidth ≥ width then totalWidth - width else 0
      let hi : Nat := if totalWidth ≥ 1 then totalWidth - 1 else 0
      CompilerM.emitAssign resWire (.slice (.ref wireS) hi lo)
      return some resWire

    -- Signal.snd (new readable syntax)
    if name == ``Sparkle.Core.Signal.Signal.snd && args.size >= 1 then
      trace[sparkle.compiler] "→ tuple projection (snd)"
      let s := args[args.size-1]!
      let wireS ← translateExprToWire s "s" (isTopLevel := false)
      let wireWidth ← CompilerM.getWireWidth wireS
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
      -- snd takes lower `width` bits, clamped to wire's declared width.
      let sTypeSnd ← cachedInferType s
      let sHWTypeSnd ← inferHWTypeFromSignal sTypeSnd
      let typeTotalSnd := match sHWTypeSnd with | .bitVector w => w | .bit => 1 | _ => 8
      checkProjWireWidth "Signal.snd" wireS wireWidth typeTotalSnd
      let actualWidth := width
      let hi : Nat := if actualWidth ≥ 1 then actualWidth - 1 else 0
      CompilerM.emitAssign resWire (.slice (.ref wireS) hi 0)
      return some resWire

    -- Signal.bundle2 — pack two Signals into a Prod Signal.
    -- (Duplicates the early-interception rule above so paths
    -- that reach here via Bind/Pure reduction also work.)
    if name == ``Sparkle.Core.Signal.bundle2 && args.size >= 2 then
      let wireA ← translateExprToWire args[args.size-2]! "a"
      let wireB ← translateExprToWire args[args.size-1]! "b"
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire (.concat [.ref wireA, .ref wireB])
      return some resWire

    -- Signal.map Prod.fst/snd (legacy syntax).
    -- Accept both bare `Prod.fst` and the partially-applied form
    -- `@Prod.fst α β` that Lean produces when the universe / type
    -- arguments are explicit.  We look at the head of `f`.
    if name == ``Sparkle.Core.Signal.Signal.map && args.size >= 2 then
      let f := args[args.size-2]!
      let s := args[args.size-1]!
      let fHead := f.getAppFn
      if fHead.isConstOf ``Prod.fst then
        trace[sparkle.compiler] "→ tuple projection (map fst)"
        let wireS ← translateExprToWire s "s" (isTopLevel := false)
        let wireWidth ← CompilerM.getWireWidth wireS
        let exprType ← cachedInferType e
        let hwType ← inferHWTypeFromSignal exprType
        let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
        let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
        let sType ← cachedInferType s
        let sHWType ← inferHWTypeFromSignal sType
        let typeTotal := match sHWType with | .bitVector w => w | .bit => 1 | _ => 8
        -- Issue #67 step 2: clamp slice to the wire's
        -- declared width.  When the elaborator partially
        -- unfolds a `bundle2` chain, `wireWidth` shrinks
        -- below the Prod-type-implied total — slicing
        -- `[typeTotal-1:typeTotal-width]` then points past
        -- the wire's last bit.
        checkProjWireWidth "Signal.map Prod.fst" wireS wireWidth typeTotal
        let totalWidth := wireWidth
        let lo : Nat := if totalWidth ≥ width then totalWidth - width else 0
        let hi : Nat := if totalWidth ≥ 1 then totalWidth - 1 else 0
        CompilerM.emitAssign resWire (.slice (.ref wireS) hi lo)
        return some resWire
      if fHead.isConstOf ``Prod.snd then
        trace[sparkle.compiler] "→ tuple projection (map snd)"
        let wireS ← translateExprToWire s "s" (isTopLevel := false)
        let wireWidth ← CompilerM.getWireWidth wireS
        let exprType ← cachedInferType e
        let hwType ← inferHWTypeFromSignal exprType
        let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
        let width := match hwType with | .bitVector w => w | .bit => 1 | _ => 8
        let sTypeSnd ← cachedInferType s
        let sHWTypeSnd ← inferHWTypeFromSignal sTypeSnd
        let typeTotalSnd := match sHWTypeSnd with | .bitVector w => w | .bit => 1 | _ => 8
        checkProjWireWidth "Signal.map Prod.snd" wireS wireWidth typeTotalSnd
        let actualWidth := width
        let hi : Nat := if actualWidth ≥ 1 then actualWidth - 1 else 0
        CompilerM.emitAssign resWire (.slice (.ref wireS) hi 0)
        return some resWire

    return none

  /-- Handle Signal.ap — binary op lifting, concat/sshiftRight special cases.

      Also handles N-ary applicative chains
      `f <$> a₁ <*> a₂ <*> ... <*> aₙ`  (n ≥ 2).
      These desugar to nested `Signal.ap` calls — the
      outermost is `Signal.ap (Signal.ap (... (Signal.map f a₁) ...) aₙ₋₁) aₙ`.
      We strip the chain into the inner `Signal.map f a₁` plus
      the trailing argument signals `[a₂, ..., aₙ]`, then apply
      `f` to the wires sequentially.  For chains whose `f` is
      a pure op (or / and / xor / add / etc.) operating
      pairwise on a left-fold, this resolves into a chain of
      binary IR ops. -/
  partial def handleApplicative (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    if name == ``Sparkle.Core.Signal.Signal.ap && args.size >= 2 then
      -- Walk the nested ap-chain to its innermost Signal.map.
      -- Collect the trailing arguments in order.
      let rec collectAp (acc : Array Lean.Expr) (cur : Lean.Expr) :
          Option (Lean.Expr × Array Lean.Expr) :=
        let fn := cur.getAppFn
        let cArgs := cur.getAppArgs
        if fn.isConstOf ``Sparkle.Core.Signal.Signal.ap ∧ cArgs.size ≥ 2 then
          collectAp (acc.push cArgs[cArgs.size-1]!) cArgs[cArgs.size-2]!
        else if fn.isConstOf ``Sparkle.Core.Signal.Signal.map ∧ cArgs.size ≥ 2 then
          some (cur, acc.reverse)
        else
          none
      let chainStart : Lean.Expr :=
        Lean.mkAppN (Lean.mkConst ``Sparkle.Core.Signal.Signal.ap)
                    args[:args.size]
      let chainStart := if args.size > 2 then e else chainStart
      let _ := chainStart
      let topAcc : Array Lean.Expr := #[args[args.size-1]!]
      match collectAp topAcc args[args.size-2]! with
      | some (mapExpr, trailingArgs) =>
        -- `mapExpr` is `Signal.map f a₁`.  `trailingArgs` is
        -- `[a₂, a₃, ..., aₙ]` in left-to-right order.
        if trailingArgs.size ≥ 2 then
          trace[sparkle.compiler] s!"→ applicative (N-ary, n = {trailingArgs.size + 1})"
          let mapArgs := mapExpr.getAppArgs
          let f := mapArgs[mapArgs.size-2]!
          let a₁ := mapArgs[mapArgs.size-1]!
          -- only a body that IS the left fold of the parameters by one operator (standard
          -- instance at every level); any other body is not this shortcut
          let fold? ← match leftFoldLevels? f (trailingArgs.size + 1) with
            | some (opName, levels) => do
              for lv in levels do
                if let some m ← CompilerM.liftMetaM (nonStandardOpMsg? lv.getAppFn lv.getAppArgs) then
                  CompilerM.liftMetaM <| throwError
                    "Unsupported lambda in an n-ary `Signal.ap`: {m} (lambda: {f})"
              pure (getOperator opName)
            | none => pure none
          -- the body is headed by an operator (the shape the shortcut used to fold whatever the
          -- tree was) but is not the left fold: refused here with the reason, not lowered
          if fold?.isNone then
            let head? ← try pure (getOperator (← getPrimitiveNameFromLambda f)) catch _ => pure none
            if head?.isSome then
              CompilerM.liftMetaM <| throwError
                "n-ary `Signal.ap` ({trailingArgs.size + 1} signals): only a body \
                 `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, each parameter once, in \
                 order) is lowered; this body is not (lambda: {f}).  Compute the inner terms as \
                 their own `Signal` steps, or combine two signals at a time"
          match fold? with
          | some op =>
            -- f is binop-shaped: apply pairwise left-fold.
            -- This handles `(fun x y => x | y) <$> a <*> b <*> c <*> d`
            -- as `((a | b) | c) | d` — matches Lean's
            -- left-associative `<*>` parse.
            let wireA1 ← translateExprToWire a₁ "a"
            let mut accWire := wireA1
            let mut idx := 0
            let exprType ← cachedInferType e
            let hwType ← inferHWTypeFromSignal exprType
            for nextArg in trailingArgs do
              let isLast := idx + 1 == trailingArgs.size
              let nextWire ← translateExprToWire nextArg s!"a{idx + 2}"
              let resWire ←
                if isLast then
                  CompilerM.makeWire hint hwType (named := isNamed)
                else
                  CompilerM.makeWire s!"{hint}_acc" hwType (named := false)
              CompilerM.emitAssign resWire (.op op [.ref accWire, .ref nextWire])
              accWire := resWire
              idx := idx + 1
            return some accWire
          | none => pure ()
        -- Fall through to the 2-ary path when chain isn't a
        -- single-op left-fold.
      | none => pure ()
      let sf := args[args.size-2]!
      let b := args[args.size-1]!
      let sfFn := sf.getAppFn
      let sfArgs := sf.getAppArgs
      if sfFn.isConstOf ``Sparkle.Core.Signal.Signal.map && sfArgs.size >= 2 then
        trace[sparkle.compiler] "→ applicative (Signal.ap)"
        let f := sfArgs[sfArgs.size-2]!
        let a := sfArgs[sfArgs.size-1]!
        let wireA ← translateExprToWire a "a"
        let wireB ← translateExprToWire b "b"
        -- COMPOUND-body special case: `fun x y => !(x OP y)`.
        -- `getPrimitiveNameFromLambda` returns just the outermost
        -- `not`, losing the inner `OP`, so the fast path below would
        -- emit `.op .not [a, b]` — a unary op with two args, which the
        -- Verilog/CSim backends render as
        -- `/* ERROR: not requires 1 argument */`.  Recognise this exact
        -- shape (the bit-serial engines' `busy = !(isIdle || isFinish)`)
        -- and emit the correct nested `not (a OP b)`.
        let compoundNot? : Option (Operator × Bool) :=
          match f with
          | .lam _ _ (.lam _ _ notBody _) _ =>
            let nfn := notBody.getAppFn
            let nargs := notBody.getAppArgs
            -- outer must be a unary complement/not with one arg…
            if (nfn.isConstOf ``not || nfn.isConstOf ``Bool.not
                || nfn.isConstOf ``Complement.complement || nfn.isConstOf ``BitVec.not)
               && nargs.size >= 1 then
              let inner := nargs[nargs.size-1]!
              let ifn := inner.getAppFn
              let iargs := inner.getAppArgs
              -- …applied to a single binary op on the two bound vars.
              match ifn with
              | .const iname _ =>
                match bvarPair? iargs with
                | some sw => (getOperator iname).map (·, sw)
                | none => none
              | _ => none
            else none
          | _ => none
        match compoundNot? with
        | some (innerOp, innerSw) =>
          CompilerM.liftMetaM (checkLamBodyStd f (inner := true))
          let exprType ← cachedInferType e
          let hwType ← inferHWTypeFromSignal exprType
          let innerWire ← CompilerM.makeWire s!"{hint}_inner" hwType (named := false)
          let (il, ir) := if innerSw && !isCommutativeOp innerOp then (wireB, wireA) else (wireA, wireB)
          CompilerM.emitAssign innerWire (.op innerOp [.ref il, .ref ir])
          let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
          CompilerM.emitAssign resWire (.op .not [.ref innerWire])
          return some resWire
        | none => pure ()
        if let some w ← lowerNonExactLam2 e f wireA wireB hint isNamed then
          return some w
        let opName ← getPrimitiveNameFromLambda f
        let swapped := match lam2Shape f with | .exact s => s | _ => lamSwapsArgs f
        match getOperator opName with
        | some op =>
          let exprType ← cachedInferType e
          let hwType ← inferHWTypeFromSignal exprType
          let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
          let (wl, wr) := if swapped && !isCommutativeOp op then (wireB, wireA) else (wireA, wireB)
          CompilerM.emitAssign resWire (.op op [.ref wl, .ref wr])
          return some resWire
        | none =>
          let (wireA, wireB) := if swapped then (wireB, wireA) else (wireA, wireB)
          -- Special: BitVec.append / HAppend → concat
          if opName == ``HAppend.hAppend || opName == ``BitVec.append then
            let exprType ← cachedInferType e
            let hwType ← inferHWTypeFromSignal exprType
            let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
            CompilerM.emitAssign resWire (.concat [.ref wireA, .ref wireB])
            return some resWire
          -- Special: BitVec.sshiftRight → asr (Nat arg handled via signal wire)
          if opName == ``BitVec.sshiftRight then
            let exprType ← cachedInferType e
            let hwType ← inferHWTypeFromSignal exprType
            let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
            CompilerM.emitAssign resWire (.op .asr [.ref wireA, .ref wireB])
            return some resWire
          -- unsigned division / remainder on `BitVec` (the standard instance, checked by
          -- `checkLamBodyStd`): a combinational restoring divider (`lowerUDivRem`)
          if opName == ``HDiv.hDiv || opName == ``HMod.hMod || opName == ``BitVec.udiv
              || opName == ``BitVec.umod then
            let wa ← CompilerM.getWireWidth wireA
            let wbW ← CompilerM.getWireWidth wireB
            if wa == wbW && 0 < wa then
              let isRem := opName == ``HMod.hMod || opName == ``BitVec.umod
              return some (← lowerUDivRem wireA wireB hint wa isRem isNamed)
          -- signed division / remainder: no lowering (the IR has no divider operator)
          if opName == ``HDiv.hDiv || opName == ``HMod.hMod || opName == ``BitVec.udiv
              || opName == ``BitVec.umod || opName == ``BitVec.sdiv || opName == ``BitVec.smod
              || opName == ``BitVec.srem then
            CompilerM.liftMetaM $ throwError
              s!"Division / modulo ({opName}) is not supported here: unsigned `/` and `%` of two `BitVec`s of \
                one width are lowered to a restoring divider; signed division / remainder and other shapes \
                are not (the IR has no divider operator)"
          CompilerM.liftMetaM $ throwError s!"Complex lift of {opName} not yet supported: operator not found"
    return none

  /-- Handle BitVec.extractLsb', shifts, concat, isPrimitive dispatch -/
  partial def handleBitVecOps (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- BitVec.extractLsb': bit slice extraction
    if name == ``BitVec.extractLsb' && args.size >= 4 then
      trace[sparkle.compiler] "→ extractLsb'"
      let start ← extractDimExpr args[args.size - 3]!
      let len ← extractDimExpr args[args.size - 2]!
      let bvWire ← translateExprToWire args[args.size - 1]! "slice_src"
      let resWire ← CompilerM.makeWire hint (hwTypeFromDim len) (named := isNamed)
      CompilerM.emitAssign resWire
        (makeSliceFromStartLength (.ref bvWire) start len)
      return some resWire

    -- BitVec.shiftLeft / BitVec.ushiftRight / BitVec.sshiftRight
    -- BitVec.zeroExtend / BitVec.setWidth: unsigned extension or truncation.
    if (name == ``BitVec.zeroExtend || name == ``BitVec.setWidth) && args.size >= 2 then
      trace[sparkle.compiler] "→ zeroExtend"
      let targetWidth ← extractDimExpr args[args.size - 2]!
      let sourceWire ← translateExprToWire args[args.size - 1]! "zext_src"
      return some (← lowerZeroExtendWire hint sourceWire targetWidth (isNamed := isNamed))

    if (name == ``BitVec.shiftLeft || name == ``BitVec.ushiftRight || name == ``BitVec.sshiftRight)
        && args.size >= 3 then
      trace[sparkle.compiler] "→ shift op {name}"
      let bvExpr := args[args.size - 2]!
      let natExpr := args[args.size - 1]!
      let wire1 ← translateExprToWire bvExpr "shift_a"
      let wire2 ← translateShiftAmount bvExpr natExpr "shift_b"
      let op := if name == ``BitVec.shiftLeft then Operator.shl
                else if name == ``BitVec.ushiftRight then Operator.shr
                else Operator.asr
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire (.op op [.ref wire1, .ref wire2])
      return some resWire

    -- BitVec.append / HAppend.hAppend: concatenation
    if (name == ``HAppend.hAppend || name == ``BitVec.append) && args.size >= 2 then
      trace[sparkle.compiler] "→ concat"
      let hiWire ← translateExprToWire args[args.size - 2]! "concat_hi"
      let loWire ← translateExprToWire args[args.size - 1]! "concat_lo"
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire (.concat [.ref hiWire, .ref loWire])
      return some resWire

    -- isPrimitive dispatch
    if isPrimitive name then
      trace[sparkle.compiler] "→ primitive {name}"
      match getOperator name with
      | some op =>
        -- Unary operators: NOT, NEG, Complement.complement
        -- These may have extra typeclass/type args before the actual signal arg
        let isUnary := op == .not || op == .neg
        if isUnary && args.size >= 1 then
           let wire1 ← translateExprToWire args[args.size-1]! "arg1"
           let exprType ← cachedInferType e
           let hwType ← inferHWTypeFromSignal exprType
           let resultWire ← CompilerM.makeWire hint hwType (named := isNamed)
           CompilerM.emitAssign resultWire (.op op [.ref wire1])
           return some resultWire
        else if args.size >= 2 then
          let wire1 ← translateExprToWire args[args.size-2]! "arg1"
          let wire2 ← translateExprToWire args[args.size-1]! "arg2"
          let exprType ← cachedInferType e
          let hwType ← inferHWTypeFromSignal exprType
          let resultWire ← CompilerM.makeWire hint hwType (named := isNamed)
          CompilerM.emitAssign resultWire (.op op [.ref wire1, .ref wire2])
          return some resultWire
      | none =>
        CompilerM.liftMetaM $ throwError s!"Internal error: {name} is marked as primitive but has no operator"

    return none

  /-- Handle Signal.register, Signal.registerWithEnable -/
  partial def handleRegister (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    if isSignalPrim name "register" && args.size >= 2 then
      trace[sparkle.compiler] "→ register"
      let init := args[args.size-2]!
      let input := args[args.size-1]!
      let (initVal, _) ← extractBitVecLiteral init
      let inputWire ← translateExprToWire input "reg_input"
      let exprType ← CompilerM.liftMetaM (inferType e)
      let hwType ← inferHWTypeFromSignal exprType
      let resetKind ← inferResetKindFromSignal exprType
      let w ← CompilerM.emitRegister hint "clk" "rst" (.ref inputWire) initVal hwType
                (named := isNamed) (resetKind := resetKind)
      return some w

    -- Signal.registerWithEnable: register with conditional update
    if isSignalPrim name "registerWithEnable" && args.size >= 3 then
      trace[sparkle.compiler] "→ registerWithEnable"
      let init := args[args.size-3]!
      let en := args[args.size-2]!
      let input := args[args.size-1]!
      let (initVal, _) ← extractBitVecLiteral init
      let enWire ← translateExprToWire en "reg_en"
      let inputWire ← translateExprToWire input "reg_input"
      let exprType ← CompilerM.liftMetaM (inferType e)
      let hwType ← inferHWTypeFromSignal exprType
      let resetKind ← inferResetKindFromSignal exprType
      let muxWire ← CompilerM.makeWire (hint ++ "_mux") hwType
      let regWire ← CompilerM.emitRegister hint "clk" "rst" (.ref muxWire) initVal hwType
                     (named := isNamed) (resetKind := resetKind)
      CompilerM.emitAssign muxWire (.op .mux [.ref enWire, .ref inputWire, .ref regWire])
      return some regWire

    return none

  /-- Handle Signal.mux, lutMuxTree -/
  partial def handleMux (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- lutMuxTree: generate mux chain from concrete lookup table
    if name == lutMuxTreeName && args.size >= 5 then
      trace[sparkle.compiler] "→ lutMuxTree"
      let tableArg := args[args.size-2]!
      let indexArg := args[args.size-1]!
      let tableValues ← extractBitVecArray tableArg
      if tableValues.size > 0 then
        let exprType ← cachedInferType e
        let hwType ← inferHWTypeFromSignal exprType
        let (_, dataWidth) := tableValues[0]!
        let indexType ← CompilerM.liftMetaM (Lean.Meta.inferType indexArg)
        let indexHwType ← inferHWTypeFromSignal indexType
        let indexWidth := indexHwType.bitWidth
        let indexWire ← translateExprToWire indexArg "lut_idx"
        let mut resultWire ← CompilerM.makeWire (hint ++ "_d") hwType
        CompilerM.emitAssign resultWire (.const tableValues[0]!.1 dataWidth)
        for i in [:tableValues.size] do
          let (val, _) := tableValues[i]!
          let eqWire ← CompilerM.makeWire s!"{hint}_eq{i}" (.bitVector 1)
          CompilerM.emitAssign eqWire (.op .eq [.ref indexWire, .const i indexWidth])
          let muxWire ← CompilerM.makeWire s!"{hint}_m{i}" hwType
          CompilerM.emitAssign muxWire (.op .mux [.ref eqWire, .const val dataWidth, .ref resultWire])
          resultWire := muxWire
        return some resultWire

    -- Signal.mux
    if isSignalPrim name "mux" && args.size >= 3 then
      trace[sparkle.compiler] "→ mux"
      let cond := args[args.size-3]!
      let thenSig := args[args.size-2]!
      let elseSig := args[args.size-1]!
      let cW ← translateExprToWire cond "mux_cond"
      let tW ← translateExprToWire thenSig "mux_then"
      let eW ← translateExprToWire elseSig "mux_else"
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let rW ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign rW (.op .mux [.ref cW, .ref tW, .ref eW])
      return some rW

    return none

  /-- Handle Signal.memory, Signal.memoryComboRead -/
  partial def handleMemory (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- Signal.memory: synchronous RAM/BRAM
    if isSignalPrim name "memory" && args.size >= 4 then
      trace[sparkle.compiler] "→ memory (sync)"
      -- Memory dedupe: a `Signal.memory ...` expression should
      -- emit ONE BRAM per synth pass, not one per
      -- splitReturnLeaves leaf.  The per-synth `exprCache`
      -- would handle this automatically — except `isNamed`
      -- bypasses the cache.  Maintain a separate
      -- memory-specific cache keyed on the Lean.Expr so
      -- repeat translations return the same readData wire
      -- and avoid re-emitting the memory statement.
      let addrWidthArg := args[args.size-6]!
      let dataWidthArg := args[args.size-5]!
      let (addrWidth, _) ← extractNatLiteral addrWidthArg
      let (dataWidth, _) ← extractNatLiteral dataWidthArg
      let writeAddr := args[args.size-4]!
      let writeData := args[args.size-3]!
      let writeEnable := args[args.size-2]!
      let readAddr := args[args.size-1]!
      let waW ← translateExprToWire writeAddr "mem_waddr"
      let wdW ← translateExprToWire writeData "mem_wdata"
      let weW ← translateExprToWire writeEnable "mem_we"
      let raW ← translateExprToWire readAddr "mem_raddr"
      -- Dedupe memory statements within a single module:
      -- if an existing `.memory` statement has identical
      -- (writeAddr, writeData, writeEnable, readAddr) wire
      -- refs, return its readData wire instead of emitting
      -- a new BRAM.  Required because per-leaf
      -- translations re-elaborate the same `Signal.memory
      -- writeSlot data we raddr` expression with fresh
      -- Lean.Expr identities — the structural exprCache
      -- misses, but the IR statement shape is identical.
      let parent := (← get).module
      let cachedRD : Option String := parent.body.findSome? fun stmt =>
        match stmt with
        | .memory _ aw dw _clk wa wd we ra rd _cr .. =>
          if aw == addrWidth ∧ dw == dataWidth then
            match wa, wd, we, ra with
            | .ref a, .ref d, .ref e, .ref r =>
              if a == waW ∧ d == wdW ∧ e == weW ∧ r == raW then
                some rd
              else none
            | _, _, _, _ => none
          else none
        | _ => none
      match cachedRD with
      | some rd => return some rd
      | none =>
        let w ← CompilerM.emitMemory hint addrWidth dataWidth "clk"
          (.ref waW) (.ref wdW) (.ref weW) (.ref raW) (named := isNamed)
        return some w

    -- Signal.memoryComboRead: memory with combinational (same-cycle) read
    if isSignalPrim name "memoryComboRead" && args.size >= 4 then
      trace[sparkle.compiler] "→ memory (combo read)"
      let addrWidthArg := args[args.size-6]!
      let dataWidthArg := args[args.size-5]!
      let (addrWidth, _) ← extractNatLiteral addrWidthArg
      let (dataWidth, _) ← extractNatLiteral dataWidthArg
      let writeAddr := args[args.size-4]!
      let writeData := args[args.size-3]!
      let writeEnable := args[args.size-2]!
      let readAddr := args[args.size-1]!
      let waW ← translateExprToWire writeAddr "mem_waddr"
      let wdW ← translateExprToWire writeData "mem_wdata"
      let weW ← translateExprToWire writeEnable "mem_we"
      let raW ← translateExprToWire readAddr "mem_raddr"
      let w ← CompilerM.emitMemoryComboRead hint addrWidth dataWidth "clk"
        (.ref waW) (.ref wdW) (.ref weW) (.ref raW) (named := isNamed)
      return some w

    return none

  /-- Handle Signal.loop, HWVector.get -/
  partial def handleLoop (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- HWVector.get: array indexing
    if name == ``Sparkle.Core.Vector.HWVector.get && args.size >= 2 then
      trace[sparkle.compiler] "→ HWVector.get"
      let vec := args[args.size-2]!
      let idx := args[args.size-1]!
      let vecWire ← translateExprToWire vec "vec"
      let idxWire ← translateExprToWire idx "idx"
      let exprType ← cachedInferType e
      let hwType ← inferHWTypeFromSignal exprType
      let resWire ← CompilerM.makeWire hint hwType (named := isNamed)
      CompilerM.emitAssign resWire (.index (.ref vecWire) (.ref idxWire))
      return some resWire

    -- Signal.memoize: simulation-only cache wrapper.  It's
    -- functionally identity (returns its argument Signal
    -- unchanged) — `runCircuitH` adds it to break the
    -- Compiler C2 exponential evaluation cost.  Synthesis
    -- treats it as a pass-through so it never reaches Verilog.
    --
    -- IMPORTANT: when `inner` is a bound variable (BVar) — most
    -- commonly the `live` lambda binder of an enclosing
    -- `Signal.loop` — we must NOT recursively translate.  The
    -- BVar isn't bound in any local context yet (Signal.loop's
    -- handler binds it later), so naively translating it
    -- triggers an unfolder fallback that re-walks the *whole
    -- outer expression* — an infinite loop characteristic for
    -- FSM-shaped circuits where register reads feed register
    -- writes via memoize.  In this case we fall back to letting
    -- the caller's translation context handle the wrapper later
    -- (the Signal.loop handler that introduced the BVar will
    -- see the memoize chain after its own bind, where the BVar
    -- is replaced with a real wire).
    if isSignalPrim name "memoize" && args.size >= 1 then
      -- Peel ALL nested Signal.memoize wrappers iteratively.
      -- Each peel checks the head: if the application's head is
      -- ".memoize", pull the last arg as new "inner" and repeat.
      -- This is the same as stripMemoizeWrappers but at handler
      -- level, where we can run after Lean has resolved any
      -- aliases — the preprocessor at synth entry can't see
      -- memoize wrappers introduced by reducible/inline defs.
      let rec peelMemoize : Lean.Expr → Lean.Expr := fun ex =>
        let exFn := ex.getAppFn
        match exFn with
        | .const constName _ =>
          if isSignalPrim constName "memoize" then
            let exArgs := ex.getAppArgs
            if exArgs.size >= 1 then
              peelMemoize exArgs[exArgs.size - 1]!
            else ex
          else ex
        | _ => ex
      let inner := peelMemoize args.back!
      -- Special case: `Signal.memoize <fvar>` where the fvar is
      -- a known loop-state wire (registered in varMap by an
      -- enclosing Signal.loop).  Short-circuit directly without
      -- triggering the unfold path that loops back through the
      -- loop body.
      if let .fvar fvarId := inner then
        match ← CompilerM.lookupVar fvarId with
        | some wireName =>
          trace[sparkle.compiler] "→ memoize (resolved to loop-state wire {wireName})"
          return some wireName
        | none => pure ()
      trace[sparkle.compiler] "→ memoize (transparent for synth, peeled)"
      return some (← translateExprToWire inner "memoize_passthrough")

    -- Signal.loop
    if isSignalPrim name "loop" && args.size >= 1 then
      trace[sparkle.compiler] "→ loop"
      let f := args.back!
      let fReduced ← match f with
        | .lam .. => pure f
        | _ => CompilerM.liftMetaM (Lean.Meta.whnf f)
      match fReduced with
      | .lam binderName binderType body _ =>
        -- one `Signal.loop` per distinct hardware: the second evaluation
        -- of a `runCircuitH` body (see `sparkleLoopWireCache`) reaches
        -- the same loop expression modulo the enclosing live signal's
        -- name; canonicalised, it is a cache hit and NOT a second copy
        -- of the nested circuit's registers
        let loopKey ← canonHardwareKey e
        if (← IO.getEnv "SPARKLE_NO_LOOPCACHE").isNone then
         if let some w := (← CompilerM.liftMetaM (sparkleLoopWireCache.get : IO _)).get? loopKey then
          trace[sparkle.compiler] "→ loop (cache hit: {w})"
          return some w
        let exprType ← cachedInferType e
        let hwType ← inferHWTypeFromSignal exprType
        let loopWire ← CompilerM.makeWire "loop" hwType
        -- Use CompilerM.withLocalDecl to keep the fvar in scope for both
        -- MetaM (type checking) and CompilerM (wire mapping).
        let resultWire ← CompilerM.withLocalDecl binderName binderType fun fvar => do
          let bodyInst := body.instantiate1 fvar
          -- Register the loop fvar → loopWire mapping in BOTH
          -- the reader-scoped varMap (for the body's
          -- translation) and the persistent
          -- `sparkleFvarWireMap` (so later leaves that
          -- revisit body sub-expressions via the expression
          -- cache can still resolve the loop binder after
          -- `withVarMapping` scope has exited).
          CompilerM.liftMetaM
            (sparkleFvarWireMap.modify (·.insert fvar.fvarId!.name loopWire))
          CompilerM.withVarMapping fvar.fvarId! loopWire do
            translateExprToWire bodyInst "loop_body"
        CompilerM.emitAssign loopWire (.ref resultWire)
        CompilerM.liftMetaM do
          sparkleWireCanon.modify (·.insert resultWire loopWire)
          sparkleLoopWireCache.modify (·.insert loopKey resultWire)
        return some resultWire
      | _ => CompilerM.liftMetaM $ throwError "Signal.loop argument must be a lambda"

    return none

  /-- Handle `Bind.bind` / `Pure.pure` specialised to the
      Sparkle Circuit monad.

      Lean's `do`-notation desugars to `Bind.bind m k` /
      `Pure.pure v` where Bind/Pure are typeclass projections.
      `unfoldDefinition?` (the default tryInline path) cannot
      reduce typeclass projections — it stops at the symbol with
      the instance still opaque, and the elaborator gives up.

      For Sparkle's Circuit monad the bind/pure unfold to pure
      value-level Prod manipulation that the existing Prod /
      Signal-map rules already lower.  We force a `.all`
      transparency `reduce` on the whole expression and recurse,
      mirroring how `Prod.rec` / `Prod.casesOn` are handled. -/
  partial def handleCircuitMonad (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    -- Recognize Bind.bind / Pure.pure when specialised to the
    -- Sparkle Circuit monad — typeclass projection that the
    -- default unfoldDefinition? path can't reduce.  We force a
    -- `.all`-transparency `whnf` to peel the typeclass projection,
    -- then recurse on the reduced expression.
    if name == ``Bind.bind || name == ``Pure.pure then
      if args.size >= 1 then
        let rec peelLambdas : Lean.Expr → Lean.Expr
          | .lam _ _ body _ => peelLambdas body
          | e => e
        let mHead := peelLambdas args[0]!
        if mHead.isAppOf ``Sparkle.Core.Circuit then
          let e' ← CompilerM.liftMetaM
            (withTransparency TransparencyMode.all $ whnf e)
          if e' != e then
            return some (← translateExprToWire e' hint (isNamed := isNamed))
    -- Value-level Prod.mk hit directly as the expression head.
    -- This shows up after `Bind.bind` peels and the user's `do`
    -- block reduces to `Prod.mk out_payload builder` (where
    -- `builder : Circuit.NextBuilder dom S`).  We're being asked
    -- for the wire of the whole Prod, but the only meaningful
    -- payload is the first component (the output: a Signal, a
    -- tuple of Signals, or a user-defined record packing
    -- Signals); the builder is a closure with no wire
    -- representation.
    --
    -- Detection: the second component's type is
    -- `Circuit.NextBuilder dom S` (= `Signal dom S → Signal
    -- dom S`).  When that pattern matches we treat the Prod as
    -- "circuit return + state-update accumulator" and only
    -- translate the first component.  This covers both the
    -- single-Signal case the original code handled and the
    -- ρ-generalised case (multi-output records / tuples).
    if name == ``Prod.mk && args.size >= 4 then
      let αType := args[0]!
      let βType := args[1]!
      -- Detection: either
      --   (a) α is a Signal (the legacy single-output case), OR
      --   (b) β is a `Circuit.NextBuilder` (or its η-expanded form
      --       `Signal _ S → Signal _ S`), meaning the Prod came
      --       from a `Circuit.pure'` and the second slot is the
      --       state-update accumulator that has no wire image.
      -- Either way, only the first component carries the wire(s);
      -- the second is discarded.
      let isNextBuilder :=
        βType.isAppOf ``Sparkle.Core.Circuit.NextBuilder ||
        βType.isAppOf ``Sparkle.Core.Circuit.SigList ||
        (match βType with
         | .forallE _ _ _ _ => true  -- η-expanded Signal _ S → Signal _ S
         | _ => false)
      if αType.isAppOf ``Sparkle.Core.Signal.Signal || isNextBuilder then
        let outExpr := args[2]!
        -- Force-reduce so any `Reg.liveRead r` (which unfolds to
        -- `r.1` = `Prod.fst (Prod.mk live slot)`) becomes `live`
        -- before we hand it off to translateExprToWire.  Without
        -- this the elaborator interprets the surviving `Prod.fst`
        -- expression as a Signal-Prod slice and emits a phantom
        -- `[totalWidth-1 : totalWidth - w]` Verilog range.
        let outReduced ← CompilerM.liftMetaM
          (withTransparency TransparencyMode.all $ whnf outExpr)
        return some (← translateExprToWire outReduced hint (isNamed := isNamed))
    -- Value-level Prod.fst / Prod.snd hitting a `Prod.mk a b`
    -- under `.all` transparency — iota-reduce to the chosen
    -- component.  Lean's default-transparency whnf doesn't
    -- always strip these (esp. when the Prod.mk has functions
    -- as components, as `runCircuit`'s `(out, builder)` does).
    if (name == ``Prod.fst || name == ``Prod.snd) && args.size >= 3 then
      -- `Prod.fst/snd` takes `[α, β, pair]` (3 explicit args).
      -- When the result is then applied further (e.g.
      -- `bResult.snd live` parses as `(Prod.snd pair) live`),
      -- `getAppArgs` still gives us `[α, β, pair, extra...]`.
      let pair := args[2]!
      let pairReduced ← CompilerM.liftMetaM
        (withTransparency TransparencyMode.all $ whnf pair)
      if pairReduced.isAppOf ``Prod.mk then
        let mkArgs := pairReduced.getAppArgs
        if mkArgs.size >= 4 then
          let chosen := if name == ``Prod.fst then mkArgs[2]! else mkArgs[3]!
          -- Re-apply any trailing args after the projection
          let trailing := args.toList.drop 3 |>.toArray
          let appliedExpr := mkAppN chosen trailing
          return some (← translateExprToWire appliedExpr hint (isNamed := isNamed))
    return none

  /-- Handle a Lean function call by either inlining the body
      (the **default**) or emitting a sub-module instance (only
      when the declaration is tagged `@[hardware_module]`).

      Default = inline keeps the generated Verilog flat, which is
      what most users want for alias-style helpers and small
      combinational functions: writing
      `def passthrough x := x` shouldn't multiply the module
      count of every caller.

      Opt INTO sub-module emission with `@[hardware_module]` for
      designs you want to see as their own Verilog `module foo`
      block — a CPU, an ALU you intend to re-use, an arbiter,
      etc.  Downstream tools (P&R, OOC synth, hierarchical
      timing) can then treat the boundary as a real compile
      unit.

      `@[inline_hardware]` is accepted as a self-documenting
      synonym for "always inline".  Today it has no effect over
      the default, but it stays binding if a future heuristic
      ever auto-promotes a definition to a module. -/
  partial def handleDefinitionUnfold (e : Lean.Expr) (name : Name) (args : Array Lean.Expr) (hint : String) (isNamed : Bool) : CompilerM (Option String) := do
    let isValidDef ← CompilerM.liftMetaM do
      try
        let constInfo ← getConstInfo name
        match constInfo with
        | .defnInfo _ => return true
        | _ => return false
      catch _ => return false

    if !isValidDef then return none

    let env ← CompilerM.liftMetaM getEnv

    -- Debugging hook: log hw-module call sites for cache-miss
    -- diagnosis.  Activated only when env var
    -- SPARKLE_DEBUG_HWCALL=1 to keep the normal trace clean.
    if Sparkle.Compiler.isHardwareModule env name then
      let dbg ← CompilerM.liftMetaM (do
        let s ← IO.getEnv "SPARKLE_DEBUG_HWCALL"
        return s.isSome)
      if dbg then
        let cache ← CompilerM.liftMetaM (sparkleSubInstanceOutputs.get : IO _)
        CompilerM.liftMetaM $ IO.eprintln
          s!"[hwcall-dbg] {name} eHash={e.hash} args.size={args.size} subInstanceMap.size={cache.size}"
        CompilerM.liftMetaM (← IO.getStderr).flush
    -- Structure field accessors (e.g. `RxOut.dmac`) are valid
    -- `defnInfo`s but they have a different calling convention
    -- than a hardware function: the value-level arg is the
    -- record itself, and `synthesizeCombinational` would try to
    -- open it into N fields (one per `Signal dom α` field).
    -- Always inline projections through `unfoldDefinition?` and
    -- never fall back to sub-module synthesis.
    if let some structName := env.getProjectionStructureName? name then
      -- Multi-output sub-module shortcut: if the projection's
      -- record argument is a direct call to an `@[hardware_module]`
      -- def whose return type is the same struct, we can avoid
      -- the whnf unfold (which is expensive and step-limited)
      -- by emitting a sub-module instance and pulling the field
      -- straight from the corresponding output port.
      -- Multi-output sub-module shortcut: if the projection's
      -- record argument is (after fvar resolution) a direct call
      -- to a `@[hardware_module]` def, translate the call first
      -- — that emits a sub-module instance and populates
      -- sparkleSubInstanceOutputs with one entry per output port.
      -- Then look up the wire for the projected field name.
      --
      -- This avoids the previous shortcut's duplicate sub-module
      -- synthesis and works whether the call site is a literal
      -- application or a `let engine := kvHw …` binding.
      if args.size >= 1 then
        let recordArgRaw := args.back!
        let mut recordArg := recordArgRaw
        if recordArg.isFVar then
          let fvarId := recordArg.fvarId!
          let fvarMap ← CompilerM.liftMetaM (sparkleFvarValueMap.get : IO _)
          match fvarMap.get? fvarId.name with
          | some val => recordArg := val
          | none =>
            let val? ← CompilerM.liftMetaM do
              let lctx ← getLCtx
              match lctx.find? fvarId with
              | some decl => return decl.value?
              | none => return none
            if let some val := val? then
              recordArg := val
        let recFn := recordArg.getAppFn
        if let .const recName _ := recFn then
          let envNow ← CompilerM.liftMetaM getEnv
          if Sparkle.Compiler.isHardwareModule envNow recName then
            -- Resolve the field name from the projection.
            let some projInfo := envNow.getProjectionFnInfo? name
              | pure ()
            let some indVal ← (try some <$> CompilerM.liftMetaM (getConstInfoInduct structName) catch _ => pure none)
              | pure ()
            let ctorName := indVal.ctors.head!
            let ctorInfo ← CompilerM.liftMetaM (getConstInfoCtor ctorName)
            let fieldName ← CompilerM.liftMetaM do
              Lean.Meta.forallTelescopeReducing ctorInfo.type fun fargs _ => do
                let allFields := fargs.toList.drop indVal.numParams
                if h : projInfo.i < allFields.length then
                  return (← allFields[projInfo.i].fvarId!.getUserName).toString
                else
                  return s!"field{projInfo.i}"
            -- Cache key.  We must agree with the sub-module
            -- instance emit handler below — both sides canonise
            -- the SAME call expression (the projection recovers
            -- the original app from `sparkleFvarValueMap`, and
            -- `translateExprToWire` hands that very object to the
            -- emit handler), so `canonHardwareKey` yields the same
            -- string at both sites.
            --
            -- Raw `arg.hash` cannot be used (fvar names regenerate
            -- per pass → per-leaf-distinct keys → one instance per
            -- projection, issue #71), and the previous
            -- `(recName, args.size)` key could not tell two calls
            -- with DIFFERENT arguments apart — a mesh of
            -- `pe a …`/`pe b …` silently collapsed onto the first
            -- instance (issue #120).  The fvar→wire abstraction
            -- distinguishes argument wires while staying stable
            -- within the pass.
            let callKey : CanonKey ← canonHardwareKey recordArg
            let portMap ← CompilerM.liftMetaM (sparkleSubInstanceOutputs.get : IO _)
            if let some w := portMap.get? (callKey, fieldName) then
              trace[sparkle.compiler] "→ projection: cached wire {w} for {fieldName}"
              return some w
            -- Not cached yet → translate the call once.  The
            -- multi-output sub-module instance path will populate
            -- sparkleSubInstanceOutputs as a side effect.
            let _ ← translateExprToWire recordArg s!"sub_call"
            let portMap' ← CompilerM.liftMetaM (sparkleSubInstanceOutputs.get : IO _)
            if let some w := portMap'.get? (callKey, fieldName) then
              trace[sparkle.compiler] "→ projection: wired sub-call, returning {w} for {fieldName}"
              return some w
            trace[sparkle.compiler] "→ projection: sub-call did not register {fieldName} (call key {callKey.expr.hash})"
      -- Standard path (no multi-output shortcut): reduce the
      -- record arg until a `.mk` constructor appears, then pull
      -- the field directly.  Same as the original implementation.
      if args.size >= 1 then
        let recordArg := args.back!
        let mkName := structName ++ `mk
        let mut cur := recordArg
        let mut steps := 0
        while steps < 32 do
          -- Reduce the head: try unfoldDefinition? first, then
          -- whnf for the harder cases (typeclass dispatch under
          -- runCircuitH).  Stop as soon as the head is the
          -- expected ctor.
          let headName? := cur.getAppFn.constName?
          if headName? == some mkName then
            break
          let stepped ← CompilerM.liftMetaM do
            match ← Lean.Meta.unfoldDefinition? cur with
            | some e' => return e'
            | none => Lean.Meta.whnf cur
          if stepped == cur then break
          cur := stepped
          steps := steps + 1
        if cur != recordArg then
          -- Got the constructor — directly grab the projected
          -- field from the ctor's args rather than re-applying
          -- the projection definition (which would route back to
          -- this same code path).  The structure projection's
          -- `structureFieldIdx` field gives the position of the
          -- field within the constructor's value args.
          let headName? := cur.getAppFn.constName?
          let mkName := structName ++ `mk
          if headName? == some mkName then
            -- Find which field this projection targets.
            let some projInfo := env.getProjectionFnInfo? name
              | return none
            -- ctor args = [implicit params...] ++ [field values]
            let ctorArgs := cur.getAppArgs
            let fieldIdx := projInfo.numParams + projInfo.i
            if fieldIdx < ctorArgs.size then
              let fieldExpr := ctorArgs[fieldIdx]!
              let w ← translateExprToWire fieldExpr hint (isNamed := isNamed)
              return some w
          -- Couldn't pull out the field directly; fall back to
          -- re-assembling and hoping a later pass picks it up.
          let projHead := e.getAppFn
          let leadingArgs := args.pop
          let eReassembled := mkAppN (mkAppN projHead leadingArgs) #[cur]
          let w ← translateExprToWire eReassembled hint (isNamed := isNamed)
          return some w
      return none

    let optedIntoModule := Sparkle.Compiler.isHardwareModule env name

    -- Helper: try the "unfold and translate inline" path — the default.
    -- Returns the wire on success, or stashes the deepest captured
    -- inline failure for the outer error message.
    -- Hold the raw exception, NOT its rendered string.  Rendering a
    -- Lean exception (`toMessageData.toString`) pretty-prints the
    -- offending Expr and is expensive; on wide FSMs the inline path
    -- fails-then-recovers thousands of times, so eagerly stringifying
    -- every recoverable failure dominated synth wall-time.  We defer
    -- the render to the single terminal error site (line ~2548),
    -- which only runs when we actually throw.
    let lastInlineFail : IO.Ref (Option Lean.Exception) ← IO.mkRef none
    let tryInline : CompilerM (Option String) := do
      -- List arguments are reduced once, call-by-value, before the
      -- body is inlined (see `ListArgEval`): recursion over a list of
      -- signals otherwise re-reduces the list term at every step.
      let e ← CompilerM.liftMetaM (Sparkle.Compiler.ListArgEval.evalListArgs e)
      let eReduced ← CompilerM.liftMetaM do
        match ← Lean.Meta.unfoldDefinition? e with
          | some e' => return e'
          | none => return e
      if eReduced != e then
        try
          let w ← translateExprToWire eReduced hint (isNamed := isNamed)
          return some w
        catch ex1 =>
          lastInlineFail.set (some ex1)
          -- Inline expansion failed (often due to mixed Signal/BitVec operators
          -- inside the expanded body). Retry with reducible transparency to
          -- prevent over-expansion of Signal.pure and OfNat instances.
          try
            let eReduced2 ← CompilerM.liftMetaM do
              Lean.Meta.withTransparency .reducible do
                match ← Lean.Meta.unfoldDefinition? e with
                | some e' => return e'
                | none => return e
            if eReduced2 != e then
              let w ← translateExprToWire eReduced2 hint (isNamed := isNamed)
              return some w
            else
              return none
          catch ex2 =>
            lastInlineFail.set (some ex2)
            return none
      else
        return none

    -- Default: inline the body into the caller.  Only opt INTO a
    -- sub-module instance when the user tagged the definition
    -- `@[hardware_module]`, OR when inlining genuinely fails
    -- (typeclass dispatch, opaque dictionaries, …) and a fresh
    -- module synthesis can rescue the call.
    let subResult? : Option (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design) ←
      if optedIntoModule then
        trace[sparkle.compiler] "→ sub-module instance {name} (hardware_module)"
        try
          some <$> CompilerM.liftMetaM (synthesizeCombinational name)
        catch _ =>
          CompilerM.liftMetaM $ throwError
            s!"Sub-module synthesis failed for {name} (tagged @[hardware_module])"
      else
        -- Try inlining first.  If it succeeds we return immediately;
        -- if not, fall through to a sub-module synthesis attempt.
        trace[sparkle.compiler] "→ definition unfold {name} (inline by default)"
        match ← tryInline with
        | some w => return some w
        | none =>
          try
            some <$> CompilerM.liftMetaM (synthesizeCombinational name)
          catch _ => pure none
    match subResult? with
    | none =>
      let lastFail ← lastInlineFail.get
      let detail ←
        match lastFail with
        | some ex => do
          let msg ← CompilerM.liftMetaM ex.toMessageData.toString
          pure s!"\n\nInline expansion failed with:\n{msg}{synthFailHint msg}"
        | none => pure ""
      CompilerM.liftMetaM $ throwError
        s!"Cannot synthesise {name}: not inlinable and not a hardware module.{detail}"
    | some (subModule, subDesign) =>

    trace[sparkle.compiler] "→ sub-module synthesis {name}"
    -- Add the child's transitive modules and the child itself to the
    -- design, but only if not already present.  Two calls to the same
    -- sub-module must produce *one* module definition + two
    -- instantiations, not two duplicate definitions.
    let existing := (← get).design.modules.map (·.name)
    for m in subDesign.modules do
      if !existing.contains m.name then
        CompilerM.addModuleToDesign m
    if !existing.contains subModule.name &&
       !((← get).design.modules.any (·.name == subModule.name)) then
      CompilerM.addModuleToDesign subModule

    let mut connections := []
    -- Wire the child's clk / rst to the parent's clk / rst port (if
    -- the child has them).  If the parent doesn't already declare
    -- the matching input port, add it: a sequential sub-module
    -- requires its parent to expose clk/rst at its own boundary.
    -- Otherwise nextpnr / Verilator will complain about an
    -- undriven clock.
    for p in subModule.inputs do
      if p.name == "clk" || p.name == "rst" then
        let parent := (← get).module
        if !parent.inputs.any (·.name == p.name) then
          CompilerM.addInput p.name p.ty
        connections := (p.name, Sparkle.IR.AST.Expr.ref p.name) :: connections

    let inputPorts := subModule.inputs.filter (fun p => p.name != "clk" && p.name != "rst")
    if args.size < inputPorts.length then
       CompilerM.liftMetaM $ throwError s!"Sub-module {name} requires {inputPorts.length} args, but got {args.size}"

    for i in [:inputPorts.length] do
       let argExpr := args[args.size - inputPorts.length + i]!
       let argWire ← translateExprToWire argExpr s!"arg{i}"
       connections := (inputPorts[i]!.name, Sparkle.IR.AST.Expr.ref argWire) :: connections

    -- Single-output sub-module: allocate one wire bound to "out".
    -- Multi-output (struct-returning) sub-module: allocate one
    -- wire per output port, remember each (call-expr-hash, field
    -- name) → wire mapping in the global sub-instance port map so
    -- subsequent projection handlers can recover them, and return
    -- the *first* wire as a placeholder (the projection handlers
    -- will normally resolve through the map and never look at it).
    let exprType ← cachedInferType e
    let resWire ← match subModule.outputs with
      | [singleOut] =>
        -- Bind to the sub-module's ACTUAL output port name
        -- rather than a hardcoded "out".  For scalar-Signal
        -- sub-modules `synthesizeCombinational` emits the
        -- port literally named "out" — those still work.  For
        -- a sub-module whose body is a single struct-field
        -- projection (e.g. `httpGotSig` wrapping
        -- `(httpRequestParser b v).gotRequest`), the realised
        -- single output keeps the field's name (`gotRequest`),
        -- and the previous hardcoded "out" produced C++ /
        -- Verilog that referenced a non-existent port.
        -- (Issue #74.)
        let hwType ← inferHWTypeFromSignal exprType
        -- Idempotency guard (Issue #107): if this exact instance
        -- (same parent module, same child module, same input
        -- connections) was already emitted during an earlier
        -- leaf pass of the current module synth, reuse its
        -- output wire instead of emitting a duplicate.  The
        -- connections list at this point holds clk/rst + all
        -- input-port wires, built in deterministic order, so it
        -- serialises into a stable key.
        let parentName := (← get).module.name
        let connKey := String.intercalate ";"
          (connections.reverse.map (fun (p, rhs) => s!"{p}={rhs}"))
        let instKey := s!"{parentName}#{subModule.name}#{connKey}"
        let instCache ← CompilerM.liftMetaM (sparkleSingleOutInstanceCache.get : IO _)
        if let some cachedW := instCache.get? instKey then
          return some cachedW
        let w ← CompilerM.makeWire hint hwType (named := isNamed)
        CompilerM.liftMetaM
          (sparkleSingleOutInstanceCache.modify (·.insert instKey w))
        connections := (singleOut.name, Sparkle.IR.AST.Expr.ref w) :: connections
        pure w
      | _multiOut =>
        -- IMPORTANT: the cache key must agree between this
        -- (sub-module instance emit) and the projection handler
        -- that later looks up `(callKey, fieldName) → wire`.
        -- The projection handler keys on `recordArg.hash` AFTER
        -- fvar resolution (`let engine := kvHw …; engine.foo`
        -- looks up `engine` in `sparkleFvarValueMap` to recover
        -- `kvHw …`).  We must mirror that here: use the call's
        -- **function-name-and-args** hash, not the raw `e.hash`
        -- — Lean re-elaborates structurally-identical apps into
        -- distinct Expr objects, so pointer-equal hashes won't
        -- match across the two handlers.
        --
        -- Match the projection handler's cache key: both sites
        -- run `canonHardwareKey` over the same call expression
        -- (see the projection arm in handleDefinitionUnfold), so
        -- every projection on a `let engine := kvHw …` resolves to
        -- the same emitted instance (issue #71) while calls with
        -- different argument wires get their own instances
        -- (issue #120).
        let keyHash : CanonKey ← canonHardwareKey e
        -- Idempotency check.  If we've already emitted this
        -- `(keyHash, _)` instance in the current synth, return
        -- the cached first-output wire and skip the emit step.
        -- Without this, every projection on the same
        -- `let engine := kvHw …` triggers a fresh emitInstance
        -- (Issue #71).
        let portMapNow ← CompilerM.liftMetaM (sparkleSubInstanceOutputs.get : IO _)
        let firstOutP? := subModule.outputs.head?
        let alreadyEmitted := match firstOutP? with
          | some firstOutP => portMapNow.contains (keyHash, firstOutP.name)
          | none => false
        if alreadyEmitted then
          -- Re-declare all the cached wires in the current
          -- module's wires list before returning the cached
          -- first-output wire.  Without this, the
          -- `sparkleSubInstanceOutputs` cache persists across
          -- nested `synthesizeCombinational` calls (e.g.
          -- `msvrByte` then `msvrValid` both inlining the same
          -- memcachedServer body) and the second module ends
          -- up referencing wire names it never declared,
          -- producing C++/Verilog where
          -- `_tmp_engine_replyValid_29` is used but never
          -- declared in the enclosing class/module.
          -- If this parent module ALREADY has the cached wires
          -- declared, the instance was emitted earlier in the
          -- same synth pass — just return the cached wire.
          -- Re-emitting the instance here would produce N copies
          -- of the sub-module in the parent (one per projection
          -- of `let engine := kvHw …; engine.foo`, which is
          -- exactly the over-instantiation Issue #71 step-2
          -- already tracks).
          let firstOutP := firstOutP?.get!
          let cachedW := portMapNow.get? (keyHash, firstOutP.name) |>.get!
          let parentNow := (← get).module
          let alreadyDeclared :=
            parentNow.wires.any (·.name == cachedW) ||
            parentNow.inputs.any (·.name == cachedW) ||
            parentNow.outputs.any (·.name == cachedW)
          if alreadyDeclared then
            return some cachedW
          -- New parent module that doesn't yet have the cached
          -- wires (cross-module reuse).  Declare them and emit
          -- the instance once.
          for outP in subModule.outputs do
            if let some cachedName := portMapNow.get? (keyHash, outP.name) then
              let parent := (← get).module
              if !parent.inputs.any (·.name == cachedName)
                 ∧ !parent.wires.any (·.name == cachedName)
                 ∧ !parent.outputs.any (·.name == cachedName) then
                let p : Port := { name := cachedName, ty := outP.ty }
                let cs ← get
                set { cs with module := cs.module.addWire p }
                CompilerM.liftMetaM
                  (sparkleWireWidthCache.modify
                    (·.insert cachedName (match outP.ty with
                      | .bitVector w => w | .bit => 1 | _ => 8)))
              connections := (outP.name, Sparkle.IR.AST.Expr.ref cachedName) :: connections
          let instName ← CompilerM.freshName s!"inst_{subModule.name}"
          CompilerM.emitInstance subModule.name instName connections.reverse
          return some cachedW
        let mut firstW : Option String := none
        for outP in subModule.outputs do
          let w ← CompilerM.makeWire s!"{hint}_{outP.name}" outP.ty (named := false)
          connections := (outP.name, Sparkle.IR.AST.Expr.ref w) :: connections
          CompilerM.liftMetaM (sparkleSubInstanceOutputs.modify (·.insert (keyHash, outP.name) w))
          if firstW.isNone then firstW := some w
        pure (firstW.getD "")

    -- Generate a fresh, unique instance name.  Two calls to the same
    -- sub-module within a single parent must produce two distinct
    -- `inst_*` names — otherwise the emitted Verilog has a duplicate
    -- identifier.
    let instName ← CompilerM.freshName s!"inst_{subModule.name}"
    CompilerM.emitInstance subModule.name instName connections.reverse
    return some resWire

  -- ===========================================================================
  -- Main dispatcher: routes expressions to the appropriate handler
  -- ===========================================================================

  partial def translateExprToWireApp (e : Lean.Expr) (hint : String) (isNamed : Bool := false) : CompilerM String := do
    let fn := e.getAppFn
    let args := e.getAppArgs

    match fn with
    | .const name _ =>
      trace[sparkle.compiler] "translateExprToWireApp name={name} args.size={args.size}"

      -- Note: We don't detect unbundle2 usage here because:
      -- 1. unbundle2 itself is fine (returns a tuple)
      -- 2. Pattern matching on unbundle2 gets compiled away before synthesis
      -- 3. We'd only catch non-problematic uses, creating false positives

      profHandler 0 (handleErrorPatterns e name args hint isNamed)  -- throws or returns ()

      -- `Signal.map f s` reaching here without the early recognition of `translateExprToWireImpl`
      -- (in a `circuit do` body the map only takes this form after a reduction step): `signExtend` /
      -- shifts by a constant get the same lowering, with the same operand and amount checks
      -- (`lowerMapUnaryOnWire`); anything else goes on as before
      if name == ``Sparkle.Core.Signal.Signal.map && args.size >= 2 then
        let f ← do
          let f := args[args.size-2]!
          if f.isLambda then pure f else
            match f.getAppFn with
            | .const n _ => if isMapUnaryOnWire n then CompilerM.liftMetaM (try Meta.etaExpand f catch _ => pure f)
                            else pure f
            | _ => pure f
        if let .lam _ _ body _ := f then
          if let .const opName _ := body.getAppFn then
            if isMapUnaryOnWire opName then
              let wireS ← translateExprToWire args[args.size-1]! "s" (isTopLevel := false)
              if let some w ← lowerMapUnaryOnWire opName body.getAppArgs wireS hint isNamed then
                return w

      -- `Signal.synthAttr a s` / `Signal.synthAttrs as s`: `s`, with the
      -- synthesis attributes recorded on the wire that carries it.
      if (name == ``Sparkle.Core.Signal.Signal.synthAttr ||
          name == ``Sparkle.Core.Signal.Signal.synthAttrs) && args.size == 4 then
        let w ← translateExprToWire args[3]! hint (isNamed := isNamed)
        let attrs ← CompilerM.liftMetaM (Sparkle.Compiler.evalSynthAttrs args[2]!)
        modify fun cs => { cs with module := { cs.module with
          signalAttributes := cs.module.signalAttributes ++ [(w, attrs)] } }
        return w

      -- `Circuit.SigList`'s chain terminator carries no data, so it lowers
      -- to a 0-width constant rather than a module instantiation.  It shows
      -- up either bare (`PUnit.unit`, which carries a universe argument and
      -- so arrives here as an application) or wrapped (`Signal.pure
      -- PUnit.unit`).
      --
      -- Both forms are gated on the argument's TYPE, never on a whnf'd
      -- payload value: `whnf` of a payload at some other type can reduce to
      -- `Unit.unit`, and collapsing on that basis silently rewrites a real
      -- output to constant zero.  That is what broke the Keccak sponge —
      -- the digest came out equal to the unpermuted padded input.
      if name == ``PUnit.unit || name == ``Unit.unit then
        let resWire ← CompilerM.makeWire hint (.bitVector 0) (named := isNamed)
        CompilerM.emitAssign resWire (.const 0 0)
        return resWire
      if (name == ``Sparkle.Core.Signal.Signal.pure ||
          name == ``Sparkle.Core.Signal.Signal.lit) && args.size >= 1 then
        -- Cheap syntactic pre-filter first: the terminator is literally
        -- `PUnit.unit` / `Unit.unit`.  Only then pay for inferType+whnf.
        -- Running those on every `Signal.pure` blew the heartbeat budget on
        -- the BLS12-381 Fp12/G2 modules.
        let a := args.back!
        let looksUnit := a.isConstOf ``PUnit.unit || a.isConstOf ``Unit.unit
        let argTy ← if !looksUnit then pure (Lean.mkConst ``Nat) else
          CompilerM.liftMetaM (whnf (← Lean.Meta.inferType a))
        if argTy.isConstOf ``Unit || argTy.isConstOf ``PUnit then
          let resWire ← CompilerM.makeWire hint (.bitVector 0) (named := isNamed)
          CompilerM.emitAssign resWire (.const 0 0)
          return resWire
      if (name == ``Seq.seq || name == ``Functor.map) && args.size >= 1 then
        if args[0]!.isAppOf ``Sparkle.Core.Signal.Signal then
          let rec normSpine (x : Lean.Expr) (fuel : Nat) : MetaM Lean.Expr := do
            match fuel with
            | 0 => return x
            | fuel + 1 =>
              let h := x.getAppFn
              if h.isConstOf ``Seq.seq then
                match ← withTransparency TransparencyMode.all
                    (Lean.Meta.whnfUntil x ``Sparkle.Core.Signal.Signal.ap) with
                | some x' => normSpine x' fuel
                | none => return x
              else if h.isConstOf ``Functor.map then
                match ← withTransparency TransparencyMode.all
                    (Lean.Meta.whnfUntil x ``Sparkle.Core.Signal.Signal.map) with
                | some x' => normSpine x' fuel
                | none => return x
              else if h.isConstOf ``Sparkle.Core.Signal.Signal.ap then
                let xargs := x.getAppArgs
                if xargs.size ≥ 2 then
                  let fpos ← normSpine xargs[xargs.size - 2]! fuel
                  return Lean.mkAppN h (xargs.set! (xargs.size - 2) fpos)
                else return x
              else return x
          let e' ← CompilerM.liftMetaM (normSpine e 32)
          if e' != e then
            return ← translateExprToWire e' hint (isNamed := isNamed)

      -- handleCircuitMonad must run before handleTupleProjections /
      -- handleDefinitionUnfold so that Bind.bind / Pure.pure get
      -- peeled, and value-level Prod.fst / Prod.snd / Prod.mk on
      -- Circuit-produced pairs reach our specialised path before
      -- the default unfold tries (and fails) to translate them.
      if let some w ← profHandler 1 (handleCircuitMonad e name args hint isNamed) then return w
      if let some w ← profHandler 2 (handleTupleProjections e name args hint isNamed) then return w
      if let some w ← profHandler 3 (handleApplicative e name args hint isNamed) then return w
      if let some w ← profHandler 4 (handleBitVecOps e name args hint isNamed) then return w
      if let some w ← profHandler 5 (handleRegister e name args hint isNamed) then return w
      if let some w ← profHandler 6 (handleMux e name args hint isNamed) then return w
      if let some w ← profHandler 7 (handleMemory name args hint isNamed) then return w
      if let some w ← profHandler 8 (handleLoop e name args hint isNamed) then return w
      if let some w ← profHandler 9 (handleDefinitionUnfold e name args hint isNamed) then return w
      -- Not a valid module - throw error with debug info
      CompilerM.liftMetaM $ do
        if name.toString.contains "ite" || name.toString.contains "Decidable" then
          throwError s!"Detected problematic pattern {name}.\n\n\
            This might be from if-then-else which cannot be synthesized.\n\
            Use Signal.mux instead:\n\
            ❌ WRONG: if cond then a else b\n\
            ✓ RIGHT:  Signal.mux cond a b"
        else
          throwError s!"Cannot instantiate {name}: not a hardware module definition"

    | _ =>
      let fn := e.getAppFn
      CompilerM.liftMetaM $ throwError s!"Unsupported application: {e}\nHead: {fn} (ctor: {fn.ctorName})"

  /-- Translate a Nat shift amount argument to a hardware wire.
      Unwraps BitVec.toNat / Fin.val if the Nat came from a BitVec signal,
      otherwise treats it as a constant shift amount. -/
  partial def translateShiftAmount (bvExpr natExpr : Lean.Expr) (hint : String) : CompilerM String := do
    let natExpr' ← CompilerM.liftMetaM (whnf natExpr)
    let natFn := natExpr'.getAppFn
    let natArgs := natExpr'.getAppArgs
    if let .const natName _ := natFn then
      if natName == ``BitVec.toNat && natArgs.size >= 2 then
        return ← translateExprToWire natArgs[natArgs.size - 1]! hint
      if natName == ``Fin.val && natArgs.size >= 2 then
        return ← translateExprToWire natArgs[natArgs.size - 1]! hint
    -- Fallback: treat as a constant shift amount
    let n ← extractNat natExpr'
    let exprType ← CompilerM.liftMetaM (Lean.Meta.inferType bvExpr)
    let bvHwType ← inferHWTypeFromSignal exprType
    let width := match bvHwType with | .bitVector w => w | .bit => 1 | _ => 32
    let constWire ← CompilerM.makeWire "shift_const" (.bitVector width)
    CompilerM.emitAssign constWire (.const (Int.ofNat n) width)
    return constWire

  partial def getPrimitiveNameFromLambda (e : Lean.Expr) : CompilerM Name := do
    match e with
    | .lam _ _ body _ => getPrimitiveNameFromLambda body
    | _ =>
      let fn := e.getAppFn
      match fn with
      | .const name _ => return name
      | _ => CompilerM.liftMetaM $ throwError s!"Could not identify primitive in lambda body: {e}"

  /-- Split a return value of type ρ into a list of
      `(suggested-port-name, leaf-Lean-expr)` pairs at the
      Lean-expression level — one entry per `Signal dom τ` leaf
      under ρ.

      Handled shapes:
        * `Signal dom τ`     → one anonymous leaf carrying the
                               original expression.
        * `Prod α β`         → recursively split `Prod.fst e` /
                               `Prod.snd e` (positional names
                               `out_0`, `out_1`, …).
        * single-constructor inductive (i.e. user record) →
                               for each field, recurse on
                               `e.field` and prefix the field
                               name so each leaf gets a
                               human-readable port (`dmac`,
                               `payloadValid`, …).

      Falls back to `[(none, e)]` if the type doesn't match any
      of the above — that keeps non-Signal payloads round-
      tripping through the legacy single-wire path. -/
  partial def splitReturnLeaves
      (e : Lean.Expr) (prefix? : Option String := none) :
      MetaM (Array (String × Lean.Expr)) := do
    -- If the body is still wrapped in lambdas (e.g. the top-
    -- level `def f (x : ...) : RxOut dom := …` whose params
    -- weren't opened by `openRecordInputs` because they were
    -- already flat Signals), peel through them so the per-leaf
    -- splitting sees the actual record value.  We re-wrap each
    -- leaf in the SAME lambda binders (one telescope, shared
    -- across leaves) so all leaves reference the same parameter
    -- fvars — otherwise downstream port-collection would see one
    -- input set per leaf (e.g. 6 leaves × 4 params = 24 ports).
    if e.isLambda then
      return ← Lean.Meta.lambdaTelescope e fun xs innerBody => do
        let innerLeaves ← splitReturnLeaves innerBody prefix?
        innerLeaves.mapM fun (n, leafE) => do
          let wrapped ← Lean.Meta.mkLambdaFVars xs leafE
          return (n, wrapped)
    let ty ← inferType e
    let tyN ← whnf ty
    -- For multi-output (Prod / record) returns, reduce `e`
    -- once at the top of the recursion so the per-field arms
    -- below see a concrete `Prod.mk` / ctor application
    -- instead of paying the body-whnf cost per leaf.  Skip
    -- the whnf for single-Signal returns to avoid peeling
    -- past `Signal.mk` and leaking its Stream binder into
    -- the wire context.
    let needsReduce :=
      (tyN.isAppOf ``Prod && tyN.getAppNumArgs == 2) ||
      (match tyN.getAppFn with
        | .const indName _ =>
          indName != ``Sparkle.Core.Signal.Signal
        | _ => false)
    let e ← if needsReduce then whnf e else pure e
    -- Signal dom τ — base case, one leaf.
    if tyN.isAppOf ``Sparkle.Core.Signal.Signal then
      let portName := prefix?.getD "out"
      return #[(portName, e)]
    -- Prod α β — recurse on .fst / .snd.
    if tyN.isAppOf ``Prod && tyN.getAppNumArgs == 2 then
      let lhsName := (prefix?.getD "out") ++ "_0"
      let rhsName := (prefix?.getD "out") ++ "_1"
      -- Cheap pre-reduce: when `e` is *literally* `Prod.mk a b
      -- c d` already (no whnf needed), hand `c` / `d` directly
      -- to the recursion.  Otherwise leave the `Prod.fst` /
      -- `Prod.snd` wrapper in place — the cost of `whnf` is
      -- O(body) at every leaf, which scales catastrophically
      -- for 6+ output records.  The Expr cache in
      -- translateExprToWire still memoises the body's wire so
      -- the wrapper case stays correct, just slower than the
      -- literal case.
      let lhsExpr ← if e.isAppOfArity ``Prod.mk 4
                    then pure (e.getArg! 2)
                    else mkAppM ``Prod.fst #[e]
      let rhsExpr ← if e.isAppOfArity ``Prod.mk 4
                    then pure (e.getArg! 3)
                    else mkAppM ``Prod.snd #[e]
      let lhsLeaves ← splitReturnLeaves lhsExpr (some lhsName)
      let rhsLeaves ← splitReturnLeaves rhsExpr (some rhsName)
      return lhsLeaves ++ rhsLeaves
    -- Single-ctor inductive (records like `RxOut dom`) —
    -- recurse on each field, prefixing the field name so the
    -- emitted Verilog ports are human-readable.
    if let .const indName _ := tyN.getAppFn then
      if let some indVal ← (try some <$> getConstInfoInduct indName catch _ => pure none) then
        if indVal.ctors.length == 1 && !indVal.isRec then
          let ctorName := indVal.ctors.head!
          let ctorInfo ← getConstInfoCtor ctorName
          let nParams := indVal.numParams
          let mut acc : Array (String × Lean.Expr) := #[]
          let fieldNames ← forallTelescopeReducing ctorInfo.type fun args _ => do
            let mut ns : Array Name := #[]
            for f in args.toList.drop nParams do
              ns := ns.push (← f.fvarId!.getUserName)
            return ns
          -- `e` is already whnf'd at the top of splitReturnLeaves
          -- (above), so check the ctor head directly.
          let ctorArgs? :=
            if e.isAppOf ctorName then
              some (e.getAppArgs.toList.drop nParams |>.toArray)
            else
              none
          for (fName, idx) in fieldNames.zipIdx do
            let fieldExpr ← match ctorArgs? with
              | some args =>
                if h : idx < args.size then
                  pure args[idx]
                else
                  pure e   -- shouldn't happen; defensive
              | none =>
                let projName := indName ++ fName
                try
                  mkAppM projName #[e]
                catch _ =>
                  pure e
            let combinedPrefix :=
              match prefix? with
              | none => fName.toString
              | some p => p ++ "_" ++ fName.toString
            let sub ← splitReturnLeaves fieldExpr (some combinedPrefix)
            acc := acc ++ sub
          return acc
    -- Anything else: treat as a single leaf with whatever name.
    return #[(prefix?.getD "out", e)]

  /-- "Open" record-typed parameters at the synth boundary.

      For a function `body = fun (p₁ : T₁) (rec : MyRec) (p₂) => …`
      where `MyRec` is a single-constructor inductive whose
      fields are all `Signal …`, rewrite to
        `fun (p₁) (f₁ : F₁) (f₂ : F₂) … (p₂) =>
              body p₁ { f₁, f₂, … } p₂`
      so the IR elaborator sees per-field Signal inputs instead
      of an unsplittable record argument.

      Records with no Signal fields (or with non-Signal mixed
      in) are left untouched.  Recursion is one-level — a record
      whose fields are themselves records is partially opened
      (the outer record is unwrapped; inner records pass
      through).  Good enough for the common HFT-NIC case where
      each layer's `RxIn` is a flat record of Signals.

      Implementation: walk params with a worker that recurses
      *inside* successive `forallTelescopeReducing` callbacks so
      every fvar stays in scope when `mkLambdaFVars` runs at
      the deepest layer.  No IO.Ref shenanigans — the worker
      threads state purely. -/
  partial def openRecordInputs (body : Lean.Expr) : MetaM Lean.Expr := do
    let bodyType ← inferType body
    forallTelescopeReducing bodyType fun params _ => do
      let inner := mkAppN body params
      -- Worker: walk the param list with accumulators for the
      -- output binders (in source order), substitution pairs
      -- (orig fvar → rebuilt record value), and an "anything
      -- opened?" flag.  We need to stay *inside* every
      -- `forallTelescopeReducing` cb we open so the field
      -- fvars remain in the local context when we finally call
      -- `mkLambdaFVars`.
      let rec walk
          (idx : Nat)
          (binders : Array Lean.Expr)
          (subst   : Array (Lean.FVarId × Lean.Expr))
          (opened  : Bool) : MetaM Lean.Expr := do
        if h : idx < params.size then
          let p := params[idx]
          let pType ← whnf (← inferType p)
          match pType.getAppFn with
          | .const indName _ =>
            let some indVal ← (try some <$> getConstInfoInduct indName catch _ => pure none)
              | walk (idx + 1) (binders.push p) subst opened
            unless indVal.ctors.length == 1 && !indVal.isRec do
              return ← walk (idx + 1) (binders.push p) subst opened
            let ctorName := indVal.ctors.head!
            let ctorInfo ← getConstInfoCtor ctorName
            let nParams := indVal.numParams
            let paramArgs := pType.getAppArgs.toList.take nParams |>.toArray
            let ctorType ← instantiateForall ctorInfo.type paramArgs
            forallTelescopeReducing ctorType fun fields _ => do
              -- Guard: only open records whose every field is
              -- `Signal _ _`.  Reg, Slot, Prod-as-state, etc.
              -- are technically single-ctor but opening them
              -- would split a register handle into its internal
              -- (Signal, Slot) pair and break the rest of the
              -- elaborator.  HFT-NIC `RxIn` / `RxOut` / similar
              -- shapes are all "flat Signal record"; that's
              -- exactly what we want to catch.
              let allSignalFields ← fields.allM fun f => do
                let fT ← whnf (← inferType f)
                return fT.isAppOf ``Sparkle.Core.Signal.Signal
              if !allSignalFields then
                walk (idx + 1) (binders.push p) subst opened
              else
                let recVal := mkAppN (.const ctorName (ctorInfo.levelParams.map Level.param))
                                (paramArgs ++ fields)
                walk (idx + 1)
                  (binders ++ fields)
                  (subst.push (p.fvarId!, recVal))
                  true
          | _ => walk (idx + 1) (binders.push p) subst opened
        else
          -- Reached the end of the param list.  If nothing was
          -- opened, return the original `body` as-is; otherwise
          -- apply the accumulated substitution and close.
          if !opened then return body
          let mut substituted := inner
          for (origFvarId, recVal) in subst do
            substituted := substituted.replaceFVarId origFvarId recVal
          mkLambdaFVars binders substituted
      walk 0 #[] #[] false

  /-- Deep-strip every `Signal.memoize x` sub-expression to `x`
      in a Lean expression tree.  `Signal.memoize` is a sim-only
      identity wrapper used by Compiler C2 to cache per-cycle
      register reads; for synthesis it serves no purpose and
      causes infinite-loop hangs in FSM-shaped circuits where
      register-read → register-write → memoize chain re-enters
      via Signal.loop body inlining.  Stripping them once at
      the synth entry point breaks the cycle definitively.

      Implementation: post-order traversal — strip children
      first, then check if THIS node is `Signal.memoize` and
      unwrap if so.  Does not recurse under binders (lambdas)
      because BVars under a binder have no fvar-binding yet and
      the memoize wrap there will be handled by Signal.loop's
      handler when it instantiates the binder. -/
  partial def stripMemoizeWrappers (e : Lean.Expr) : Lean.Expr := Id.run do
    let e' ← match e with
      | .app f a => pure (.app (stripMemoizeWrappers f) (stripMemoizeWrappers a))
      | .lam binderName binderTy body binderInfo =>
          pure (.lam binderName (stripMemoizeWrappers binderTy) body binderInfo)
      | .forallE binderName binderTy body binderInfo =>
          pure (.forallE binderName (stripMemoizeWrappers binderTy) body binderInfo)
      | .letE declName declTy declVal body nondep =>
          pure (.letE declName (stripMemoizeWrappers declTy) (stripMemoizeWrappers declVal) body nondep)
      | .mdata md sub => pure (.mdata md (stripMemoizeWrappers sub))
      | _ => pure e
    let fn := e'.getAppFn
    match fn with
    | .const constName _ =>
        if isSignalPrim constName "memoize" then
          let cArgs := e'.getAppArgs
          if cArgs.size >= 1 then
            return cArgs[cArgs.size - 1]!
        return e'
    | _ => return e'

  partial def synthesizeCombinationalCore (declName : Name)
      (parameters : List (String × Nat)) (symbolicMode : Bool) :
      MetaM (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design) := do
    if symbolicMode then
      let hasDuplicate := parameters.any fun (name, _) =>
        (parameters.filter fun (other, _) => other == name).length > 1
      if hasDuplicate then
        throwError "Retained hardware parameter names must be unique"
      for (name, defaultValue) in parameters do
        if defaultValue == 0 then
          throwError s!"Retained hardware parameter '{name}' must have a positive default"
    let profile := (← IO.getEnv "SPARKLE_PROFILE").isSome
    let logProf (msg : String) : IO Unit := do
      if profile then
        IO.eprintln msg
        (← IO.getStderr).flush
        let h ← IO.FS.Handle.mk "/tmp/sparkle-profile.log" .append
        h.putStrLn msg
        h.flush
    logProf s!"[profile] synthesizeCombinational {declName} entering"
    -- Depth-gated cache reset (Issue #67).
    --
    -- The per-synth caches must be wiped at the start of every
    -- *outermost* `#synthesizeVerilog` invocation so Expr identity
    -- from one decl doesn't alias into the next, BUT they must
    -- NOT be wiped on recursive re-entry — when a `circuit do`
    -- body projects multiple fields off a single
    -- `@[hardware_module]` call (e.g. `engine.replyValid`,
    -- `engine.replyKind`, ...), each projection triggers a fresh
    -- `synthesizeCombinational kvHw` nested call.  Resetting
    -- `sparkleSubModuleCache` / `sparkleSubInstanceOutputs` at
    -- that point forces every later projection of the same call
    -- to re-walk `kvHw` from scratch, which is the O(N²)
    -- behaviour memcached server top-level synth hits today
    -- (kvHw walked 8× per top-level synth, ~17 min total).
    --
    -- `sparkleSynthDepth` tracks recursion depth; we only clear
    -- when entering at depth 0 and bump+release the counter
    -- around the body via `try ... finally` so it stays
    -- balanced across throwError / panic exits.
    let depth ← sparkleSynthDepth.get
    -- Snapshot the fvar-value and sub-instance maps so nested
    -- `synthesizeCombinational` calls (e.g. memcachedServer
    -- inside memcachedServerTop) don't pollute their parent's
    -- view of `let stReg := …` fvar bindings.  Without this,
    -- the parent's `sparkleFvarValueMap` entries from a
    -- previously-translated sub-module get reused when the
    -- parent later translates its OWN register fvars that
    -- happen to share user names — collapsing distinct
    -- `stReg` / `valueReg` references onto the wrong wire.
    --
    -- The per-`(callKey, fieldName)` instance dedupe relies on
    -- `sparkleSubInstanceOutputs` persisting across nested
    -- synths (it's how the cross-module wire-reuse cache hit
    -- in commit ae779e5 fires), so we ONLY snapshot the
    -- fvar-value map.
    let savedFvarMap ← if depth == 0 then pure ({} : Std.HashMap Lean.Name Lean.Expr)
                       else sparkleFvarValueMap.get
    let savedFvarWireMap ← if depth == 0 then pure ({} : Std.HashMap Lean.Name String)
                           else sparkleFvarWireMap.get
    -- `sparkleWireWidthCache` is keyed by wire NAME (e.g.
    -- `_tmp_loop_0`).  Wire names are allocated per-`CircuitM`
    -- (i.e. per-module) so a parent module and a nested
    -- sub-module can both have a wire named `_tmp_loop_0`
    -- with DIFFERENT widths.  If we let the cache persist
    -- across nested synth boundaries, the second module's
    -- insert overwrites the first's — and any later
    -- `getWireWidth "_tmp_loop_0"` from the parent context
    -- gets the child's width.  This was the root cause of
    -- Issue #67-step-2's `_gen_stSig_N = slice (_tmp_loop_0)
    -- 242 239` bug in memcachedServer: the slice handler
    -- read `_tmp_loop_0`'s width as 243 (kvHw's loop wire)
    -- while it should have been 340 (memcachedServer's).
    let savedWireWidthCache ←
      if depth == 0 then pure ({} : Std.HashMap String Nat)
      else sparkleWireWidthCache.get
    -- The hardware-`let`, `Signal.loop` and wire-canonicalisation caches
    -- map keys to wire NAMES of the module being synthesised, so they are
    -- per-module too: a nested synth starts them empty and the parent's
    -- are restored afterwards.  Without the restore the parent continued
    -- with the CHILD's entries and could reuse a child wire name that, in
    -- the parent module, is another wire (or none).
    let savedLetWireCache ←
      if depth == 0 then pure ({} : Std.HashMap CanonKey String)
      else sparkleLetWireCache.get
    let savedLoopWireCache ←
      if depth == 0 then pure ({} : Std.HashMap CanonKey String)
      else sparkleLoopWireCache.get
    let savedWireCanon ←
      if depth == 0 then pure ({} : Std.HashMap String String)
      else sparkleWireCanon.get
    if depth == 0 then
      sparkleTypeCache.set {}
      sparkleTypeCacheHits.set 0
      sparkleTypeCacheMiss.set 0
      sparkleSubModuleCache.set {}
      sparkleSubInstanceOutputs.set {}
      sparkleSingleOutInstanceCache.set {}
      sparkleFvarValueMap.set {}
      sparkleFvarWireMap.set {}
      sparkleWireWidthCache.set {}
      sparkleLetWireCache.set {}
      sparkleLoopWireCache.set {}
      sparkleWireCanon.set {}
    else
      -- Nested synth: fresh fvar map (the parent's fvars are
      -- scoped to the parent's body and can't be visible
      -- inside the child's body either) and fresh wire-width
      -- cache (wire names are per-module).
      sparkleFvarValueMap.set {}
      sparkleFvarWireMap.set {}
      sparkleWireWidthCache.set {}
      sparkleLetWireCache.set {}
      sparkleLoopWireCache.set {}
      sparkleWireCanon.set {}
    sparkleSynthDepth.set (depth + 1)
    -- Extract the body into a local closure so `try ... finally`
    -- can wrap the entire synthesis path (including the
    -- `throwError` arm) with one balanced decrement, regardless
    -- of which return path or exception fires.
    let doSynth : MetaM (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design) := do
      -- Issue #67: memoise the (Module × Design) result by declName
      -- for the duration of one outermost synth.  A `@[hardware_module]`
      -- projected across many output fields (e.g. Keccak's 25 lane
      -- fields, each a leaf of the parent's return) otherwise re-walks
      -- this whole body once per projection — and its own sub-modules
      -- (e.g. keccakRcHW) O(N) times on top, giving the O(N²) blow-up.
      -- The cache is reset at depth==0 alongside the other per-synth
      -- caches, so it can't alias across independent top-level synths.
      if !symbolicMode then
        let memo ← sparkleSubModuleCache.get
        if let some cached := memo.get? declName then
          logProf s!"[profile] synthesizeCombinational {declName} MEMO HIT"
          return cached
      let constInfo ← getConstInfo declName
      logProf s!"[profile] getConstInfo done"
      match constInfo with
      | .defnInfo defnInfo =>
        logProf s!"[profile] synthesizeCombinational {declName} starting (defnInfo)"
        let t0 ← IO.monoMsNow
        logProf s!"[profile] calling openRecordInputs"
        let body0 ← openRecordInputs defnInfo.value
        -- Strip sim-only Signal.memoize wrappers from the body
        -- BEFORE translation.  This breaks the FSM memoize-cycle
        -- root cause (see stripMemoizeWrappers doc).
        let body := stripMemoizeWrappers body0
        let t1 ← IO.monoMsNow
        logProf s!"[profile] openRecordInputs done ({t1 - t0} ms)"
        -- Open the lambda telescope ONCE so every leaf sees the
        -- same fresh fvars.  Previously each leaf re-entered
        -- `withLocalDecl` independently, giving the same source
        -- argument fresh fvars per leaf — distinct enough that
        -- `Expr.equal` rejected structurally identical sub-trees
        -- and the per-synth cache missed across leaf boundaries
        -- (Issue #67).
        Lean.Meta.lambdaTelescope body fun xs innerBody => do
          logProf s!"[profile] calling splitReturnLeaves"
          if symbolicMode then
            for (parameterName, _) in parameters do
              let mut foundNatBinder := false
              for x in xs do
                let decl ← x.fvarId!.getDecl
                if decl.userName.toString == parameterName then
                  let binderType ← whnf decl.type
                  if binderType.isConstOf ``Nat then
                    foundNatBinder := true
              if !foundNatBinder then
                throwError
                  s!"Requested retained hardware parameter '{parameterName}' is not a top-level Nat binder of {declName}"

          checkOutputPayload declName innerBody
          let leaves ← splitReturnLeaves innerBody
          let t2 ← IO.monoMsNow
          logProf s!"[profile] splitReturnLeaves done ({t2 - t1} ms, leaves={leaves.size})"
          let cacheRef ← IO.mkRef ({} : Lean.ExprStructMap String)
          -- Walk the bound fvars and wire each Signal-typed
          -- argument to a fresh input port; non-Signal binders
          -- (e.g. type-class instances) stay as local decls in
          -- the Meta context but don't become hardware ports.
          let rec buildEnv (i : Nat) (k : CompilerM String) : CompilerM String := do
            if h : i < xs.size then
              let x := xs[i]
              let fvarId := x.fvarId!
              let decl ← CompilerM.liftMetaM fvarId.getDecl
              let binderName := decl.userName
              let binderType := decl.type
              let parameterDefault? :=
                (parameters.find? fun (name, _) => name == binderName.toString).map (·.2)
              match parameterDefault? with
              | some defaultValue =>
                CompilerM.addParameter binderName.toString defaultValue
                CompilerM.withDimVarMapping fvarId (.parameter binderName.toString)
                  (buildEnv (i + 1) k)
              | none =>
                let isSignalArg ← isSignalBinderType binderType
                if symbolicMode && isSignalArg then
                  -- Do not catch failures here: an unretained width must report
                  -- its symbolic-parameter diagnostic instead of disappearing.
                  let hwType ← inferHWTypeFromSignal binderType
                  let w ← CompilerM.makeWire binderName.toString hwType (named := true)
                  CompilerM.addInput w hwType
                  CompilerM.withVarMapping fvarId w (buildEnv (i + 1) k)
                else
                  -- Preserve the legacy fallback for unusual concrete HW args.
                  let isHWArg ← try
                    let _ ← inferHWTypeFromSignal binderType
                    pure true
                  catch _ => pure false
                  if isHWArg then
                    let hwType ← inferHWTypeFromSignal binderType
                    let w ← CompilerM.makeWire binderName.toString hwType (named := true)
                    CompilerM.addInput w hwType
                    CompilerM.withVarMapping fvarId w (buildEnv (i + 1) k)
                  else
                    buildEnv (i + 1) k
            else
              k
          let compilerBody : CompilerM String := do
            let mut firstWire : Option String := none
            let mut leafIdx := 0
            for (portName, leafExpr) in leaves do
              let tLeaf0 ← CompilerM.liftMetaM IO.monoMsNow
              let callsBefore ← CompilerM.liftMetaM sparkleCallCounter.get
              let hitsBefore  ← CompilerM.liftMetaM sparkleCacheHits.get
              CompilerM.liftMetaM (logProf s!"[profile] leaf {leafIdx} ({portName}) translate starting (calls={callsBefore} hits={hitsBefore})")
              -- isTopLevel := false because the input ports are
              -- already declared by `buildEnv` above — the per-leaf
              -- translator must NOT re-create them.
              let leafWire ← translateExprToWire leafExpr portName
                                (isTopLevel := false) (isNamed := true)
              let tLeaf1 ← CompilerM.liftMetaM IO.monoMsNow
              let callsAfter ← CompilerM.liftMetaM sparkleCallCounter.get
              let hitsAfter  ← CompilerM.liftMetaM sparkleCacheHits.get
              CompilerM.liftMetaM (logProf s!"[profile] leaf {leafIdx} ({portName}) translate {tLeaf1 - tLeaf0} ms (calls Δ={callsAfter - callsBefore} hits Δ={hitsAfter - hitsBefore})")
              leafIdx := leafIdx + 1
              if firstWire.isNone then firstWire := some leafWire
              -- Record the leaf-expr → wire mapping so subsequent
              -- leaves that share sub-expressions (the common
              -- `Signal.loop` body in a multi-output return) reuse
              -- the wire instead of re-walking the whole tree.
              if !leafExpr.isFVar then
                CompilerM.liftMetaM (cacheRef.modify (·.insert ⟨leafExpr⟩ leafWire))
              let cs ← get
              let wireDecl := cs.module.wires.find? (fun (p : Port) => p.name == leafWire)
              let outputType ← match wireDecl with
                | some decl => pure decl.ty
                | none =>
                  match cs.module.inputs.find? (fun p => p.name == leafWire) with
                  | some inputPort => pure inputPort.ty
                  | none => CompilerM.liftMetaM $ throwError
                      s!"output port '{portName}': leaf wire '{leafWire}' is not declared as a wire or input, so its type is unknown"
              CompilerM.addOutput portName outputType
              CompilerM.emitAssign portName (.ref leafWire)
            return firstWire.getD "out"
          let compiler := buildEnv 0 compilerBody
          let circuitState := CircuitM.init declName.toString
          let compilerState : CompilerState :=
            { varMap := {}, dimVarMap := [], symbolicMode := symbolicMode
            , clockWire := none, resetWire := none
            , exprCache := some cacheRef }
          let (_, finalCircuitState) ← (compiler.run compilerState).run circuitState
          let mut module := finalCircuitState.module
          let hasRegisters := module.body.any (fun stmt =>
            match stmt with
            | .register .. => true
            | .memory .. => true
            | _ => false
          )
          if symbolicMode then
            if module.body.any fun stmt => match stmt with
                | .register .. | .memory .. | .inst .. => true
                | _ => false then
              throwError
                "Native symbolic-width synthesis currently supports combinational modules only"
            for (parameterName, _) in parameters do
              if !module.parameters.any (fun parameter => parameter.name == parameterName) then
                throwError
                  s!"Requested retained hardware parameter '{parameterName}' was not added to module {declName}"

          if hasRegisters then
            -- Idempotent: a sub-module instance handler may have
            -- already declared clk/rst (see line 2307-2312 where
            -- @[hardware_module] sub-modules require parent to
            -- expose the same clock/reset).  Skip duplicate adds.
            if !module.inputs.any (·.name == "clk") then
              module := module.addInput { name := "clk", ty := .bit }
            if !module.inputs.any (·.name == "rst") then
              module := module.addInput { name := "rst", ty := .bit }
          -- Finalize the in-progress module: addInput / addOutput /
          -- addWire / addStmt all use O(1) head-prepend during the
          -- synth loop; `finalize` reverses each list once so
          -- downstream consumers (Verilog backend, CppSim, etc.)
          -- see the natural forward order they always did.
          let modAttrs := Sparkle.Compiler.synthAttrsOf (← getEnv) declName
          if !modAttrs.isEmpty then
            module := { module with attributes := module.attributes ++ modAttrs }
          let result := (module.finalize, finalCircuitState.design)
          -- Issue #67: cache the result by declName for reuse by
          -- later projections/instantiations within this synth.
          if !symbolicMode then
            sparkleSubModuleCache.modify (·.insert declName result)
          return result
      | _ =>
        throwError s!"Cannot synthesize {declName}: not a definition"
    try
      doSynth
    finally
      sparkleSynthDepth.modify (· - 1)
      -- Restore parent's per-module caches after a nested synth.
      if depth != 0 then
        sparkleFvarValueMap.set savedFvarMap
        sparkleFvarWireMap.set savedFvarWireMap
        sparkleWireWidthCache.set savedWireWidthCache
        sparkleLetWireCache.set savedLetWireCache
        sparkleLoopWireCache.set savedLoopWireCache
        sparkleWireCanon.set savedWireCanon
  partial def synthesizeCombinational (declName : Name) :
      MetaM (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design) := do
    let (m, d) ← synthesizeCombinationalCore declName [] false
    -- zero-width cleanup, then merge the duplicate hardware the two-pass
    -- body evaluation leaves behind (see Sparkle/IR/RegDedup.lean)
    -- (`SPARKLE_NO_REGDEDUP=1` skips the merge, for A/B diagnosis)
    let m := Sparkle.IR.ZeroWidth.dropZeroWidthModule m
    let d := Sparkle.IR.ZeroWidth.dropZeroWidthDesign d
    if (← IO.getEnv "SPARKLE_NO_REGDEDUP").isSome then return (m, d)
    let attrAware ← dedupAttrAware
    return (Sparkle.IR.RegDedup.mergeDuplicates m attrAware,
      Sparkle.IR.RegDedup.mergeDuplicatesDesign d attrAware)

  partial def synthesizeCombinationalWithParameters (declName : Name)
      (parameters : List (String × Nat)) :
      MetaM (Sparkle.IR.AST.Module × Sparkle.IR.AST.Design) := do
    let (m, d) ← synthesizeCombinationalCore declName parameters true
    let m := Sparkle.IR.ZeroWidth.dropZeroWidthModule m
    let d := Sparkle.IR.ZeroWidth.dropZeroWidthDesign d
    if (← IO.getEnv "SPARKLE_NO_REGDEDUP").isSome then return (m, d)
    let attrAware ← dedupAttrAware
    return (Sparkle.IR.RegDedup.mergeDuplicates m attrAware,
      Sparkle.IR.RegDedup.mergeDuplicatesDesign d attrAware)
end

def printModule (m : Sparkle.IR.AST.Module) : MetaM Unit := do
  IO.println s!"Module: {m.name}"
  IO.println s!"Inputs: {m.inputs.length}"
  for input in m.inputs do
    IO.println s!"  - {input.name}: {input.ty}"
  IO.println s!"Outputs: {m.outputs.length}"
  for output in m.outputs do
    IO.println s!"  - {output.name}: {output.ty}"
  IO.println s!"Wires: {m.wires.length}"
  for wire in m.wires do
    IO.println s!"  - {wire.name}: {wire.ty}"
  IO.println s!"Statements: {m.body.length}"
  for stmt in m.body do
    IO.println s!"  {stmt}"

elab "#synthesize" id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let (module, _) ← synthesizeCombinational declName
    printModule module
    IO.println "\n-- IR successfully generated!"

register_option sparkle.drc.strict : Bool := {
  defValue := false
  descr := "Fail synthesis commands on DRC error-class findings (combinational loops, multiple or missing drivers, undeclared names)."
}

/-- Report DRC findings.  Every finding is a warning unless
    `set_option sparkle.drc.strict true`, which turns error-class findings
    into errors and fails the command. -/
def reportDRC (diags : List Sparkle.Compiler.DRC.Diag) : MetaM Unit := do
  let strict := sparkle.drc.strict.get (← getOptions)
  let mut nErr := 0
  for d in diags do
    if strict && d.severity == .error then
      nErr := nErr + 1
      Lean.logError m!"{d.render}"
    else
      Lean.logWarning m!"{d.render}"
  if nErr > 0 then
    throwError s!"DRC failed with {nErr} error(s) (sparkle.drc.strict is on)"

def runModuleDRC (module : Sparkle.IR.AST.Module) : MetaM Unit :=
  reportDRC (Sparkle.Compiler.DRC.checkModule module)

def runDesignDRC (design : Sparkle.IR.AST.Design) : MetaM Unit :=
  reportDRC (Sparkle.Compiler.DRC.checkDesign design)

/-- Plain-text Verilog elaborator.

    `#synthesizeVerilog id` synthesises `id` and prints the resulting
    SystemVerilog to stdout.  Output is **plain text** — no MIME wrapper,
    no highlighting — so it works identically under `lake build`,
    `lake env lean`, CI, and any Jupyter kernel.

    For a syntax-highlighted view inside JupyterLab use `#showVerilog`
    instead; for writing to a file use `#writeVerilogDesign id "path"`. -/
elab "#synthesizeVerilog" id:ident : command => do
  -- Profile breadcrumbs.  When SPARKLE_PROFILE=1 is set, write
  -- to *both* stderr and /tmp/sparkle-profile.log so the timing
  -- survives even when `timeout` SIGKILLs the process before
  -- stdio buffers flush.  The log is append-mode so consecutive
  -- runs accumulate (delete it yourself between runs if you
  -- want a clean slate).
  let profile := (← IO.getEnv "SPARKLE_PROFILE").isSome
  let logProf (msg : String) : IO Unit := do
    if profile then
      IO.eprintln msg
      (← IO.getStderr).flush
      let h ← IO.FS.Handle.mk "/tmp/sparkle-profile.log" .append
      h.putStrLn msg
      h.flush
  logProf s!"[profile] #synthesizeVerilog entry id={id}"
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  logProf s!"[profile] declName resolved: {declName}"
  Lean.Elab.Command.liftTermElabM do
    logProf s!"[profile] entering liftTermElabM, calling synthesizeCombinational"
    let tSynth0 ← IO.monoMsNow
    let (module, _) ← synthesizeCombinational declName
    let tSynth1 ← IO.monoMsNow
    runModuleDRC module
    let tDrc ← IO.monoMsNow
    -- Run the IR optimizer so 0-bit shapes (from `runCircuitH` /
    -- `bundle2 _ (Signal.pure ())`) are stripped before emission —
    -- without this we'd output `assign x = 0'd0;`, an invalid
    -- 0-width SystemVerilog literal that yosys/iverilog reject.
    let optimized := Sparkle.IR.Optimize.optimizeModule module
    auditOptimized { topModule := module.name, modules := [module] } none
    let verilog := toVerilog optimized
    -- NB: `IO.println`, not `logInfo`.  This command's primary role
    -- is CLI / `lake build` smoke-testing — the synthesis check is
    -- what matters; the printed Verilog is for terminal use only.
    -- Inside the xeus-lean WASM notebook stdout is swallowed by
    -- the browser DevTools console — use `#showVerilog` (which
    -- emits via `logInfo`) for notebook display.
    IO.println verilog
    let tEmit ← IO.monoMsNow
    -- One-line phase summary (SPARKLE_PROFILE=1): where the time went.
    logProf s!"[profile] #synthesizeVerilog {declName}: synth {tSynth1 - tSynth0} ms, drc {tDrc - tSynth1} ms, optimize+print {tEmit - tDrc} ms ({module.wires.length} wires, {module.body.length} statements)"
    IO.println "\n-- Verilog successfully generated!"

declare_syntax_cat sparkleParameterBinding
syntax ident " := " num : sparkleParameterBinding
syntax (name := synthesizeParameterizedVerilog)
  "#synthesizeParameterizedVerilog " ident " [" sparkleParameterBinding,* "]" : command

/-- Emit one native parameterized module. Defaults validate the contract and
    serve downstream tools; widths remain symbolic in the emitted module. -/
elab_rules : command
  | `(#synthesizeParameterizedVerilog $id:ident [$bindings:sparkleParameterBinding,*]) => do
    let mut parameters : List (String × Nat) := []
    for binding in bindings.getElems do
      match binding with
      | `(sparkleParameterBinding| $name:ident := $value:num) =>
        parameters := parameters ++ [(name.getId.toString, value.getNat)]
      | _ => throwUnsupportedSyntax
    let declName ← Lean.Elab.Command.liftCoreM do
      Lean.resolveGlobalConstNoOverload id
    Lean.Elab.Command.liftTermElabM do
      let (module, _) ← synthesizeCombinationalWithParameters declName parameters
      runModuleDRC module
      IO.println (toVerilog module)
      IO.println "\n// Native parameterized Verilog successfully generated."

/-- Highlighted Verilog viewer for JupyterLab.

    `#showVerilog id` synthesises `id` and renders the SystemVerilog
    output inside an HTML `<pre><code class="language-verilog">` block,
    routed through xeus-lean's `text/html` MIME channel so JupyterLab's
    bundled highlight.js paints the source.

    Outside Jupyter (plain `lake env lean`, CI) the MIME marker bytes
    are still emitted but ESC / RS aren't visible, so the listing reads
    as the raw HTML.  In that case prefer `#synthesizeVerilog` for a
    clean text dump or `#writeVerilogDesign` to land the SV on disk. -/
elab "#showVerilog" id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let (module, _) ← synthesizeCombinational declName
    runModuleDRC module
    -- Optimize before emission — same rationale as #synthesizeVerilog.
    let optimized := Sparkle.IR.Optimize.optimizeModule module
    auditOptimized { topModule := module.name, modules := [module] } none
    let src := toVerilog optimized
    let escSrc := src
      |>.replace "&" "&amp;"
      |>.replace "<" "&lt;"
      |>.replace ">" "&gt;"
    let elemId := s!"sv-{(hash src).toUSize.toNat}"
    let html := String.intercalate "" [
      "<div class='xlean-verilog' style='margin:0'>",
      "<pre id='", elemId, "' style=\"background:#f6f8fa;padding:8px 12px;border-radius:4px;border:1px solid #e1e4e8;font-size:12px;line-height:1.4;overflow:auto;margin:0\">",
      "<code class='language-verilog'>", escSrc, "</code></pre></div>",
      "<script>(function(){",
      "var el=document.querySelector('#", elemId, " code');",
      "if(!el||el.dataset.hlPainted)return;",
      "function paint(){if(window.hljs){window.hljs.highlightElement(el);el.dataset.hlPainted='1';}}",
      "if(window.hljs){paint();return;}",
      "var s=document.createElement('script');",
      "s.src='https://cdn.jsdelivr.net/npm/highlight.js@11.9.0/lib/core.min.js';",
      "s.onload=function(){var v=document.createElement('script');",
      "v.src='https://cdn.jsdelivr.net/npm/highlight.js@11.9.0/lib/languages/verilog.min.js';",
      "v.onload=function(){window.hljs.registerLanguage('verilog', window.hljsVerilog||(()=>({})));paint();};",
      "document.head.appendChild(v);};document.head.appendChild(s);})();</script>"
    ]
    -- Route through Lean's info-message log (not raw IO.println).
    -- The xeus-lean WASM kernel does NOT capture stdout (its
    -- `withIsolatedStreams`-based stdout pipe was disabled when
    -- the kernel was ported to WASM), so `IO.println` lands in
    -- the browser DevTools console and never reaches the cell.
    -- `logInfo`-routed MIME markers go through the
    -- `messages[severity=info]` channel, which xinterpreter_wasm
    -- DOES scan with `extract_mime_payloads`, so the HTML payload
    -- is published as `text/html` rich output.
    -- Native (`lake env lean` / xeus native) sees the marker
    -- bytes the same way it did before.
    Sparkle.Display.Mime.logHtml html

def synthesizeHierarchicalWithParameters (declName : Name)
    (parameters : List (String × Nat)) : MetaM Sparkle.IR.AST.Design := do
  let (module, design) ← synthesizeCombinationalWithParameters declName parameters
  let design' := if (design.modules.any (·.name == module.name)) then design else design.addModule module
  return design'

def synthesizeHierarchical (declName : Name) : MetaM Sparkle.IR.AST.Design := do
  let (module, design) ← synthesizeCombinational declName
  let design' := if (design.modules.any (·.name == module.name)) then design else design.addModule module
  return design'

elab "#synthesizeDesign" id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    for m in design.modules do
      printModule m
    IO.println "\n-- Hierarchical IR successfully generated!"

elab "#synthesizeVerilogDesign" id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    runDesignDRC design
    let verilog := toVerilogDesign design
    IO.println verilog
    IO.println "\n-- Hierarchical Verilog successfully generated!"

elab "#writeVerilogDesign" id:ident str:str : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    runDesignDRC design
    let verilog := toVerilogDesign design
    let path := str.getString
    if let some dir := (System.FilePath.mk path).parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path verilog
    IO.println s!"Written {design.modules.length} modules to {path}"

elab "#writeCppSimDesign" id:ident str:str : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    runDesignDRC design
    let optimized := Sparkle.IR.Optimize.optimizeDesign design
    auditOptimized design none
    let cSrc := Sparkle.Backend.CSim.toCDesign optimized
    let path := str.getString
    if let some dir := (System.FilePath.mk path).parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path cSrc
    IO.println s!"Written C simulation ({optimized.modules.length} modules) to {path}"

syntax (name := writeParameterizedCppSimDesign)
  "#writeParameterizedCppSimDesign " ident " [" sparkleParameterBinding,* "]" str : command

/-- Emit one fixed-ABI CSim model after specializing all retained dimensions
    for an explicit parameter configuration. -/
elab_rules : command
  | `(#writeParameterizedCppSimDesign $id:ident [$bindings:sparkleParameterBinding,*]
      $path:str) => do
    let mut parameters : List (String × Nat) := []
    for binding in bindings.getElems do
      match binding with
      | `(sparkleParameterBinding| $name:ident := $value:num) =>
        parameters := parameters ++ [(name.getId.toString, value.getNat)]
      | _ => throwUnsupportedSyntax
    let declName ← Lean.Elab.Command.liftCoreM do
      Lean.resolveGlobalConstNoOverload id
    Lean.Elab.Command.liftTermElabM do
      let design ← synthesizeHierarchicalWithParameters declName parameters
      let concrete ←
        match Sparkle.IR.Specialize.specializeDesign design parameters with
        | .ok specialized => pure specialized
        | .error message => throwError message
      -- CSim has a fixed ABI.  Optimize only after every symbolic dimension
      -- has become concrete because the optimizer itself queries bit widths.
      let optimized := Sparkle.IR.Optimize.optimizeDesign concrete
      auditOptimized concrete none
      let cSrc := Sparkle.Backend.CSim.toCDesign optimized
      let outputPath := path.getString
      if let some dir := (System.FilePath.mk outputPath).parent then
        IO.FS.createDirAll dir
      IO.FS.writeFile outputPath cSrc
      IO.println s!"Written specialized C simulation to {outputPath}"

/-- Emit the CUDA **batch** backend (`.cu`): N independent instances of the
    design, one GPU thread each — Monte-Carlo / fuzzing / test-vector sweeps.
    Compile: `nvcc -O2 -std=c++17 -shared -Xcompiler -fPIC -o lib<top>.so <top>.cu`.
    See `docs/CudaSim.md`. -/
elab "#writeCudaDesign" id:ident str:str : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    runDesignDRC design
    let optimized := Sparkle.IR.Optimize.optimizeDesign design
    auditOptimized design none
    let cu := Sparkle.Backend.CudaSim.toCudaSimDesign optimized
    let path := str.getString
    if let some dir := (System.FilePath.mk path).parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path cu
    IO.println s!"Written CUDA batch simulation ({optimized.modules.length} modules) to {path}"

syntax (name := writeParameterizedCudaDesign)
  "#writeParameterizedCudaDesign " ident " [" sparkleParameterBinding,* "]" str : command

/-- Emit one fixed-layout CUDA batch model after specializing every retained
    dimension for an explicit parameter configuration. -/
elab_rules : command
  | `(#writeParameterizedCudaDesign $id:ident [$bindings:sparkleParameterBinding,*]
      $path:str) => do
    let mut parameters : List (String × Nat) := []
    for binding in bindings.getElems do
      match binding with
      | `(sparkleParameterBinding| $name:ident := $value:num) =>
        parameters := parameters ++ [(name.getId.toString, value.getNat)]
      | _ => throwUnsupportedSyntax
    let declName ← Lean.Elab.Command.liftCoreM do
      Lean.resolveGlobalConstNoOverload id
    Lean.Elab.Command.liftTermElabM do
      -- CUDA shares CSim's fixed data layout.  Retain dimensions during Lean
      -- synthesis, specialize the whole design, and only then run passes that
      -- query concrete bit widths.
      let design ← synthesizeHierarchicalWithParameters declName parameters
      let concrete ←
        match Sparkle.IR.Specialize.specializeDesign design parameters with
        | .ok specialized => pure specialized
        | .error message => throwError message
      let optimized := Sparkle.IR.Optimize.optimizeDesign concrete
      auditOptimized concrete none
      let cu := Sparkle.Backend.CudaSim.toCudaSimDesign optimized
      let outputPath := path.getString
      if let some dir := (System.FilePath.mk outputPath).parent then
        IO.FS.createDirAll dir
      IO.FS.writeFile outputPath cu
      IO.println s!"Written specialized CUDA batch simulation to {outputPath}"

/-- Emit the CUDA **intra** backend (`.cu`): ONE design instance with one GPU
    thread per top-level sub-module instance (PE-per-thread) — makes a single
    large design (systolic array, core bank) simulate faster.  Analysis
    failures (Mealy boundaries, unsupported connections, …) surface here as
    build errors with the offender named.  Compile with `-rdc=true`.
    See `docs/CudaIntraSim-design.md`. -/
elab "#writeCudaIntraDesign" id:ident str:str : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    runDesignDRC design
    let optimized := Sparkle.IR.Optimize.optimizeDesign design
    auditOptimized design none
    match Sparkle.Backend.CudaIntra.toCudaIntraDesign optimized with
    | .error e => throwError "CUDA intra backend: {e}"
    | .ok cu =>
      let path := str.getString
      if let some dir := (System.FilePath.mk path).parent then
        IO.FS.createDirAll dir
      IO.FS.writeFile path cu
      IO.println s!"Written CUDA intra simulation to {path}"

/-- Evaluate an Array String constant at elaboration time -/
private unsafe def evalStringArrayImpl (name : Name) : TermElabM (Array String) :=
  Lean.Meta.evalExpr (Array String)
    (mkApp (mkConst ``Array [.zero]) (mkConst ``String []))
    (mkConst name [])

@[implemented_by evalStringArrayImpl]
private opaque evalStringArray (name : Name) : TermElabM (Array String)

/-- Core implementation for #writeDesign -/
private def writeDesignCore (declName : Name) (svPath cppPath : String)
    (observableWires : Option (List String)) : TermElabM Unit := do
  let design ← synthesizeHierarchical declName
  runDesignDRC design
  -- Ensure output directories exist
  if let some svDir := (System.FilePath.mk svPath).parent then
    IO.FS.createDirAll svDir
  if let some cppDir := (System.FilePath.mk cppPath).parent then
    IO.FS.createDirAll cppDir
  -- Verilog (unoptimized)
  let verilog := toVerilogDesign design
  IO.FS.writeFile svPath verilog
  IO.println s!"Written {design.modules.length} modules to {svPath}"
  -- CSim (optimized, no observableWires — keep all _gen_ as members for header)
  let optimized := Sparkle.IR.Optimize.optimizeDesign design
  auditOptimized design none
  let cSrc := Sparkle.Backend.CSim.toCDesign optimized
  IO.FS.writeFile cppPath cSrc
  IO.println s!"Written C simulation ({optimized.modules.length} modules) to {cppPath}"
  -- JIT wrapper (optimized with observableWires — demote non-observable to locals)
  let jitOptimized := Sparkle.IR.Optimize.optimizeDesign design observableWires
  auditOptimized design observableWires
  let jitC := Sparkle.Backend.CSim.toCJIT jitOptimized observableWires
  let jitPath :=
    (cppPath.replace "_cppsim.h" "_jit.c").replace "_jit.c" "_jit.c"
  IO.FS.writeFile jitPath jitC
  IO.println s!"Written JIT wrapper to {jitPath}"

/-- Combined command: synthesize once, emit both Verilog and optimized C++ simulation -/
elab "#writeDesign" id:ident svPath:str cppPath:str : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    writeDesignCore declName svPath.getString cppPath.getString none

/-- Combined command with observable wires: emit both Verilog and optimized C++ simulation,
    with JIT code restricted to only the specified observable wires -/
elab "#writeDesign" id:ident svPath:str cppPath:str wiresId:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  Lean.Elab.Command.liftTermElabM do
    let wiresName ← Lean.resolveGlobalConstNoOverload wiresId
    let wiresArr ← evalStringArray wiresName
    writeDesignCore declName svPath.getString cppPath.getString (some wiresArr.toList)

/-- Helper: elaborate a string as a Lean command -/
private def elabSimStr (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error err => throwError "#sim parse error:\n{err}\n\nSource:\n{s}"
  | .ok stx => elabCommand stx

/-- Names treated as clock/reset (excluded from SimInput) -/
private def isSimClkRst (name : String) : Bool :=
  ["clk", "clock", "CLK", "rst", "reset", "RST", "rst_n", "resetn", "RESETN"].any (· == name)
  || name.endsWith "_clk" || name.endsWith "_rst"

/-- Sanitize a name to valid Lean identifier -/
private def simLeanIdent (s : String) : String :=
  s.map fun c => if c.isAlphanum || c == '_' then c else '_'

/-- #sim — Generate typed JIT simulator from a Signal DSL definition.

    Usage:
      def counter : Signal Domain (BitVec 8) := ...
      #sim counter

    Generates:
      counter.Sim.SimInput, SimOutput, Simulator, load, jitCppPath
-/
elab "#sim" id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM do
    Lean.resolveGlobalConstNoOverload id
  -- Phase 1: Synthesize + generate JIT C++ AND Verilog .sv (in TermElabM)
  let (ns, jitPath, svPath, topName, userInputs, outputs) ← Lean.Elab.Command.liftTermElabM do
    let design ← synthesizeHierarchical declName
    let optimized := Sparkle.IR.Optimize.optimizeDesign design
    auditOptimized design none
    let jitC := Sparkle.Backend.CSim.toCJIT optimized
    let verilog := Sparkle.Backend.Verilog.toVerilogDesign optimized
    let ns := simLeanIdent (toString declName.components.getLast!)
    let jitPath := s!".lake/build/gen/sim/{ns}_jit.c"
    let svPath  := s!".lake/build/gen/sim/{ns}.sv"
    try
      IO.FS.createDirAll ".lake/build/gen/sim"
      IO.FS.writeFile jitPath jitC
      IO.FS.writeFile svPath  verilog
    catch _ => pure ()
    -- Locate the TOP module by declName.  `synthesizeHierarchical`
    -- appends top last, but each sub-module (`@[hardware_module]`)
    -- was registered first via the synth-time submodule cache, so
    -- `modules.head?` picks up the sub-module instead of the top.
    -- Match by name (the synthesizeCombinational result uses
    -- `declName.toString` as the module name).
    let topModName := toString declName
    let m ← match optimized.modules.find? (·.name == topModName) with
      | some m => pure m
      | none =>
        -- Fallback: last module (which is what addModule appends).
        -- Should never fire in practice; better than throwing.
        match optimized.modules.getLast? with
        | some m => pure m
        | none => throwError "#sim: no module in design"
    let userInputs := m.inputs.filter fun p => !isSimClkRst p.name
    let outputs := m.outputs
    pure (ns, jitPath, svPath, m.name, userInputs, outputs)
  -- Phase 2: Generate typed wrappers (in CommandElabM)
  let lb := "{"
  let rb := "}"
  elabSimStr s!"namespace {ns}.Sim"
  elabSimStr "open Sparkle.Core.JIT"
  elabSimStr s!"def jitCppPath : String := \"{jitPath}\""
  if userInputs.isEmpty then
    elabSimStr "structure SimInput where\n  deriving Repr, BEq, Inhabited"
  else
    let fields := String.intercalate "\n" <|
      userInputs.map fun p => s!"  {simLeanIdent p.name} : BitVec {p.ty.bitWidth}"
    elabSimStr s!"structure SimInput where\n{fields}\n  deriving Repr, BEq, Inhabited"
  if outputs.isEmpty then
    elabSimStr "structure SimOutput where\n  deriving Repr, BEq, Inhabited"
  else
    let fields := String.intercalate "\n" <|
      outputs.map fun p => s!"  {simLeanIdent p.name} : BitVec {p.ty.bitWidth}"
    elabSimStr s!"structure SimOutput where\n{fields}\n  deriving Repr, BEq, Inhabited"
  elabSimStr "structure Simulator where\n  handle : JITHandle"
  -- The C `set_input` numbers a > 64-bit input as ⌈w/32⌉ consecutive
  -- 32-bit slots (low word first), like the output side below.  Indexing
  -- one slot per port set only the low 64 bits of a wide input and shifted
  -- every later port's index (e.g. `sha256Block`'s `first` landed on a
  -- `blockIn` word).
  let (setCalls, _) := userInputs.foldl
    (fun (acc : List String × Nat) (p : Port) =>
      let w := p.ty.bitWidth
      let nm := simLeanIdent p.name
      if w ≤ 64 then
        (acc.1 ++ [s!"  JIT.setInput sim.handle {acc.2} i.{nm}.toNat.toUInt64"], acc.2 + 1)
      else
        let nWords := (w + 31) / 32
        let calls := (List.range nWords).map fun j =>
          s!"  JIT.setInput sim.handle {acc.2 + j} ((i.{nm}.toNat >>> {32 * j}) &&& 0xFFFFFFFF).toUInt64"
        (acc.1 ++ calls, acc.2 + nWords))
    ([], 0)
  let stepBody := String.intercalate "\n" setCalls
  elabSimStr s!"def Simulator.step (sim : Simulator) (i : SimInput) : IO Unit := do\n{stepBody}\n  JIT.evalTick sim.handle"
  -- For each output port: when the port width is > 64 bits,
  -- emit multiple `JIT.getOutput` calls reading 32-bit chunks
  -- (the C-side `jit_get_output` already exposes wide ports
  -- as N consecutive switch cases of `uint32_t` slot reads —
  -- see `emitGetOutputSwitch` in Sparkle/Backend/CSim.lean).
  -- Then OR-shift them into the BitVec.  Fixes Issue #75
  -- (silent truncation of > 64-bit JIT output ports).
  let (readLines, _) := outputs.foldl
    (fun (acc : List String × Nat) (p : Port) =>
      let w := p.ty.bitWidth
      let nameId := simLeanIdent p.name
      if w ≤ 64 then
        let line :=
          s!"  let v_{nameId} ← JIT.getOutput sim.handle {acc.2}\n" ++
          s!"  let {nameId} := BitVec.ofNat {w} v_{nameId}.toNat"
        (acc.1 ++ [line], acc.2 + 1)
      else
        -- Wide port: read ⌈w/32⌉ 32-bit slots and OR-shift.
        let nWords := (w + 31) / 32
        let slotIdxs := List.range nWords
        let reads := slotIdxs.map fun j =>
          s!"  let v_{nameId}_{j} ← JIT.getOutput sim.handle {acc.2 + j}"
        -- Assemble: each slot j contributes
        --   (BitVec.ofNat w v_<nameId>_j.toNat) <<< (32 * j)
        -- and we fold them with `|||`.
        let combineTerm (j : Nat) : String :=
          s!"(BitVec.ofNat {w} (v_{nameId}_{j}.toNat &&& 0xFFFFFFFF) <<< {32 * j})"
        let combined :=
          match slotIdxs with
          | [] => s!"(BitVec.ofNat {w} 0)"
          | j :: rest =>
            rest.foldl (fun s k => s ++ " ||| " ++ combineTerm k) (combineTerm j)
        let assemble :=
          s!"  let {nameId} : BitVec {w} := {combined}"
        (acc.1 ++ reads ++ [assemble], acc.2 + nWords))
    ([], 0)
  let readBody := String.intercalate "\n" readLines
  let readReturn := String.intercalate ", " <| outputs.map fun p => simLeanIdent p.name
  elabSimStr s!"def Simulator.read (sim : Simulator) : IO SimOutput := do\n{readBody}\n  pure {lb} {readReturn} {rb}"
  elabSimStr "def Simulator.reset (sim : Simulator) : IO Unit :=\n  JIT.reset sim.handle"
  elabSimStr "def Simulator.destroy (sim : Simulator) : IO Unit :=\n  JIT.destroy sim.handle"
  elabSimStr s!"def load : IO Simulator := do\n  let h ← JIT.compileAndLoad jitCppPath\n  pure {lb} handle := h {rb}"
  -- Opt the generated wrapper into the unified `Sparkle.Core.Sim.Sim`
  -- typeclass so call-sites can write `sim.step inp` / `sim.read`
  -- against any backend (pure-Lean / JIT / Verilator) without
  -- knowing which one produced `sim`.
  elabSimStr <|
    "instance : Sparkle.Core.Sim.Sim Simulator SimInput SimOutput where\n" ++
    "  reset   := Simulator.reset\n" ++
    "  step    := Simulator.step\n" ++
    "  read    := Simulator.read\n" ++
    "  destroy := Simulator.destroy"
  -- Verilator backend.  Reuses the same `Simulator` shape because
  -- the Verilator wrapper exposes the JIT C ABI; only `load`
  -- differs (it builds a `.so` from the `.sv` instead of from
  -- the JIT `.cpp`).
  elabSimStr s!"def svPath : String := \"{svPath}\""
  elabSimStr s!"def topModuleName : String := \"{topName}\""
  let portSpec (p : Sparkle.IR.AST.Port) : String :=
    "{ name := \"" ++ p.name ++ "\", width := " ++ toString p.ty.bitWidth ++ " : Sparkle.Core.Sim.Verilator.PortSpec }"
  let inputPortSpecs := String.intercalate ", " (userInputs.map portSpec)
  let outputPortSpecs := String.intercalate ", " (outputs.map portSpec)
  elabSimStr <|
    "def loadVerilator : IO Sparkle.Core.Sim.Verilator.Simulator :=\n" ++
    "  Sparkle.Core.Sim.Verilator.of svPath topModuleName\n" ++
    "    [" ++ inputPortSpecs ++ "]\n" ++
    "    [" ++ outputPortSpecs ++ "]"
  elabSimStr s!"end {ns}.Sim"

end Sparkle.Compiler.Elab
