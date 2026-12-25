/-
  IR Optimization Pass

  Eliminates wide concat/slice chains that arise from tuple packing/unpacking
  in Signal.loop bodies. Transforms:
    _tmp = concat(a, b, c, ...)
    x = _tmp[hi:lo]              -- maps exactly to 'a'
  Into:
    x = a                        -- direct reference

  Also performs dead-code elimination on unused wires.
-/

import Sparkle.IR.AST
import Sparkle.IR.Type
import Std.Data.HashMap
import Std.Data.HashSet

namespace Sparkle.IR.Optimize

open Sparkle.IR.AST
open Sparkle.IR.Type
open Std (HashMap)

instance : Inhabited Expr := ⟨.const 0 0⟩

/-- O(1) lookup maps built from module data -/
abbrev DefMap := HashMap String Expr
abbrev WidthMap := HashMap String Nat

/-- Build a name → defining-expression map from assign statements -/
def buildDefMap (stmts : List Stmt) : DefMap :=
  stmts.foldl (fun m s =>
    match s with
    | .assign lhs rhs => m.insert lhs rhs
    | _ => m
  ) {}

/-- Build name → bit-width map from module ports and wires -/
def buildWidthMap (m : Module) : WidthMap :=
  let addPorts (wm : WidthMap) (ports : List Port) :=
    ports.foldl (fun acc p => acc.insert p.name p.ty.bitWidth) wm
  addPorts (addPorts (addPorts {} m.inputs) m.outputs) m.wires

/-- Infer the bit-width of an expression -/
partial def inferWidth (wm : WidthMap) : Expr → Nat
  | .const _ w => w
  | .ref name => wm.getD name 0
  | .slice _ hi lo => hi - lo + 1
  | .sliceDim _ _ _ => 0
  | .concat args => args.foldl (fun acc a => acc + inferWidth wm a) 0
  | .op .eq _ | .op .lt_u _ | .op .lt_s _ | .op .le_u _
  | .op .le_s _ | .op .gt_u _ | .op .gt_s _ | .op .ge_u _
  | .op .ge_s _ => 1
  | .op .mux args =>
    match args with
    | [_, t, _] => inferWidth wm t
    | _ => 0
  | .op _ args =>
    match args with
    | [a, _] => inferWidth wm a
    | [a] => inferWidth wm a
    | _ => 0
  | .index _ _ => 0

/-- Try to resolve a slice of a concat to a direct reference or narrower slice.

    For concat [a(wa), b(wb), c(wc), ...] with total width T:
    - a occupies [T-1 : T-wa]
    - b occupies [T-wa-1 : T-wa-wb]
    - etc. (MSB-first layout, same as Verilog {a, b, c, ...})

    Returns the replacement if the slice maps entirely within one arg. -/
partial def resolveSliceOfConcatAux
    (remaining : List (Expr × Nat)) (hiEdge : Nat)
    (sliceHi sliceLo : Nat) : Option Expr :=
  match remaining with
  | [] => none
  | (arg, w) :: rest =>
    if w == 0 then resolveSliceOfConcatAux rest hiEdge sliceHi sliceLo
    else
      let argHi := hiEdge - 1
      let argLo := hiEdge - w
      if sliceHi ≤ argHi && sliceLo ≥ argLo then
        if sliceHi == argHi && sliceLo == argLo then
          some arg
        else
          some (.slice arg (sliceHi - argLo) (sliceLo - argLo))
      else if sliceHi < argLo then
        resolveSliceOfConcatAux rest (hiEdge - w) sliceHi sliceLo
      else
        none

def resolveSliceOfConcat (args : List Expr) (widths : List Nat)
    (sliceHi sliceLo : Nat) : Option Expr :=
  let totalWidth := widths.foldl (· + ·) 0
  resolveSliceOfConcatAux (args.zip widths) totalWidth sliceHi sliceLo

/-- Resolve a slice of a named wire through the defMap, recursively following:
    1. Ref aliases:    X = Y       → slice(Y, hi, lo)
    2. Slice chains:  X = Y[h:l]  → slice(Y, l+hi, l+lo)
    3. Concat args:   X = {a, b}  → a (if slice matches exactly)

    Terminates structurally, with no step budget: the walk carries the set
    of names already followed (`seen`) and stops at the first repeat, which
    can only happen on a combinational alias cycle.  Stopping returns
    `slice (ref name) hi lo`, which is the same value as the slice that was
    asked for, so a stop is never a correctness issue.  (A step budget of
    500 used to cut long alias/slice chains short; that was merely
    suboptimal, but a budget has no place in a rewrite whose result is
    meant to be canonical.) -/
partial def resolveSlice (dm : DefMap) (wm : WidthMap)
    (name : String) (hi lo : Nat) (seen : Std.HashSet String := {}) : Expr :=
  if seen.contains name then .slice (.ref name) hi lo
  else
    let seen := seen.insert name
    match dm.get? name with
    | some (.ref otherName) =>
      resolveSlice dm wm otherName hi lo seen
    | some (.slice innerExpr innerHi innerLo) =>
      let newHi := innerLo + hi
      let newLo := innerLo + lo
      if newHi ≤ innerHi then
        match innerExpr with
        | .ref innerName =>
          resolveSlice dm wm innerName newHi newLo seen
        | _ => .slice innerExpr newHi newLo
      else .slice (.ref name) hi lo
    | some (.concat args) =>
      let widths := args.map (inferWidth wm)
      if widths.any (· == 0) then .slice (.ref name) hi lo
      else match resolveSliceOfConcat args widths hi lo with
        | some (.ref resolvedName) => .ref resolvedName
        | some (.slice (.ref innerName) innerHi innerLo) =>
          resolveSlice dm wm innerName innerHi innerLo seen
        | some other => other
        | none => .slice (.ref name) hi lo
    | _ => .slice (.ref name) hi lo

/-- Convert Int constant to unsigned Nat using two's complement with given bit width.
    e.g., toUnsigned (-1) 32 = 0xFFFFFFFF, toUnsigned (-1) 8 = 0xFF -/
private def toUnsigned (v : Int) (w : Nat) : Nat :=
  let modulus := (2 : Nat) ^ w
  ((v % modulus + modulus) % modulus).toNat

/-- Fold constant expressions -/
def foldConstants : Expr → Expr
  -- mux(true, t, e) = t
  | .op .mux [.const 1 1, t, _] => t
  -- mux(false, t, e) = e
  | .op .mux [.const 0 1, _, e] => e
  -- eq(a, b) where both constants
  | .op .eq [.const a _, .const b _] => .const (if a == b then 1 else 0) 1
  -- add(0, e) = e, add(e, 0) = e
  | .op .add [.const 0 _, e] => e
  | .op .add [e, .const 0 _] => e
  -- or(0, e) = e, or(e, 0) = e
  | .op .or [.const 0 _, e] => e
  | .op .or [e, .const 0 _] => e
  -- and(0, e) = 0, and(e, 0) = 0
  | .op .and [.const 0 w, _] => .const 0 w
  | .op .and [_, .const 0 w] => .const 0 w
  -- mux(0, t, e) = e (0 in any width is false)
  | .op .mux [.const 0 _, _, e] => e
  -- mux(cond, 1, 0) = cond (boolean identity)
  | .op .mux [cond, .const 1 1, .const 0 1] => cond
  -- mux(cond, 0, 1) = not(cond)
  | .op .mux [cond, .const 0 1, .const 1 1] => .op .not [cond]
  -- eq(x, 0) used as boolean → not(x) (only for 1-bit result context)
  -- This is handled in emitExpr instead since foldConstants lacks width context
  -- not(not(x)) = x
  | .op .not [.op .not [x]] => x
  -- Complementary nested conditions: an inner mux on the SAME predicate
  -- as the enclosing one can only take the branch the outer choice
  -- already implies, so the other arm is dead.
  --   mux(not c, t, mux(c, u, _)) = mux(not c, t, u)
  --   mux(not c, t, mux(not c, _, v)) = mux(not c, t, v)
  --   mux(c, mux(c, u, _), e)     = mux(c, u, e)
  --   mux(c, t, mux(c, _, v))     = mux(c, t, v)
  -- Every register lowered from `if (reset) … else …` carried a dead
  -- `reset ? init : old` arm inside the else branch — emitted as
  -- `(~reset ? d : (reset ? 0 : q))` — which yosys counts as real cells.
  | .op .mux [.op .not [c], t, .op .mux [c', u, v]] =>
    if c == c' then .op .mux [.op .not [c], t, u]
    else if c' == .op .not [c] then .op .mux [.op .not [c], t, v]
    else .op .mux [.op .not [c], t, .op .mux [c', u, v]]
  | .op .mux [c, .op .mux [c', u, v], e] =>
    if c == c' then .op .mux [c, u, e]
    else .op .mux [c, .op .mux [c', u, v], e]
  | .op .mux [c, t, .op .mux [c', u, v]] =>
    if c == c' then .op .mux [c, t, v]
    else .op .mux [c, t, .op .mux [c', u, v]]
  -- and(x, all-ones) = x (identity mask removal)
  -- IMPORTANT: This rewrite is only sound when x's width equals w. The Expr IR
  -- does not carry per-node widths, so we cannot verify that in general. We
  -- conservatively only fire when x is itself a `.const` (the const-const fold
  -- handles that). Previously the unconditional rule miscompiled the picorv32
  -- pcpi_mul carry-save chain when it was flattened (see Issue 7): 4-bit mask
  -- constants `0xF` were removed from `(slice >> 40) & 0xF` expressions where
  -- the slice was 64-bit, dropping the per-nibble masks and corrupting
  -- multiplication results.
  | .op .and [x, .const v w] =>
    match x with
    | .const b _ => .const (Int.ofNat (toUnsigned b w &&& toUnsigned v w)) w
    | _ => .op .and [x, .const v w]
  | .op .and [.const v w, x] =>
    match x with
    | .const b _ => .const (Int.ofNat (toUnsigned v w &&& toUnsigned b w)) w
    | _ => .op .and [.const v w, x]
  -- Fully constant binary operations (use toUnsigned for correct two's complement)
  | .op .add [.const a w, .const b _] =>
    let r := toUnsigned a w + toUnsigned b w
    .const (Int.ofNat (r % (2 ^ w))) w
  | .op .sub [.const a w, .const b _] =>
    let r := toUnsigned a w + (2 ^ w) - toUnsigned b w
    .const (Int.ofNat (r % (2 ^ w))) w
  | .op .or [.const a w, .const b _] =>
    .const (Int.ofNat (toUnsigned a w ||| toUnsigned b w)) w
  | .op .xor [.const a w, .const b _] =>
    .const (Int.ofNat (toUnsigned a w ^^^ toUnsigned b w)) w
  | .op .not [.const v w] =>
    .const (Int.ofNat (toUnsigned v w ^^^ ((1 <<< w) - 1))) w
  | .op .shl [.const a w, .const b _] =>
    .const (Int.ofNat ((toUnsigned a w <<< toUnsigned b w) % (2 ^ w))) w
  | .op .shr [.const a w, .const b _] =>
    .const (Int.ofNat (toUnsigned a w >>> toUnsigned b w)) w
  | .op .lt_u [.const a aw, .const b bw] =>
    .const (if toUnsigned a aw < toUnsigned b bw then 1 else 0) 1
  -- slice of constant
  | .slice (.const v w) hi lo =>
    if hi < w then
      let modulus := (2 : Int) ^ w
      let unsigned := ((v % modulus) + modulus) % modulus
      let shifted := unsigned.toNat / (2 ^ lo)
      let mask := 2 ^ (hi - lo + 1) - 1
      .const (Int.ofNat (shifted &&& mask)) (hi - lo + 1)
    else .slice (.const v w) hi lo
  | e => e

/-- Optimize a single expression by resolving slice chains, folding constants,
    and propagating constant-assigned wires. -/
partial def optimizeExpr (dm : DefMap) (wm : WidthMap) : Expr → Expr
  | .ref name => .ref name  -- Note: constant propagation deferred (needs use-count guard)
  | .slice (.ref name) hi lo => foldConstants (resolveSlice dm wm name hi lo)
  | .slice e hi lo => foldConstants (.slice (optimizeExpr dm wm e) hi lo)
  | .sliceDim e hi lo => .sliceDim (optimizeExpr dm wm e) hi lo
  | .op op args => foldConstants (.op op (args.map (optimizeExpr dm wm ·)))
  | .concat args => .concat (args.map (optimizeExpr dm wm ·))
  | .index arr idx => .index (optimizeExpr dm wm arr) (optimizeExpr dm wm idx)
  | e => e

/-- Collect all reference names from an expression.

    Accumulator form: the old `flatMap`/`++` version re-copied every
    child's result list at each ancestor, i.e. O(nodes × depth) — on
    XiangShan's RenameTable/Rob (mux chains tens of thousands of nodes
    deep) this alone made lowering minutes-long.  One pass, O(nodes). -/
partial def collectExprRefsAux (acc : List String) : Expr → List String
  | .ref name => name :: acc
  | .op _ args => args.foldl collectExprRefsAux acc
  | .concat args => args.foldl collectExprRefsAux acc
  | .slice e _ _ => collectExprRefsAux acc e
  | .sliceDim e _ _ => collectExprRefsAux acc e
  | .index a i => collectExprRefsAux (collectExprRefsAux acc a) i
  | .const _ _ => acc

def collectExprRefs (e : Expr) : List String := collectExprRefsAux [] e

partial def countExprUses (e : Expr) (counts : HashMap String Nat)
    : HashMap String Nat :=
  match e with
  | .ref name => counts.insert name ((counts.getD name 0) + 1)
  | .const _ _ => counts
  | .slice inner _ _ => countExprUses inner counts
  | .sliceDim inner _ _ => countExprUses inner counts
  | .concat args => args.foldl (fun acc a => countExprUses a acc) counts
  | .op _ args => args.foldl (fun acc a => countExprUses a acc) counts
  | .index arr idx => countExprUses idx (countExprUses arr counts)

/-- Count uses of each wire across all statements -/
def countAllUses (stmts : List Stmt) : HashMap String Nat :=
  stmts.foldl (fun counts stmt =>
    match stmt with
    | .assign _ rhs => countExprUses rhs counts
    | .register _ clkName (rstName, _) input _ =>
      -- The reset AND the clock live in String fields, not Exprs — count
      -- both as uses.  A synthesized reset wire (`_no_rst = 0`) was
      -- already guarded; a DERIVED clock (`clock_falling = ~clock`,
      -- JtagTapController's negedge domain) was still dropped as dead,
      -- leaving `always_ff @(posedge clock_falling)` with no driver.
      let counts := counts.insert rstName ((counts.getD rstName 0) + 1)
      let counts := counts.insert clkName ((counts.getD clkName 0) + 1)
      countExprUses input counts
    | .memory _ _ _ clkName wa wd we ra _ _ ew er =>
      -- The memory's clock is a String field too, and the EXTRA
      -- read/write ports' expressions were not counted at all — a wire
      -- feeding only a second port looked dead.
      let counts := counts.insert clkName ((counts.getD clkName 0) + 1)
      let base := [wa, wd, we, ra]
        ++ ew.flatMap (fun (a, d, e) => [a, d, e]) ++ er.map (·.1)
      base.foldl (fun acc e => countExprUses e acc) counts
    | .inst _ _ conns =>
      conns.foldl (fun acc (_, e) => countExprUses e acc) counts
  ) {}

/-- Optimize a single statement's expressions -/
def optimizeStmt (dm : DefMap) (wm : WidthMap) : Stmt → Stmt
  | .assign lhs rhs => .assign lhs (optimizeExpr dm wm rhs)
  | .register output clock reset input initValue =>
    .register output clock reset (optimizeExpr dm wm input) initValue
  | .memory name aw dw clk wa wd we ra rd cr ew er =>
    -- extra ports must be rewritten too, or a multi-port memory silently
    -- degrades to port 0 as it passes through the optimizer
    .memory name aw dw clk
      (optimizeExpr dm wm wa) (optimizeExpr dm wm wd)
      (optimizeExpr dm wm we) (optimizeExpr dm wm ra) rd cr
      (ew.map fun (a, d, e) =>
        (optimizeExpr dm wm a, optimizeExpr dm wm d, optimizeExpr dm wm e))
      (er.map fun (a, r) => (optimizeExpr dm wm a, r))
  | .inst modName instName conns =>
    .inst modName instName (conns.map fun (p, e) => (p, optimizeExpr dm wm e))

/-- Recursively substitute inlinable references with their defining expressions.

    There is no fuel: the recursion follows `.ref` edges between wires of the
    `inlinable` set only, and `planInlining` guarantees that this set is
    acyclic and at most `maxInlineDepth` levels deep, so the recursion
    terminates and every inlinable reference is replaced by its (fully
    substituted) definition.  Callers must pass a set produced by
    `planInlining`; on an arbitrary set a combinational cycle would not
    terminate.

    `widthOfWire` is the substituted wire's DECLARED width, and it is load-
    bearing: CSim emits expressions unmasked and re-masks only at named-wire
    assignment boundaries (`self->w = (expr) & 0x7ULL`).  A wire is therefore
    a masking point, and inlining one deletes its mask.  When the declared
    width differs from the width C arithmetic naturally wraps at (32 for
    promoted narrow operands, 64 for wide storage), the value changes:
    CAVLC's 3-bit `slDec = suffixLen - 1` reads 7 as a wire but −1 → 2³²−1
    inlined, and `3 << slDec` went from 384 to garbage — every emitted
    bitstream block was wrong.  So any inlined definition whose declared
    width is not exactly 32 or 64 is re-wrapped in an explicit
    `& (2^w − 1)`, which every backend renders inline and constant-folds. -/
partial def substituteExpr (dm : DefMap) (inlinable : HashMap String Bool)
    (widthOfWire : String → Nat) : Expr → Expr
  | .ref name =>
    if inlinable.getD name false then
      match dm.get? name with
      | some defExpr =>
        let e' := substituteExpr dm inlinable widthOfWire defExpr
        let w := widthOfWire name
        let needsMask :=
          w != 32 && w != 64 && w != 0 &&
          (match e' with
           -- already-in-range shapes: a stored wire, a constant, or a
           -- low slice that is itself the mask
           | .ref _ => false
           | .const _ _ => false
           | .slice _ hi 0 => hi + 1 != w
           | _ => true)
        if needsMask && w ≤ 64 then
          .op .and [e', .const ((1 <<< w) - 1 : Int) w]
        else e'
      | none => .ref name
    else .ref name
  | .const v w => .const v w
  | .slice e hi lo => .slice (substituteExpr dm inlinable widthOfWire e) hi lo
  | .sliceDim e hi lo => .sliceDim (substituteExpr dm inlinable widthOfWire e) hi lo
  | .concat args => .concat (args.map (substituteExpr dm inlinable widthOfWire ·))
  | .op op args => .op op (args.map (substituteExpr dm inlinable widthOfWire ·))
  | .index arr idx =>
    .index (substituteExpr dm inlinable widthOfWire arr) (substituteExpr dm inlinable widthOfWire idx)

/-- Transitive closure of `next` from `seeds`.  Worklist with a visited set:
    every name is expanded at most once, so the walk terminates on any input
    and needs no step budget.  (It used to carry a `fuel` bound that had to
    be re-derived whenever a new kind of edge was added, and a bound that
    was too small silently truncated the result — pruning live registers.) -/
partial def reachClosure (next : String → List String) (seeds : List String)
    : HashMap String Bool :=
  let rec go (work : List String) (seen : HashMap String Bool) : HashMap String Bool :=
    match work with
    | [] => seen
    | w :: rest =>
      if seen.contains w then go rest seen
      else go (next w ++ rest) (seen.insert w true)
  go seeds {}

/-- Policy: how many levels of single-use wires may be folded into one
    expression.  Deeper nests make backend expressions (and the host C
    compiler's parser) blow up.  This is a size POLICY, not a correctness
    mechanism: a wire beyond the limit is simply not inlined (see
    `planInlining`), so its definition and every reference to it survive. -/
def maxInlineDepth : Nat := 100

/-- Decide which of the `candidates` (single-use wires) are inlined.

    The candidates form a forest: a single-use wire has exactly one reader,
    its parent (another candidate, or a statement that is kept).  A candidate
    is accepted when

      1. it is not on a combinational cycle (a cycle never becomes ready in
         the children-first pass below, so it is refused, not unrolled), and
      2. its nesting depth is at most `maxDepth`, where the depth is 1 for a
         wire read by a kept statement, a wire that was refused, or a wire
         outside the candidate set, and `1 + depth(parent)` when the parent is
         itself accepted.

    A refused wire keeps its assign, and its own definition is again a root
    (its children start counting from 1), so a long chain is cut every
    `maxDepth` levels counted from the reader.  This is exactly where the
    old fuel-limited substitution cut, but decided up front on the whole
    forest instead of discovered halfway through a rewrite.

    Cost: one children-first pass (Kahn's algorithm: iterative, so chains tens
    of thousands long are fine) and one parents-first pass; both linear.

    Result invariant: the accepted set is acyclic with depth ≤ `maxDepth`, so
    `substituteExpr` over it terminates and fully substitutes every accepted
    wire. -/
def planInlining (dm : DefMap) (candidates : HashMap String Bool)
    (maxDepth : Nat := maxInlineDepth) : HashMap String Bool :=
  Id.run do
    let mut pending : HashMap String Nat := {}
    let mut parent : HashMap String String := {}
    let mut ready : List String := []
    for (w, _) in candidates.toList do
      let kids := (match dm.get? w with
        | some e => collectExprRefs e
        | none => []).filter (fun k => candidates.contains k)
      pending := pending.insert w kids.length
      for k in kids do
        parent := parent.insert k w
      if kids.isEmpty then ready := w :: ready
    -- children-first order; wires on a cycle never appear
    let mut order : Array String := #[]
    while !ready.isEmpty do
      match ready with
      | [] => pure ()
      | w :: rest =>
        ready := rest
        order := order.push w
        match parent.get? w with
        | some p =>
          let n := pending.getD p 1 - 1
          pending := pending.insert p n
          if n == 0 then ready := p :: ready
        | none => pure ()
    -- parents-first: depth from the nearest kept reader
    let mut depth : HashMap String Nat := {}
    let mut accepted : HashMap String Bool := {}
    for w in order.reverse do
      let d := match parent.get? w with
        | some p => if accepted.contains p then depth.getD p 0 + 1 else 1
        | none => 1
      depth := depth.insert w d
      if d ≤ maxDepth then accepted := accepted.insert w true
    return accepted

/-- Inline single-use wires: replace references with their defining expressions
    and remove the now-dead assign statements. -/
def inlineSingleUseWires (m : Module) (body : List Stmt)
    (observableWires : Option (List String) := none)
    (protectedWires : HashMap String Bool := {}) : List Stmt × List Port :=
  let dm := buildDefMap body
  let useCounts := countAllUses body
  -- Declared widths, for the masking rule in `substituteExpr`.
  let wireWidths : HashMap String Nat :=
    (m.inputs ++ m.outputs ++ m.wires).foldl
      (fun acc p => acc.insert p.name p.ty.bitWidth) {}
  let widthOfWire := fun (n : String) => wireWidths.getD n 0

  -- Build sets of names that must NOT be inlined
  let outputSet := m.outputs.foldl (fun s p => s.insert p.name true) ({} : HashMap String Bool)
  let registerOutputs := body.foldl (fun s stmt =>
    match stmt with
    | .register output .. => s.insert output true
    | _ => s
  ) ({} : HashMap String Bool)
  -- A register's reset is referenced BY NAME (a String field, not an
  -- Expr), so `substituteExpr` can never reach it — inlining a reset
  -- wire's assign deletes its only driver (`_no_rst = 0`,
  -- `_rst_<sig>_inv = ~sig`) and the emitted Verilog fails elaboration.
  let resetNames := body.foldl (fun s stmt =>
    match stmt with
    | .register _ clkName (rstName, _) _ _ =>
      -- Clocks are String-typed like resets: a derived clock's driving
      -- assign must survive inlining too (see countAllUses).
      (s.insert rstName true).insert clkName true
    | .memory _ _ _ clkName _ _ _ _ _ _ _ _ => s.insert clkName true
    | _ => s
  ) ({} : HashMap String Bool)
  let memoryReadData := body.foldl (fun s stmt =>
    match stmt with
    | .memory _ _ _ _ _ _ _ _ rd _ _ er =>
      er.foldl (fun acc (_, r) => acc.insert r true) (s.insert rd true)
    | _ => s
  ) ({} : HashMap String Bool)
  -- Wires feeding a memory PORT must survive too, not just the read-data
  -- wire.  Inlining the write-data wire away deletes the write statement's
  -- operand and the backend then drops the write entirely: the H.264
  -- quant-roundtrip lost `if (isProcess) outMem[addr] = result`, so every
  -- negative coefficient came back unsigned (−50 read as 32717).
  --
  -- This was masked while `_gen_*` wires were unconditionally treated as
  -- observable; making observability opt-in exposed it.
  -- Transitive: `wd` is usually a wire whose own definition names further
  -- wires, and inlining ANY of them collapses the write's data cone.  Walk
  -- the assign graph to a fixed point from the port operands.
  let memoryPortRefs :=
    let assignDefs := body.foldl (fun (m : HashMap String Expr) stmt =>
      match stmt with
      | .assign lhs rhs => m.insert lhs rhs
      | _ => m) {}
    let seeds := body.foldl (fun acc stmt =>
      match stmt with
      | .memory _ _ _ _ wa wd we ra _ _ ew er =>
        acc ++ ([wa, wd, we, ra] ++ ew.flatMap (fun (a, d, e) => [a, d, e])
                  ++ er.map (·.1)).flatMap collectExprRefs
      | _ => acc) []
    reachClosure (fun w => (assignDefs.get? w |>.map collectExprRefs).getD []) seeds

  -- Width map (name → bit width) from the module's ports and wires.
  let widthOf := (m.inputs ++ m.outputs ++ m.wires).foldl
    (fun s (p : Port) => s.insert p.name p.ty.bitWidth) ({} : HashMap String Nat)

  -- Build candidate set: used exactly once, not output/register/memory-read/named
  let candidates := body.foldl (fun s stmt =>
    match stmt with
    | .assign lhs rhs =>
      -- Never inline a WIDE (>64-bit) `concat` wire.  The CSim/Verilog
      -- wide-concat emitters re-emit each argument once per 32-bit output
      -- word, so inlining a chain of single-use wide concats into one
      -- deeply-nested concat explodes emit to O(nWords^depth) (megabytes
      -- from a handful of nodes — e.g. Keccak's 1600-bit state assembly).
      -- Keeping wide concats as named wires emits each exactly once.
      -- Never inline a WIDE (>64-bit) wire whose RHS is anything but a
      -- plain ref/const.  This used to be a per-shape blacklist (wide
      -- `concat`: O(nWords^depth) emit explosion; wide `slice` with a
      -- non-zero offset: silently drops the offset), and the blacklist was
      -- incomplete: CAVLC's 160-bit tuple-output cone contains wide shapes
      -- that also mis-render when nested inside `emitExpr` (a wide value is
      -- a uint32_t ARRAY in CSim — most expression contexts cannot take one
      -- inline), and folding them corrupted the emitted bitstream on every
      -- block.  As named wires, all of these emit through the
      -- assignment-shape handlers, which are word-serial and correct.  The
      -- masking was accidental: `_gen_*` wires were unconditionally treated
      -- as JIT-observable, which pinned most wide cones by luck.
      let isWideConcat := match rhs with
        | .ref _ => false
        | .const _ _ => false
        | _ => (widthOf.getD lhs 0) > 64
      if (useCounts.getD lhs 0) == 1
        && !isWideConcat
        && !outputSet.contains lhs
        && !registerOutputs.contains lhs
        && !resetNames.contains lhs
        && !memoryReadData.contains lhs
        && !memoryPortRefs.contains lhs
        && !protectedWires.contains lhs
        && (match observableWires with
            | some ws => !ws.contains lhs
            -- No explicit list ⇒ nothing is pinned, so the optimiser is
            -- free.  This used to default to "every `_gen_*` wire is
            -- JIT-observable", which protected hundreds of wires in order to
            -- preserve the handful a driver actually samples, and blocked
            -- sub-module CSE outright (issue #107's `stateArg` shape).
            --
            -- Observability is now opt-in, via the 4-argument `#writeDesign`
            -- (`#writeDesign mod "x.sv" "x.h" observableWires`) — the form the
            -- RV32 SoC always used.  A design whose drivers read internal
            -- wires by name must declare them; see
            -- `IP/Video/H264/CAVLCSynth.lean : cavlcObservableWires`.
            | none => true)
      then s.insert lhs true
      else s
    | _ => s
  ) ({} : HashMap String Bool)

  -- Accept the candidates that can be inlined completely (acyclic, depth
  -- within policy); everything else keeps its assign.
  let inlinable := planInlining dm candidates

  -- Substitute in all statements
  let inlinedBody := body.map fun stmt =>
    match stmt with
    | .assign lhs rhs =>
      .assign lhs (substituteExpr dm inlinable widthOfWire rhs)
    | .register output clock reset input initValue =>
      .register output clock reset (substituteExpr dm inlinable widthOfWire input) initValue
    | .memory name aw dw clk wa wd we ra rd cr ew er =>
      .memory name aw dw clk
        (substituteExpr dm inlinable widthOfWire wa) (substituteExpr dm inlinable widthOfWire wd)
        (substituteExpr dm inlinable widthOfWire we) (substituteExpr dm inlinable widthOfWire ra) rd cr
        (ew.map fun (a, d, e) =>
          (substituteExpr dm inlinable widthOfWire a,
           substituteExpr dm inlinable widthOfWire d,
           substituteExpr dm inlinable widthOfWire e))
        (er.map fun (a, r) => (substituteExpr dm inlinable widthOfWire a, r))
    | .inst modName instName conns =>
      .inst modName instName (conns.map fun (p, e) => (p, substituteExpr dm inlinable widthOfWire e))

  -- Remove inlined assignments.  `planInlining` accepted only wires that
  -- `substituteExpr` replaces completely, so no reference to an accepted
  -- wire survives; `stillReferenced` is kept as a structural safety net
  -- (a surviving reference keeps its definition rather than dangling) and is
  -- asserted never to fire by the well-formedness checks in the tests.
  let stillReferenced := inlinedBody.foldl (fun (acc : HashMap String Bool) (stmt : Stmt) =>
    let es : List Expr := match stmt with
      | .assign _ rhs => [rhs]
      | .register _ _ _ input _ => [input]
      | .memory _ _ _ _ wa wd we ra _ _ ew er =>
        [wa, wd, we, ra] ++ ew.flatMap (fun (x : Expr × Expr × Expr) => [x.1, x.2.1, x.2.2]) ++
          er.map (fun (x : Expr × String) => x.1)
      | .inst _ _ conns => conns.map (·.2)
    es.foldl (fun acc e => (collectExprRefs e).foldl (fun acc r => acc.insert r true) acc) acc) {}
  let removed (name : String) : Bool :=
    inlinable.getD name false && !stillReferenced.contains name
  let filteredBody := inlinedBody.filter fun stmt =>
    match stmt with
    | .assign lhs _ => !removed lhs
    | _ => true

  -- Remove inlined wires from wire list
  let filteredWires := m.wires.filter fun w => !removed w.name

  (filteredBody, filteredWires)

/-- Propagate constant and simple-ref assignments into all uses.
    x = const → replace all refs to x with const
    x = y     → replace all refs to x with y (alias elimination)
    This runs even for _gen_ (JIT-observable) wires since they're just aliases. -/
def propagateConstants (body : List Stmt) : List Stmt :=
  -- Find wires assigned to a constant or simple ref
  let constMap := body.foldl (fun (acc : HashMap String Expr) stmt =>
    match stmt with
    | .assign lhs rhs =>
      match rhs with
      | .const _ _ => acc.insert lhs rhs
      | .ref name =>
        -- Follow chains: if name is also a const/ref, resolve
        match acc.get? name with
        | some resolved => acc.insert lhs resolved
        | none => acc.insert lhs rhs
      | _ => acc
    | _ => acc
  ) {}
  let rec substExpr : Expr → Expr
    | .ref name => match constMap.get? name with
      | some replacement => replacement
      | none => .ref name
    | .const v w => .const v w
    | .slice e hi lo => .slice (substExpr e) hi lo
    | .sliceDim e hi lo => .sliceDim (substExpr e) hi lo
    | .concat args => .concat (args.map substExpr)
    | .op op args => .op op (args.map substExpr)
    | .index arr idx => .index (substExpr arr) (substExpr idx)
  let substStmt : Stmt → Stmt
    | .assign lhs rhs => .assign lhs (substExpr rhs)
    | .register o c r input iv => .register o c r (substExpr input) iv
    | .memory n aw dw clk wa wd we ra rd cr ew er =>
      .memory n aw dw clk (substExpr wa) (substExpr wd) (substExpr we) (substExpr ra) rd cr
        (ew.map fun (a, d, e) => (substExpr a, substExpr d, substExpr e))
        (er.map fun (a, r) => (substExpr a, r))
    | .inst mn ins conns => .inst mn ins (conns.map fun (p, e) => (p, substExpr e))
  let newBody := body.map substStmt
  newBody

/-- Filter zero-bit elements out of an Expr tree.

    `lowerExpr` / `runCircuitH`-style elaborators can produce IR
    nodes that thread a `bitVector 0` "empty payload" through
    `.concat` and `.slice` chains — for instance `bundle2 X
    (Signal.pure ())` lowers to `.concat [X, <0-bit ref>]`, and
    the matching `Signal.map Prod.fst` lowers to a slice that
    discards the 0-bit tail.

    Emitting these into SystemVerilog produces invalid constructs
    like `assign x = 0'd0;` (a zero-width literal is not legal SV).
    This pass rewrites the IR so that:
      - `.const v 0` is dropped from `.concat` arg lists;
      - `.concat [x]` (after dropping zero-bit args) collapses to
        the single remaining arg;
      - `.concat []` collapses to a 1-bit zero placeholder (should
        be unreachable in practice — pruned later by DCE);
      - `.slice e hi lo` where `hi - lo + 1 == 0` is rewritten to
        a 0-bit constant (later dropped at the use site).

    Sub-expressions are rewritten recursively. -/
partial def eliminateZeroBitInExpr (wm : WidthMap) : Expr → Expr
  | .const v w => .const v w
  | .ref name => .ref name
  | .op o args => .op o (args.map (eliminateZeroBitInExpr wm))
  | .concat args =>
    let cleaned := (args.map (eliminateZeroBitInExpr wm)).filter fun a =>
      inferWidth wm a > 0
    match cleaned with
    | []  => .const 0 0       -- whole concat collapsed away
    | [x] => x
    | xs  => .concat xs
  | .slice e hi lo =>
    let e' := eliminateZeroBitInExpr wm e
    -- Two safe slice peepholes:
    --   (a) `slice X 0 0` where X is 1-bit → X
    --       (the runCircuitH `Signal.map Prod.fst` shape)
    --   (b) `slice (.op …) hi 0` where the op's inferred width
    --       matches `hi+1` → drop the slice.  This avoids
    --       emitting `(a + 1)[7:0]` to Verilog, which is a
    --       syntax error (slices may only follow identifiers,
    --       not parenthesised expressions).
    -- Wider slices over `.ref` / `.slice` are left alone — they
    -- still map to legal Verilog `name[hi:lo]` and the
    -- SoC-Verilog field indexer relies on them.
    let w := inferWidth wm e'
    match e' with
    -- A left shift is context-sized in the backends (it can grow past
    -- its operand; `inferWidth` reports only the operand's width), so the
    -- slice over it is the explicit truncation the elaborator emitted for a
    -- fixed-width shift: keep it, also for a 1-bit operand.
    | .op .shl _ => .slice e' hi lo
    | _ =>
      if hi == 0 && lo == 0 && w == 1 then e'
      else
        match e' with
        | .op _ _ =>
          if lo == 0 && w == hi + 1 then e'
          else .slice e' hi lo
        | _ => .slice e' hi lo
  | .index a i => .index (eliminateZeroBitInExpr wm a) (eliminateZeroBitInExpr wm i)
  | .sliceDim e hi lo =>
    .sliceDim (eliminateZeroBitInExpr wm e) hi lo

/-- Drop `Stmt.assign` whose LHS has zero width — these only exist as
    leftover bookkeeping from 0-bit IR construction (see
    `eliminateZeroBitInExpr`).  Other Stmt kinds are kept as is. -/
def eliminateZeroBitStmt (wm : WidthMap) : Stmt → Option Stmt
  | .assign lhs rhs =>
    if wm.getD lhs 0 == 0 then none
    else some (.assign lhs (eliminateZeroBitInExpr wm rhs))
  | .register output clk rst input init =>
    some (.register output clk rst (eliminateZeroBitInExpr wm input) init)
  | .memory name aw dw clk wa wd we ra rd cr ew er =>
    some (.memory name aw dw clk
      (eliminateZeroBitInExpr wm wa)
      (eliminateZeroBitInExpr wm wd)
      (eliminateZeroBitInExpr wm we)
      (eliminateZeroBitInExpr wm ra)
      rd cr
      (ew.map fun (a, d, e) =>
        (eliminateZeroBitInExpr wm a, eliminateZeroBitInExpr wm d,
         eliminateZeroBitInExpr wm e))
      (er.map fun (a, r) => (eliminateZeroBitInExpr wm a, r)))
  | .inst modName instName conns =>
    some (.inst modName instName
      (conns.map fun (p, e) => (p, eliminateZeroBitInExpr wm e)))

/-- Names defined by statements other than `assign` (register outputs and
    memory read-data wires) — the statements dead-code elimination keeps
    unconditionally, whose wires it must therefore keep too. -/
def statementDefinedNames (body : List Stmt) : HashMap String Bool :=
  body.foldl (fun s stmt => match stmt with
    | .register out .. => s.insert out true
    | .memory _ _ _ _ _ _ _ _ rd _ _ extraReads =>
      extraReads.foldl (fun acc (_, r) => acc.insert r true) (s.insert rd true)
    | _ => s) {}

/-- Run the 0-bit elimination pass over a module's body and wire list. -/
def eliminateZeroBits (m : Module) : Module :=
  let wm := buildWidthMap m
  let body' := m.body.filterMap (eliminateZeroBitStmt wm)
  let wires' := m.wires.filter (·.ty.bitWidth > 0)
  { m with body := body', wires := wires' }

/-- Structural hash of an IR expression.  Only a hash BUCKET: every cache keyed
    by it (`VNKey`, `InstKey`) compares the full expression with `BEq` on a
    hit, so a collision costs a comparison and can never merge two different
    expressions (the failure mode of issue #228's `Expr.hash`-keyed caches). -/
partial def hashExpr : Expr → UInt64
  | .const v w => mixHash 1 (mixHash (hash v) (hash w))
  | .ref n => mixHash 2 (hash n)
  | .op o args => args.foldl (fun h a => mixHash h (hashExpr a)) (mixHash 3 (hash (toString o)))
  | .concat args => args.foldl (fun h a => mixHash h (hashExpr a)) 4
  | .slice e hi lo => mixHash (mixHash (mixHash 5 (hashExpr e)) (hash hi)) (hash lo)
  | .sliceDim e _ _ => mixHash 6 (hashExpr e)
  | .index a i => mixHash (mixHash 7 (hashExpr a)) (hashExpr i)

/-- Value-numbering key of an assign: destination width and the full rhs. -/
structure VNKey where
  width : Nat
  rhs : Expr
  deriving BEq

instance : Hashable VNKey := ⟨fun k => mixHash (hash k.width) (hashExpr k.rhs)⟩

/-- Key of an instance for duplicate merging: module and input connections. -/
structure InstKey where
  modName : String
  conns : List (String × Expr)
  deriving BEq

instance : Hashable InstKey where
  hash k := k.conns.foldl (fun h (p, e) => mixHash (mixHash h (hash p)) (hashExpr e)) (hash k.modName)

/-- Resolve a wire name through the CSE substitution map, following
    chains (`w2 → w1 → w0`).  Chains are acyclic by construction —
    a wire only enters the map when its defining statement is
    dropped, and the representative's statement is always kept —
    so plain recursion terminates. -/
partial def resolveSubst (subst : HashMap String String) (w : String) : String :=
  match subst.get? w with
  | some w' => if w' == w then w else resolveSubst subst w'
  | none => w

/-- Rewrite every wire reference through the CSE substitution map. -/
partial def renameRefs (subst : HashMap String String) : Expr → Expr
  | .ref name => .ref (resolveSubst subst name)
  | .op o args => .op o (args.map (renameRefs subst))
  | .concat args => .concat (args.map (renameRefs subst))
  | .slice e hi lo => .slice (renameRefs subst e) hi lo
  | .sliceDim e hi lo => .sliceDim (renameRefs subst e) hi lo
  | .index a i => .index (renameRefs subst a) (renameRefs subst i)
  | e => e

/-- Apply `f` to every expression embedded in a statement. -/
def mapStmtExprs (f : Expr → Expr) : Stmt → Stmt
  | .assign lhs rhs => .assign lhs (f rhs)
  | .register out clk rst input init => .register out clk rst (f input) init
  | .memory name aw dw clk wa wd we ra rd cr ew er =>
      .memory name aw dw clk (f wa) (f wd) (f we) (f ra) rd cr
        (ew.map fun (a, d, e) => (f a, f d, f e))
        (er.map fun (a, r) => (f a, r))
  | .inst mn inm conns => .inst mn inm (conns.map fun (p, e) => (p, f e))

/-- Phase 0.6: cross-wire common-subexpression elimination +
    duplicate sub-module instance merging (Issue #107).

    The synth elaborator re-walks the circuit body once per register
    next-state leaf; wires derived from `let`/loop-bound state come
    out under fresh names per walk (`_gen_x`, `_gen_x_1`, …) even
    though they compute identical expressions over identical base
    wires, and each walk re-emits the sub-module instances fed by
    those wires — E = I·(D+1) instances instead of I.  The Lean-side
    caches can't see through the fresh fvars, but at the IR level
    everything is canonical: the clones are literally `assign x_1 =
    <same rhs>` and `inst … (<same input connections>)`.

    Value-number assigns by their (substitution-rewritten) rhs; when
    a later assign duplicates an earlier one, drop it and alias its
    lhs to the representative.  Merge instances of the same module
    whose *input* connections are identical, aliasing their output
    wires.  A connection `.ref w` where `w` is not driven by any
    non-instance statement (and is not a module input) is an output
    of that instance — no cross-module port-direction table needed.

    Merging stateful instances is sound: same module + same inputs +
    same clock/reset ⇒ same state trajectory ⇒ same outputs, which
    is exactly the denotation Sparkle's pure semantics assigns to
    structurally identical calls.  (This is the fold yosys's
    `opt_merge` refuses to do because it would need sequential
    equivalence checking; here it is correct by construction.)

    `protectedWire` (module outputs + observable waveform taps)
    never gets aliased away.  Iterates to a fixpoint because folding
    one layer of duplicates makes the next layer's keys equal. -/
def cseAndMergeInstances (m : Module) (body0 : List Stmt)
    (protectedWire : String → Bool) : List Stmt :=
  Id.run do
    -- Widths, for the value-numbering key below.
    let wireW : Std.HashMap String Nat :=
      (m.inputs ++ m.outputs ++ m.wires).foldl
        (fun acc p => acc.insert p.name p.ty.bitWidth) {}
    -- Register resets and clocks and memory clocks are String fields,
    -- which `renameRefs` never rewrites.  Dropping such a wire as a
    -- duplicate would leave the field naming a wire with no driver (a
    -- synthesized `_no_rst = 0` merged into any other 1-bit zero assign:
    -- CSim then read an uninitialised local as the register's reset).
    let nameFieldUses : HashMap String Bool := body0.foldl (fun acc s =>
      match s with
      | .register _ clk (rst, _) _ _ => (acc.insert clk true).insert rst true
      | .memory _ _ _ clk .. => acc.insert clk true
      | _ => acc) {}
    let protectedWire := fun (w : String) =>
      protectedWire w || nameFieldUses.contains w
    let mut body := body0
    for _ in [:16] do
      -- Wires driven by a non-instance statement or module input.
      -- Instance connections referencing anything else are that
      -- instance's outputs.
      let mut drivenElsewhere : HashMap String Bool := {}
      for p in m.inputs do
        drivenElsewhere := drivenElsewhere.insert p.name true
      for s in body do
        match s with
        | .assign lhs _ => drivenElsewhere := drivenElsewhere.insert lhs true
        | .register out _ _ _ _ => drivenElsewhere := drivenElsewhere.insert out true
        | .memory _ _ _ _ _ _ _ _ rd _ _ er =>
          drivenElsewhere := er.foldl (fun acc (_, r) => acc.insert r true)
            (drivenElsewhere.insert rd true)
        | .inst _ _ _ => pure ()
      -- A wire connected to MORE THAN ONE instance cannot be treated as
      -- "this instance's output": it may be another instance's output
      -- feeding this one's INPUT (XiangShan MulModuleS0: PPGen's
      -- `io_in_code(_booth4_N_io_out)` comes from a Booth4 — the old
      -- rule dropped it from the merge key, all 16 PPGens looked
      -- identical, and their Booth4 codes were aliased to one).
      let mut instConnCount : HashMap String Nat := {}
      for s in body do
        match s with
        | .inst _ _ conns =>
          for (_, e) in conns do
            match e with
            | .ref w => instConnCount := instConnCount.insert w ((instConnCount.getD w 0) + 1)
            | _ => pure ()
        | _ => pure ()
      let isInstOutput : HashMap String String → (String × Expr) → Bool :=
        fun subst (_, e) =>
          match e with
          | .ref w =>
            let w' := resolveSubst subst w
            !drivenElsewhere.contains w' && instConnCount.getD w 0 ≤ 1
          | _ => false
      let mut subst : HashMap String String := {}
      let mut assignVN : HashMap VNKey String := {}
      let mut instVN : HashMap InstKey (List (String × Expr)) := {}
      let mut kept : List Stmt := []
      let mut dropped := 0
      for s0 in body do
        let s := mapStmtExprs (renameRefs subst) s0
        match s with
        | .assign lhs rhs =>
          -- The value-numbering key MUST include the destination width.  An
          -- `assign` truncates its RHS to the wire's declared width, so two
          -- assigns with the same RHS text but different widths compute
          -- different values — `a16 = x + y` masks to 16 bits where
          -- `a32 = x + y` does not.  Keying on the RHS alone folded exactly
          -- such pairs in the H.264 CAVLC encoder (narrow counters share
          -- their RHS shape with wider datapath adds), and every reader of
          -- the narrow wire then saw the unmasked value: the emitted
          -- bitstream had bitPos 73 where the reference said 32.
          let vnKey : VNKey := ⟨wireW.getD lhs 0, rhs⟩
          match assignVN.get? vnKey with
          | some rep =>
            if rep != lhs && !protectedWire lhs then
              subst := subst.insert lhs rep
              dropped := dropped + 1
            else
              kept := s :: kept
          | none =>
            assignVN := assignVN.insert vnKey lhs
            kept := s :: kept
        | .inst modName _ conns =>
          let inputConns := conns.filter (fun c => !isInstOutput subst c)
          let key : InstKey := ⟨modName, inputConns⟩
          match instVN.get? key with
          | some repConns =>
            -- Alias every output wire to the representative's; bail
            -- out (keep the duplicate) if any output is protected or
            -- shaped unexpectedly.
            let mut mergeable := true
            let mut aliases : List (String × String) := []
            for (p, e) in conns do
              if isInstOutput subst (p, e) then
                match e, repConns.find? (fun pc => pc.1 == p) with
                | .ref w, some (_, .ref repW) =>
                  if protectedWire w then mergeable := false
                  else aliases := (w, repW) :: aliases
                | _, _ => mergeable := false
            if mergeable then
              for (w, repW) in aliases do
                subst := subst.insert w repW
              dropped := dropped + 1
            else
              kept := s :: kept
          | none =>
            instVN := instVN.insert key conns
            kept := s :: kept
        | _ => kept := s :: kept
      -- Final rewrite with the complete substitution: statements kept
      -- early in the pass may reference wires whose duplicate-drop
      -- happened later (backward references through loop wires).
      body := kept.reverse.map (mapStmtExprs (renameRefs subst))
      if dropped == 0 then
        break
    return body


/-- Optimize a module: strip zero-bit shapes, eliminate concat/slice
    chains, then remove dead code.

    `optimizeModuleM` is the single implementation.  After every phase it
    calls `hook phaseName moduleSoFar`, which lets a caller check an
    invariant on each intermediate module (see `Sparkle.IR.Audit`: IR
    well-formedness after every pass) and abort in its own monad.  The plain
    `optimizeModule` runs it in `Id` with a no-op hook.  Intermediate modules
    that carry the phase's body but not a refreshed wire list reuse the wire
    list of the previous phase. -/
def optimizeModuleM {M : Type → Type} [Monad M] (hook : String → Module → M Unit)
    (m : Module) (observableWires : Option (List String) := none) : M Module := do
  if m.isPrimitive then return m
  else
    hook "input" m
    -- Phase -1: strip 0-bit wires and the constants/slices/concats that
    -- only existed to carry them.  Must run before the other passes so
    -- they don't get a chance to canonicalise the broken shapes.
    let m := eliminateZeroBits m
    hook "eliminateZeroBits" m
    let wm := buildWidthMap m
    -- Collect wires directly referenced by register inputs (before any optimization).
    -- These must not be inlined away, because CppSim's evalTick generates
    -- them as local variables in the combinational section.
    let registerInputWires := m.body.foldl (fun (s : HashMap String Bool) stmt =>
      match stmt with
      | .register _ _ _ input _ =>
        (collectExprRefs input).foldl (fun acc r => acc.insert r true) s
      | _ => s
    ) {}

    -- Phase 0: Constant and alias propagation
    -- Only propagate constants and aliases to wires that are NOT register outputs.
    -- Register outputs change every cycle and must not be treated as constants.
    let constPropBody := propagateConstants m.body
    hook "propagateConstants" { m with body := constPropBody }

    -- Phase 0.5: Remove duplicate and identity assigns.
    -- SSA lowering can produce identical assigns from case/if branches,
    -- and identity assigns (x = x) from output reg declarations.
    -- Single forward pass: for each `.assign lhs rhs`, drop it if it is
    -- either (a) an identity assign `x = ref x`, or (b) an identical repeat
    -- of an earlier assign to the same lhs. Non-assign statements and
    -- assigns with a NEW rhs for an existing lhs are kept verbatim (the
    -- latter should not arise in well-formed SSA, but we preserve it to
    -- avoid silently dropping the later write).
    let dedupBody := Id.run do
      let mut seen : HashMap String Expr := {}
      let mut result : List Stmt := []
      for s in constPropBody do
        match s with
        | .assign lhs rhs =>
          let isIdentity := match rhs with | .ref name => name == lhs | _ => false
          if isIdentity then
            pure ()  -- drop
          else match seen.get? lhs with
          | some prevRhs =>
            if prevRhs == rhs then
              pure ()  -- identical duplicate → drop
            else
              seen := seen.insert lhs rhs  -- different rhs: record new, keep stmt
              result := result ++ [s]
          | none =>
            seen := seen.insert lhs rhs
            result := result ++ [s]
        | _ => result := result ++ [s]
      result
    hook "dedupAssigns" { m with body := dedupBody }

    -- Phase 0.6: cross-wire CSE + duplicate instance merge (Issue
    -- #107 — the elaborator's per-register-leaf re-walks duplicate
    -- whole logic cones and the sub-module instances they feed).
    let outputSet0 := m.outputs.foldl (fun s p => s.insert p.name true)
      ({} : HashMap String Bool)
    let protectedWire := fun (w : String) =>
      outputSet0.contains w ||
      (match observableWires with
       | some ws => ws.contains w
       -- Match Phase 3 (see the note there): observability is opt-in.
       | none => false)
    let cseBody := cseAndMergeInstances m dedupBody protectedWire
    hook "cseAndMergeInstances" { m with body := cseBody }
    -- Rebuild the def-map: CSE renamed references, and Phase 1's
    -- slice-of-concat resolution must not chase stale entries that
    -- mention dropped wires.
    let dm := buildDefMap cseBody

    -- Phase 1: Replace slice-of-concat with direct references
    let optimizedBody := cseBody.map (optimizeStmt dm wm)
    hook "resolveSlices" { m with body := optimizedBody }

    -- Phase 2: Dead code elimination.  Observable wires (read BY NAME at
    -- runtime through `JIT.resolveWires`, e.g. `_gen_done`,
    -- `_gen_trap_taken`) count as used: once constant/alias propagation
    -- has redirected every reference to an alias's target, the alias has
    -- zero uses but must still exist under its own name.
    let useCounts := countAllUses optimizedBody
    let outputSet := m.outputs.foldl (fun s p => s.insert p.name true) ({} : HashMap String Bool)
    let observableSet : HashMap String Bool :=
      (observableWires.getD []).foldl (fun s w => s.insert w true) {}
    let keepName := fun (w : String) => outputSet.contains w || observableSet.contains w

    let prunedBody := optimizedBody.filter fun stmt =>
      match stmt with
      | .assign lhs _ =>
        keepName lhs || (useCounts.getD lhs 0) > 0
      | _ => true

    -- Registers and memories survive this phase (`| _ => true` above), so
    -- their output wires must too, even when nothing reads them: an unread
    -- register kept its `always_ff` but lost its declaration (VexRiscv's
    -- DataCache `tagsWriteLastCmd_*`), and iverilog rejected the result.
    -- Phase 4.5 drops dead registers together with their wires.
    let stmtDefined := statementDefinedNames optimizedBody
    let prunedWires := m.wires.filter fun w =>
      (useCounts.getD w.name 0) > 0 || keepName w.name ||
        stmtDefined.contains w.name

    let m2 := { m with body := prunedBody, wires := prunedWires }
    hook "deadCode" m2

    -- Phase 3: Single-use wire inlining
    let (inlinedBody, inlinedWires) := inlineSingleUseWires m2 m2.body observableWires registerInputWires
    hook "inlineSingleUseWires" { m with body := inlinedBody, wires := inlinedWires }

    -- Phase 4: Dead code elimination (again, to catch newly-dead wires)
    let useCounts2 := countAllUses inlinedBody
    let finalBody := inlinedBody.filter fun stmt =>
      match stmt with
      | .assign lhs _ =>
        keepName lhs || (useCounts2.getD lhs 0) > 0
      | _ => true

    let stmtDefined2 := statementDefinedNames finalBody
    let finalWires := inlinedWires.filter fun w =>
      (useCounts2.getD w.name 0) > 0 || keepName w.name ||
        stmtDefined2.contains w.name

    -- Phase 4.5: prune registers (and instances) unreachable from the
    -- module's outputs.
    --
    -- Phases 2 and 4 only filter `.assign`; `| _ => true` keeps every
    -- `.register` unconditionally.  A plain use-count cannot do better,
    -- because a dead register *bank* is self-referential: each register's
    -- input mentions its siblings, so all of them show a nonzero count
    -- while the bank as a whole feeds nothing observable.
    --
    -- This is exactly how a duplicated sub-engine survived: the second copy
    -- of `dividerQ`'s 5 registers fed only a `packRegister` concat chain
    -- that nothing read.  Reachability from the outputs is the only
    -- analysis that removes it, and it is what takes `regDependentEngine`
    -- from 15 registers to 9 and `tvkTop` from 22 to 16.
    --
    -- Fixed point from the output set, following refs through assigns,
    -- register inputs, memory ports and instance connections.  Instances
    -- are kept when ANY of their connected wires is live: a connection can
    -- be an input being driven, so an instance is only dead when it is
    -- wholly disconnected from the live set.
    let assignDefs : HashMap String Expr := finalBody.foldl (fun s stmt =>
      match stmt with
      | .assign lhs rhs => s.insert lhs rhs
      | _ => s) {}
    let regInputs : HashMap String Expr := finalBody.foldl (fun s stmt =>
      match stmt with
      | .register out _ _ input _ => s.insert out input
      | _ => s) {}
    -- The reset is a String field, invisible to `collectExprRefs`; a live
    -- register must keep its reset wire (and that wire's driving assign)
    -- live, or Phase 5's width-map rebuild drops the assign and the
    -- emitted Verilog references an undeclared wire.
    let regResets : HashMap String String := finalBody.foldl (fun s stmt =>
      match stmt with
      | .register out _ (rstName, _) _ _ => s.insert out rstName
      | _ => s) {}
    -- Clocks are String-typed exactly like resets, so a DERIVED clock
    -- (`clock_falling = ~clock`, JtagTapController's negedge domain) was
    -- invisible to this walk and its driving assign was pruned — the
    -- emitted `always_ff @(posedge clock_falling)` referenced an
    -- undeclared wire.
    let regClocks : HashMap String String := finalBody.foldl (fun s stmt =>
      match stmt with
      | .register out clkName _ _ _ => s.insert out clkName
      | _ => s) {}
    let seeds : List String :=
      m.outputs.map (·.name) ++
      -- Wires the caller has declared observable are roots too.  `#sim`
      -- passes the JIT's probe list here, and those wires are read BY NAME
      -- at runtime (`JIT.resolveWires`) rather than through a port — so
      -- reachability cannot see the use and would prune them.  The RV32 SoC
      -- oracle test reads `_gen_trap_taken` exactly this way.
      (observableWires.getD []) ++
      finalBody.foldl (fun acc stmt =>
        match stmt with
        -- memory writes and instance ports are observable side effects
        | .memory _ _ _ clk wa wd we ra _ _ ew er =>
          acc ++ clk :: ([wa, wd, we, ra] ++ ew.flatMap (fun (a, d, e) => [a, d, e])
                          ++ er.map (·.1)).flatMap collectExprRefs
        | .inst _ _ conns => acc ++ conns.flatMap (fun (_, e) => collectExprRefs e)
        | _ => acc) []
    let liveSet := reachClosure (fun w =>
        (assignDefs.get? w |>.map collectExprRefs |>.getD []) ++
        (regInputs.get? w |>.map collectExprRefs |>.getD []) ++
        (regResets.get? w |>.map ([·]) |>.getD []) ++
        (regClocks.get? w |>.map ([·]) |>.getD [])) seeds
    -- Prune assigns together with the registers: the wire list is cut to the
    -- live set just below, so an assign left behind would name an undeclared
    -- wire (its only reader was a dead register).  An assign whose lhs is not
    -- live is read by nothing live and is not an output/observable.
    let reachableBody := finalBody.filter fun stmt =>
      match stmt with
      | .register out .. => liveSet.contains out
      | .assign lhs _ => liveSet.contains lhs || keepName lhs
      | _ => true
    -- A surviving register or memory keeps the wire it drives declared even
    -- when nothing reads it: an unread memory read port (`_gen_<mem>_rdata`)
    -- used to lose its declaration here while the memory statement that
    -- assigns it stayed, so the emitted SystemVerilog assigned an undeclared
    -- name.  (Found by the per-phase well-formedness check on the H.264
    -- designs.)
    let keptDriven := statementDefinedNames reachableBody
    let reachableWires := finalWires.filter fun w =>
      liveSet.contains w.name || outputSet.contains w.name || keptDriven.contains w.name
    -- Only adopt the pruned body if it still drives every output.  A
    -- reachability bug that drops a live register would otherwise silently
    -- produce a module with undriven outputs; keeping the unpruned body in
    -- that case makes this pass fail safe (bigger, never wrong).
    let drivenAfter : HashMap String Bool := reachableBody.foldl (fun s stmt =>
      match stmt with
      | .assign lhs _ => s.insert lhs true
      | .register out .. => s.insert out true
      | .memory _ _ _ _ _ _ _ _ rd _ _ er =>
          er.foldl (fun acc (_, r) => acc.insert r true) (s.insert rd true)
      | .inst _ _ conns => conns.foldl (fun acc (_, e) =>
          match e with | .ref r => acc.insert r true | _ => acc) s) {}
    let allOutputsDriven := m.outputs.all fun p => drivenAfter.contains p.name
    let (finalBody, finalWires) :=
      if allOutputsDriven then (reachableBody, reachableWires)
      else (finalBody, finalWires)

    -- Phase 5: re-run the 0-bit / slice-of-op peephole.  Phase 3's
    -- single-use inlining can turn a `slice (.ref X) hi lo` into a
    -- `slice (.op …) hi lo` if X was an op-defining assign.  Emitting
    -- that to Verilog produces `(a + 1)[7:0]`, which is a syntax
    -- error.  Run the peephole again on the post-inline body.
    hook "reachability" { m with body := finalBody, wires := finalWires }
    let finalM := { m with body := finalBody, wires := finalWires }
    let result := eliminateZeroBits finalM
    hook "eliminateZeroBits(final)" result
    return result

/-- Optimize a module (no per-phase hook). -/
def optimizeModule (m : Module)
    (observableWires : Option (List String) := none) : Module :=
  Id.run (optimizeModuleM (fun _ _ => pure ()) m observableWires)

/-- Optimize all modules in a design -/
def optimizeDesign (d : Design)
    (observableWires : Option (List String) := none) : Design :=
  { d with modules := d.modules.map (optimizeModule · observableWires) }

end Sparkle.IR.Optimize
