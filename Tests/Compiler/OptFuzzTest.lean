/-
  Randomized soundness check of `optimizeModule`.

  For many seeded, randomly generated IR modules (single-use chains, shared
  wires, muxes, slices, concats, registers, constants, aliases, duplicates,
  wide wires) the test requires, per module:

    1. the generated module is well-formed (so the generator is sound);
    2. after EVERY optimizer phase the module is still well-formed
       (`Sparkle.IR.Audit.optimizeChecked`: all names declared, one driver
       per wire, outputs driven, slice ranges inside operands, operator
       arities, no combinational cycle);
    3. the optimized module is cycle-equivalent to the unoptimized one on
       seeded pseudo-random stimulus (`Sparkle.IR.Audit.checkEquivalent`).

  Everything is synthetic and seeded: the stimulus and the modules are pure
  functions of the integer seeds printed on failure.
-/
import Sparkle.IR.Audit

namespace Sparkle.Tests.Compiler.OptFuzz

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Audit

/-- Tiny seeded generator state. -/
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Rng × Nat :=
  let s := splitmix g.s
  (⟨s⟩, (s >>> 11).toNat)

/-- Uniform-ish value in `[0, n)` (`n > 0`). -/
def Rng.below (g : Rng) (n : Nat) : Rng × Nat :=
  let (g, v) := g.next
  (g, v % n)

abbrev G := StateM Rng

instance : Inhabited Operator := ⟨.and⟩

def below (n : Nat) : G Nat := modifyGet fun g => let (g', v) := g.below n; (v, g')

def pick {α} [Inhabited α] (xs : List α) : G α := do
  let i ← below xs.length
  return xs[i]!

/-- Names with widths available to read. -/
abbrev Pool := List (String × Nat)

def widths : List Nat := [1, 2, 3, 4, 8, 16, 32, 65]

/-- An expression of exactly width `w`. -/
partial def genExpr (pool : Pool) (w : Nat) (depth : Nat) : G Expr := do
  let same := pool.filter (·.2 == w)
  let wider := pool.filter (·.2 > w)
  let kind ← below (if depth == 0 then 4 else 14)
  match kind with
  | 0 | 1 =>
    if same.isEmpty then
      return .const (Int.ofNat ((← below (2 ^ min w 20)))) w
    else return .ref (← pick same).1
  | 2 => return .const (Int.ofNat ((← below (2 ^ min w 20)))) w
  | 3 =>
    if wider.isEmpty then
      return .const (Int.ofNat ((← below (2 ^ min w 20)))) w
    else
      let (n, wn) ← pick wider
      let lo ← below (wn - w + 1)
      return .slice (.ref n) (lo + w - 1) lo
  | 4 | 5 | 6 =>
    let op ← pick [Operator.and, .or, .xor, .add, .sub]
    return .op op [← genExpr pool w (depth - 1), ← genExpr pool w (depth - 1)]
  | 7 => return .op .not [← genExpr pool w (depth - 1)]
  | 8 | 9 =>
    return .op .mux [← genExpr pool 1 (depth - 1), ← genExpr pool w (depth - 1),
                     ← genExpr pool w (depth - 1)]
  | 10 =>
    -- slice of a larger expression
    let extra ← pick [1, 2, 5]
    let lo ← below (extra + 1)
    let inner ← genExpr pool (w + extra) (depth - 1)
    return .slice inner (lo + w - 1) lo
  | 11 =>
    if w < 2 then return .ref (← pick (if same.isEmpty then [("rst", 1)] else same)).1
    else
      let w1 ← (do let v ← below (w - 1); pure (v + 1))
      return .concat [← genExpr pool w1 (depth - 1), ← genExpr pool (w - w1) (depth - 1)]
  | 12 =>
    if w == 1 then
      let ow ← pick [2, 4, 8]
      let op ← pick [Operator.eq, .lt_u, .le_u, .gt_u, .ge_u, .lt_s]
      return .op op [← genExpr pool ow (depth - 1), ← genExpr pool ow (depth - 1)]
    else return .op .not [← genExpr pool w (depth - 1)]
  | _ =>
    -- shift by a small constant of the value's own width.  (A narrower value
    -- shifted by a wider amount is width-ambiguous between the Verilog
    -- self-determined rule that `foldConstants` applies and the proof-facing
    -- `Semantics.widthOf` that the simulation uses; the generator stays out
    -- of that corner.)
    let amt ← below (min 4 (2 ^ w))
    let op ← pick [Operator.shl, .shr]
    return .op op [← genExpr pool w (depth - 1), .const (Int.ofNat amt) w]

/-- A seeded random module.  `chainLen` adds a single-use XOR chain of that
    length (crossing the inliner's depth policy when large). -/
def genModule (seed chainLen : Nat) : Module :=
  let act : G Module := do
    let nIn ← (do let v ← below 3; pure (v + 2))
    let mut inputs : List Port := [⟨"clk", .bit⟩, ⟨"rst", .bit⟩]
    let mut pool : Pool := [("rst", 1)]
    for i in [0:nIn] do
      let w ← pick widths
      inputs := inputs ++ [⟨s!"in{i}", .bitVector w⟩]
      pool := pool ++ [(s!"in{i}", w)]
    -- registers (outputs visible to wires; next state generated last)
    let nReg ← below 4
    let mut regs : List (String × Nat) := []
    for i in [0:nReg] do
      let w ← pick widths
      regs := regs ++ [(s!"r{i}", w)]
    pool := pool ++ regs
    -- combinational wires
    let nWire ← (do let v ← below 14; pure (v + 3))
    let mut body : List Stmt := []
    let mut wires : List Port := regs.map fun (n, w) => ⟨n, .bitVector w⟩
    for i in [0:nWire] do
      let w ← pick widths
      let name := s!"w{i}"
      let shape ← below 8
      let rhs ←
        if shape == 0 && !pool.isEmpty then
          -- plain alias of a same-width signal, else a constant
          let same := pool.filter (·.2 == w)
          if same.isEmpty then pure (Expr.const 0 w) else pure (Expr.ref (← pick same).1)
        else if shape == 1 then pure (Expr.const (Int.ofNat (← below 200)) w)
        else genExpr pool w 3
      body := body ++ [.assign name rhs]
      wires := wires ++ [⟨name, .bitVector w⟩]
      pool := pool ++ [(name, w)]
    -- optional single-use XOR chain over the 8-bit input `ck`
    if chainLen > 0 then
      inputs := inputs ++ [⟨"ck", .bitVector 8⟩]
      body := body ++ [.assign "c_0" (.ref "ck")]
      wires := wires ++ [⟨"c_0", .bitVector 8⟩]
      for k in [1:chainLen] do
        let other := if k % 2 == 0 then Expr.const (Int.ofNat (k % 251)) 8 else Expr.ref "ck"
        body := body ++ [.assign s!"c_{k}" (.op .xor [.ref s!"c_{k-1}", other])]
        wires := wires ++ [⟨s!"c_{k}", .bitVector 8⟩]
    -- registers' next-state
    for (n, w) in regs do
      body := body ++ [.register n "clk" ("rst", .synchronous) (← genExpr pool w 3)
        (Int.ofNat (← below (2 ^ min w 4)))]
    -- outputs
    let mut outs : List Port := []
    for i in [0:3] do
      if chainLen > 0 && i == 0 then
        outs := outs ++ [⟨"o0", .bitVector 8⟩]
        body := body ++ [.assign "o0" (.ref s!"c_{chainLen - 1}")]
      else
        let w ← pick widths
        outs := outs ++ [⟨s!"o{i}", .bitVector w⟩]
        body := body ++ [.assign s!"o{i}" (← genExpr pool w 3)]
    return { name := s!"fuzz_{seed}_{chainLen}", inputs := inputs, outputs := outs
             wires := wires, body := body }
  (act.run ⟨UInt64.ofNat (seed * 2654435761 + 12345)⟩).1

/-- Directed case found by the per-phase check on the H.264 designs: a memory
    whose read data nobody reads.  The memory statement stays, so the wire it
    drives must stay declared. -/
def unreadMemoryModule : Module :=
  let w8 := HWType.bitVector 8
  { name := "unread_mem"
    inputs := [⟨"clk", .bit⟩, ⟨"a", .bitVector 4⟩, ⟨"d", w8⟩, ⟨"we", .bit⟩]
    outputs := [⟨"o", w8⟩]
    wires := [⟨"m_rdata", w8⟩]
    body := [ .memory "m" 4 8 "clk" (.ref "a") (.ref "d") (.ref "we") (.ref "a") "m_rdata" false [] []
            , .assign "o" (.ref "d") ] }

def main : IO UInt32 := do
  let mem := wellFormed (Sparkle.IR.Optimize.optimizeModule unreadMemoryModule)
  IO.println s!"  {if mem.isEmpty then "✓" else "✗"} unread memory read port stays declared {mem}"
  IO.println "=== optimizeModule: seeded random IR, well-formedness per phase + simulation equivalence ==="
  let mut bad := if mem.isEmpty then 0 else 1
  let mut checked := 0
  let mut skipped := 0
  for seed in [0:400] do
    let chain := if seed % 25 == 0 then 140 else 0
    let m := genModule seed chain
    let wf := wellFormed m
    unless wf.isEmpty do
      IO.println s!"  ✗ seed {seed}: generator produced an ill-formed module: {wf.take 3}"
      bad := bad + 1
      continue
    let a := auditModule m
    match a.failure, a.eq with
    | some e, _ =>
      IO.println s!"  ✗ seed {seed}: {e}"
      bad := bad + 1
    | none, .mismatch d =>
      IO.println s!"  ✗ seed {seed}: {d}"
      bad := bad + 1
      if bad ≤ 2 then
        -- show the first failures' before/after IR so a mismatch is debuggable from CI logs
        IO.println "    --- before"
        for st in m.body do IO.println s!"    {st}"
        IO.println "    --- after"
        for st in (Sparkle.IR.Optimize.optimizeModule m).body do IO.println s!"    {st}"
        IO.println s!"    widths: {(m.inputs ++ m.outputs ++ m.wires).map (fun p => (p.name, p.ty.bitWidth))}"
    | none, .skipped why =>
      skipped := skipped + 1
      IO.println s!"  - seed {seed}: skipped ({why})"
    | none, .equal .. => checked := checked + 1
  IO.println s!"  modules {400}: equivalent {checked}, skipped {skipped}, failing {bad}"
  -- every generated module must be checked: an unexpected skip means the
  -- simulator no longer covers the generator's fragment
  if checked != 400 || skipped != 0 then
    IO.println s!"  ✗ expected checked=400 skipped=0, got checked={checked} skipped={skipped}"
    bad := bad + 1
  IO.println (if bad == 0 then "ALL PASS" else "FAIL")
  return (if bad == 0 then 0 else 1)

end Sparkle.Tests.Compiler.OptFuzz
