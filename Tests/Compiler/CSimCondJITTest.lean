/-
  CSimCondJITTest — the C backend's decision trees must test a condition
  at its own width and group `b` / `!b` only when they are exclusive.

  Built directly in IR (no SV front end), emitted with `toCJIT` in both
  configurations (default `eval` + `tick`, and `fusedLocalWires := true`,
  whose `eval_tick` writes registers in place and clusters their tests),
  compiled with cc -O2, and compared cycle by cycle with values computed
  here in Lean.

  * Width of a condition.  `c = x + y` at 4 bits is 0 for x = 15, y = 1,
    but the C scalar holds 16.  The registers `ra` (a one-arm chain),
    `rh` (a chain that holds) and the wire `oa` select on `c`.
    Control: the same shapes on a 1-bit input `b1`.
  * Exclusive tests.  `r = b2 ? 1 : r` and `s = ~b2 ? 2 : s` with a 2-bit
    `b2 = 1`: `~b2 = 2` is also non-zero, so BOTH registers update.
    Grouped as `if (b2) … else …` one of them was lost.
    Control: the same on the 1-bit `b1`, where exactly one updates.
  * Memory ports.  Four 4×4-bit memories, each with one port expression
    that wraps at its width: the write enable `s + t` (2 bits), the write
    address `p + q`, the write data `d + d` (4 bits), and a synchronous
    read address `p + q`.  The other ports are plain inputs (`ra`, `d`,
    the 1-bit `w1`).  Four write cycles, then four read cycles whose
    outputs are compared.

  Exit 0 on success.   Run:  lake exe csim-cond-jit-test
-/

import Sparkle.Backend.CSim
import Sparkle.Core.JIT
import Sparkle.IR.AST
import Sparkle.IR.Type

open Sparkle.IR.AST
open Sparkle.IR.Type
open Sparkle.Core.JIT

namespace Sparkle.Test.CSimCondJIT

private def bv (w : Nat) : HWType := .bitVector w

private def reg (o : String) (input : Expr) : Stmt :=
  .register o "clk" ("_no_rst", .synchronous) input 0

/-- A register without a reset: its reset name is no signal of the module,
    so the backend adds no reset arm and its chain's own test leads.  Only
    then do two registers' leading tests (`b2`, `~b2`) meet in one group. -/
private def regNoRst (o : String) (input : Expr) : Stmt :=
  .register o "clk" ("no_such_reset", .synchronous) input 0

/-- Outputs in port order. -/
def outs : List String :=
  ["o_ra", "o_rh", "o_oa", "o_ra1", "o_rh1", "o_r", "o_s", "o_r1", "o_s1"]

def condModule : Module :=
  let x := Expr.ref "x"; let y := Expr.ref "y"
  let c := Expr.op .add [x, y]                  -- 4 bits, wraps
  let b2 := Expr.ref "b2"; let b1 := Expr.ref "b1"
  let k (v w : Nat) := Expr.const v w
  { name := "Cond"
    inputs := [⟨"clk", .bit⟩, ⟨"x", bv 4⟩, ⟨"y", bv 4⟩, ⟨"b2", bv 2⟩, ⟨"b1", .bit⟩]
    outputs := outs.map (⟨·, bv 8⟩)
    wires := [⟨"_no_rst", .bit⟩, ⟨"ra", bv 8⟩, ⟨"rh", bv 8⟩, ⟨"ra1", bv 8⟩, ⟨"rh1", bv 8⟩,
              ⟨"r", bv 8⟩, ⟨"s", bv 8⟩, ⟨"r1", bv 8⟩, ⟨"s1", bv 8⟩]
    body :=
      [ .assign "_no_rst" (k 0 1)
      , reg "ra" (.op .mux [c, k 1 8, k 2 8])
      , reg "rh" (.op .mux [c, .op .add [.ref "rh", k 1 8], .ref "rh"])
      , .assign "o_oa" (.op .mux [c, k 3 8, k 4 8])
      , reg "ra1" (.op .mux [b1, k 1 8, k 2 8])
      , reg "rh1" (.op .mux [b1, .op .add [.ref "rh1", k 1 8], .ref "rh1"])
      , regNoRst "r" (.op .mux [b2, k 1 8, .ref "r"])
      , regNoRst "s" (.op .mux [.op .not [b2], k 2 8, .ref "s"])
      , regNoRst "r1" (.op .mux [b1, k 1 8, .ref "r1"])
      , regNoRst "s1" (.op .mux [.op .not [b1], k 2 8, .ref "s1"])
      , .assign "o_ra" (.ref "ra"), .assign "o_rh" (.ref "rh")
      , .assign "o_ra1" (.ref "ra1"), .assign "o_rh1" (.ref "rh1")
      , .assign "o_r" (.ref "r"), .assign "o_s" (.ref "s")
      , .assign "o_r1" (.ref "r1"), .assign "o_s1" (.ref "s1") ] }

def condDesign : Design := { topModule := "Cond", modules := [condModule] }

/-- Inputs per cycle: (x, y, b2, b1). -/
def stimulus : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 1, 1), (15, 1, 1, 1), (3, 4, 1, 0), (8, 8, 2, 1), (15, 1, 3, 0),
   (0, 0, 0, 0), (7, 9, 1, 1), (1, 2, 2, 0)]

/-- The state after each cycle, as the outputs read after it. -/
def expected : List (List Nat) := Id.run do
  let mut ra := 0; let mut rh := 0; let mut ra1 := 0; let mut rh1 := 0
  let mut r := 0; let mut s := 0; let mut r1 := 0; let mut s1 := 0
  let mut out : List (List Nat) := []
  for (x, y, b2, b1) in stimulus do
    let c := (x + y) % 16 != 0
    let nb2 := (3 - b2) != 0                    -- ~b2 at 2 bits
    ra := if c then 1 else 2
    rh := if c then (rh + 1) % 256 else rh
    ra1 := if b1 != 0 then 1 else 2
    rh1 := if b1 != 0 then (rh1 + 1) % 256 else rh1
    if b2 != 0 then r := 1
    if nb2 then s := 2
    if b1 != 0 then r1 := 1
    if b1 == 0 then s1 := 2
    let oa := if c then 3 else 4
    out := out ++ [[ra, rh, oa, ra1, rh1, r, s, r1, s1]]
  return out

def runOne (fused : Bool) : IO Bool := do
  let label := if fused then "fused-local" else "default"
  let dir := ".lake/build/csim-cond-jit"
  IO.FS.createDirAll dir
  let path := s!"{dir}/{label}_jit.c"
  IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT condDesign (fusedLocalWires := fused))
  let h ← JIT.compileAndLoad path
  JIT.reset h
  let mut ok := true
  for ((x, y, b2, b1), want, cyc) in stimulus.zip (expected.zip (List.range stimulus.length)) do
    -- the clock is not an input port: x 0, y 1, b2 2, b1 3
    JIT.setInput h 0 x.toUInt64
    JIT.setInput h 1 y.toUInt64
    JIT.setInput h 2 b2.toUInt64
    JIT.setInput h 3 b1.toUInt64
    JIT.evalTick h
    JIT.eval h
    let mut got : List Nat := []
    for i in [:outs.length] do
      got := got ++ [(← JIT.getOutput h i.toUInt32).toNat]
    if got != want then
      ok := false
      IO.println s!"  FAIL {label} cycle {cyc} (x={x} y={y} b2={b2} b1={b1}): {outs.zip got} want {want}"
  JIT.destroy h
  IO.println s!"{if ok then "ok  " else "FAIL"} {label}: {stimulus.length} cycles × {outs.length} outputs"
  return ok

/-! ## Memory ports at their own widths -/

def memOuts : List String := ["o_e", "o_a", "o_d", "o_l"]

def memModule : Module :=
  let r (n : String) := Expr.ref n
  let pq := Expr.op .add [r "p", r "q"]           -- 2 bits, wraps
  let st := Expr.op .add [r "s", r "t"]           -- 2 bits, wraps
  let dd := Expr.op .add [r "d", r "d"]           -- 4 bits, wraps
  { name := "MemPorts"
    inputs := [⟨"clk", .bit⟩, ⟨"p", bv 2⟩, ⟨"q", bv 2⟩, ⟨"s", bv 2⟩, ⟨"t", bv 2⟩,
               ⟨"d", bv 4⟩, ⟨"ra", bv 2⟩, ⟨"w1", .bit⟩]
    outputs := memOuts.map (⟨·, bv 4⟩)
    wires := [⟨"rd_e", bv 4⟩, ⟨"rd_a", bv 4⟩, ⟨"rd_d", bv 4⟩, ⟨"rd_l", bv 4⟩]
    body :=
      [ .memory "mE" 2 4 "clk" (r "ra") (r "d") st (r "ra") "rd_e" (comboRead := true)
      , .memory "mA" 2 4 "clk" pq (r "d") (r "w1") (r "ra") "rd_a" (comboRead := true)
      , .memory "mD" 2 4 "clk" (r "ra") dd (r "w1") (r "ra") "rd_d" (comboRead := true)
      , .memory "mL" 2 4 "clk" (r "ra") (r "d") (r "w1") pq "rd_l"
      , .assign "o_e" (r "rd_e"), .assign "o_a" (r "rd_a")
      , .assign "o_d" (r "rd_d"), .assign "o_l" (r "rd_l") ] }

def memDesign : Design := { topModule := "MemPorts", modules := [memModule] }

/-- Inputs per cycle: (p, q, s, t, d, ra, w1).  Writes, then reads. -/
def memWrites : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 3, 1, 3, 5, 0, 1), (2, 3, 1, 0, 7, 1, 1), (1, 1, 2, 0, 9, 2, 1), (0, 0, 2, 2, 12, 3, 1)]
def memReads : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(2, 3, 0, 0, 0, 0, 0), (3, 3, 0, 0, 0, 1, 0), (1, 3, 0, 0, 0, 2, 0), (3, 0, 0, 0, 0, 3, 0)]

/-- Outputs after each read cycle: the rows written in the write cycles. -/
def memExpected : List (List Nat) := Id.run do
  let mut mE := #[0, 0, 0, 0]; let mut mA := #[0, 0, 0, 0]
  let mut mD := #[0, 0, 0, 0]; let mut mL := #[0, 0, 0, 0]
  for (p, q, s, t, d, ra, w1) in memWrites do
    if (s + t) % 4 != 0 then mE := mE.set! ra d
    if w1 != 0 then
      mA := mA.set! ((p + q) % 4) d
      mD := mD.set! ra ((d + d) % 16)
      mL := mL.set! ra d
  return memReads.map fun (p, q, _, _, _, ra, _) =>
    [mE[ra]!, mA[ra]!, mD[ra]!, mL[(p + q) % 4]!]

def runMem (fused : Bool) : IO Bool := do
  let label := if fused then "fused-local" else "default"
  let dir := ".lake/build/csim-cond-jit"
  IO.FS.createDirAll dir
  let path := s!"{dir}/mem-{label}_jit.c"
  IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT memDesign (fusedLocalWires := fused))
  let h ← JIT.compileAndLoad path
  JIT.reset h
  let step (v : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : IO Unit := do
    let (p, q, s, t, d, ra, w1) := v
    -- the clock is not an input port: p 0 … w1 6
    for (x, i) in [p, q, s, t, d, ra, w1].zipIdx do
      JIT.setInput h i.toUInt32 x.toUInt64
    JIT.evalTick h
    JIT.eval h
  for v in memWrites do step v
  let mut ok := true
  for (v, want, cyc) in memReads.zip (memExpected.zip (List.range memReads.length)) do
    step v
    let mut got : List Nat := []
    for i in [:memOuts.length] do
      got := got ++ [(← JIT.getOutput h i.toUInt32).toNat]
    if got != want then
      ok := false
      IO.println s!"  FAIL mem {label} read cycle {cyc} {v}: {memOuts.zip got} want {want}"
  JIT.destroy h
  IO.println s!"{if ok then "ok  " else "FAIL"} mem {label}: {memReads.length} read cycles × {memOuts.length} outputs"
  return ok

end Sparkle.Test.CSimCondJIT

open Sparkle.Test.CSimCondJIT in
def main : IO UInt32 := do
  let d ← runOne false
  let f ← runOne true
  let md ← runMem false
  let mf ← runMem true
  return if d && f && md && mf then 0 else 1
