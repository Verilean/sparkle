/-
  Regression: `optimizeModule` must not drop live logic when a chain of
  single-use wires is deeper than the inliner's depth limit
  (Issue sparkle-opt-inline-fuel).

  The inliner substitutes single-use wires up to 100 levels deep. It used to
  remove EVERY inlinable assign afterwards, also those it had to leave as a
  reference at the depth limit; the cone behind such a reference then lost its
  definition and was pruned (the generation-time baseline lost 1792 of 8192
  registers in a 64x64 mesh whose output is a 127-deep XOR chain).

  Design: `n` registers `r_k <= a + k`, a single-use chain
  `w_0 = r_0`, `w_k = w_{k-1} ^ r_k`, output `out = w_{n-1}`. After
  `optimizeModule`: all `n` registers remain, and every name referenced in the
  body is an input, an output, a wire, a register or a memory output.
  `n = 50` (below the limit) is the control; `n = 130` and `n = 300` cross it.
-/
import Sparkle.IR.Optimize

namespace Sparkle.Tests.Compiler.OptInlineDepth

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Optimize

def chainModule (n : Nat) : Module :=
  let w8 := HWType.bitVector 8
  let regs := (List.range n).map fun k =>
    Stmt.register s!"r_{k}" "clk" ("rst", .synchronous)
      (.op .add [.ref "a", .const (Int.ofNat k) 8]) 0
  let chain := (List.range n).map fun k =>
    if k == 0 then Stmt.assign "w_0" (.ref "r_0")
    else Stmt.assign s!"w_{k}" (.op .xor [.ref s!"w_{k - 1}", .ref s!"r_{k}"])
  { name := s!"chain{n}"
    inputs := [⟨"clk", .bit⟩, ⟨"rst", .bit⟩, ⟨"a", w8⟩]
    outputs := [⟨"out", w8⟩]
    wires := (List.range n).map (fun k => ⟨s!"r_{k}", w8⟩) ++ (List.range n).map (fun k => ⟨s!"w_{k}", w8⟩)
    body := regs ++ chain ++ [.assign "out" (.ref s!"w_{n - 1}")] }

partial def refs : Expr → List String
  | .ref n => [n]
  | .const .. => []
  | .op _ args | .concat args => args.flatMap refs
  | .slice e .. | .sliceDim e .. => refs e
  | .index a i => refs a ++ refs i

def check (n : Nat) : Bool × String :=
  let m := optimizeModule (chainModule n)
  let regCount := m.body.filter (fun | .register .. => true | _ => false) |>.length
  let declared := (m.inputs ++ m.outputs ++ m.wires).map (·.name) ++
    m.body.filterMap (fun | .register o .. => some o | .assign l _ => some l | _ => none)
  let used := m.body.flatMap fun
    | .assign _ e => refs e
    | .register _ _ _ e _ => refs e
    | _ => []
  let dangling := used.filter (fun u => !declared.contains u)
  (regCount == n && dangling.isEmpty,
   s!"n={n}: registers {regCount}/{n}, dangling refs {dangling.length}{if dangling.isEmpty then "" else s!" (e.g. {dangling.head!})"}")

def main : IO UInt32 := do
  IO.println "=== optimizeModule: single-use chains deeper than the inliner limit ==="
  let mut ok := true
  for n in [50, 130, 300] do
    let (good, msg) := check n
    IO.println s!"  {if good then "✓" else "✗"} {msg}"
    ok := ok && good
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.Compiler.OptInlineDepth
