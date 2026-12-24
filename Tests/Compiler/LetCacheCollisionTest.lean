/-
  Regression for #228: the hardware-`let` / `Signal.loop` / sub-instance
  caches were keyed by `Lean.Expr.hash` (32 bits, and a literal hashes
  through `UInt64`, so `n` and `n + 2^64` collide too).  Two different
  expressions with equal hashes were treated as the same hardware and the
  second `let` silently reused the first one's wire.

  Seeded and synthetic: the colliding pairs are FOUND at elaboration time by
  a deterministic sweep of raw nat literals, nothing is hard-coded except
  the sweep bound.  For every pair the test synthesizes
      let a := x + c1; let b := x + c2; a ^^^ b
  and requires that BOTH constants reach the netlist (a merged wire would
  show only the first), and that a control with c1 = c2 still shares one
  adder.  The elaboration-time asserts make `lake build` of this target
  the test; `main` additionally checks the cache key type directly.
-/
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.IR.Optimize

namespace Sparkle.Tests.Compiler.LetCacheCollision

open Lean Elab Command
open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Compiler.Elab (CanonKey)

/-- The shape of a `let` value: a head applied to a literal. -/
def probeExpr (n : Nat) : Lean.Expr := mkApp (mkConst `f) (mkRawNatLit n)

/-- Deterministic sweep: pairs `(a, b)`, `a < b < bound`, with equal
    `Expr.hash` and `a ≠ b`.  At most `maxPairs`. -/
def collisionPairs (bound maxPairs : Nat) : List (Nat × Nat) := Id.run do
  let mut seen : Std.HashMap UInt64 Nat := {}
  let mut out : List (Nat × Nat) := []
  for n in [0:bound] do
    let h := (probeExpr n).hash
    match seen.get? h with
    | some k => if out.length < maxPairs then out := (k, n) :: out
    | none => seen := seen.insert h n
  return out.reverse

/-- Pairs that differ by `2^64` (literals equal modulo 2^64), seeded. -/
def wrapPairs : List (Nat × Nat) :=
  [1, 7, 54795, 1234567].map fun n => (n, n + 2 ^ 64)

open Sparkle.IR.AST in
def constsOf (m : Sparkle.IR.AST.Module) : List Int :=
  let rec go : Sparkle.IR.AST.Expr → List Int
    | .const v _ => [v]
    | .op _ args | .concat args => args.flatMap go
    | .slice e .. | .sliceDim e .. => go e
    | .index a i => go a ++ go i
    | .ref _ => []
  m.body.flatMap fun
    | .assign _ e => go e
    | .register _ _ _ e _ => go e
    | _ => []

open Sparkle.IR.AST in
def addCount (m : Sparkle.IR.AST.Module) : Nat :=
  let rec go : Sparkle.IR.AST.Expr → Nat
    | .op .add args => 1 + (args.map go).foldl (· + ·) 0
    | .op _ args | .concat args => (args.map go).foldl (· + ·) 0
    | .slice e .. | .sliceDim e .. => go e
    | .index a i => go a + go i
    | _ => 0
  (m.body.map fun
    | .assign _ e => go e
    | _ => 0).foldl (· + ·) 0

/-- Define the pair designs for width `w`, synthesize, and assert. -/
def checkPair (tag : String) (w : Nat) (n1 n2 : Nat) : CommandElabM Unit := do
  let nm := mkIdent (Name.mkSimple s!"collide_{tag}_{n1}")
  let ctl := mkIdent (Name.mkSimple s!"ctl_{tag}_{n1}")
  let wl := Syntax.mkNumLit (toString w)
  let l1 := Syntax.mkNumLit (toString n1)
  let l2 := Syntax.mkNumLit (toString n2)
  elabCommand (← `(command|
    @[hardware_module] def $nm {dom : DomainConfig} (x : Signal dom (BitVec $wl)) :
        Signal dom (BitVec $wl) :=
      let a := x + Signal.lit dom ($l1 : BitVec $wl)
      let b := x + Signal.lit dom ($l2 : BitVec $wl)
      a ^^^ b))
  elabCommand (← `(command|
    @[hardware_module] def $ctl {dom : DomainConfig} (x : Signal dom (BitVec $wl)) :
        Signal dom (BitVec $wl) :=
      let a := x + Signal.lit dom ($l1 : BitVec $wl)
      let b := x + Signal.lit dom ($l1 : BitVec $wl)
      a ^^^ b))
  let nmC ← liftCoreM (Lean.resolveGlobalConstNoOverload nm)
  let ctlC ← liftCoreM (Lean.resolveGlobalConstNoOverload ctl)
  let (m, c) ← liftTermElabM do
    let (m, _) ← Sparkle.Compiler.Elab.synthesizeCombinational nmC
    let (c, _) ← Sparkle.Compiler.Elab.synthesizeCombinational ctlC
    pure (m, c)
  let consts := constsOf m
  -- a literal is stored reduced modulo 2^w
  unless consts.contains (Int.ofNat (n1 % 2 ^ w)) && consts.contains (Int.ofNat (n2 % 2 ^ w)) do
    throwError "#228: let with {n2} reused the wire of the let with {n1} (consts {consts})"
  unless addCount m == 2 do
    throwError "#228: expected 2 adders for distinct literals {n1}/{n2}, got {addCount m}"
  unless addCount c == 1 do
    throwError "control: identical lets must still share one adder, got {addCount c}"

elab "#check_let_collisions" : command => do
  let pairs := collisionPairs 400000 8
  if pairs.length < 3 then throwError "sweep found only {pairs.length} collisions"
  for (a, b) in pairs do checkPair "n32" 32 a b
  for (a, b) in wrapPairs do checkPair "w128" 128 a b

#check_let_collisions

/-- Direct check of the cache key: equal hash must not mean equal key. -/
def keyChecks : IO Bool := do
  let mut ok := true
  let pairs := collisionPairs 400000 8 ++ wrapPairs
  let mut cache : Std.HashMap CanonKey String := {}
  for (a, b) in pairs do
    let ka : CanonKey := ⟨probeExpr a⟩
    let kb : CanonKey := ⟨probeExpr b⟩
    let hashEq := (probeExpr a).hash == (probeExpr b).hash
    let keysEq := ka == kb
    let good := hashEq && !keysEq
    IO.println s!"  {if good then "✓" else "✗"} {a} vs {b}: hash equal {hashEq}, keys equal {keysEq}"
    ok := ok && good
    cache := (cache.insert ka s!"w{a}").insert kb s!"w{b}"
    ok := ok && cache.get? ka == some s!"w{a}" && cache.get? kb == some s!"w{b}"
  -- the same expression is still one key (sharing is not lost)
  let k1 : CanonKey := ⟨probeExpr 42⟩
  let k2 : CanonKey := ⟨probeExpr 42⟩
  ok := ok && k1 == k2
  return ok

/-- The IR-level value-numbering (CSE) used to key on `toString rhs`, whose
    text is not injective: the operation `and(a, b)` and a reference to a wire
    NAMED `and(a, b)` print the same.  Keyed structurally they must stay
    apart (the second reads the input, not the first assign). -/
def cseKeyCheck : Bool :=
  let w8 := Sparkle.IR.Type.HWType.bitVector 8
  let m : Sparkle.IR.AST.Module :=
    { name := "cse_text"
      inputs := [⟨"a", w8⟩, ⟨"b", w8⟩, ⟨"and(a, b)", w8⟩, ⟨"x", w8⟩]
      outputs := [⟨"o1", w8⟩, ⟨"o2", w8⟩]
      wires := [⟨"p", w8⟩, ⟨"q", w8⟩]
      body := [ .assign "p" (.op .and [.ref "a", .ref "b"])
              , .assign "q" (.ref "and(a, b)")
              , .assign "o1" (.op .xor [.ref "p", .ref "x"])
              , .assign "o2" (.op .add [.ref "q", .ref "x"]) ] }
  let r := Sparkle.IR.Optimize.optimizeModule m
  let names := r.body.flatMap fun
    | .assign _ e => Sparkle.IR.Optimize.collectExprRefs e
    | _ => []
  names.contains "and(a, b)"

def main : IO UInt32 := do
  IO.println "=== #228: hash-colliding lets keep separate wires ==="
  IO.println "  ✓ elaboration-time design checks passed (see #check_let_collisions)"
  let ok ← keyChecks
  let cse := cseKeyCheck
  IO.println s!"  {if cse then "✓" else "✗"} IR value numbering: `and(a, b)` (op) vs wire named `and(a, b)` stay apart"
  let ok := ok && cse
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.Compiler.LetCacheCollision
