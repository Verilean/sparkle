/-
  WideMulJITTest — runtime check of the C backend's wide (>64-bit) multiply.

  Builds an IR module with three wide products, emits it with `toCJIT`,
  compiles it the way every JIT user does (`JIT.compileAndLoad`: cc -O2),
  and compares each 32-bit word of each product with the exact value
  computed with `Nat` (product mod 2^width).

    p80  : 80-bit  = {48'0, a} * {48'0, b}
    q80  : 80-bit  = {a, b, a[15:0]} * {48'0, b}      (operand bits above 64)
    p416 : 416-bit = {32'0, a ×12} * {384'0, b}       (384-bit × 32-bit)

  Before the fix the statement form copied the product out of a compound
  literal whose storage had already ended, so at -O1 and above the words
  read 0 (the BitNet SoC peripheral's 80-bit scale products, which made the
  boot-ROM selftest print out == in); and only the low 64 bits of each
  operand were multiplied, so q80 and p416 were wrong as well.

  Both the raw design and the optimized one (`optimizeDesign`, as
  `#writeDesign` does) are checked.  Exit 0 on success.

  Run:  lake exe wide-mul-jit-test
-/

import Sparkle.Backend.CSim
import Sparkle.Core.JIT
import Sparkle.IR.AST
import Sparkle.IR.Type
import Sparkle.IR.Optimize

open Sparkle.IR.AST
open Sparkle.IR.Type
open Sparkle.Core.JIT

namespace Sparkle.Test.WideMulJIT

private def bv (w : Nat) : HWType := .bitVector w

/-- Output word names, in port order: (product, word index, word width). -/
private def outWords : List (String × Nat × Nat) :=
  [("p80", 0, 32), ("p80", 1, 32), ("p80", 2, 16),
   ("q80", 0, 32), ("q80", 1, 32), ("q80", 2, 16)] ++
  (List.range 13).map (fun k => ("p416", k, 32))

private def outName (p : String) (k : Nat) : String := s!"{p}_w{k}"

def wideMulModule : Module :=
  let a := Expr.ref "a"; let b := Expr.ref "b"
  { name := "WideMul"
    inputs := [⟨"a", bv 32⟩, ⟨"b", bv 32⟩]
    outputs := outWords.map (fun (p, k, w) => ⟨outName p k, bv w⟩)
    wires := [⟨"a80", bv 80⟩, ⟨"b80", bv 80⟩, ⟨"aq80", bv 80⟩, ⟨"p80", bv 80⟩, ⟨"q80", bv 80⟩,
              ⟨"a416", bv 416⟩, ⟨"b416", bv 416⟩, ⟨"p416", bv 416⟩]
    body :=
      [ .assign "a80" (.concat [.const 0 48, a])
      , .assign "b80" (.concat [.const 0 48, b])
      , .assign "aq80" (.concat [a, b, .slice a 15 0])
      , .assign "p80" (.op .mul [.ref "a80", .ref "b80"])
      , .assign "q80" (.op .mul [.ref "aq80", .ref "b80"])
      , .assign "a416" (.concat (.const 0 32 :: List.replicate 12 a))
      , .assign "b416" (.concat [.const 0 384, b])
      , .assign "p416" (.op .mul [.ref "a416", .ref "b416"]) ] ++
      outWords.map (fun (p, k, w) => .assign (outName p k) (.slice (.ref p) (32 * k + w - 1) (32 * k))) }

def wideMulDesign : Design := { topModule := "WideMul", modules := [wideMulModule] }

/-- Expected words for inputs `a`, `b`. -/
def expected (a b : Nat) : List Nat :=
  let p80 := (a * b) % 2 ^ 80
  let aq := a * 2 ^ 48 + b * 2 ^ 16 + a % 2 ^ 16
  let q80 := (aq * b) % 2 ^ 80
  let a384 := (List.range 12).foldl (fun acc _ => acc * 2 ^ 32 + a) 0
  let p416 := (a384 * b) % 2 ^ 416
  outWords.map fun (p, k, w) =>
    let v := if p == "p80" then p80 else if p == "q80" then q80 else p416
    (v / 2 ^ (32 * k)) % 2 ^ w

def cases : List (Nat × Nat) :=
  [(0x10000, 0x1000000), (0xFFFFFFFF, 0xFFFFFFFF), (0x12345678, 0x9ABCDEF0),
   (0x80000001, 3), (0, 0xDEADBEEF), (1, 1)]

def runOne (label : String) (d : Design) : IO Bool := do
  let dir := ".lake/build/wide-mul-jit"
  IO.FS.createDirAll dir
  let path := s!"{dir}/{label}_jit.c"
  IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT d)
  let h ← JIT.compileAndLoad path
  let mut ok := true
  for (a, b) in cases do
    JIT.setInput h 0 a.toUInt64
    JIT.setInput h 1 b.toUInt64
    JIT.eval h
    let want := expected a b
    for ((p, k, _), i) in outWords.zipIdx do
      let got := (← JIT.getOutput h i.toUInt32).toNat
      let w := want[i]!
      if got != w then
        ok := false
        IO.println s!"  FAIL {label} a=0x{Nat.toDigits 16 a |> String.ofList} b=0x{Nat.toDigits 16 b |> String.ofList} {p}[{k}]: got 0x{Nat.toDigits 16 got |> String.ofList} want 0x{Nat.toDigits 16 w |> String.ofList}"
  JIT.destroy h
  IO.println s!"{if ok then "ok  " else "FAIL"} {label}: {cases.length} input pairs × {outWords.length} words"
  return ok

end Sparkle.Test.WideMulJIT

open Sparkle.Test.WideMulJIT in
def main : IO UInt32 := do
  let raw ← runOne "raw" wideMulDesign
  let opt ← runOne "optimized" (Sparkle.IR.Optimize.optimizeDesign wideMulDesign)
  return if raw && opt then 0 else 1
