import Sparkle
import Sparkle.IR.Audit

/-!
# A map body's inner term is kept or the map is refused (nested-map counterexample)

`Signal.map (fun x => BitVec.extractLsb' 0 4 (~~~x)) a` was synthesized as `a[3:0]`, and
`Signal.map (fun x => BitVec.zeroExtend 16 (~~~x)) a` as `{8'd0, a}`: the map shortcuts of
`Sparkle/Compiler/Elab.lean` looked at the body's head (`extractLsb'`, `zeroExtend`, `setWidth`,
a binary operator with one literal, a unary operator) and applied it to the operand's wire without
checking that the operand is the lambda parameter itself.  They now take only such a body
(`isUnaryOfParam`, or the parameter itself beside one literal); any other body goes to the general
body lowering or is refused.

Each circuit here (one 8-bit input) is synthesized, and its module is evaluated, before and after
`optimizeModule` (the optimized module is what the Verilog backend emits), for all 256 input
values against Lean's own value of the same declaration.  The table says `OK` (both equal Lean's
value everywhere), `refused: <diagnostic>` (synthesis failed with that reason, first 100 characters;
only the synthesis call is caught, an exception after it fails the table), or the first
input where a module differs.  A `differs` row is a miscompilation; both tables are pinned with
`#guard_msgs`, so a miscompilation, a newly refused circuit or a newly accepted one fails the build.
The emitted Verilog of the same circuits is compared with Verilator by `scripts/ved-map-rtl.sh`
(manual).
-/

namespace Tests.Ved.NestedMapLowerCheck

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal

abbrev S8 := Signal defaultDomain (BitVec 8)

/-! ## The counterexamples and their kind (compound operand under the shortcut's operator) -/

def sliceNotMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 0 4 (~~~x)) a
def sliceNotFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun x => BitVec.extractLsb' 0 4 (~~~x)) <$> a
def extendNotMap (a : S8) : Signal defaultDomain (BitVec 16) :=
  Signal.map (fun x => BitVec.zeroExtend 16 (~~~x)) a
def extendNotFun (a : S8) : Signal defaultDomain (BitVec 16) :=
  (fun x => BitVec.zeroExtend 16 (~~~x)) <$> a
def widenNotMap (a : S8) : Signal defaultDomain (BitVec 16) :=
  Signal.map (fun x => BitVec.setWidth 16 (~~~x)) a
def widenNotFun (a : S8) : Signal defaultDomain (BitVec 16) :=
  (fun x => BitVec.setWidth 16 (~~~x)) <$> a
def narrowNotMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.setWidth 4 (~~~x)) a
def narrowNotFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun x => BitVec.setWidth 4 (~~~x)) <$> a
def sliceAddMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 2 4 (x + 1#8)) a
def sliceAddFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun x => BitVec.extractLsb' 2 4 (x + 1#8)) <$> a
def addNotMap (a : S8) : S8 := Signal.map (fun x => (~~~x) + 1#8) a
def addNotFun (a : S8) : S8 := (fun x => (~~~x) + 1#8) <$> a
def xorAddFun (a : S8) : S8 := (fun x => (x + 1#8) ^^^ 0x0F#8) <$> a
def notAddFun (a : S8) : S8 := (fun x => ~~~(x + 1#8)) <$> a
def negNotFun (a : S8) : S8 := (fun x => -(~~~x)) <$> a

/-! ## Constant bodies (no operand at all) -/

def constSliceMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun _ => BitVec.extractLsb' 0 4 0xA5#8) a
def constSliceFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun _ => BitVec.extractLsb' 0 4 0xA5#8) <$> a
def constExtendFun (a : S8) : Signal defaultDomain (BitVec 16) :=
  (fun _ => BitVec.zeroExtend 16 0xA5#8) <$> a
def constNotFun (a : S8) : S8 := (fun _ => ~~~(0x0F#8)) <$> a
def sliceOverNotMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 6 4 (~~~x)) a
def sliceOverMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 6 4 x) a
def constAddFun (a : S8) : S8 := (fun _ => 0x10#8 + 0x01#8) <$> a

/-! ## Positive controls: the shortcuts' own shape (parameter itself) -/

def sliceMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 2 4 x) a
def sliceFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun x => BitVec.extractLsb' 2 4 x) <$> a
def extendMap (a : S8) : Signal defaultDomain (BitVec 16) :=
  Signal.map (fun x => BitVec.zeroExtend 16 x) a
def extendFun (a : S8) : Signal defaultDomain (BitVec 16) :=
  (fun x => BitVec.zeroExtend 16 x) <$> a
def narrowMap (a : S8) : Signal defaultDomain (BitVec 4) :=
  Signal.map (fun x => BitVec.setWidth 4 x) a
def narrowFun (a : S8) : Signal defaultDomain (BitVec 4) :=
  (fun x => BitVec.setWidth 4 x) <$> a
def addFun (a : S8) : S8 := (fun x => x + 3#8) <$> a
def raddFun (a : S8) : S8 := (fun x => 3#8 + x) <$> a
def catFun (a : S8) : Signal defaultDomain (BitVec 12) := (fun x => 0xF#4 ++ x) <$> a
def notMap (a : S8) : S8 := Signal.map (fun x => ~~~x) a
def notFun (a : S8) : S8 := (fun x => ~~~x) <$> a

/-! ## The check -/

/-- Lean's value of `f` at input `x`, as a number -/
def leanAt {m : Nat} (f : S8 → Signal defaultDomain (BitVec m)) (x : Nat) : Nat :=
  ((f (Signal.pure (BitVec.ofNat 8 x))).val 0).toNat

/-- The single output `out` of combinational module `m` with the inputs `ins` (`_gen_a := x`, …) -/
def irAtIns (m : Sparkle.IR.AST.Module) (ins : List (String × Nat)) : Option Nat := do
  let ports := m.inputs ++ m.outputs ++ m.wires
  let wm : Std.HashMap String Nat := ports.foldl (fun acc p => acc.insert p.name p.ty.bitWidth) {}
  let we : Sparkle.IR.Semantics.WEnv := fun nm => wm.getD nm 0
  let (order, stuck) := Sparkle.IR.Audit.assignOrder m.body
  unless stuck.isEmpty do none
  let mut env : Std.HashMap String Nat := ins.foldl (fun e (n, v) => e.insert n v) {}
  for (l, r) in order do
    let v ← Sparkle.IR.Semantics.evalExpr we (fun n => env.getD n 0) r
    env := env.insert l (Sparkle.IR.Semantics.mask (we l) v)
  env.get? "out"

def irAt (m : Sparkle.IR.AST.Module) (x : Nat) : Option Nat := irAtIns m [("_gen_a", x)]

/-- The synthesized design, or the synthesis diagnostic (its first line, at most 100 characters).
Only the synthesis call is caught: an exception in the evaluation after it is not a refusal and
fails the table. -/
def synth? (decl : Name) : TermElabM (Except String Sparkle.IR.AST.Design) := do
  let st ← saveState
  let r ← try
      pure (.ok (← Sparkle.Compiler.Elab.synthesizeHierarchical decl))
    catch e => do
      let msg ← e.toMessageData.toString
      pure (.error s!"{((msg.splitOn "\n").headD "").take 100}")
  st.restore
  return r

/-- `OK`, `refused: <diagnostic>`, or the first input where the module (before / after optimization) differs.
With `VED_MAP_RTL_DIR` set, an `OK` circuit's Verilog (`Sparkle.Backend.Verilog.toVerilogDesign`,
after the design checks, as `#writeVerilogDesign`) and Lean's value for every input go to
`DIR/<name>.v` / `DIR/<name>.txt` for `scripts/ved-map-rtl.sh`. -/
def outcome (decl : Name) (lean : Nat → Nat) : TermElabM String := do
  match ← synth? decl with
  | .error msg => return s!"refused: {msg}"
  | .ok d =>
      let some m := d.modules.find? (·.name == d.topModule) | return "no top module"
      if let some dir ← IO.getEnv "VED_MAP_RTL_DIR" then
        Sparkle.Compiler.Elab.runDesignDRC d
        let nm := decl.componentsRev.head!.toString
        IO.FS.writeFile s!"{dir}/{nm}.v" (Sparkle.Backend.Verilog.toVerilogDesign d)
        IO.FS.writeFile s!"{dir}/{nm}.txt"
          (String.join ((List.range 256).map fun x => s!"{x} {lean x}\n"))
      if m.body.any (fun | .inst .. | .register .. | .memory .. => true | _ => false) then
        return "not combinational"
      let o := Sparkle.IR.Optimize.optimizeModule m
      let mut res := "OK"
      for x in [0:256] do
        let e := lean x
        if irAt m x != some e then
          res := s!"differs at {x}: Lean {e}, IR {irAt m x}"; break
        if irAt o x != some e then
          res := s!"differs at {x}: Lean {e}, optimized IR {irAt o x}"; break
      return res

def cases : List (Name × (Nat → Nat)) :=
  [(``sliceNotMap, leanAt sliceNotMap), (``sliceNotFun, leanAt sliceNotFun),
   (``extendNotMap, leanAt extendNotMap), (``extendNotFun, leanAt extendNotFun),
   (``widenNotMap, leanAt widenNotMap), (``widenNotFun, leanAt widenNotFun),
   (``narrowNotMap, leanAt narrowNotMap), (``narrowNotFun, leanAt narrowNotFun),
   (``sliceAddMap, leanAt sliceAddMap), (``sliceAddFun, leanAt sliceAddFun),
   (``addNotMap, leanAt addNotMap), (``addNotFun, leanAt addNotFun),
   (``xorAddFun, leanAt xorAddFun), (``notAddFun, leanAt notAddFun), (``negNotFun, leanAt negNotFun),
   (``constSliceMap, leanAt constSliceMap), (``constSliceFun, leanAt constSliceFun),
   (``constExtendFun, leanAt constExtendFun), (``constNotFun, leanAt constNotFun),
   (``constAddFun, leanAt constAddFun),
   (``sliceOverNotMap, leanAt sliceOverNotMap), (``sliceOverMap, leanAt sliceOverMap),
   (``sliceMap, leanAt sliceMap), (``sliceFun, leanAt sliceFun),
   (``extendMap, leanAt extendMap), (``extendFun, leanAt extendFun),
   (``narrowMap, leanAt narrowMap), (``narrowFun, leanAt narrowFun),
   (``addFun, leanAt addFun), (``raddFun, leanAt raddFun), (``catFun, leanAt catFun),
   (``notMap, leanAt notMap), (``notFun, leanAt notFun)]

/--
info: NESTED MAP TABLE
sliceNotMap OK
sliceNotFun OK
extendNotMap OK
extendNotFun OK
widenNotMap OK
widenNotFun OK
narrowNotMap OK
narrowNotFun OK
sliceAddMap OK
sliceAddFun OK
addNotMap OK
addNotFun OK
xorAddFun OK
notAddFun OK
negNotFun OK
constSliceMap OK
constSliceFun OK
constExtendFun OK
constNotFun OK
constAddFun OK
sliceOverNotMap refused: `extractLsb' 6 4` of a 8-bit term in a map body reaches past the term's width (Lean pads with zeros)
sliceOverMap OK
sliceMap OK
sliceFun OK
extendMap OK
extendFun OK
narrowMap OK
narrowFun OK
addFun OK
raddFun OK
catFun OK
notMap OK
notFun OK

-/
#guard_msgs in
run_cmd liftTermElabM do
  let mut out := ""
  for (d, f) in cases do
    out := out ++ s!"{d.componentsRev.head!} {← outcome d f}\n"
  logInfo m!"NESTED MAP TABLE\n{out}"

/-! ## Three-input `Signal.ap` (the n-ary counterexample, `scripts/ved_nary_probe.py`)

`Signal.ap (Signal.ap (Signal.map f a) b) c` and `f <$> a <*> b <*> c` with four-bit inputs;
every one of the 4096 input triples, Lean against the module before / after optimization.  The
n-ary shortcut of `handleApplicative` now takes only a body that is the left fold of the
parameters by one operator (`leftFoldLevels?`). -/

abbrev S4 := Signal defaultDomain (BitVec 4)

def leftSub (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y z => (x - y) - z) a) b) c
def rightSub (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y z => x - (y - z)) a) b) c
def swapSub (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y z => (y - x) - z) a) b) c
def repeatSub (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y _ => (x - y) - y) a) b) c
def mixedSub (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y z => (x + y) - z) a) b) c
def dropArg (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x _ z => x ^^^ z) a) b) c
def constArg (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y _ => (x &&& y) ||| 3#4) a) b) c
def leftOr (a b c : S4) : S4 := Signal.ap (Signal.ap (Signal.map (fun x y z => (x ||| y) ||| z) a) b) c
def rightSubSeq (a b c : S4) : S4 := (fun x y z => x - (y - z)) <$> a <*> b <*> c
def mixedSeq (a b c : S4) : S4 := (fun x y z => (x + y) - z) <$> a <*> b <*> c
def leftSubSeq (a b c : S4) : S4 := (fun x y z => (x - y) - z) <$> a <*> b <*> c

def leanAt3 (f : S4 → S4 → S4 → S4) (x y z : Nat) : Nat :=
  ((f (Signal.pure (BitVec.ofNat 4 x)) (Signal.pure (BitVec.ofNat 4 y))
      (Signal.pure (BitVec.ofNat 4 z))).val 0).toNat

def outcome3 (decl : Name) (lean : Nat → Nat → Nat → Nat) : TermElabM String := do
  match ← synth? decl with
  | .error msg => return s!"refused: {msg}"
  | .ok d =>
      let some m := d.modules.find? (·.name == d.topModule) | return "no top module"
      if m.body.any (fun | .inst .. | .register .. | .memory .. => true | _ => false) then
        return "not combinational"
      let o := Sparkle.IR.Optimize.optimizeModule m
      let mut res := "OK"
      for x in [0:16] do
        for y in [0:16] do
          for z in [0:16] do
            if res != "OK" then continue
            let ins := [("_gen_a", x), ("_gen_b", y), ("_gen_c", z)]
            let e := lean x y z
            if irAtIns m ins != some e then
              res := s!"differs at {x},{y},{z}: Lean {e}, IR {irAtIns m ins}"
            else if irAtIns o ins != some e then
              res := s!"differs at {x},{y},{z}: Lean {e}, optimized IR {irAtIns o ins}"
      return res

def cases3 : List (Name × (Nat → Nat → Nat → Nat)) :=
  [(``leftSub, leanAt3 leftSub), (``rightSub, leanAt3 rightSub), (``swapSub, leanAt3 swapSub),
   (``repeatSub, leanAt3 repeatSub), (``mixedSub, leanAt3 mixedSub), (``dropArg, leanAt3 dropArg),
   (``constArg, leanAt3 constArg), (``leftOr, leanAt3 leftOr), (``rightSubSeq, leanAt3 rightSubSeq),
   (``mixedSeq, leanAt3 mixedSeq), (``leftSubSeq, leanAt3 leftSubSeq)]

/--
info: NARY AP TABLE
leftSub OK
rightSub refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
swapSub refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
repeatSub refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
mixedSub refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
dropArg refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
constArg refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
leftOr OK
rightSubSeq refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
mixedSeq refused: n-ary `Signal.ap` (3 signals): only a body `fun x₁ … xₙ => op (… (op x₁ x₂) …) xₙ` (one operator, ea
leftSubSeq OK

-/
#guard_msgs in
run_cmd liftTermElabM do
  let mut out := ""
  for (d, f) in cases3 do
    out := out ++ s!"{d.componentsRev.head!} {← outcome3 d f}\n"
  logInfo m!"NARY AP TABLE\n{out}"

end Tests.Ved.NestedMapLowerCheck
