import Tests.Ved.U1EqLutCheck

/-!
# Cycle traces of a synthesized circuit against Lean, for the generated matrix

`scripts/ved_matrix.py` prints one `traceCheck` per generated declaration.  The check drives the
declaration's inputs with a seeded sequence (edge values first, then a linear congruential
sequence) and compares, cycle by cycle, Lean's value of the declaration with

* the synthesized top module, instances inlined (`flatten`), evaluated by `traceIR`, and
* the same module after `Sparkle.IR.Optimize.optimizeModule`.

`traceIR` starts every register at its reset value (Lean's `Signal.register` at cycle 0) and
holds `rst` low afterwards.  With `VED_GEN_RTL_DIR` set, each accepted declaration's Verilog and
its trace (a header `# clocked|comb <cycles> <inputs>`, then `cycle in… out` per line) are written
for `scripts/ved-gen-rtl.sh`, which simulates the Verilog with Verilator.

`traceKill` is the control: an IR mutant of a declaration's VED module must differ from Lean at
some cycle (the mutation is observable), reported with the first such cycle.
-/

namespace Tests.Ved.GenTrace

open Lean Elab Command Term Meta
open Sparkle.IR.AST

/-- `k` input values of width `w`: `0`, all ones, the sign bit, `1`, then a linear congruential
sequence from `seed` -/
def stim (seed w k : Nat) : Array Nat := Id.run do
  let m := 2 ^ w
  let mut out : Array Nat := #[0, m - 1, m / 2, 1 % m]
  let mut s := seed
  while out.size < k do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    out := out.push ((s / 2 ^ 33) % m)
  return out.extract 0 k

open Sparkle.Core.Domain Sparkle.Core.Signal in
/-- Lean's output trace of a one-input declaration -/
def leanTrace1 {w o : Nat} (f : Signal defaultDomain (BitVec w) → Signal defaultDomain (BitVec o))
    (xs : Array Nat) : Array Nat :=
  let s := f ⟨fun t => BitVec.ofNat w (xs[t]?.getD 0)⟩
  (Array.range xs.size).map fun t => (s.val t).toNat

open Sparkle.Core.Domain Sparkle.Core.Signal in
/-- Lean's output trace of a two-input declaration -/
def leanTrace2 {w o : Nat}
    (f : Signal defaultDomain (BitVec w) → Signal defaultDomain (BitVec w) → Signal defaultDomain (BitVec o))
    (xs ys : Array Nat) : Array Nat :=
  let s := f ⟨fun t => BitVec.ofNat w (xs[t]?.getD 0)⟩ ⟨fun t => BitVec.ofNat w (ys[t]?.getD 0)⟩
  (Array.range xs.size).map fun t => (s.val t).toNat

private def isClkRst (n : String) : Bool := n == "clk" || n == "rst"

/-- The top module with every instance replaced by the instantiated module's statements (names
prefixed `<instance>__`, `clk` and `rst` shared).  Memories are not handled (an error). -/
partial def flatten (d : Sparkle.IR.AST.Design) (m : Sparkle.IR.AST.Module) : Except String Sparkle.IR.AST.Module := do
  let mut body : List Stmt := []
  let mut wires := m.wires
  for s in m.body do
    match s with
    | .inst modName instName conns =>
        let some sub := d.modules.find? (·.name == modName)
          | throw s!"instance {instName}: no module {modName}"
        if sub.isPrimitive then throw s!"instance {instName}: primitive module {modName}"
        let sub ← flatten d sub
        let pre := instName ++ "__"
        let names := (sub.inputs ++ sub.outputs ++ sub.wires).map (·.name) |>.filter (!isClkRst ·)
        let subst : Std.HashMap String String := names.foldl (fun h n => h.insert n (pre ++ n)) {}
        let ren := Sparkle.IR.Optimize.renameRefs subst
        let rn := fun n => subst.getD n n
        wires := wires ++ ((sub.inputs ++ sub.outputs ++ sub.wires).filter (!isClkRst ·.name)).map
          fun p => { p with name := pre ++ p.name }
        for (port, e) in conns do
          if isClkRst port then continue
          if sub.inputs.any (·.name == port) then
            body := body ++ [.assign (pre ++ port) e]
          else if sub.outputs.any (·.name == port) then
            match e with
            | .ref w => body := body ++ [.assign w (.ref (pre ++ port))]
            | _ => throw s!"instance {instName}: output {port} connected to {e}"
          else throw s!"instance {instName}: {modName} has no port {port}"
        for t in sub.body do
          match t with
          | .assign l r => body := body ++ [.assign (rn l) (ren r)]
          | .register o c r i v => body := body ++ [.register (rn o) c r (ren i) v]
          | _ => throw s!"instance {instName}: unsupported statement {t}"
    | .memory .. => throw "memories are not handled"
    | s => body := body ++ [s]
  return { m with body := body, wires := wires }

/-- The output `out` of `m` (flat: no instances or memories) at each cycle, the inputs `ins` driven
as given.  Registers start at their reset value; `rst` is low throughout. -/
def traceIR (m : Sparkle.IR.AST.Module) (ins : List (String × Array Nat)) (k : Nat) : Except String (Array Nat) := do
  let ports := m.inputs ++ m.outputs ++ m.wires
  let wm : Std.HashMap String Nat := ports.foldl (fun acc p => acc.insert p.name p.ty.bitWidth) {}
  let we : Sparkle.IR.Semantics.WEnv := fun nm => wm.getD nm 0
  unless m.outputs.any (·.name == "out") do throw "no output `out`"
  for p in m.inputs do
    unless isClkRst p.name || ins.any (·.1 == p.name) do throw s!"input {p.name} not driven"
  for (n, _) in ins do
    unless m.inputs.any (·.name == n) do throw s!"no input {n}"
  if m.body.any (fun | .inst .. | .memory .. => true | _ => false) then
    throw "instances or memories left"
  let (order, stuck) := Sparkle.IR.Audit.assignOrder m.body
  unless stuck.isEmpty do throw s!"combinational cycle through {stuck}"
  let regs := m.body.filterMap fun
    | .register o _ _ i v => some (o, i, v) | _ => none
  let mut st : Std.HashMap String Nat :=
    regs.foldl (fun h (o, _, v) => h.insert o (Sparkle.IR.Semantics.encodeInit v (we o))) {}
  let mut outs : Array Nat := #[]
  for t in [0:k] do
    let mut env := st.insert "rst" 0
    for (n, xs) in ins do env := env.insert n (xs[t]?.getD 0)
    for (l, r) in order do
      let some v := Sparkle.IR.Semantics.evalExpr we (fun n => env.getD n 0) r
        | throw s!"cycle {t}: {l} cannot be evaluated"
      env := env.insert l (Sparkle.IR.Semantics.mask (we l) v)
    outs := outs.push (env.getD "out" 0)
    let mut st' := st
    for (o, i, _) in regs do
      let some v := Sparkle.IR.Semantics.evalExpr we (fun n => env.getD n 0) i
        | throw s!"cycle {t}: the input of register {o} cannot be evaluated"
      st' := st'.insert o (Sparkle.IR.Semantics.mask (we o) v)
    st := st'
  return outs

/-- The first cycle where the traces differ -/
def firstDiff (a b : Array Nat) : Option Nat :=
  (List.range (max a.size b.size)).find? fun t => a[t]? != b[t]?

/-- The synthesized design, or the synthesis diagnostic (first line, at most 100 characters).
Only the synthesis call is caught. -/
def synth? (decl : Name) : TermElabM (Except String Sparkle.IR.AST.Design) := do
  let st ← saveState
  let r ← try
      pure (.ok (← Sparkle.Compiler.Elab.synthesizeHierarchical decl))
    catch e => do
      let msg ← e.toMessageData.toString
      pure (.error s!"{((msg.splitOn "\n").headD "").take 100}")
  st.restore
  return r

/-- The inputs of a declaration with `n` inputs of width `w`: `_gen_a`, `_gen_b`, … -/
def inputsOf (seed w n k : Nat) : List (String × Array Nat) :=
  (List.range n).map fun i =>
    (s!"_gen_{Char.ofNat ('a'.toNat + i)}", stim (seed * 31 + i) w k)

/-- `OK <cycles>` or `refused: <diagnostic>`; an error if a module (before or after optimization)
differs from Lean at some cycle, naming the first one and the inputs up to it. -/
def traceCheck (decl : Name) (w n seed k : Nat) (lean : List (Array Nat) → Array Nat) :
    CommandElabM Unit := liftTermElabM do
  let ins := inputsOf seed w n k
  let want := lean (ins.map (·.2))
  match ← synth? decl with
  | .error msg => logInfo m!"{decl.componentsRev.head!} refused: {msg}"
  | .ok d =>
      let some top := d.modules.find? (·.name == d.topModule) | throwError "{decl}: no top module"
      let flat ← match flatten d top with
        | .ok m => pure m | .error e => throwError "{decl}: {e}"
      for (what, m) in [("IR", flat), ("optimized IR", Sparkle.IR.Optimize.optimizeModule flat)] do
        let got ← match traceIR m ins k with
          | .ok o => pure o | .error e => throwError "{decl} ({what}): {e}"
        if let some t := firstDiff want got then
          throwError "{decl}: {what} differs from Lean at cycle {t}: Lean {want[t]?}, {what} {got[t]?}; \
            inputs up to it {ins.map fun (p, xs) => (p, xs.extract 0 (t + 1))}"
      if let some dir ← IO.getEnv "VED_GEN_RTL_DIR" then
        Sparkle.Compiler.Elab.runDesignDRC d
        let nm := decl.componentsRev.head!.toString
        IO.FS.writeFile s!"{dir}/{nm}.v" (Sparkle.Backend.Verilog.toVerilogDesign d)
        let clocked := top.inputs.any (·.name == "clk")
        let header := s!"# {if clocked then "clocked" else "comb"} {k} {String.intercalate " " (ins.map (·.1))}\n"
        IO.FS.writeFile s!"{dir}/{nm}.txt" <| header ++ String.join ((List.range k).map fun t =>
          s!"{t} {String.intercalate " " (ins.map fun (_, xs) => toString (xs[t]?.getD 0))} {want[t]?.getD 0}\n")
      logInfo m!"{decl.componentsRev.head!} OK {k} cycles"

/-- Control: the mutant of `decl`'s VED module differs from Lean at some cycle (reported), or an
error (the mutation is not observable on this trace, or the mutator did not apply). -/
def traceKill (what : String) (decl : Name) (w n seed k : Nat) (lean : List (Array Nat) → Array Nat)
    (mutant : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module) : CommandElabM Unit := liftTermElabM do
  let ins := inputsOf seed w n k
  let want := lean (ins.map (·.2))
  let m ← match mutant (← Tests.Ved.U1EqLutCheck.modOf decl) with
    | .ok m => pure m | .error e => throwError "{what}: mutator failed: {e}"
  let got ← match traceIR m ins k with
    | .ok o => pure o | .error e => throwError "{what}: {e}"
  match firstDiff want got with
  | some t => logInfo m!"{what}: differs from Lean at cycle {t}"
  | none => throwError "{what}: the mutant agrees with Lean on all {k} cycles"

/-! ## Mutators (each fails when its target is absent) -/

/-- the first subterm (pre-order, left to right) that `f` rewrites, rewritten -/
partial def rewriteFirst (f : Sparkle.IR.AST.Expr → Option Sparkle.IR.AST.Expr) (e : Sparkle.IR.AST.Expr) : Option Sparkle.IR.AST.Expr :=
  match f e with
  | some e' => some e'
  | none =>
    let rec goList : List Sparkle.IR.AST.Expr → Option (List Sparkle.IR.AST.Expr)
      | [] => none
      | x :: xs => match rewriteFirst f x with
        | some x' => some (x' :: xs)
        | none => (goList xs).map (x :: ·)
    match e with
    | .op o args => (goList args).map (.op o ·)
    | .concat args => (goList args).map .concat
    | .slice x hi lo => (rewriteFirst f x).map (.slice · hi lo)
    | _ => none

open Tests.Ved.U1EqLutCheck in
/-- the `n`-th statement with a subterm `f` rewrites, its first such subterm rewritten -/
def mutExpr (f : Sparkle.IR.AST.Expr → Option Sparkle.IR.AST.Expr) (n : Nat) : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module :=
  mutNth n fun
    | .assign l r => (rewriteFirst f r).map (.assign l ·)
    | .register o c rs i v => (rewriteFirst f i).map (.register o c rs · v)
    | _ => none

/-- the operator `a` replaced by `b` (in the `n`-th statement using it) -/
def swapOp (a b : Operator) (n : Nat := 0) : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module :=
  mutExpr (fun | .op o args => if o == a then some (.op b args) else none | _ => none) n

open Tests.Ved.U1EqLutCheck in
/-- the `n`-th constant assignment (any width) plus one: a shift amount, for example -/
def bumpAnyConst (n : Nat := 0) : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module :=
  mutNth n fun | .assign o (.const v w) => some (.assign o (.const (v + 1) w)) | _ => none

open Tests.Ved.U1EqLutCheck in
/-- the `n`-th register's reset value plus one -/
def bumpInit (n : Nat := 0) : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module :=
  mutNth n fun | .register o c rs i v => some (.register o c rs i (v + 1)) | _ => none

open Tests.Ved.U1EqLutCheck in
/-- the `n`-th register replaced by a wire (its input, one cycle early) -/
def dropReg (n : Nat := 0) : Sparkle.IR.AST.Module → Except String Sparkle.IR.AST.Module :=
  mutNth n fun | .register o _ _ i _ => some (.assign o i) | _ => none

end Tests.Ved.GenTrace
