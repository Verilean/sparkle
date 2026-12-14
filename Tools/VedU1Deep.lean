import Tools.VedU1Entry
import Tools.DeepElab
import Tools.VedU1Loop
import Tools.VedU1Cone

/-!
# U1 entry with the DeepElab generator (`#ved_u1_deep decl`)

Issue sparkle-ved-gen1.  Design: docs/VERIFY-ELAB-DEEP-U0U1-DESIGN-2026-11-08.md
§11 (route 1–4, reviewer ruling 6).  Nothing in `Sparkle/` or
`Tools/DeepElab.lean` is changed.

`vedU1DeepEntry declName` is `vedU1Entry` (`synthesizeCombinational` exactly ONCE, the
full `U1Stmt` over the returned module `m` and the declaration constant
itself, kernel, strict audit; `m` is returned only on success) with a
different proof source: a script built from what `#verify_elab_deep` has
already generated for the declaration, of which it uses ONLY

* `{f}_deep : Cdo Γr Γi w` (the reified circuit), `{f}_nm` (its names),
  `{f}_inp` (its input map),
* `{f}_deep_trace` (Signal = `Cdo.irState` / compiled output, via
  `Cdo.elab_general`), `{f}_deep_next`, `{f}_deep_inits`, `{f}_deep_out`.

These are standard-axiom theorems.  The cone constants, `_deep_fidelity_*`,
DeepElab's re-synthesised IR, and every `native_decide`-dependent theorem
(`_deep_coneEval_*`, `_deep_regstep`, `_deep_signal_run`, …) are NOT used.
They may exist in the environment; the final theorem's axiom closure is
checked by the strict audit, and its constant-dependency closure by the
Check file.

The step obligation is discharged on the checked arrangement `nm.body`
(`OrderOk m nm.body`, a well-ordered permutation of `m.body`): one cycle of
it is evaluated by the kernel (`simp` over `stepModule`) and compared with
one step of `Cdo.irState` (the compiled `next`, evaluated the same way);
`outputs_of_order` then carries the result to EVERY well-ordered arrangement
of `m.body` (`runModule_perm`).  This is not a statement about running the
returned list `m.body` in its own order with `runModule`, nor about the C
simulator.

The invariant (k ≥ 1 registers) is the conjunction, over the Cdo's register
slots `i < k`, of `st (_nm ⟨i, _⟩) = Cdo.irState … s ⟨i, _⟩`: the register of
`m` that `_nm` names for slot `i` equals that slot at the same cycle.  The
correspondence is by the `_nm` names, never by the order of the registers in
`m`: two registers whose names are swapped in the module fail here.  Name/slot
correspondence, widths (`declWidth` / `weOfC`), the mask, the initial value
(`st0` / `_deep_inits`) and the time direction (`outputs_of_step`,
`seedFwd_time`) are all closed inside that kernel proof; nothing is observed,
and the two synthesis runs are not assumed equal.  The contract
(`Tools/VedU1Contract.lean`: `regsOf`, `st0`, `ShapeCore`, `U1Stmt`) is
unchanged; it already states multi-register modules.

Bool data inputs use the declaration's own semantics: the contract side is
`PTy.sig .bit` (`ins t n != 0`, observed by `PTy.obs`), the deep side is
`{f}_inp`'s 1-bit encoding (`bif b then 1#1 else 0#1`); the proof uses
`InputsOk` (`ins < 2 ^ declWidth` = 2) and no value encoding of its own.

Generated binders in the script are macro-scoped fresh names
(`mkFreshUserName`), so user parameters (`reset`, `en`, `a`, `b`, `u`, `m`, …)
are never captured.

Scope of this slice (the script fails, and the entry refuses, outside it):
k ≥ 1 registers, data inputs of Bool or bit-vector type, one output, no memory.
The builder refuses up front when `#verify_elab_deep` has not produced the
constants above, when the module's register count differs from the Cdo's, or
the shape is otherwise outside the slice.  Known limits (measured, see
notes/ved/VED-U1-MAIN.md): the proof is a single `simp`/`omega` script, so a
circuit with many registers AND several inputs can exceed the default
heartbeat budget of the checker (refused at `[checker]`, never accepted);
the global limits are not raised.
-/

namespace Tools.VedU1Deep

open Lean Meta Elab Term
open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics
open Sparkle.Core.Domain Sparkle.Core.Signal
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Cone

/-- The name `#verify_elab_deep decl` gives a fact in namespace `ns`: DeepElab
declares `{last component of decl}{suffix}` in the CURRENT namespace. -/
def deepNameAt (ns decl : Name) (suffix : String) : Name :=
  match (privateToUserName? decl).getD decl with
  | .str _ s => .str ns (s ++ suffix)
  | _ => .str ns suffix

/-- The same name in the declaration's own namespace (older spelling). -/
def deepName (decl : Name) (suffix : String) : Name :=
  deepNameAt ((privateToUserName? decl).getD decl).getPrefix decl suffix

/-- The DeepElab constants the script reads (and nothing else). -/
def deepParts : List String :=
  ["_deep", "_nm", "_inp", "_deep_trace", "_deep_next", "_deep_inits", "_deep_out"]

/-- The namespace holding `decl`'s deep facts: the current one (where
`#verify_elab_deep` ran), else the declaration's own.  Both present and
different is ambiguous and refused.  Any wrong choice still has to pass the
kernel check and the exact type comparison. -/
def deepScope (decl : Name) : CoreM Name := do
  let env ← getEnv
  let cur ← getCurrNamespace
  let own := ((privateToUserName? decl).getD decl).getPrefix
  let has (ns : Name) := env.contains (deepNameAt ns decl "_deep")
  if cur != own && has cur && has own then
    throwError "ambiguous deep facts for {decl}: {deepNameAt cur decl "_deep"} (current namespace) and {deepNameAt own decl "_deep"} (declaration namespace) both exist"
  return if has cur then cur else own

/-- Auxiliary definitions the builder registers (inside the checker's scope). -/
def auxNames (base : Name) : List Name :=
  [base ++ `ved_inpU, base ++ `ved_irS]

/-- A definition with ordinary (not `abbrev`) reducibility, so `simp`/`omega`
see `ved_irS ins s` as one atom until it is unfolded on purpose. -/
def addDefnRegular (n : Name) (ty val : Lean.Expr) : MetaM Unit := do
  addDecl (.defnDecl (mkDefinitionValEx n [] ty val (.regular 1) .safe []))
  enableRealizationsForConst n

/-- Elaborate a closed term (no expected type) and register it as `n`. -/
def addTermDef (n : Name) (stx : Term) : TermElabM Unit := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then throwError "auxiliary {n} is not closed"
  addDefnRegular n (← inferType e) e

/-- A closed `Nat` expression to its value. -/
def natLit? (e : Lean.Expr) : MetaM (Option Nat) := do
  let r ← reduce (← instantiateMVars e)
  if let some v := r.rawNatLit? then return some v
  (evalNat r).run

/-- `Fin.val` of a numeral: core has `Fin.val_zero/one/two` only, so the context
lookups `[w₀, …][↑3]` of a four-register circuit would stay stuck. -/
simproc reduceFinVal (Fin.val _) := fun e => do
  let_expr Fin.val n x := e | return .continue
  let x ← instantiateMVars x
  unless x.isAppOfArity ``OfNat.ofNat 3 do return .continue
  -- the bound is often `List.length [..]`, not a numeral
  let some nv ← natLit? n | return .continue
  let some k := (x.getArg! 1).rawNatLit? | return .continue
  if nv == 0 then return .continue
  return .done { expr := toExpr (k % nv) }

/-- The register widths `Γr` of a `Cdo Γr Γi w` type (a list literal). -/
partial def readWidths (e : Lean.Expr) : MetaM (List Nat) := do
  let e ← whnfR (← instantiateMVars e)
  match e.getAppFnArgs with
  | (``List.nil, _) => pure []
  | (``List.cons, #[_, h, t]) =>
    let some n ← evalNat (← instantiateMVars h) | throwError "register width {h} is not a literal"
    return n :: (← readWidths t)
  | _ => throwError "register context {e} is not a list literal"

/-- A fresh, macro-scoped identifier (never capturable by a user name). -/
def freshId (base : String) : MetaM Ident := do
  return mkIdent (← mkFreshUserName (Name.mkSimple base))

/-- Right-nested `∧` projection `i` of `k`. -/
def conjProj (h : Ident) (i k : Nat) : TermElabM Term := do
  let mut t : Term := h
  for _ in [0:i] do t ← `($t.2)
  if i + 1 < k then `($t.1) else pure t

open Lean Elab Tactic in
/-- `ved_widthof`: a closed `Sparkle.IR.Semantics.widthOf we e` left in the goal (the width of a module expression under the
module's own width table, an exponent of `2 ^ …`) is a number: evaluate it and rewrite with the `rfl` proof of its value.  `simp`
does not evaluate those over the larger cones (the width table is a lambda over the net names). -/
elab "ved_widthof" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let rec collect (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    let acc := if e.getAppFn.constName? == some ``Sparkle.IR.Semantics.widthOf && !e.hasFVar && !e.hasMVar && !acc.contains e
      then acc.push e else acc
    match e with
    | .app f a => collect a (collect f acc)
    | .lam _ t b _ => collect b (collect t acc)
    | .mdata _ b => collect b acc
    | _ => acc
  for e in collect tgt #[] do
    let some v ← natLit? e | continue
    let prop ← mkEq e (mkNatLit v)
    let pf ← mkExpectedTypeHint (← mkEqRefl e) prop
    evalTactic (← `(tactic| try simp only [$(← Term.exprToSyntax pf):term]))

open Lean Elab Tactic in
/-- `ved_pack_slots`: the step goal of a many-register circuit reads each register out of the module's packed register word,
`(… / 2 ^ s) % 2 ^ w`; every such term is, by `omega` from the range facts of the registers, the register's own value
`Cdo.irState … i` (the hypotheses `hl_i : irState … i < 2 ^ w`).  Rewrite each one to that atom, so that the conditions of the two
sides of the goal are the same terms and one case split serves both.  (A tactic like any other: the kernel checks the rewrites.) -/
elab "ved_pack_slots" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  -- the register atoms, with their bound, from the hypotheses `a < n`
  let mut cands : Array (Lean.Expr × Nat) := #[]
  let mut candPf : Array Lean.Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``LT.lt 4 then
      let a := ty.getArg! 2
      if a.isFVar || a.getAppFn.constName?.any (fun n => n.getString! == "irState") then
        if let some b ← natLit? (ty.getArg! 3) then
          cands := cands.push (a, b)
          candPf := candPf.push d.toExpr
  -- the register atoms of the goal may be spelled differently from those of the hypotheses (`irState … ⟨2, _⟩` against
  -- `irState … 2`): `omega` sees two atoms.  State the bound once more for the goal's spelling.
  let rec atomsOf (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    let acc := if e.getAppFn.constName?.any (fun n => n.getString! == "irState") && !acc.contains e then acc.push e else acc
    match e with
    | .app f a => atomsOf a (atomsOf f acc)
    | .lam _ t b _ => atomsOf b (atomsOf t acc)
    | .mdata _ b => atomsOf b acc
    | _ => acc
  for A in atomsOf tgt #[] do
    unless cands.any (fun c => c.1 == A) do
      for i in [0:cands.size] do
        if ← isDefEq cands[i]!.1 A then
          let prop ← mkAppM ``LT.lt #[A, mkNatLit cands[i]!.2]
          let pf ← mkExpectedTypeHint candPf[i]! prop
          evalTactic (← `(tactic| have := $(← Term.exprToSyntax pf)))
          cands := cands.push (A, cands[i]!.2)
          candPf := candPf.push pf
          break
  -- the `have`s above extend the context: re-enter it so that `omega` (run on fresh goals) sees them
  withMainContext do
    -- the registers' slot in the word: index `i` (the last argument of the atom), width `w` (its bound is `2 ^ w`); the word
    -- is `r₀ ‖ r₁ ‖ …`, so slot `i` sits at shift `Σ_{j > i} w_j`
    let idxOf (a : Lean.Expr) : MetaM (Option Nat) := do
      if !a.isApp then return none
      natLit? (← mkAppM ``Fin.val #[a.appArg!]) <|> pure none
    let mut slotW : Array (Nat × Nat) := #[]   -- (index, width)
    for (a, b) in cands do
      if let some i ← (try idxOf a catch _ => pure none) then
        if !slotW.any (·.1 == i) then slotW := slotW.push (i, Nat.log2 b)
    let shiftOf (i : Nat) : Nat := slotW.foldl (fun acc (j, w) => if j > i then acc + w else acc) 0
    -- (term, the bound its value must have, the divisor): `(P % M / c) % m` (bound `m`), `P % M / c` (bound `M / c`) and
    -- `(hi * 2 ^ s + lo) / c` (any bound, `0`)
    let mut terms : Array (Lean.Expr × Nat × Nat) := #[]
    let rec collect (e : Lean.Expr) (acc : Array (Lean.Expr × Nat × Nat)) : MetaM (Array (Lean.Expr × Nat × Nat)) := do
      let mut acc := acc
      if e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 4).isAppOfArity ``HDiv.hDiv 6 then
        if let (some m, some c) := (← natLit? (e.getArg! 5), ← natLit? ((e.getArg! 4).getArg! 5)) then
          if !acc.any (·.1 == e) then acc := acc.push (e, m, c)
      if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 4).isAppOfArity ``HMod.hMod 6 then
        if let (some c, some mm) := (← natLit? (e.getArg! 5), ← natLit? ((e.getArg! 4).getArg! 5)) then
          if c != 0 && !acc.any (·.1 == e) then acc := acc.push (e, mm / c, c)
      if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 4).isAppOfArity ``HAdd.hAdd 6 then
        if let some c := ← natLit? (e.getArg! 5) then
          if c ≥ 65536 && !acc.any (·.1 == e) then acc := acc.push (e, 0, c)
      match e with
      | .app f a => acc ← collect a (← collect f acc)
      | .lam _ t b _ => acc ← collect b (← collect t acc)
      | .forallE _ t b _ => acc ← collect b (← collect t acc)
      | .letE _ t v b _ => acc ← collect b (← collect v (← collect t acc))
      | .mdata _ b => acc ← collect b acc
      | .proj _ _ b => acc ← collect b acc
      | _ => pure ()
      return acc
    terms ← collect tgt terms
    for (t, m, c) in terms do
      -- the slot at this shift (`c = 2 ^ shift`); its atoms in either spelling are the candidates
      let slot? := slotW.find? (fun (i, _) => shiftOf i == Nat.log2 c)
      for (a, b) in cands do
        if m != 0 && b != m then continue
        if let some (i, _) := slot? then
          if (← (try idxOf a catch _ => pure none)) != some i then continue
        let prop ← mkEq t a
        let mv ← mkFreshExprMVar prop
        let saved ← getGoals
        setGoals [mv.mvarId!]
        let ok ← try
            Tactic.withoutRecover (evalTactic (← `(tactic| omega)))
            pure (← getGoals).isEmpty
          catch _ => pure false
        setGoals saved
        if !ok then continue
        let pf ← mkExpectedTypeHint (← instantiateMVars mv) prop
        evalTactic (← `(tactic| try simp only [$(← Term.exprToSyntax pf):term]))
        break

open Lean in
/-- The operator skeleton of a Nat term (debugging only, see `ved_stage`): arithmetic nodes are shown, everything else is an atom. -/
partial def vedSkel (e : Lean.Expr) (d : Nat) : String :=
  if d == 0 then "…" else
  let f := e.getAppFn
  let a := e.getAppArgs
  match f.constName? with
  | some n =>
    if a.size == 6 && [``HAdd.hAdd, ``HMul.hMul, ``HMod.hMod, ``HDiv.hDiv, ``HOr.hOr, ``HAnd.hAnd, ``HXor.hXor, ``HPow.hPow,
        ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft].contains n then
      s!"({vedSkel a[4]! (d - 1)} {n.toString.drop 1 |>.takeWhile (· != '.') |>.toString |>.take 4} {vedSkel a[5]! (d - 1)})"
    else if n == ``ite && a.size == 5 then
      s!"[if {vedSkel a[1]! (d - 1)} then {vedSkel a[3]! (d - 1)} else {vedSkel a[4]! (d - 1)}]"
    else if n == ``OfNat.ofNat && a.size == 3 then (match a[1]! with | .lit (.natVal v) => s!"{if v < 100000 then toString v else "L"}" | _ => "n")
    else if n == ``Eq && a.size == 3 then s!"({vedSkel a[1]! (d - 1)} = {vedSkel a[2]! (d - 1)})"
    else if n == ``Ne && a.size == 3 then s!"({vedSkel a[1]! (d - 1)} ≠ {vedSkel a[2]! (d - 1)})"
    else if n == ``Not && a.size == 1 then s!"¬{vedSkel a[0]! (d - 1)}"
    else if n == ``Nat.succ || n == ``Fin.succ then "S"
    else if n == ``Sparkle.IR.Semantics.mask then "mask"
    else s!"<{n.toString.drop (n.toString.length - 12)}>"
  | none =>
    match e with
    | .forallE _ t b _ => s!"({vedSkel t (d - 1)} → {vedSkel b (d - 1)})"
    | .mdata _ b => vedSkel b d
    | .fvar _ => "v"
    | .lit _ => "l"
    | .app _ _ => "?app"
    | .proj .. => "?proj"
    | .lam .. => "?lam"
    | _ => "?"

open Lean Elab Tactic in
/-- `ved_stage "label"`: a measurement marker (only emitted when `sparkle.vedStageMarks` is set): time, heartbeats (in thousands),
the resident and peak memory of the process, the number of goals. -/
elab "ved_stage " l:str : tactic => do
  let status ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let field (k : String) : String :=
    match (status.splitOn "\n").find? (·.startsWith k) with
    | some ln => ((ln.drop k.length).trimAscii).toString
    | none => "?"
  let c ← readThe Core.Context
  IO.eprintln s!"VEDSTAGE {l.getString} t={← IO.monoMsNow} hb={(← IO.getNumHeartbeats) / 1000}k init={c.initHeartbeats / 1000}k max={c.maxHeartbeats / 1000}k rss={field "VmRSS:"} peak={field "VmHWM:"} goals={(← getGoals).length}"
  if let some path ← IO.getEnv "VED_STAGE_GOAL" then
    if let g :: _ ← getGoals then
      let s ← Meta.ppGoal g
      IO.FS.writeFile (path ++ "." ++ l.getString.replace " " "_") (toString s)
  if let some path ← IO.getEnv "VED_STAGE_SKEL" then
    if let g :: _ ← getGoals then
      IO.FS.writeFile (path ++ ".skel." ++ l.getString.replace " " "_") (vedSkel (← instantiateMVars (← g.getType)) 40)
  if let some path ← IO.getEnv "VED_STAGE_ITE" then
    if let g :: _ ← getGoals then
      let t ← instantiateMVars (← g.getType)
      let rec findIte (e : Lean.Expr) : Option Lean.Expr :=
        if e.isAppOfArity ``ite 5 && (e.getArg! 1).isAppOfArity ``Eq 3 && ((e.getArg! 1).getArg! 1).isAppOfArity ``ite 5
            && ((e.getArg! 1).getArg! 1 |>.getArg! 3).isAppOfArity ``OfNat.ofNat 3 && ((e.getArg! 1).getArg! 1 |>.getArg! 1).isAppOfArity ``Eq 3
            && !(((e.getArg! 1).getArg! 1 |>.getArg! 1).getArg! 1).isAppOf ``ite then some e
        else match e with
          | .app f a => (findIte f).orElse fun _ => findIte a
          | .lam _ t b _ => (findIte t).orElse fun _ => findIte b
          | .mdata _ b => findIte b
          | _ => none
      match findIte t with
      | some e =>
        let s ← withOptions (fun o => o.setBool `pp.explicit true) (Meta.ppExpr e)
        IO.FS.writeFile (path ++ "." ++ l.getString.replace " " "_") (toString s)
      | none => IO.FS.writeFile (path ++ "." ++ l.getString.replace " " "_") "none"
  if let some path ← IO.getEnv "VED_STAGE_LOG" then
    let hbNow ← IO.getNumHeartbeats
    let tNow ← IO.monoMsNow
    IO.FS.withFile path .append fun h => h.putStrLn s!"{l.getString} hb={hbNow / 1000 - c.initHeartbeats / 1000}k t={tNow}"

open Sparkle.IR.AST Sparkle.IR.Semantics in
/-- Cone mode: the packed register word.  The synthesizer packs the registers into one wide word (a chain of `concat` wires) and
every read of a register is a `slice` of a chain of `slice`/`concat`/`ref` wires over it.  Inlined, every such read is a big sum of
all the registers (the goal the closers could not handle: the output goal of `pipeSig`).  This finds the wires `X = slice (ref S) hi lo`
whose value equals one register `r` (the same value on every one of 8 pseudo-random assignments of the registers and inputs),
with the indices of the statements of the chain below `S` (only `ref`/`concat`/`slice` wires: plain arithmetic).  The result is a
candidate only: the script proves `envF X = st r` by `omega` from those statements and the registers' bounds, so a wrong
candidate makes the script fail, never a wrong theorem.  Entries are `(index of X's statement, X, r, chain indices)`. -/
def findSlotReads (m : Sparkle.IR.AST.Module) (b0 : List Stmt) : Array (Nat × String × String × Array Nat) := Id.run do
  let we := Tools.VedU1Contract.declWidth m
  let regs : List String := b0.filterMap fun st => match st with | .register o .. => some o | _ => none
  let leaves := regs ++ m.inputs.map (·.name)
  let sample (k : Nat) (n : String) : Nat := Id.run do
    let mut acc := 0
    for c in [0:we n / 32 + 1] do
      -- (the low bits of `hash` are constant for these names: mix, take the high half)
      let h : UInt64 := hash (n, k, c)
      let z := (h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9
      let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
      let z := z ^^^ (z >>> 31)
      acc := acc * 4294967296 + (z >>> 16).toNat % 4294967296
    return acc % 2 ^ we n
  let mut runs : Array (Env) := #[]
  for k in [0:8] do
    let env0 : Env := fun n => if leaves.contains n then sample k n else 0
    match evalAssigns we (fun _ _ => 0) b0 env0 with
    | some e => runs := runs.push e
    | none => return #[]
  let stmts := b0.toArray
  let defIdx : Std.HashMap String Nat := Id.run do
    let mut h : Std.HashMap String Nat := {}
    for j in [0:stmts.size] do
      if let some (.assign l _) := stmts[j]? then h := h.insert l j
    return h
  let rec okPack : Sparkle.IR.AST.Expr → Bool
    | .ref _ => true
    | .concat args => args.attach.all fun ⟨a, _⟩ => okPack a
    | .slice e _ _ => okPack e
    | _ => false
  let mut out : Array (Nat × String × String × Array Nat) := #[]
  for j in [0:stmts.size] do
    let some (.assign l (.slice (.ref S) _ _)) := stmts[j]? | continue
    unless defIdx.contains S do continue
    let some r := regs.find? (fun r => we r == we l && runs.all fun e => e l == e r) | continue
    -- the chain below `S`
    let mut todo : List String := [S]
    let mut seen : Std.HashSet String := {}
    let mut chain : Array Nat := #[]
    let mut ok := true
    let mut fuel := stmts.size + 1
    while ok && fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => fuel := 0
      | n :: rest =>
        todo := rest
        if seen.contains n then continue
        seen := seen.insert n
        match defIdx[n]? with
        | none => pure ()
        | some c =>
          match stmts[c]? with
          | some (.assign _ rhs) =>
            if okPack rhs then
              chain := chain.push c
              todo := Sparkle.IR.Reorder.refsOf rhs ++ todo
            else ok := false
          | _ => ok := false
    if ok && !chain.isEmpty then out := out.push (j, l, r, chain.qsort (· < ·))
  return out

/-- The script builder: registers `ved_inpU` / `ved_irS` (under the checker's
base) and returns the proof script of `U1Stmt C M stmtDecl`, built from the
DeepElab constants of `decl`.  The entry passes the same declaration for
both; the controls pass another declaration's DeepElab constants. -/
def buildDeepWith (stmtDecl decl : Name) (tbl : DeclTable) (nm : Names) (m : Sparkle.IR.AST.Module) :
    TermElabM Syntax := do
  let ns ← deepScope decl
  for s in deepParts do
    unless (← getEnv).contains (deepNameAt ns decl s) do
      throwError "{deepNameAt ns decl s} missing (run #verify_elab_deep {decl} first)"
  let deepC ← getConstInfo (deepNameAt ns decl "_deep")
  unless deepC.type.getAppFn.constName? == some ``Cdo do
    throwError "{deepNameAt ns decl "_deep"} is not a Cdo (memories are outside this slice)"
  let widths ← readWidths (deepC.type.getAppArgs[0]!)
  let k := widths.length
  if k == 0 then throwError "no register (outside this slice)"
  unless (regsOf m.body).length == k do
    throwError "module has {(regsOf m.body).length} registers, {deepNameAt ns decl "_deep"} has {k}"
  unless tbl.out.flat.length == 1 do throwError "not one output"
  let mut sigs : Array Term := #[]
  for (p, b) in tbl.ins.zip tbl.binders do
    match p with
    | .bv pw =>
      sigs := sigs.push (← `(PTy.sig (.bv $(quote pw)) ins $(quote ("_gen_" ++ b))))
    | .bit =>
      sigs := sigs.push (← `(PTy.sig .bit ins $(quote ("_gen_" ++ b))))
  let base := nm.mod.getPrefix
  let inpU := mkCIdent (base ++ `ved_inpU)
  let irS := mkCIdent (base ++ `ved_irS)
  let inpC := mkCIdent (deepNameAt ns decl "_inp")
  let deep := mkCIdent (deepNameAt ns decl "_deep")
  let nmC := mkCIdent (deepNameAt ns decl "_nm")
  addTermDef (base ++ `ved_inpU)
    (← `(fun (ins : Nat → String → Nat) (t : Nat) j => ($inpC $sigs* j).val t))
  addTermDef (base ++ `ved_irS)
    (← `(fun (ins : Nat → String → Nat) (t : Nat) =>
          Cdo.irState $deep $nmC ($inpU ins) t))
  let C := mkCIdent nm.contract
  let M := mkCIdent nm.mod
  let O := mkCIdent nm.outs
  let f := mkCIdent stmtDecl
  let B := mkCIdent nm.body
  let trace := mkCIdent (deepNameAt ns decl "_deep_trace")
  let next := mkCIdent (deepNameAt ns decl "_deep_next")
  let inits := mkCIdent (deepNameAt ns decl "_deep_inits")
  let out := mkCIdent (deepNameAt ns decl "_deep_out")
  -- per register: its slot name (through `_nm`), its bound, its invariant hypothesis
  let mut slotN : Array Term := #[]
  let mut slotV : Array Term := #[]
  for i in [0:k] do
    slotN := slotN.push (← `($nmC ⟨$(quote i), by decide⟩))
    slotV := slotV.push (← `($irS ins s ⟨$(quote i), by decide⟩))
  let mut inv : Term ← `(st $(slotN[k-1]!) = $(slotV[k-1]!))
  for i in (List.range (k - 1)).reverse do
    inv ← `(st $(slotN[i]!) = $(slotV[i]!) ∧ $inv)
  let hltIds ← (List.range k).toArray.mapM fun i => freshId s!"hlt{i}"
  let hRId ← freshId "hR"
  let hRIds ← (List.range k).toArray.mapM fun i => freshId s!"hR{i}"
  let hltTacs ← (List.range k).toArray.mapM fun i => do
    let h := hltIds[i]!
    let wS := Syntax.mkNumLit (toString widths[i]!)
    `(tactic| have $h:ident : ∀ ins t, $irS ins t ⟨$(quote i), by decide⟩ < 2 ^ $wS := by
        intro ins t
        unfold $irS:ident
        exact Eq.mpr (congrArg (· < 2 ^ _) (Cdo.irState_eq $deep $nmC hinj _ _ _)) (BitVec.isLt _))
  let hlIds ← (List.range k).toArray.mapM fun i => freshId s!"hl{i}"
  let hlTacs ← (List.range k).toArray.mapM fun i => do
    let h : Ident := hltIds[i]!
    `(tactic| have $(hlIds[i]!):ident := $h ins s)
  let locs : Array (TSyntax `ident) := hRIds ++ hlIds
  let hMods : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← hlIds.mapM fun h => `(Lean.Parser.Tactic.simpLemma| Nat.mod_eq_of_lt $h:ident)
  let hRs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← hRIds.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
  let hRTacs ← (List.range k).toArray.mapM fun i => do
    `(tactic| have $(hRIds[i]!):ident := $(← conjProj hRId i k))
  let holes : Array Term ← (List.range k).toArray.mapM fun _ => `(?_)
  let mut inpAts : Array Ident := #[]
  for j in [0:tbl.ins.length] do
    for sfx in [s!"_inp_at_{j}", s!"_inp_at_mk_{j}"] do
      if (← getEnv).contains (deepNameAt ns decl sfx) then
        inpAts := inpAts.push (mkCIdent (deepNameAt ns decl sfx))
  let mut inpL : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for i in inpAts do inpL := inpL.push (← `(Lean.Parser.Tactic.simpLemma| $i:ident))
  inpL := inpL.push (← `(Lean.Parser.Tactic.simpLemma| PTy.sig))
  let splitK : Lean.TSyntax `tactic ← if k == 1 then `(tactic| skip) else `(tactic| refine ⟨$[$holes],*⟩)
  let pre ← `(tactic| have hinj : ∀ i j, $nmC i = $nmC j → i = j := by decide)
  -- Bool-input fan-out (k ≥ 3 registers and a Bool data input): the `Fin.succ` context lookups of the
  -- later input slots stay stuck under `-Fin.reduceSucc`, and `simp_all` below then exhausts the recursion
  -- depth / heartbeats (once per register).  Tried right after `omega` (the `split` closers after it blow up on these goals before ever
  -- reaching a later alternative); for every other shape the alternative is `fail`, i.e. the closer order is unchanged.
  -- the shape: Bool input(s) shared by many registers.  Two registers count when three or more Bool inputs (the pair example)
  let fanShape : Bool := (k ≥ 3 && tbl.ins.any (· matches .bit)) || (k ≥ 2 && (tbl.ins.filter (· matches .bit)).length ≥ 3)
  let fanTac : Lean.TSyntax `tactic ←
    if fanShape then do
      -- a mask select `(m &&& a) ||| (~~~m &&& b)` leaves `lit &&& x` / `x &&& lit` with `lit = 2 ^ w - 1`
      let mut andL : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
      for w in (widths.eraseDups) do
        let lit := Syntax.mkNumLit (toString (2 ^ w - 1))
        let wS := Syntax.mkNumLit (toString w)
        andL := andL.push (← `(Lean.Parser.Tactic.simpLemma|
          show ∀ x : Nat, x &&& $lit = x % 2 ^ $wS from fun x => by
            rw [show ($lit : Nat) = 2 ^ $wS - 1 from by decide]; exact Nat.and_two_pow_sub_one_eq_mod x $wS))
        andL := andL.push (← `(Lean.Parser.Tactic.simpLemma|
          show ∀ x : Nat, $lit &&& x = x % 2 ^ $wS from fun x => by
            rw [Nat.and_comm, show ($lit : Nat) = 2 ^ $wS - 1 from by decide]; exact Nat.and_two_pow_sub_one_eq_mod x $wS))
      `(tactic| ((try simp only [Fin.reduceSucc, Fin.isValue]) <;> (try simp [-Fin.isValue]) <;> (try simp [Sparkle.IR.Semantics.widthOf.go]) <;> (try ved_widthof) <;> (try ved_pack_slots) <;> (try simp only [apply_ite BitVec.toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]) <;> (first | omega | ((try ved_bv_ctx) <;> (repeat' (split <;> (try simp [-Fin.isValue, $[$andL],*]) <;> (try simp_all))) <;> (try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_true_eq_false] at *) <;> omega) | ((repeat' split) <;> (try simp [-Fin.isValue, $[$andL],*]) <;> (try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_true_eq_false] at *) <;> omega) | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))))
    else `(tactic| fail)
  -- the one-cycle evaluation of the module's body: `simp`'s default 100000 steps (`Simp.Config.maxSteps`) for every shape that
  -- already closes; the Bool-input fan-out shape evaluates every register cone once per Bool-derived select
  let stepMax : Lean.TSyntax `num := Syntax.mkNumLit (toString (if fanShape then 4000000 else 100000))
  -- The output goal of the fan-out shape reads a 34-bit concatenation (flags and a 4-way mux over 32-bit registers) out of
  -- the packed register word.  One `simp` call over all of these lemmas gives a proof the kernel cannot check (`deep recursion
  -- detected`, measured step by step: each of the three calls below checks, the single call does not).  For that shape the
  -- same lemmas are applied in three calls; every other shape keeps the single call.
  let outSimp : Lean.TSyntax `tactic ←
    if fanShape then
      `(tactic| (
        try simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
          Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, envOfC, weOfC, chainMap, List.finRange,
          $nmC:ident, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat, reduceFinVal] at $locs* ⊢
        try simp [natJoin, widthOf, mask, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat] at $locs* ⊢
        try simp [Nat.shiftRight_eq_div_pow, or_mod _ _ _ _ rfl,
          $[$inpL],*, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat] at $locs* ⊢))
    else
      `(tactic| simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
          Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, envOfC, weOfC, chainMap, List.finRange,
          $nmC:ident, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat, reduceFinVal, natJoin, widthOf, mask, Nat.shiftRight_eq_div_pow, or_mod _ _ _ _ rfl,
          $[$inpL],*] at $locs* ⊢)
  let mainTac ← `(tactic| (
      refine ⟨by decide, by decide, by decide, ⟨$B, by decide⟩, ?_⟩
      apply outputs_of_order $B (by decide)
      apply outputs_of_step $C $M $B $f $O (by decide) (fun ins s st => $inv)
      · intro ins hok
        simp [st0, $C:ident, contractOf, regsOf, $M:ident, encodeInit, mask, declWidth,
          $irS:ident, Cdo.irState, $inits:ident, $nmC:ident, List.lookup, -Fin.isValue]
      · intro ins hok s st mems $hRId
        have hin := hok.1 s
        have hrst := hok.2 s
        $hRTacs*
        $hlTacs*
        simp [$C:ident, contractOf, Contract.dataInputs, $M:ident, declWidth] at hin hrst
        simp (maxSteps := $stepMax) [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalList,
          Sparkle.IR.Semantics.evalExpr.go, Sparkle.IR.Semantics.evalOp,
          widthOf, seedIn, applyNexts, $O:ident, $M:ident, $B:ident, declWidth,
          mask, hrst, or_mod _ _ _ _ rfl, Nat.shiftRight_eq_div_pow]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩
        · try rw [if_pos rfl]
          all_goals simp [srcOf, $C:ident, contractOf, applyIns, OTy.obs, PTy.obs, $nmC:ident]
          all_goals rw [$trace:ident]
          all_goals unfold $irS:ident $inpU:ident at $locs*
          all_goals simp only [CExpr.compile, $out:ident]
          all_goals $outSimp:tactic
          all_goals try simp only [$[$hRs],*]
          all_goals try simp only [$[$hMods],*]
          all_goals (first | omega | $fanTac:tactic | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))
        · $splitK:tactic
          all_goals simp only [List.find?, $nmC:ident]
          all_goals simp [-Fin.isValue]
          all_goals unfold $irS:ident at *
          all_goals simp only [Cdo.irState, $next:ident, CExpr.compile]
          all_goals unfold $inpU:ident at *
          all_goals simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
            Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, envOfC, weOfC, chainMap, List.finRange,
            $nmC:ident, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat, reduceFinVal, natJoin, widthOf, mask, Nat.shiftRight_eq_div_pow, or_mod _ _ _ _ rfl,
            $[$inpL],*, Signal.map, cond_eq_ite, bne_iff_ne, ne_eq] at $locs* ⊢
          all_goals (try simp only [$[$hRs],*])
          all_goals (first | omega | $fanTac:tactic | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))))
  -- Cone mode (option `sparkle.vedConeSplit`, default off: the script above is then generated unchanged).  Instead of ONE
  -- `simp` that evaluates the whole body (`stepModule`), the facts of `Tools.VedU1Cone.step_cone` are used: one equation
  -- `envF wire = value` per statement of the registers' and the output's cones (a few lines each), then the goals are
  -- rewritten with them.  See `notes/gaa/u1-fanout-report.md`, round 3.
  if sparkle.vedConeSplit.get (← getOptions) then
    let marksOn := sparkle.vedStageMarks.get (← getOptions)
    let marks : String → TermElabM (Array (TSyntax `tactic)) := fun l => do
      if marksOn then return #[← `(tactic| ved_stage $(Syntax.mkStrLit l))] else return #[]
    let b0 := orderBody m.body
    let stmts := b0.toArray
    let mut needed : Std.HashSet String := {}
    for st in b0 do
      match st with
      | .register _ _ (rs, _) i _ =>
        needed := needed.insert rs
        for n in Sparkle.IR.Reorder.refsOf i do needed := needed.insert n
      | _ => pure ()
    for p in m.outputs do needed := needed.insert p.name
    let written : Std.HashSet String := b0.foldl (fun acc st => match st with | .assign l _ => acc.insert l | _ => acc) {}
    -- the reads of the packed register word: `X = slice … ` equal to one register (see `findSlotReads`)
    let slotAt : Std.HashMap Nat (String × String × Array Nat) :=
      (findSlotReads m b0).foldl (fun h (j, l, r, ch) => h.insert j (l, r, ch)) {}
    let mut needStmt : Array Bool := Array.replicate stmts.size false
    let mut slotNeed : Array Nat := #[]
    for jj in [0:stmts.size] do
      let j := stmts.size - 1 - jj
      match stmts[j]? with
      | some (.assign l r) =>
        if needed.contains l then
          if let some (_, reg, chain) := slotAt[j]? then
            slotNeed := slotNeed.push j
            needed := needed.insert reg
            for c in chain do
              if let some (.assign _ rc) := stmts[c]? then
                for n in Sparkle.IR.Reorder.refsOf rc do
                  unless written.contains n do needed := needed.insert n
          else
            needStmt := needStmt.set! j true
            for n in Sparkle.IR.Reorder.refsOf r do needed := needed.insert n
      | _ => pure ()
    slotNeed := slotNeed.reverse
    -- the names whose width the equations need
    let mut widthNames : Array String := #[]
    let addW := fun (arr : Array String) (n : String) => if arr.contains n then arr else arr.push n
    for st in b0 do
      match st with
      | .register o _ (rs, _) i _ =>
        widthNames := addW widthNames o
        widthNames := addW widthNames rs
        for n in Sparkle.IR.Reorder.refsOf i do widthNames := addW widthNames n
      | _ => pure ()
    for j in [0:stmts.size] do
      if needStmt[j]! then
        match stmts[j]? with
        | some (.assign l r) =>
          widthNames := addW widthNames l
          for n in Sparkle.IR.Reorder.refsOf r do widthNames := addW widthNames n
        | _ => pure ()
    for j in slotNeed do
      if let some (l, reg, chain) := slotAt[j]? then
        widthNames := addW (addW widthNames l) reg
        for c in chain do
          if let some (.assign lc rc) := stmts[c]? then
            widthNames := addW widthNames lc
            for n in Sparkle.IR.Reorder.refsOf rc do widthNames := addW widthNames n
    for p in m.outputs do widthNames := addW widthNames p.name
    -- the width facts, in chunks of 40: one conjunction of more than about 100 conjuncts is past `synthInstance.maxSize`
    -- (the `Decidable` instance of `by decide +kernel`)
    let mut hWChunks : Array Term := #[]
    let mut hWty : Term ← `(True)
    let mut inChunk := 0
    for n in widthNames.reverse do
      hWty ← `(declWidth $M $(quote n) = $(quote (declWidth m n)) ∧ $hWty)
      inChunk := inChunk + 1
      if inChunk == 40 then
        hWChunks := hWChunks.push hWty
        hWty ← `(True)
        inChunk := 0
    if inChunk > 0 then hWChunks := hWChunks.push hWty
    let envFId ← freshId "envF"
    let nextsId ← freshId "nexts"
    let hstepId ← freshId "hstep"
    let hkeepId ← freshId "hkeep"
    let hasgId ← freshId "hasg"
    let hregId ← freshId "hreg"
    let hWIds ← hWChunks.mapM fun _ => freshId "hW"
    let hWLem ← hWIds.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
    let mut coneTacs : Array (TSyntax `tactic) := #[]
    let mut eqLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    let mut nextLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    -- the cone facts (every one speaks of `envF`): dropped before the closers, whose `simp [*]` / `simp_all` read the context
    let mut clearIds : Array Ident := #[]
    coneTacs := coneTacs.push (← `(tactic|
      obtain ⟨$envFId:ident, $nextsId:ident, $hstepId:ident, $hkeepId:ident, $hasgId:ident, $hregId:ident⟩ :=
        Tools.VedU1Cone.step_cone (declWidth $M) $B (by decide +kernel) (seedIn $M ins s st) mems))
    for (h, ty) in hWIds.zip hWChunks do
      coneTacs := coneTacs.push (← `(tactic| have $h:ident : $ty := by decide +kernel))
    let inputNames := m.inputs.map (·.name)
    -- the names read but not written: inputs and registers
    for n in needed.toList.toArray.qsort (· < ·) do
      unless written.contains n do
        let kId ← freshId "hk"
        let nq := quote n
        if inputNames.contains n then
          coneTacs := coneTacs.push (← `(tactic| have $kId:ident : $envFId $nq = ins s $nq := by
            rw [$hkeepId $nq (by decide +kernel)]; simp only [seedIn]; rw [if_pos (by decide +kernel)]))
        else
          coneTacs := coneTacs.push (← `(tactic| have $kId:ident : $envFId $nq = st $nq := by
            rw [$hkeepId $nq (by decide +kernel)]; simp only [seedIn]; rw [if_neg (by decide +kernel)]))
        eqLemmas := eqLemmas.push (← `(Lean.Parser.Tactic.simpLemma| $kId:ident))
        clearIds := clearIds.push kId
    -- the register names by index (`hR_i`, `hl_i` speak of `nm ⟨i, _⟩`)
    let mut regNames : Array String := #[]
    for i in [0:k] do
      let e := Lean.mkApp3 (Lean.mkConst ``Fin.mk) (Lean.mkNatLit 0) (Lean.mkNatLit i) (Lean.mkConst ``True.intro)
      let r ← Meta.whnf (Lean.mkApp (Lean.mkConst (deepNameAt ns decl "_nm")) e)
      match r with
      | .lit (.strVal nmStr) => regNames := regNames.push nmStr
      | _ => throwError "cone mode: cannot evaluate the name of register {i}"
    for j in slotNeed do
      let some (l, reg, chain) := slotAt[j]? | continue
      let hsId ← freshId "hs"
      let mut tacs : Array (TSyntax `tactic) := #[]
      let mut boundNames : Array String := #[reg]
      for c in chain do
        if let some (.assign _ rc) := stmts[c]? then
          for n in Sparkle.IR.Reorder.refsOf rc do
            if regNames.contains n && !boundNames.contains n then boundNames := boundNames.push n
      for c in chain.push j do
        let vId ← freshId "v"
        let hvId ← freshId "hv"
        let eId ← freshId "he"
        tacs := tacs.push (← `(tactic| obtain ⟨$vId:ident, $hvId:ident, $eId:ident⟩ := $hasgId $(quote c) _ _ rfl))
        tacs := tacs.push (← `(tactic| simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
          Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, Sparkle.IR.Semantics.widthOf, $[$hWLem],*, mask,
          or_mod _ _ _ _ rfl, Nat.shiftRight_eq_div_pow] at $hvId:ident))
        tacs := tacs.push (← `(tactic| subst $hvId:ident))
      for n in boundNames do
        let some i := regNames.findIdx? (· == n) | continue
        let bId ← freshId "hb"
        let wS := Syntax.mkNumLit (toString widths[i]!)
        tacs := tacs.push (← `(tactic| have $bId:ident : st $(quote n) < 2 ^ $wS := by
          have h := $(hlIds[i]!)
          rw [← $(hRIds[i]!)] at h
          exact h))
      tacs := tacs.push (← `(tactic| first | omega | fail $(quote s!"cone mode: slot read {l} = {reg}")))
      coneTacs := coneTacs.push (← `(tactic| have $hsId:ident : $envFId $(quote l) = st $(quote reg) := by $[$tacs]*))
      eqLemmas := eqLemmas.push (← `(Lean.Parser.Tactic.simpLemma| $hsId:ident))
      clearIds := clearIds.push hsId
    for j in [0:stmts.size] do
      match stmts[j]? with
      | some (.assign _ _) =>
        if needStmt[j]! then
          let vId ← freshId "v"
          let hvId ← freshId "hv"
          let eId ← freshId "he"
          coneTacs := coneTacs.push (← `(tactic| obtain ⟨$vId:ident, $hvId:ident, $eId:ident⟩ := $hasgId $(quote j) _ _ rfl))
          coneTacs := coneTacs.push (← `(tactic| simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
            Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, Sparkle.IR.Semantics.widthOf, $[$hWLem],*, mask,
            or_mod _ _ _ _ rfl, Nat.shiftRight_eq_div_pow] at $hvId:ident))
          coneTacs := coneTacs.push (← `(tactic| subst $hvId:ident))
          eqLemmas := eqLemmas.push (← `(Lean.Parser.Tactic.simpLemma| $eId:ident))
          clearIds := clearIds.push eId
      | some (.register ..) =>
        let uId ← freshId "u"
        let huId ← freshId "hu"
        let rId ← freshId "hr"
        coneTacs := coneTacs.push (← `(tactic| obtain ⟨$uId:ident, $huId:ident, $rId:ident⟩ := $hregId $(quote j) _ _ _ _ _ rfl))
        coneTacs := coneTacs.push (← `(tactic| simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
          Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, Sparkle.IR.Semantics.widthOf, $[$hWLem],*, mask,
          or_mod _ _ _ _ rfl, Nat.shiftRight_eq_div_pow] at $huId:ident))
        coneTacs := coneTacs.push (← `(tactic| subst $huId:ident))
        coneTacs := coneTacs.push (← `(tactic| simp only [$[$hWLem],*] at $rId:ident))
        nextLemmas := nextLemmas.push (← `(Lean.Parser.Tactic.simpLemma| $rId:ident))
        clearIds := clearIds.push rId
      | _ => pure ()
    let coneMain ← `(tactic| (
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨$B, by decide +kernel⟩, ?_⟩
      apply outputs_of_order $B (by decide +kernel)
      apply outputs_of_step $C $M $B $f $O (by decide +kernel) (fun ins s st => $inv)
      · intro ins hok
        simp [st0, $C:ident, contractOf, regsOf, $M:ident, encodeInit, mask, declWidth,
          $irS:ident, Cdo.irState, $inits:ident, $nmC:ident, List.lookup, -Fin.isValue]
      · intro ins hok s st mems $hRId
        have hin := hok.1 s
        have hrst := hok.2 s
        $hRTacs*
        $hlTacs*
        simp [$C:ident, contractOf, Contract.dataInputs, $M:ident, declWidth] at hin hrst
        $[$(← marks "C0 intro")]*
        $coneTacs*
        $[$(← marks "C1 facts")]*
        refine ⟨$envFId, $nextsId, mems, $hstepId, ?_, ?_⟩
        · simp only [$O:ident, List.mem_singleton, forall_eq]
          simp only [$[$eqLemmas],*]
          $[$(← marks "O1 out inlined")]*
          try rw [if_pos rfl]
          all_goals simp [srcOf, $C:ident, contractOf, applyIns, OTy.obs, PTy.obs, $nmC:ident]
          all_goals rw [$trace:ident]
          all_goals unfold $irS:ident $inpU:ident at $locs*
          all_goals simp only [CExpr.compile, $out:ident]
          all_goals $outSimp:tactic
          all_goals try simp only [$[$hRs],*]
          all_goals try simp only [$[$hMods],*]
          $[$(← marks "O2 out before closers")]*
          all_goals (first | ($[$(← marks "O2a omega")]*; omega) | (ved_stage "F0"; simp only [Fin.reduceSucc, Fin.isValue]; ved_stage "F1 reduceSucc"; simp [-Fin.isValue]; ved_stage "F2 simp"; (try simp [Sparkle.IR.Semantics.widthOf.go]); ved_stage "F3 widthOf.go"; (try ved_widthof); (try ved_pack_slots); ved_stage "F4 widthof pack"; omega))
          $[$(← marks "O3 out closed")]*
        · $splitK:tactic
          $[$(← marks "N0 split")]*
          all_goals simp only [$nmC:ident]
          all_goals simp [-Fin.isValue]
          all_goals simp only [$[$nextLemmas],*]
          all_goals simp only [$[$eqLemmas],*]
          all_goals unfold $irS:ident at *
          all_goals simp only [Cdo.irState, $next:ident, CExpr.compile]
          all_goals unfold $inpU:ident at *
          all_goals simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
            Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, envOfC, weOfC, chainMap, List.finRange,
            $nmC:ident, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat, reduceFinVal, natJoin, widthOf, mask, Nat.shiftRight_eq_div_pow, or_mod _ _ _ _ rfl,
            $[$inpL],*, Signal.map, cond_eq_ite, bne_iff_ne, ne_eq] at $locs* ⊢
          all_goals (try simp only [$[$hRs],*])
          all_goals (try clear $clearIds*)
          all_goals (try clear $hstepId $hkeepId $hasgId $hregId $hWIds*)
          all_goals (try clear $nextsId $envFId)
          $[$(← marks "N1 goals normalised")]*
          all_goals ($[$(← marks "N goal")]*; (try simp only [Tools.VedU1Cone.ite01]); (try simp only [Fin.reduceSucc, Fin.isValue]); $[$(← marks "G1 reduceSucc")]*; (try simp [-Fin.isValue, Tools.VedU1Cone.ite01]); (try simp only [Tools.VedU1Cone.ite01]); $[$(← marks "G2 simp")]*; (try simp [Sparkle.IR.Semantics.widthOf.go]); (try ved_widthof); (try ved_pack_slots); $[$(← marks "G4 pack")]*; (try simp only [apply_ite BitVec.toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Tools.VedU1Cone.ite01]); $[$(← marks "G5 ite")]*; (try simp [-Fin.isValue, Tools.VedU1Cone.ite_mod, Nat.mod_mod, Nat.mod_eq_of_lt, hrst, *]); $[$(← marks "G6 mod")]*; first | ($[$(← marks "H1 omega")]*; omega) | ($[$(← marks "H2 fanTac")]*; $fanTac:tactic) | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))
          $[$(← marks "N2 all closed")]*))
    let tacsC := (← marks "C-1 script start") ++ #[pre] ++ (← marks "C-0 after pre") ++ hltTacs ++ (← marks "C-0b after hlt") ++ #[coneMain]
    return (← `(by $[$tacsC]*))
  let tacs := #[pre] ++ hltTacs ++ #[mainTac]
  `(by $[$tacs]*)

/-- The entry: as `vedU1Entry` (one `synthesizeCombinational`, the same `m` checked
and returned), with the DeepElab-built script. -/
def vedU1DeepEntry (declName : Name) : TermElabM (Sparkle.IR.AST.Module × Design × Name) := do
  let tbl ← try readTable declName catch e => refuse declName "table" e.toMessageData
  unless tbl.out.flat.length == 1 do
    refuse declName "multi-output"
      m!"{tbl.out.flat.length} output projections; the synthesizer's multi-output port naming is unconfirmed, refused (v1: one output)"
  let (m, d) ← try Sparkle.Compiler.Elab.synthesizeCombinational declName
    catch e => refuse declName "synthesis" e.toMessageData
  let thm ← checkU1 declName declName declName m (.built (buildDeepWith declName declName tbl))
  return (m, d, thm)

/-- `#ved_u1_deep decl`: run the entry (after `#verify_elab_deep decl`); on
success print the theorem, its audit and the returned module. -/
elab "#ved_u1_deep " id:ident : command => do
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverload id
  Command.liftTermElabM do
    let (m, _, thm) ← vedU1DeepEntry decl
    let r ← Tools.VedStrictAudit.strictAudit thm
    logInfo m!"VED U1 OK {thm}: {Tools.VedStrictAudit.showNames r.axioms}\n{repr m}"

end Tools.VedU1Deep
