import Tools.VedU1Entry
import Tools.DeepElab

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
open Tools.VedU1Contract Tools.VedU1Entry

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
  let fanTac : Lean.TSyntax `tactic ←
    if k ≥ 3 && tbl.ins.any (· matches .bit) then do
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
      `(tactic| ((try simp only [Fin.reduceSucc, Fin.isValue]) <;> (try simp [-Fin.isValue]) <;>
          (first | omega | ((repeat' split) <;> (try simp [-Fin.isValue, $[$andL],*]) <;> (try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_true_eq_false] at *) <;> omega) | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))))
    else `(tactic| fail)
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
        simp [stepModule, evalAssigns, regNexts, memNexts, Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalList,
          Sparkle.IR.Semantics.evalExpr.go, Sparkle.IR.Semantics.evalOp,
          widthOf, seedIn, applyNexts, $O:ident, $M:ident, $B:ident, declWidth,
          mask, hrst, or_mod _ _ _ _ rfl, Nat.shiftRight_eq_div_pow]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩
        · try rw [if_pos rfl]
          all_goals simp [srcOf, $C:ident, contractOf, applyIns, OTy.obs, PTy.obs, $nmC:ident]
          all_goals rw [$trace:ident]
          all_goals unfold $irS:ident $inpU:ident at $locs*
          all_goals simp only [CExpr.compile, $out:ident]
          all_goals simp [Sparkle.IR.Semantics.evalExpr, Sparkle.IR.Semantics.evalExpr.go,
            Sparkle.IR.Semantics.evalList, Sparkle.IR.Semantics.evalOp, envOfC, weOfC, chainMap, List.finRange,
            $nmC:ident, -Fin.isValue, -Fin.reduceFinMk, -Fin.reduceSucc, -Fin.reduceOfNat, reduceFinVal, natJoin, widthOf, mask, Nat.shiftRight_eq_div_pow, or_mod _ _ _ _ rfl,
            $[$inpL],*] at $locs* ⊢
          all_goals try simp only [$[$hRs],*]
          all_goals try simp only [$[$hMods],*]
          all_goals (first | omega | ((repeat' split) <;> omega) | ((repeat' split) <;> simp_all <;> omega))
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
