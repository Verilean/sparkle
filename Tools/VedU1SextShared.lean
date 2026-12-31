import Lean
import Tools.VedInvocationDom
import Tools.VedU1Heavy

/-!
# An operation feeding a `signExtend` over wide inputs: the shared value, decided (`ved_sext_shared`)

`(a + b).map (signExtend 32 ·)` with 16-bit `a`, `b` takes the wide path of `Tools/VedU1Entry.lean`
(2^32 input values, too many to decide).  There `omega` sees the specification's
`(signExtend 32 (ofNat 16 x0 + ofNat 16 x1)).toNat` and the circuit's replicated MSB (a `|||` chain over
`(x0 + x1) % 65536`) as opaque atoms.  Both sides depend on the inputs only through ONE 16-bit value,
the operation's result.  `ved_sext_shared`:

1. finds the operand `B : BitVec w` of the goal's `signExtend` (exactly one, `w ≤ 16`) and the circuit's
   value `X % 2^w` (exactly one such atom with a compound `X`);
2. names it: `generalize X % 2^w = s`, and proves `B = BitVec.ofNat w s` (`toNat` and `omega`, from the
   input range facts), rewrites with it;
3. if no input is left in the goal, brings both sides to `Nat` arithmetic (`toNat_signExtend`,
   numerals) and decides `∀ s < 2^w` by the kernel in chunks of 2^10 (`Tools.VedInvocationDom.chunks`).

Any step that does not apply fails the tactic (the caller's other closers run).  The script is
UNTRUSTED: the kernel checks the proof term.
-/

namespace Tools.VedU1SextShared

open Lean Meta Elab Tactic

/-- `x % c` with a numeral `c` and a compound `x` mentioning a free variable -/
private def isModAtom (e : Expr) : Option (Expr × Nat) :=
  if e.isAppOfArity ``HMod.hMod 6 then
    match (e.getArg! 5).nat? with
    | some c => if (e.getArg! 4).isFVar || !(e.getArg! 4).hasFVar then none else some (e.getArg! 4, c)
    | none => none
  else none

/-- debugging only (`VED_SEXT_DEBUG` set): why the tactic stopped, on stderr (a failed `first`
alternative rolls back logged messages) -/
private def dbg (msg : MessageData) : MetaM Unit := do
  if (← IO.getEnv "VED_SEXT_DEBUG").isSome then
    IO.eprintln s!"ved_sext_shared: {((← msg.toString).replace "\n" " ").take 400}"

elab "ved_sext_shared" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  -- fail at once without a `signExtend` (`find?` is cached on shared subterms; the walk below is not)
  unless (tgt.find? (·.isAppOfArity ``BitVec.signExtend 3)).isSome do
    throwError "ved_sext_shared: no signExtend"
  dbg m!"goal {← ppExpr tgt}"
  let ops ← IO.mkRef (#[] : Array Expr)
  let mods ← IO.mkRef (#[] : Array (Expr × Nat))
  let rec go (e : Expr) : MetaM Unit := do
    if e.isAppOfArity ``BitVec.signExtend 3 then
      let b := e.getArg! 2
      unless (← ops.get).contains b do ops.modify (·.push b)
    if let some m := isModAtom e then
      unless (← mods.get).any (·.1 == m.1) do mods.modify (·.push m)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ => go t; go b
    | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  go tgt
  dbg m!"operands {← (← ops.get).mapM fun e => (ppExpr e : MetaM Format)}"
  let #[b] ← ops.get | throwError "ved_sext_shared: not exactly one signExtend operand"
  let some w ← (evalNat ((← whnfR (← inferType b)).appArg!)).run | throwError "ved_sext_shared: width"
  unless w ≤ 16 do throwError "ved_sext_shared: operand wider than 16 bits"
  let cands := (← mods.get).filter fun (m : Expr × Nat) => m.2 == 2 ^ w
  dbg m!"{cands.size} candidates of width {w}"
  let bS ← Term.exprToSyntax b
  let wS := Syntax.mkNumLit (toString w)
  let mS := Syntax.mkNumLit (toString (2 ^ w))
  let s := mkIdent `ved_s
  let hs := mkIdent `ved_hs
  let hb := mkIdent `ved_hb
  let hlt := mkIdent `ved_hlt
  -- the shared value is the candidate `X % 2^w` with `B = ofNat w (X % 2^w)` after which no input is left
  let mut found := false
  for (x, _) in cands do
    if found then continue
    let st ← saveState
    try
      let xS ← Term.exprToSyntax x
      evalTactic (← `(tactic| generalize $hs:ident : $xS % $mS = $s:ident))
      evalTactic (← `(tactic| have $hb:ident : $bS = BitVec.ofNat $wS $s := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
            BitVec.toNat_neg, Nat.reducePow]
          omega))
      evalTactic (← `(tactic| rw [$hb:ident]))
      evalTactic (← `(tactic| have $hlt:ident : $s < 2 ^ $wS := by omega))
      evalTactic (← `(tactic| clear $hb:ident $hs:ident))
      -- no input may be left: the goal is a statement about `ved_s` alone
      withMainContext do
        let sF ← getFVarId s
        let t ← instantiateMVars (← getMainTarget)
        if ((Lean.collectFVars {} t).fvarIds).any (· != sF) then
          dbg m!"candidate {← ppExpr x}: inputs left in {← ppExpr t}"
          throwError "ved_sext_shared: the goal still mentions the inputs"
      found := true
    catch e =>
      dbg m!"candidate {← ppExpr x}: {e.toMessageData}"
      st.restore
  unless found do throwError "ved_sext_shared: no shared value"
  dbg m!"shared value found; deciding"
  try
      -- the kernel's evaluation is shallower on numerals and `Nat` arithmetic than on unfolded
      -- `2 ^ (1 + … + 1)` and on `signExtend` through `BitVec.ofInt`
      evalTactic (← `(tactic| try simp only [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
          decide_eq_true_eq]))
      dbg m!"to decide {← ppExpr (← getMainTarget)}"
      evalTactic (← `(tactic| revert $hlt:ident $s:ident))
      if w ≤ 10 then
        evalTactic (← `(tactic| decide +kernel))
      else
        let k := 2 ^ (w - 10)
        let mut t : Term ← `(Tools.VedInvocationDom.allLt_zero _)
        for _ in [0:k] do
          t ← `(Tools.VedInvocationDom.allLt_succ _ _ $t ?_)
        let kS := Syntax.mkNumLit (toString k)
        evalTactic (← `(tactic| apply Tools.VedInvocationDom.chunks 1024 $kS))
        evalTactic (← `(tactic| refine $t))
        evalTactic (← `(tactic| all_goals decide +kernel))
  catch e =>
    dbg m!"decide: {e.toMessageData}"
    throw e

/-- A sign bit that a case split has fixed: every `X / c` (`X : Nat` not a numeral, `c` a numeral) that
`omega` proves to be `0` or `1` from the hypotheses is replaced by that value.  The sign extension's
replicated MSB (`X / 2^(w-1) % 2 * 2^k ||| …`) then becomes a numeral. -/
elab "ved_msb_eval" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let st ← IO.mkRef (#[] : Array Expr)
  let rec go (e : Expr) : MetaM Unit := do
    if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat?.isSome && (e.getArg! 4).nat?.isNone &&
        !e.hasLooseBVars && (e.getArg! 0).isConstOf ``Nat then
      unless (← st.get).contains e do st.modify (·.push e)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ => go t; go b
    | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  go tgt
  for x in ← st.get do
    let stx ← Term.exprToSyntax x
    evalTactic (← `(tactic| first
      | (have hv : $stx = 0 := by omega
         simp only [hv]; clear hv)
      | (have hv : $stx = 1 := by omega
         simp only [hv]; clear hv)
      | skip))

/-- debugging only: the goal before the closing `omega` of `ved_sext_split` (stderr) -/
elab "dbg_goal_sext" : tactic => withMainContext do
  dbg m!"split: before omega {← ppExpr (← getMainTarget)}"

/-- debugging only: the whole goal (hypotheses too) where `omega` failed (stderr) -/
elab "dbg_goal_full" : tactic => withMainContext do
  if (← IO.getEnv "VED_SEXT_DEBUG").isSome then
    let g ← ppGoal (← getMainGoal)
    IO.eprintln s!"ved_sext_split: omega failed on\n{g.pretty}"

/-- Two (or more) sign extensions combined (`signExtend 32 a + signExtend 32 b`): no single shared
value, but each operand's sign bit fixes its replicated MSB.  Both sides as `Nat` arithmetic
(`toNat_signExtend`, `msb_eq_decide`), one case per sign bit (`split`), the circuit's MSB fixed in each
case (`ved_msb_eval`), the numeral `|||` operand folded into a sum (`vedOrAdd`), then `omega`.  The
caller bounds it (`ved_budget`); it fails at once on a goal without a `signExtend`. -/
elab "ved_sext_split" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isAppOfArity ``BitVec.signExtend 3)).isSome do
    throwError "ved_sext_split: no signExtend"
  dbg m!"split: goal {← ppExpr tgt}"
  evalTactic (← `(tactic| simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_signExtend,
      BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.reducePow,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]))
  dbg m!"split: after simp {← ppExpr (← getMainTarget)}"
  evalTactic (← `(tactic| repeat' split))
  for g in ← getGoals do
    dbg m!"split: case {← ppExpr (← instantiateMVars (← g.getType))}"
  evalTactic (← `(tactic| all_goals (
      ved_msb_eval
      (try simp (disch := omega) only [Nat.zero_mul, Nat.one_mul, Nat.zero_or, Nat.or_zero, Nat.zero_mod,
        Nat.one_mod, Nat.mod_self, Nat.reducePow, Nat.reduceOr, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
        Tools.VedU1Heavy.vedOrAdd])
      -- the input range facts are stated as `x < 2 ^ w`: numerals for `omega`
      (try simp only [Nat.reducePow] at *)
      (try (dbg_goal_sext))
      first | omega | (dbg_goal_full; fail "ved_sext_split: omega"))))

end Tools.VedU1SextShared
