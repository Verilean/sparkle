/-
  IP.PQC.Proof.SpArbiterTop — the bridge from the GENERATED 7-client signer top
  (IP/PQC/SignerTopHWSharedAllKept3Tm.lean, `signerTopHWSharedAllKept3Tm`, scripts/pqc/gen_signer_top_hw.py
  --shared-all --kept3 --topmem --umem) to the register equations `Arb.Spec` (w = 3, n = 7) and `transparency_N` of
  IP/PQC/Proof/SpArbiter.lean (notes/pqc/shared-sponge.md, section 14).

  WHAT IS PROVED (kernel-checked, no `sorry`, no new axiom; see the `#print axioms` lines at the end):
  * for ANY state signal (no hypothesis): the arbiter registers, `canGrant`, `selIdx`, the shared sponge and the four
    units' port arguments of the generated top, and the next-state values of the ten arbiter registers, are what the
    generated text says (`tview`, `tnext0`, `tnextS`, `tcomb`, `tunits`, `top_units`);
  * `top_spec_fix`: at any fixpoint of the top's register equations, `Arb.Spec` holds for the 7-client arbiter;
  * `top_spec`, `top_sel`, `top_none`, `top_transparency`, `top_digest`: the same, `hsel`/`hnone` for n = 7 and
    `transparency_N`, for the top's own signals (`Signal.loop` of its next-state function), under `hc` below;
  * per unit (IP/PQC/Proof/SpArbiterTopArb.lean): the port it is called with IS the arbiter's view of its client
    index (`port_eq`), it sees nothing while it waits (`port_wait`), and each answered request returns `F ds len ins`
    of its own request, the same list as a dedicated sponge with the same contract (`client_transparency`).
  How: the elaborated definition of the top is read by three small commands (`#cdo_regs`, `#cdo_body`,
  `#cdo_widen`, section 1); no text is copied. The facts about the generated text are `Eq.refl`, checked by the
  kernel (`kernel_rfl`, `kernel_app`: the proof terms are given to the kernel without the elaborator's own defeq
  check, which unfolds the whole top; the kernel checks every one of them).

  WHAT STAYS A HYPOTHESIS HERE: `hc : StrictlyCausal (nextOf (tI x) (tB x))` (the top's next-state function is strictly
  causal; needed only to pass from "every fixpoint" to `Signal.loop`; PROVED in IP/PQC/Proof/SpArbiterCausal.lean,
  `top_hc`, where the theorems below are restated without it); `hS : _.S.OK` (the abstract sponge contract:
  Keccak/SHAKE and the handshake of the narrow sponge); the per-request premises of `transparency`; that each unit
  depends on its sponge only through the port contract and is latency-insensitive.
  NOT PROVED (here): `hc` (see SpArbiterCausal.lean); Keccak; liveness; the units' functions; the signature; the Verilog.
-/
import IP.PQC.SignerTopHWSharedAllKept3Tm
import IP.PQC.Proof.SpArbiterTopArb
import IP.PQC.Proof.SpArbiterBridge

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SpArbiterTop

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf run_eq)

noncomputable section

/-! ## 1. The loop body of the generated top, and its internal signals, without a copy

`#cdo_body` reads the ELABORATED definition of the generated top (`circuit do` elaborates to `runCircuitH inits body`)
and adds `topBody` and `topInits`: the same terms, as functions of the top's parameters (kernel-checked declarations).
`#cdo_widen` adds `topBodyW`: the same body (the same `Expr`s, register writes untouched), except that the final
`return r` becomes `return (TInt.mk <registers and lets in scope at the return> r)`. The fields are read by NAME from
the binders in scope at the `return` (the registers `aActR` .. `aEndR`, the lets `shSp`, `kg`, `dig`, `fors`, `lay`,
`canGrant`, `selIdx`): a generator change that renames or removes one of them makes the command fail, and every fact
of section 4 is checked by the kernel against the generated register writes. Nothing is copied by hand. -/

open Lean Elab Command Meta

/-- Close `a = b` with `Eq.refl a` WITHOUT the elaborator's own defeq check (which unfolds far more than needed on
    terms of this size); the kernel checks the proof when the declaration is added (a failing check is an error,
    nothing is assumed). -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let t ← whnfR (← g.getType)
  let some (α, a, _) := t.eq? | throwError "kernel_rfl: not an equality"
  let u ← getLevel α
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) α a)
  return []

/-- `kernel_app c a1 .. an`: close the goal with `@c a1 .. an` (ALL arguments explicit, each elaborated on its own),
    WITHOUT the elaborator's check that the arguments' types match (that check unfolds the top's body); the kernel
    checks the term when the declaration is added (a mismatch is a kernel error, nothing is assumed). -/
elab "kernel_app " c:ident args:(ppSpace colGt term:max)* : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let n ← realizeGlobalConstNoOverload c
    let mut es : Array Expr := #[]
    for a in args do
      es := es.push (← Lean.Elab.Term.elabTermAndSynthesize a none)
    g.assign (mkAppN (mkConst n) es)
    Lean.Elab.Tactic.replaceMainGoal []

/-- The de Bruijn index of the innermost binder called `n` (binder names innermost first). -/
private def bidx (names : List Name) (n : Name) : Option Nat :=
  names.findIdx? (fun m => m.eraseMacroScopes == n)

/-- The new `return` value: under the lets of `r`, `TInt.mk dom f1 .. f17 r`. -/
private partial def widenRet (fields : Array (Name × Bool)) (names : List Name) (r : Expr) : Except String Expr := do
  match r with
  | .letE n t v b nd => return .letE n t v (← widenRet fields (n :: names) b) nd
  | .mdata m b => return .mdata m (← widenRet fields names b)
  | _ =>
    let some d := bidx names `dom | throw "no binder `dom`"
    let mut args : Array Expr := #[.bvar d]
    for (f, isReg) in fields do
      let some i := bidx names f | throw s!"no binder `{f}` in scope at the return"
      args := args.push (if isReg then .proj ``Prod 0 (.bvar i) else .bvar i)
    return mkAppN (mkConst ``Sparkle.IP.PQC.Proof.SpArbiterTopArb.TInt.mk) (args.push r)

/-- `SignerOut d ↦ TInt d` everywhere on the spine of the body; the final `Circuit.pure' r` gets `widenRet`.
    Register writes (`Circuit.next ..`) are returned unchanged (the same `Expr`). -/
private partial def widenBody (fields : Array (Name × Bool)) (names : List Name) (e : Expr) : Except String Expr := do
  if e.isAppOf ``Sparkle.Core.Circuit.next then return e
  if e.isAppOfArity ``Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut 1 then
    return mkApp (mkConst ``Sparkle.IP.PQC.Proof.SpArbiterTopArb.TInt) e.appArg!
  if e.isAppOf ``Sparkle.Core.Circuit.pure' then
    let args := e.getAppArgs
    let n := args.size
    let α ← widenBody fields names args[n - 2]!
    let r ← widenRet fields names args[n - 1]!
    return mkAppN e.getAppFn ((args.set! (n - 2) α).set! (n - 1) r)
  match e with
  | .app f a => return e.updateApp! (← widenBody fields names f) (← widenBody fields names a)
  | .lam n t b _ => return e.updateLambdaE! (← widenBody fields names t) (← widenBody fields (n :: names) b)
  | .forallE n t b _ => return e.updateForallE! (← widenBody fields names t) (← widenBody fields (n :: names) b)
  | .letE n t v b nd =>
    return e.updateLet! (← widenBody fields names t) (← widenBody fields names v) (← widenBody fields (n :: names) b) nd
  | .mdata _ b => return e.updateMData! (← widenBody fields names b)
  | .proj _ _ b => return e.updateProj! (← widenBody fields names b)
  | _ => return e

/-- Rebuild the leading lambdas of `e`, applying `f` to the body under them (binder names innermost first). -/
private partial def underLams (f : List Name → Expr → Except String Expr) (names : List Name) (e : Expr) :
    Except String Expr := do
  match e with
  | .lam n t b bi => return .lam n t (← underLams f (n :: names) b) bi
  | _ => f names e

/-- `#cdo_widen src dst`: for `src params := runCircuitH inits body` (a `circuit do` returning `SignerOut`), add
    `dst := fun params => body'`, where `body'` is `body` with its `return r` replaced by `return (TInt.mk .. r)`. -/
elab "#cdo_widen " src:ident ppSpace dst:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let ci ← getConstInfoDefn n
  let fields : Array (Name × Bool) := #[(`aActR, true), (`aOwnR, true), (`aStR, true), (`aStdR, true), (`aDsR, true),
    (`aLenR, true), (`aBufV, true), (`aBufB, true), (`aBufL, true), (`aEndR, true), (`shSp, false), (`kg, false),
    (`dig, false), (`fors, false), (`lay, false), (`canGrant, false), (`selIdx, false)]
  let r := underLams (fun names e => do
      let e := e.consumeMData
      unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throw "the definition is not `runCircuitH inits body`"
      widenBody fields names e.getAppArgs[7]!) [] ci.value
  let v ← match r with
    | .ok v => pure v
    | .error s => throwError "#cdo_widen: {s}"
  let ty ← inferType v
  addDecl (.defnDecl { name := (← getCurrNamespace) ++ dst.getId, levelParams := ci.levelParams, type := ty, value := v,
                       hints := .abbrev, safety := .safe })

/-- `#cdo_body f body inits`: for `f params := runCircuitH inits body`, add `body := fun params => body` and
    `inits := fun params => inits` (the same terms; kernel-checked declarations). -/
elab "#cdo_body " src:ident ppSpace b:ident ppSpace i:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let ci ← getConstInfoDefn n
  for (nm, k) in [(b.getId, 7), (i.getId, 6)] do
    let r := underLams (fun _ e => do
        let e := e.consumeMData
        unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throw "not `runCircuitH inits body`"
        return e.getAppArgs[k]!) [] ci.value
    let v ← match r with
      | .ok v => pure v
      | .error s => throwError "#cdo_body: {s}"
    let ty ← inferType v
    addDecl (.defnDecl { name := (← getCurrNamespace) ++ nm, levelParams := ci.levelParams, type := ty, value := v,
                         hints := .abbrev, safety := .safe })

/-- `#cdo_regs f S`: for `f params := runCircuitH (αs := L) inits body`, add the reducible `S : List Type := L` (the
    register types, the same term as in `f`, so that `HList S` and the state type of `f` agree syntactically). -/
elab "#cdo_regs " src:ident ppSpace s:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let ci ← getConstInfoDefn n
  let mut e := ci.value
  while e.isLambda do e := e.bindingBody!
  e := e.consumeMData
  unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throwError "#cdo_regs: not `runCircuitH inits body`"
  let v := e.getAppArgs[1]!
  if v.hasLooseBVars then throwError "#cdo_regs: the register types depend on the parameters"
  let nm := (← getCurrNamespace) ++ s.getId
  addDecl (.defnDecl { name := nm, levelParams := [], type := mkApp (mkConst ``List [Level.one]) (mkSort Level.one), value := v,
                       hints := .abbrev, safety := .safe })
  setReducibleAttribute nm

#cdo_regs Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm TS
#cdo_body Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBody topInits
#cdo_widen Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyW

variable {dom : DomainConfig}

/-! ## 3. The top's inputs, its register state, and the arbiter slots -/

/-- The top's inputs, in port order. -/
structure TIn (dom : DomainConfig) where
  kgStart : Signal dom Bool
  signStart : Signal dom Bool
  clr : Signal dom Bool
  loadEn : Signal dom Bool
  loadData : Signal dom (BitVec 8)
  mLoadEn : Signal dom Bool
  bIn : Signal dom (BitVec 4)
  bDig : Signal dom (BitVec 5)
  hIn : Signal dom (BitVec 5)
  nTIn : Signal dom (BitVec 5)
  attemptCap : Signal dom (BitVec 33)
  outReady : Signal dom Bool


/-- The generated top's output record at inputs `x`, its loop body (`topBody`, the generated one), the widened body
    (`topBodyW`: the same body with the wider `return`), and the register initial values. -/
def tOut (x : TIn dom) := Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
abbrev tB (x : TIn dom) := topBody x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
abbrev tBW (x : TIn dom) := topBodyW x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
abbrev tI (x : TIn dom) := topInits x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady

/-- The generated top IS the view of its body at the loop of its next-state function (`runCircuitH`, kernel `rfl`). -/
theorem top_run (x : TIn dom) : tOut x = viewOf (tI x) (tB x) (Signal.loop (nextOf (tI x) (tB x))) := by
  kernel_rfl

/-- The internal signals of the generated top: the widened view at the top's OWN state loop
    `Signal.loop (nextOf (tI x) (tB x))` (the loop of `top_run`). -/
abbrev tInt (x : TIn dom) : TInt dom := viewOf (tI x) (tBW x) (Signal.loop (nextOf (tI x) (tB x)))

/-- The register state of the top is `HList TS` (`#cdo_regs`, section 1; declaration order of
    `signerTopHWSharedAllKept3Tm`: 32 sequencer registers, then the 10 arbiter registers aActR aOwnR aStR aStdR aDsR
    aLenR aBufV aBufB aBufL aEndR). `TS_eq` checks the slot types. -/
theorem TS_eq : TS = [BitVec 5, BitVec 3, BitVec 8, BitVec 2, BitVec 12, BitVec 13, BitVec 12, BitVec 2, BitVec 13,
  BitVec 13, BitVec 13, BitVec 160, BitVec 160, BitVec 176, BitVec 8, BitVec 6, BitVec 4, BitVec 5, BitVec 5, BitVec 5,
  BitVec 33, Bool, Bool, BitVec 3, Bool, Bool, Bool, BitVec 5, BitVec 5, BitVec 5, BitVec 5, BitVec 6,
  Bool, BitVec 3, Bool, Bool, BitVec 8, BitVec 16, Bool, BitVec 8, Bool, Bool] := rfl

/-- The arbiter slots 32 .. 41 of the state. -/
def rAct (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rOwn (s : HList TS) : BitVec 3 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rStR (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rStd (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rDs (s : HList TS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rLen (s : HList TS) : BitVec 16 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rBufV (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rBufB (s : HList TS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rBufL (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def rEnd (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1


/-! ## 4. What the generated top text says about the arbiter (each fact by kernel `rfl`, for ANY state signal `live`) -/

/-- The (widened) view of the top's body at a state signal `live`, and the generated body's next-state signal. -/
abbrev tV (x : TIn dom) (live : Signal dom (HList TS)) : TInt dom := viewOf (tI x) (tBW x) live
abbrev tN (x : TIn dom) (live : Signal dom (HList TS)) : Signal dom (HList TS) := nextOf (tI x) (tB x) live

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The arbiter registers of the view are the arbiter slots of the state. -/
theorem tview (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (tV x live).act.val t = rAct (live.val t) ∧ (tV x live).own.val t = rOwn (live.val t) ∧
    (tV x live).stR.val t = rStR (live.val t) ∧ (tV x live).std.val t = rStd (live.val t) ∧
    (tV x live).aDs.val t = rDs (live.val t) ∧ (tV x live).aLen.val t = rLen (live.val t) ∧
    (tV x live).bufV.val t = rBufV (live.val t) ∧ (tV x live).bufB.val t = rBufB (live.val t) ∧
    (tV x live).bufL.val t = rBufL (live.val t) ∧ (tV x live).endR.val t = rEnd (live.val t) :=
  by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The arbiter slots of the next-state signal at cycle 0 (the register initial values). -/
theorem tnext0 (x : TIn dom) (live : Signal dom (HList TS)) :
    rAct ((tN x live).val 0) = false ∧ rStR ((tN x live).val 0) = false ∧ rStd ((tN x live).val 0) = false ∧
    rBufV ((tN x live).val 0) = false :=
  by refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The arbiter slots of the next-state signal at cycle `t + 1`: the generated arbiter lines (`aActR <~ ...` ..
    `aBufL <~ ...`), read at cycle `t` of the view. -/
theorem tnextS (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := tV x live
    rAct ((tN x live).val (t + 1)) = (if V.canGrant.val t then true else if V.sp.done.val t then false else V.act.val t) ∧
    rOwn ((tN x live).val (t + 1)) = (if V.canGrant.val t then V.selIdx.val t else V.own.val t) ∧
    rStR ((tN x live).val (t + 1)) = V.canGrant.val t ∧
    rStd ((tN x live).val (t + 1)) = (if V.stR.val t then true else if V.sp.done.val t then false else V.std.val t) ∧
    rDs ((tN x live).val (t + 1)) = (if V.canGrant.val t then selDsV V t else V.aDs.val t) ∧
    rLen ((tN x live).val (t + 1)) = (if V.canGrant.val t then selLenV V t else V.aLen.val t) ∧
    rBufV ((tN x live).val (t + 1)) = (if pushT V t then true else (V.bufV.val t && !V.sp.inReady.val t)) ∧
    rBufB ((tN x live).val (t + 1)) = (if pushT V t then byteSel V t else V.bufB.val t) ∧
    rBufL ((tN x live).val (t + 1)) = (if pushT V t then lastSel V t else V.bufL.val t) ∧
    rEnd ((tN x live).val (t + 1)) =
      (if V.canGrant.val t then false else if (pushT V t && lastSel V t) then true else V.endR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- `canGrant`, `selIdx` and the shared sponge of the view. -/
theorem tcomb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := tV x live
    V.canGrant.val t = (!V.act.val t && reqAny V t) ∧ V.selIdx.val t = selV V t ∧
    V.sp = Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow V.stR V.aDs V.aLen V.bufV V.bufB V.bufL (Signal.pure true) := by
  intro V
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl


set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The units of the view, with the sponge-port arguments they are called with: keygen (client 0), digest (1),
    FORS (2) and the layer, whose four ports e, s, p, l are clients 3, 4, 5, 6. -/
theorem tunits (x : TIn dom) (live : Signal dom (HList TS)) :
    let V := tV x live
    (∃ a b c d e f g r o dn by_, V.kg = Sparkle.IP.PQC.KeygenHWKept3PortMem.keygenHWKept3PortMem a b c d e f g r o by_ dn ∧
      PortOK V 0#3 r o dn by_) ∧
    (∃ a b c d e r o dn by_, V.dig = Sparkle.IP.PQC.DigestHWPortMem.digestHWPortMem a b c d e r o by_ dn ∧
      PortOK V 1#3 r o dn by_) ∧
    (∃ a b c d e f g h i r o dn by_, V.fors = Sparkle.IP.PQC.ForsSignHWPortMem.forsSignHWPortMem a b c d e f g h i r o by_ dn ∧
      PortOK V 2#3 r o dn by_) ∧
    (∃ a b c d e f g h i j k r1 o1 b1 d1 r2 o2 b2 d2 r3 o3 b3 d3 r4 o4 b4 d4,
      V.lay = Sparkle.IP.PQC.HtLayerHWPortMem.htLayerHWPortMem a b c d e f g h i j k r1 o1 b1 d1 r2 o2 b2 d2 r3 o3 b3 d3 r4 o4 b4 d4 ∧
      PortOK V 3#3 r1 o1 d1 b1 ∧ PortOK V 4#3 r2 o2 d2 b2 ∧ PortOK V 5#3 r3 o3 d3 b3 ∧ PortOK V 6#3 r4 o4 d4 b4) := by
  intro V
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?k, ?pk⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?d, ?pd⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?f, ?pf⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?l,
      ?p1, ?p2, ?p3, ?p4⟩⟩
  case k => rfl
  case d => rfl
  case f => rfl
  case l => rfl
  all_goals (intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl)

/-! ## 5. At a fixpoint of the top's register equations, the view satisfies `TF` -/

open Sparkle.IP.PQC.Proof.SpArbiter

/-- At any FIXPOINT of the top's next-state function (any state signal that satisfies all register equations of the
    generated top), the view satisfies `TF`. No hypothesis on the units. -/
theorem tf_fix (x : TIn dom) (live : Signal dom (HList TS)) (hfix : ∀ t, live.val t = (tN x live).val t) :
    TF (tV x live) := by
  have hv := tview x live
  have h0 := tnext0 x live
  have hS := tnextS x live
  have hc := tcomb x live
  refine { act0 := ?_, stR0 := ?_, std0 := ?_, bufV0 := ?_, actS := ?_, ownS := ?_, stRS := ?_, stdS := ?_,
           dsS := ?_, lenS := ?_, bufVS := ?_, bufBS := ?_, bufLS := ?_, endS := ?_,
           cg := fun t => (hc t).1, sel := fun t => (hc t).2.1 }
  · rw [(hv 0).1, hfix 0]; exact h0.1
  · rw [(hv 0).2.2.1, hfix 0]; exact h0.2.1
  · rw [(hv 0).2.2.2.1, hfix 0]; exact h0.2.2.1
  · rw [(hv 0).2.2.2.2.2.2.1, hfix 0]; exact h0.2.2.2
  · intro t; rw [(hv (t + 1)).1, hfix (t + 1)]; exact (hS t).1
  · intro t; rw [(hv (t + 1)).2.1, hfix (t + 1)]; exact (hS t).2.1
  · intro t; rw [(hv (t + 1)).2.2.1, hfix (t + 1)]; exact (hS t).2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.2.2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.2.2.2.2.1, hfix (t + 1)]; exact (hS t).2.2.2.2.2.2.2.2.1
  · intro t; rw [(hv (t + 1)).2.2.2.2.2.2.2.2.2, hfix (t + 1)]; exact (hS t).2.2.2.2.2.2.2.2.2


/-! ## 6. The bridge for the 7-client top

Two forms. (FIX) For EVERY state signal that satisfies all register equations of the generated top (a fixpoint of
its next-state function `tN x`), the arbiter satisfies `Arb.Spec` and `transparency_N` holds: no hypothesis on the
units. (TOP) For the actual signals of `signerTopHWSharedAllKept3Tm` (`tInt x`, the view at `Signal.loop (tN x)`),
the same holds under ONE hypothesis `hc`: the top's next-state function is strictly causal (every feedback path
through the units passes through a register), which is what makes `Signal.loop` a fixpoint
(`Sparkle.Verification.LoopProps.loop_unfold`). `hc` is NOT proved here (notes/pqc/shared-sponge.md section 14). The
port / wait facts need no hypothesis at all. -/

/-- (FIX) `Arb.Spec` at any fixpoint of the top's register equations. -/
theorem top_spec_fix (x : TIn dom) (live : Signal dom (HList TS)) (hfix : ∀ t, live.val t = (tN x live).val t)
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    (tArb (tV x live) busy F).Spec :=
  tArb_spec_of _ (tf_fix x live hfix) busy F

/-- Under strict causality of the top's next-state function, its `Signal.loop` is a fixpoint
    (`Sparkle.Verification.LoopProps.loop_unfold`). -/
theorem top_fix (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x))) :
    ∀ t, (Signal.loop (nextOf (tI x) (tB x))).val t = (nextOf (tI x) (tB x) (Signal.loop (nextOf (tI x) (tB x)))).val t :=
  fun t => congrFun (congrArg Signal.val (Sparkle.Verification.LoopProps.loop_unfold _ hc)) t

/-- Under strict causality of the top's next-state function, the top's own signals satisfy `TF`. -/
theorem tf_top (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x))) :
    TF (tInt x) := by
  kernel_app tf_fix dom x (Signal.loop (nextOf (tI x) (tB x))) (top_fix x hc)

/-- (TOP) THE BRIDGE: the arbiter of the generated 7-client signer top satisfies `Arb.Spec` (w = 3). -/
theorem top_spec (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x)))
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    (tArb (tInt x) busy F).Spec :=
  tArb_spec_of _ (tf_top x hc) busy F

/-- (TOP) `hsel` / `hnone` for `n = 7`. -/
theorem top_sel (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x))) busy F (t : Nat) :
    (tArb (tInt x) busy F).sel.val t =
      BitVec.ofNat 3 (Arb.prioAux (fun j => ((tArb (tInt x) busy F).req (BitVec.ofNat 3 j)).val t) 0 (7 - 1)) :=
  tArb_sel _ (tf_top x hc) busy F t

theorem top_none (x : TIn dom) busy F (t : Nat) (j : BitVec 3) (hj : 7 ≤ j.toNat) :
    ((tArb (tInt x) busy F).req j).val t = false :=
  tArb_none _ busy F t j hj

/-- (TOP) `Arb.transparency_N` instantiated for the signer top (n = 7, w = 3). Hypotheses that REMAIN: `hc` (strict
    causality of the top's next-state function), `hS` (the abstract contract `Svc.OK` of the narrow sponge as driven
    by the arbiter: Keccak/SHAKE correctness and the handshake discipline), and the per-request premises (grant at
    `g`, empty buffer at `g`, first `done` at `d`, well-formed input). -/
theorem top_transparency (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x)))
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK)
    (g d : Nat) (hg : (tArb (tInt x) busy F).cg.val g = true) (hclean : (tArb (tInt x) busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb (tInt x) busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb (tInt x) busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb (tInt x) busy F).cIns ((tArb (tInt x) busy F).sel.val g) (g + 1) (d - g))) :
    let A := tArb (tInt x) busy F
    (A.req (A.sel.val g)).val g = true ∧
    (∀ j : BitVec 3, j.toNat < (A.sel.val g).toNat → (A.req j).val g = false) ∧
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false :=
  tArb_transparency _ (tf_top x hc) busy F hS g d hg hclean hge hd hfirst hwf

/-- (TOP) Per client `k` (0 keygen, 1 digest, 2 FORS, 3..6 layer e/s/p/l): `client_transparency` for the top. -/
theorem top_client_transparency (x : TIn dom)
    (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x)))
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK)
    (k : BitVec 3) (g d : Nat) (hg : (tArb (tInt x) busy F).cg.val g = true) (hk : (tArb (tInt x) busy F).sel.val g = k)
    (hclean : (tArb (tInt x) busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb (tInt x) busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb (tInt x) busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb (tInt x) busy F).cIns k (g + 1) (d - g))) :
    let A := tArb (tInt x) busy F
    (A.req k).val g = true ∧
    A.cOuts k (g + 1) (d - g) = F ((A.cDs k).val g) ((A.cLen k).val g) (A.cIns k (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns k (g + 1) (d - g) ∧
    (∀ (S' : Svc dom) (t0 d' : Nat), S'.OK → S'.F = F → S'.start.val t0 = true → S'.busy t0 = false → t0 ≤ d' →
      S'.done.val d' = true → (∀ t, t0 ≤ t → t < d' → S'.done.val t = false) →
      S'.ds.val t0 = (A.cDs k).val g → S'.len.val t0 = (A.cLen k).val g →
      S'.ins t0 (d' + 1 - t0) = A.cIns k (g + 1) (d - g) →
      S'.outs t0 (d' + 1 - t0) = A.cOuts k (g + 1) (d - g)) :=
  client_transparency (tInt x) (tf_top x hc) busy F hS k g d hg hk hclean hge hd hfirst hwf

/-- (TOP, no hypothesis) The sponge the arbiter drives IS the generated narrow sponge fed by the arbiter registers,
    and each unit of the top is called with port signals that are the arbiter's views of its client index:
    keygen 0, digest 1, FORS 2, layer ports e/s/p/l 3/4/5/6 (`PortOK`; with `port_eq`: `inReady = A.rdy k`,
    `outValid = A.ov k`, `outByte = A.S.outByte`, `done = A.dn k`). -/
theorem top_units (x : TIn dom) :
    let V := tInt x
    V.sp = Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow V.stR V.aDs V.aLen V.bufV V.bufB V.bufL (Signal.pure true) ∧
    (∃ a b c d e f g r o dn by_, V.kg = Sparkle.IP.PQC.KeygenHWKept3PortMem.keygenHWKept3PortMem a b c d e f g r o by_ dn ∧
      PortOK V 0#3 r o dn by_) ∧
    (∃ a b c d e r o dn by_, V.dig = Sparkle.IP.PQC.DigestHWPortMem.digestHWPortMem a b c d e r o by_ dn ∧
      PortOK V 1#3 r o dn by_) ∧
    (∃ a b c d e f g h i r o dn by_, V.fors = Sparkle.IP.PQC.ForsSignHWPortMem.forsSignHWPortMem a b c d e f g h i r o by_ dn ∧
      PortOK V 2#3 r o dn by_) ∧
    (∃ a b c d e f g h i j k r1 o1 b1 d1 r2 o2 b2 d2 r3 o3 b3 d3 r4 o4 b4 d4,
      V.lay = Sparkle.IP.PQC.HtLayerHWPortMem.htLayerHWPortMem a b c d e f g h i j k r1 o1 b1 d1 r2 o2 b2 d2 r3 o3 b3 d3 r4 o4 b4 d4 ∧
      PortOK V 3#3 r1 o1 d1 b1 ∧ PortOK V 4#3 r2 o2 d2 b2 ∧ PortOK V 5#3 r3 o3 d3 b3 ∧ PortOK V 6#3 r4 o4 d4 b4) :=
  ⟨(tcomb x _ 0).2.2, tunits x _⟩

/-- (TOP) Per unit: the digest unit (client 1) as an example of `client_transparency` + `port_outs` + `port_wait`
    stated on the digest's own port signals. For every request of the digest granted at `g` and answered at `d`, the
    bytes on the digest's own `spOutValid`/`spOutByte` port inputs over `g+1 .. d` are `F ds len ins` of its own
    request, equal to what a dedicated sponge with the same contract returns; while the digest does not own the
    grant its port shows no `inReady` / `outValid` / `done`. The same statement holds for each client index
    `0#3 .. 6#3` (keygen, digest, FORS, layer e/s/p/l) by `client_transparency`, `port_outs`, `port_wait` and
    `top_units`. -/
theorem top_digest (x : TIn dom) (hc : Sparkle.Verification.LoopProps.StrictlyCausal (nextOf (tI x) (tB x)))
    (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) :
    ∃ a b c d e r o dn by_, (tInt x).dig = Sparkle.IP.PQC.DigestHWPortMem.digestHWPortMem a b c d e r o by_ dn ∧
      (∀ t, (tArb (tInt x) busy F).own_ 1#3 t = false → r.val t = false ∧ o.val t = false ∧ dn.val t = false) ∧
      (∀ g d', (tArb (tInt x) busy F).cg.val g = true → (tArb (tInt x) busy F).sel.val g = 1#3 →
        (tArb (tInt x) busy F).bufV.val g = false → g + 1 ≤ d' → (tArb (tInt x) busy F).S.done.val d' = true →
        (∀ t, g + 1 ≤ t → t < d' → (tArb (tInt x) busy F).S.done.val t = false) →
        Svc.WF (acc (fun t => r.val t && (tInt x).dig.spInValid.val t)
          (fun t => ((tInt x).dig.spInByte.val t, (tInt x).dig.spInLast.val t)) (g + 1) (d' - g)) →
        acc (fun t => o.val t) (fun t => by_.val t) (g + 1) (d' - g) =
          F ((tInt x).dig.spDs.val g) ((tInt x).dig.spLen.val g)
            (acc (fun t => r.val t && (tInt x).dig.spInValid.val t)
              (fun t => ((tInt x).dig.spInByte.val t, (tInt x).dig.spInLast.val t)) (g + 1) (d' - g))) := by
  obtain ⟨-, -, ⟨a, b, c, d, e, r, o, dn, by_, hdig, hp⟩, -, -⟩ := top_units x
  refine ⟨a, b, c, d, e, r, o, dn, by_, hdig, fun t hw => port_wait _ busy F 1#3 r o dn by_ hp t hw, ?_⟩
  intro g d' hg hk hclean hge hd hfirst hwf
  have hins := port_ins (tInt x) busy F 1#3 r o dn by_ hp (g + 1) (d' - g)
  have houts := port_outs (tInt x) busy F 1#3 r o dn by_ hp (g + 1) (d' - g)
  have hwf' : Svc.WF ((tArb (tInt x) busy F).cIns 1#3 (g + 1) (d' - g)) := by rw [hins]; exact hwf
  obtain ⟨-, h2, -, -⟩ := client_transparency (tInt x) (tf_top x hc) busy F hS 1#3 g d' hg hk hclean hge hd hfirst hwf'
  rw [← houts, h2, hins]
  rfl


set_option maxHeartbeats 0 in
/-- The output record of the generated top is the `out` field of the widened view at the same state loop. -/
theorem tOut_eq (x : TIn dom) : tOut x = (tInt x).out := by
  kernel_rfl

end

end Sparkle.IP.PQC.Proof.SpArbiterTop

#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_run
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tOut_eq
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tview
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tnext0
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tnextS
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tcomb
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tunits
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tf_fix
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_spec_fix
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_fix
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.tf_top
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_spec
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_sel
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_none
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_transparency
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_units
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_digest
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.top_client_transparency
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTop.TS_eq
