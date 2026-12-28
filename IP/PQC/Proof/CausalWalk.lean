/-
  IP.PQC.Proof.CausalWalk — the meta program that BUILDS causality proofs (`IP.PQC.Proof.Causal.J`) over the
  elaborated hardware terms (notes/pqc/shared-sponge.md, section 15).

  The walker only constructs proof terms from the lemmas of `IP.PQC.Proof.Causal`; it is not trusted: every
  declaration it produces is added with `addDecl`, i.e. checked by the kernel (a wrong term is a kernel error).

  * `#causal_lemma c` adds `L.c` (namespace `Sparkle.IP.PQC.Proof.CausalWalk.L`): for a hardware definition `c`
    (parameters: signals and others; result: a signal or a structure of signals),
    `∀ (non-signal params) R, Mono R → ∀ p q, J R p q → … → J R (c ps).f (c qs).f ∧ …` for every signal field `f`.
    It walks the definition's elaborated body (a `circuit do` is `runCircuitH`: a `Signal.loop` of registers).
    Hardware definitions met on the way get their own lemma first (each is walked once and reused).
  * `causal_body` (tactic) closes `∀ s1 s2, J dom (RL dom (fun _ => True) σ s1 s2) σ (N s1) (N s2)` for a loop
    body `N` (the next-state function of a `circuit do`): every feedback path of `N` passes through a register.
  Rules: `Signal.register` (`J_reg`), `Signal.loop` (`J_loop`), the three memory primitives, projections of hardware
  definitions (their lemma) and of constructors, and the generic pointwise rule: after unfolding operators and
  instances to `⟨fun t => body⟩`, the maximal reads `X.val t` of varying signals are abstracted and the signal is
  rebuilt as `ap (.. (ap (pure G) X1) ..) Xn` (`J_ap`); a read at another cycle is an error. Each subterm is walked
  once, in the outermost context its atoms allow (results are moved inward by `J_imp`), and the proof terms are built
  without binders around shared subproofs (`lamAbs`), so they stay DAG-sized (the digest's lemma: about 60 thousand
  objects).
-/
import Lean
import IP.PQC.Proof.Causal

namespace Sparkle.IP.PQC.Proof.CausalWalk

open Lean Meta Elab
open Sparkle.IP.PQC.Proof.Causal

/-- A context: the predicate `R`, a proof of `Mono R`, and the implication to its parent context. -/
structure Ctx where
  R : Expr
  mono : Expr
  parent : Option Nat
  impParent : Expr
  depth : Nat := 0
  deriving Inhabited

/-- A varying signal (a parameter or a loop state): its right-hand copy, the proof `J dom R_home α lhs rhs`. -/
structure Atom where
  rhs : Expr
  proof : Expr
  home : Nat
  dom : Expr
  ty : Expr
  deriving Inhabited

/-- The result of a walk: the two instances (as the proof states them) and the proof `J R lhs rhs`. -/
structure Res where
  lhs : Expr
  rhs : Expr
  proof : Expr
  deriving Inhabited

structure St where
  ctxs : Array Ctx := #[]
  curIdx : Nat := 0
  shChild : Std.HashMap Nat Nat := {}
  atoms : Std.HashMap FVarId Atom := {}
  cache : Std.HashMap (Expr × Nat) Res := {}
  varCache : Std.HashMap Expr (Option Nat) := {}
  whnfCache : Std.HashMap Expr Expr := {}
  impCache : Std.HashMap (Nat × Nat) Expr := {}
  unitCache : Std.HashMap (Expr × Nat) (Expr × Array Expr × Array Expr) := {}
  /-- the definition whose own lemma is being built (unfolded, never used as a lemma) -/
  self : Name := .anonymous
  steps : Nat := 0

abbrev WM := StateRefT St MetaM

def lemmaName (c : Name) : Name := `Sparkle.IP.PQC.Proof.CausalWalk.L ++ c

register_option causal.trace : Bool := { defValue := false, descr := "trace the causality walker" }

/-! ## Helpers -/

def dbg (msg : String) : MetaM Unit := do
  if causal.trace.get (← getOptions) then
    if let some f ← IO.getEnv "CAUSAL_LOG" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn msg
      h.flush

def isSignalTy (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Sparkle.Core.Signal.Signal 2 then
    return some (ty.getArg! 0, ty.getArg! 1)
  return none

def elemTy (e : Expr) : MetaM (Expr × Expr) := do
  match ← isSignalTy (← inferType e) with
  | some p => return p
  | none => throwError "causal: not a signal: {(← ppExpr e).pretty.take 300}"

def curCtx : WM Ctx := do let s ← get; return s.ctxs[s.curIdx]!

/-- The deepest home context of the varying atoms of `e` (`none`: `e` mentions no varying atom). Memoized per
    subterm: the terms are DAGs with heavy sharing. -/
partial def homeOf (e : Expr) : WM (Option Nat) := do
  if !e.hasFVar then return none
  if let some b := (← get).varCache.get? e then return b
  let deeper (a b : Option Nat) : WM (Option Nat) := do
    match a, b with
    | none, x => return x
    | x, none => return x
    | some i, some j =>
      let ctxs := (← get).ctxs
      return some (if ctxs[i]!.depth ≥ ctxs[j]!.depth then i else j)
  let b ← match e with
    | .fvar f => pure ((← get).atoms.get? f |>.map (·.home))
    | .app f a => do deeper (← homeOf f) (← homeOf a)
    | .lam _ t b _ => do deeper (← homeOf t) (← homeOf b)
    | .forallE _ t b _ => do deeper (← homeOf t) (← homeOf b)
    | .letE _ t v b _ => do deeper (← deeper (← homeOf t) (← homeOf v)) (← homeOf b)
    | .mdata _ b => homeOf b
    | .proj _ _ b => homeOf b
    | _ => pure none
  modify fun s => { s with varCache := s.varCache.insert e b }
  return b

def isVarying (e : Expr) : WM Bool := do return (← homeOf e).isSome

/-- `fun bs => e` built with `Expr.abstract` (which keeps the sharing of `e`; `mkLambdaFVars` does not, and the proof
    terms here are DAGs with heavy sharing). -/
def lamAbs (bs : Array Expr) (e : Expr) (pi := false) : MetaM Expr := do
  let mut r := e.abstract bs
  for k in [0:bs.size] do
    let i := bs.size - 1 - k
    let d ← bs[i]!.fvarId!.getDecl
    let ty := d.type.abstractRange i bs
    r := if pi then .forallE d.userName ty r .default else .lam d.userName ty r .default
  return r

/-- Does `e` contain the free variable `x`? (shared subterms visited once) -/
def containsFV (e : Expr) (x : Expr) : Bool :=
  (e.findExt? fun s => if !s.hasFVar then .done else if s == x then .found else .visit).isSome

/-- `∀ t, R_from t → R_to t` along the parent chain (`to` must be an ancestor of `from`, or equal). -/
partial def impChain (fr to : Nat) : WM Expr := do
  if let some p := (← get).impCache.get? (fr, to) then return p
  let ctxs := (← get).ctxs
  let c := ctxs[fr]!
  let p ← if fr == to then
      withLocalDeclD `t (mkConst ``Nat) fun tv => withLocalDeclD `h (mkApp c.R tv) fun hv => mkLambdaFVars #[tv, hv] hv
    else
      match c.parent with
      | none => throwError "causal: a signal is used outside its context (a feedback path without a register?)"
      | some par =>
        if par == to then pure c.impParent else do
          let rest ← impChain par to
          pure (mkAppN (mkConst ``imp_trans) #[c.R, ctxs[par]!.R, ctxs[to]!.R, c.impParent, rest])
  modify fun s => { s with impCache := s.impCache.insert (fr, to) p }
  return p

def pushCtx (c : Ctx) : WM Nat := do
  let ctxs := (← get).ctxs
  let d := match c.parent with | some p => ctxs[p]!.depth + 1 | none => 0
  modify fun s => { s with ctxs := s.ctxs.push { c with depth := d } }
  return (← get).ctxs.size - 1

/-- The `Sh` child of context `i` (memoized). -/
def shOf (i : Nat) : WM Nat := do
  if let some j := (← get).shChild.get? i then return j
  let c := (← get).ctxs[i]!
  let j ← pushCtx { R := mkApp (mkConst ``Sh) c.R, mono := mkApp2 (mkConst ``mono_sh) c.R c.mono, parent := some i,
                    impParent := mkApp2 (mkConst ``imp_sh) c.R c.mono }
  modify fun s => { s with shChild := s.shChild.insert i j }
  return j

def withCtx (i : Nat) (k : WM α) : WM α := do
  let old := (← get).curIdx
  modify fun s => { s with curIdx := i }
  try k finally modify fun s => { s with curIdx := old }

/-- Is `anc` an ancestor of (or equal to) `c`? -/
partial def isAnc (anc c : Nat) : WM Bool := do
  if anc == c then return true
  match (← get).ctxs[c]!.parent with
  | some p => isAnc anc p
  | none => return false

/-- Instantiate a chain of `let`s in one pass (linear). -/
partial def zetaChain (e : Expr) : Expr :=
  go e #[]
where
  go (e : Expr) (vals : Array Expr) : Expr :=
    match e with
    | .letE _ _ v b _ => go b (vals.push (v.instantiateRev vals))
    | .mdata _ b => go b vals
    | _ => e.instantiateRev vals

/-- One unfolding step: whnf at instance transparency, else one delta step of the head. -/
def stepUnfold (e : Expr) : MetaM Expr := do
  let e1 ← withTransparency .instances <| whnf e
  if e1 != e then return e1
  match ← unfoldDefinition? e with
  | some e2 => return e2
  | none => return e

/-- A hardware definition that gets its own lemma. -/
def isUnit (c : Name) : MetaM Bool := do
  if !((`Sparkle.IP).isPrefixOf c) || (`Sparkle.IP.PQC.Proof).isPrefixOf c then return false
  if c.isInternalDetail then return false
  let env ← getEnv
  let some (.defnInfo ci) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← Meta.isMatcher c) then return false
  if (env.getProjectionFnInfo? c).isSome then return false
  forallTelescope ci.type fun _ out => do
    if (← isSignalTy out).isSome then return true
    let out ← whnfR out
    match out.getAppFn with
    | .const s _ => return isStructure env s && !(isClass env s)
    | _ => return false

/-- whnf (instances) of a structure value to a constructor application (cached). -/
partial def toCtor (s : Expr) : WM Expr := do
  if let some v := (← get).whnfCache.get? s then return v
  let t0 ← IO.monoMsNow
  let mut e := s
  for _ in [0:64] do
    let e1 ← withTransparency .instances <| whnf e
    if e1.getAppFn.isConst then
      if let some (.ctorInfo _) := (← getEnv).find? e1.getAppFn.constName! then
        e := e1; break
    -- a projection of a value that needs delta: reduce the value first
    if let .proj _ j x := e1.getAppFn then
      let x' ← toCtor x
      if x'.getAppFn.isConst then
        if let some (.ctorInfo cv) := (← getEnv).find? x'.getAppFn.constName! then
          e := mkAppN (x'.getArg! (cv.numParams + j)) e1.getAppArgs
          continue
    match ← unfoldDefinition? e1 with
    | some e2 => e := e2
    | none => e := e1; break
  modify fun st => { st with whnfCache := st.whnfCache.insert s e }
  let dt := (← IO.monoMsNow) - t0
  if dt > 200 then dbg s!"causal: toCtor {dt} ms"
  return e

/-! ## The walk -/

mutual

/-- Walk a signal-typed term at the current context. -/
partial def walk (e : Expr) : WM Res := do
  let ci := (← get).curIdx
  if let some r := (← get).cache.get? (e, ci) then return r
  let h ← homeOf e
  let r ← (do
    match h with
    | some h =>
      if h != ci && (← isAnc h ci) then
        -- walk at the term's own (outer) context, once, and move the result inward
        let r ← withCtx h (walk e)
        let imp ← impChain ci h
        let ctxs := (← get).ctxs
        let (dom, α) ← elemTy r.lhs
        pure ⟨r.lhs, r.rhs, mkAppN (mkConst ``J_imp) #[dom, ctxs[h]!.R, ctxs[ci]!.R, α, r.lhs, r.rhs, imp, r.proof]⟩
      else walkCore e
    | none => walkCore e)
  modify fun s => { s with cache := s.cache.insert (e, ci) r, steps := s.steps + 1 }
  if (← get).steps % 2000 == 0 then
    dbg s!"causal: {(← get).steps} steps, {(← get).ctxs.size} ctxs"
  return r

partial def refl (e : Expr) : WM Res := do
  let c ← curCtx
  let (dom, α) ← elemTy e
  return ⟨e, e, mkAppN (mkConst ``J_refl) #[dom, c.R, α, e]⟩

partial def walkCore (e : Expr) : WM Res := do
  if !(← isVarying e) then return ← refl e
  match e with
  | .mdata _ b => walk b
  | .fvar f => atomUse f
  | .letE .. => walk (zetaChain e)
  | .proj S j s => walkProj S j s #[]
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      if c == ``Sparkle.Core.Signal.Signal.register && args.size == 4 then return ← ruleReg fn args
      if c == ``Sparkle.Core.Signal.Signal.loop && args.size == 4 then return ← ruleLoop fn args
      if c == ``Sparkle.Core.Signal.Signal.memory && args.size == 7 then return ← ruleMem fn args 0
      if c == ``Sparkle.Core.Signal.Signal.memoryComboRead && args.size == 7 then return ← ruleMem fn args 1
      if c == ``Sparkle.Core.Signal.Signal.memoryWithInit && args.size == 8 then return ← ruleMem fn args 2
      if c == ``Sparkle.Core.Signal.Signal.mk && args.size == 3 then return ← rulePoint fn args
      if let some info ← getProjectionFnInfo? c then
        if !info.fromClass && args.size ≥ info.numParams + 1 then
          let S := (← getConstInfoCtor info.ctorName).induct
          return ← walkProj S info.i args[info.numParams]! (args.extract (info.numParams + 1) args.size)
      if c != (← get).self && (← isUnit c) then
        if (← isSignalTy (← inferType e)).isSome then
          let (pf, l, r) ← unitApp fn args
          return ⟨mkAppN fn l, mkAppN fn r, pf⟩
      step e
    | .proj S j s => walkProj S j s args
    | _ => step e
  | _ => throwError "causal: unexpected term {(← ppExpr e).pretty.take 300}"

partial def step (e : Expr) : WM Res := do
  let e' ← stepUnfold e
  if e' == e then
    throwError "causal: no rule for {(← ppExpr e).pretty.take 600}"
  walk e'

partial def atomUse (f : FVarId) : WM Res := do
  let some a := (← get).atoms.get? f | throwError "causal: unknown atom"
  let ci := (← get).curIdx
  let e := mkFVar f
  if a.home == ci then return ⟨e, a.rhs, a.proof⟩
  let imp ← impChain ci a.home
  let ctxs := (← get).ctxs
  return ⟨e, a.rhs, mkAppN (mkConst ``J_imp) #[a.dom, ctxs[a.home]!.R, ctxs[ci]!.R, a.ty, e, a.rhs, imp, a.proof]⟩

/-- A projection `s.j` (applied to `extra`): of a hardware unit (its lemma), or of a constructor (its field). -/
partial def walkProj (S : Name) (j : Nat) (s : Expr) (extra : Array Expr) : WM Res := do
  let s := s.consumeMData
  if extra.isEmpty then
    if let .const c _ := s.getAppFn then
      if c != (← get).self && (← isUnit c) then
        let (pf, l, r) ← unitApp s.getAppFn s.getAppArgs
        let fields ← signalFields c
        let some k := fields.idxOf? j | throwError "causal: field {j} of {c} is not a signal"
        let m := fields.size
        let mut p := pf
        for _ in [0:k] do p := .proj ``And 1 p
        if k + 1 < m then p := .proj ``And 0 p
        return ⟨.proj S j (mkAppN s.getAppFn l), .proj S j (mkAppN s.getAppFn r), p⟩
  let v ← toCtor s
  let env ← getEnv
  let ctorOpt : Option ConstructorVal := match v.getAppFn with
    | .const n _ => match env.find? n with
      | some (.ctorInfo c) => some c
      | _ => none
    | _ => none
  let some ctor := ctorOpt
    | throwError "causal: cannot reduce the structure value {(← ppExpr s).pretty.take 400}\nreached: {(← ppExpr v).pretty.take 600}"
  walk (mkAppN (v.getArg! (ctor.numParams + j)) extra)

/-- The signal fields of the result structure of unit `c` (indices). -/
partial def signalFields (c : Name) : WM (Array Nat) := do
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs out => do
    let out ← whnfR out
    let S := out.getAppFn.constName!
    let n := (getStructureFields (← getEnv) S).size
    let v := mkAppN (mkConst c (ci.levelParams.map mkLevelParam)) xs
    let mut r := #[]
    for j in [0:n] do
      if (← isSignalTy (← inferType (.proj S j v))).isSome then r := r.push j
    return r

/-- Apply the lemma of unit `c` to the walked arguments: (proof of the conjunction, lhs args, rhs args). -/
partial def unitApp (fn : Expr) (args : Array Expr) : WM (Expr × Array Expr × Array Expr) := do
  let ci := (← get).curIdx
  let key := mkAppN fn args
  if let some r := (← get).unitCache.get? (key, ci) then return r
  let c := fn.constName!
  ensureLemma c
  let ctx ← curCtx
  let mut nonsig := #[]
  let mut sig := #[]
  let mut l := #[]
  let mut r := #[]
  for a in args do
    if (← isSignalTy (← inferType a)).isSome then
      let ra ← walk a
      sig := sig ++ #[ra.lhs, ra.rhs, ra.proof]
      l := l.push ra.lhs
      r := r.push ra.rhs
    else
      nonsig := nonsig.push a
      l := l.push a
      r := r.push a
  let pf := mkAppN (mkConst (lemmaName c) fn.constLevels!) (nonsig ++ #[ctx.R, ctx.mono] ++ sig)
  let res := (pf, l, r)
  modify fun s => { s with unitCache := s.unitCache.insert (key, ci) res }
  return res

partial def ruleReg (fn : Expr) (args : Array Expr) : WM Res := do
  let dom := args[0]!; let α := args[1]!; let i := args[2]!; let a := args[3]!
  let c ← curCtx
  let sh ← shOf (← get).curIdx
  let ra ← withCtx sh (walk a)
  return ⟨mkAppN fn #[dom, α, i, ra.lhs], mkAppN fn #[dom, α, i, ra.rhs],
    mkAppN (mkConst ``J_reg) #[dom, c.R, α, i, ra.lhs, ra.rhs, ra.proof]⟩

partial def ruleLoop (fn : Expr) (args : Array Expr) : WM Res := do
  let dom := args[0]!; let σ := args[1]!; let inst := args[2]!; let N := args[3]!
  let ci := (← get).curIdx
  let c ← curCtx
  let sigTy := mkApp2 (mkConst ``Sparkle.Core.Signal.Signal [Level.zero]) dom σ
  withLocalDeclD `l1 sigTy fun l1 => withLocalDeclD `l2 sigTy fun l2 => do
    let RLe := mkAppN (mkConst ``RL) #[dom, c.R, σ, l1, l2]
    let rl ← pushCtx { R := RLe, mono := mkAppN (mkConst ``mono_RL) #[dom, c.R, σ, l1, l2, c.mono], parent := some ci,
                       impParent := mkAppN (mkConst ``imp_RL) #[dom, c.R, σ, l1, l2] }
    let shc ← shOf rl
    let at1 : Atom := { rhs := l2, proof := mkAppN (mkConst ``J_atomRL) #[dom, c.R, σ, l1, l2], home := shc, dom := dom, ty := σ }
    modify fun s => { s with atoms := s.atoms.insert l1.fvarId! at1 }
    let rb ← withCtx rl (walk (N.beta #[l1]))
    let N1 ← lamAbs #[l1] rb.lhs
    let N2 ← lamAbs #[l2] rb.rhs
    let h ← lamAbs #[l1, l2] rb.proof
    return ⟨mkAppN fn #[dom, σ, inst, N1], mkAppN fn #[dom, σ, inst, N2],
      mkAppN (mkConst ``J_loop) #[dom, σ, inst, c.R, c.mono, N1, N2, h]⟩

/-- `kind` 0: `memory wa wd we ra`, 1: `memoryComboRead wa wd we ra`, 2: `memoryWithInit init wa wd we ra`. -/
partial def ruleMem (fn : Expr) (args : Array Expr) (kind : Nat) : WM Res := do
  let dom := args[0]!; let aw := args[1]!; let dw := args[2]!
  let off := if kind == 2 then 4 else 3
  let wa := args[off]!; let wd := args[off+1]!; let we := args[off+2]!; let ra := args[off+3]!
  let c ← curCtx
  let sh ← shOf (← get).curIdx
  let ha ← withCtx sh (walk wa)
  let hd ← withCtx sh (walk wd)
  let he ← withCtx sh (walk we)
  let hr ← if kind == 0 then withCtx sh (walk ra) else walk ra
  let pre := if kind == 2 then #[args[3]!] else #[]
  let lhs := mkAppN fn (#[dom, aw, dw] ++ pre ++ #[ha.lhs, hd.lhs, he.lhs, hr.lhs])
  let rhs := mkAppN fn (#[dom, aw, dw] ++ pre ++ #[ha.rhs, hd.rhs, he.rhs, hr.rhs])
  let lem := match kind with | 0 => ``J_memory | 1 => ``J_memoryComboRead | _ => ``J_memoryWithInit
  return ⟨lhs, rhs, mkAppN (mkConst lem) (#[dom, aw, dw, c.R, c.mono] ++ pre ++
    #[ha.lhs, ha.rhs, hd.lhs, hd.rhs, he.lhs, he.rhs, hr.lhs, hr.rhs, ha.proof, hd.proof, he.proof, hr.proof])⟩

/-- The pointwise rule: `⟨fun t => body⟩` whose body reads varying signals only as `X.val t`. -/
partial def rulePoint (fn : Expr) (args : Array Expr) : WM Res := do
  let dom := args[0]!; let α := args[1]!; let f := args[2]!
  let f ← if f.isLambda then pure f else pure (Expr.lam `t (mkConst ``Nat) (mkApp f (.bvar 0)) .default)
  let c ← curCtx
  withLocalDeclD `t (mkConst ``Nat) fun tv => do
    let body := f.bindingBody!.instantiate1 tv
    -- collect the maximal reads `X.val t` of varying signals
    let occRef ← IO.mkRef (#[] : Array (Expr × Expr × FVarId))   -- (X, β, placeholder)
    let visited ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Expr Expr)
    let rec visit (e : Expr) : WM Expr := do
      if !(← isVarying e) then return e
      if let some r := (← visited.get).get? e then return r
      let r ← (do
        if e.isAppOfArity ``Sparkle.Core.Signal.Signal.val 4 && e.getArg! 3 == tv && !containsFV (e.getArg! 2) tv then
          let X := e.getArg! 2
          let occs ← occRef.get
          match occs.find? (fun o => o.1 == X) with
          | some o => return mkFVar o.2.2
          | none =>
            let id ← mkFreshFVarId
            occRef.set (occs.push (X, e.getArg! 1, id))
            return mkFVar id
        match e with
        | .app g a => return e.updateApp! (← visit g) (← visit a)
        | .lam _ t b _ => return e.updateLambdaE! (← visit t) (← visit b)
        | .forallE _ t b _ => return e.updateForallE! (← visit t) (← visit b)
        | .letE n t v b nd => return .letE n (← visit t) (← visit v) (← visit b) nd
        | .mdata _ b => return e.updateMData! (← visit b)
        | .proj _ _ b => return e.updateProj! (← visit b)
        | _ => return e)
      visited.modify (·.insert e r)
      return r
    let body' ← visit body
    if ← isVarying body' then
      throwError "causal: a signal is read at another cycle than t in {(← ppExpr body').pretty.take 600}"
    let occs ← occRef.get
    -- walk each read signal
    let mut rs : Array Res := #[]
    for (X, _, _) in occs do rs := rs.push (← walk X)
    -- `⟨fun t => body'[X1.val t, ..]⟩` = `ap (.. (ap (pure G) X1) ..) Xn` with `G := fun [t] v1 .. vn => body'`; the
    -- child proofs are arguments of `J_ap` (no binder around them: the proof DAG keeps its sharing under `abstract`)
    let useT := containsFV body' tv
    let ids := occs.map (fun o => mkFVar o.2.2)
    let tsigE := mkApp (mkConst ``tsig) dom
    let args : Array (Expr × Res) := (if useT then #[(mkConst ``Nat, ⟨tsigE, tsigE, mkAppN (mkConst ``J_refl) #[dom, c.R, mkConst ``Nat, tsigE]⟩)] else #[]) ++
      (List.range occs.size).toArray.map (fun i => (occs[i]!.2.1, rs[i]!))
    let xs := (if useT then #[tv] else #[]) ++ ids
    let n := args.size
    let mut G := body'.abstract xs
    for k in [0:n] do
      let i := n - 1 - k
      G := .lam `v args[i]!.1 G .default
    -- Ts[k] = β_k → … → α (the type of the partial application after k arguments)
    let mut Ts : Array Expr := #[α]
    for k in [0:n] do
      let i := n - 1 - k
      Ts := Ts.push (.forallE `_ args[i]!.1 Ts.back! .default)
    Ts := Ts.reverse
    let pureG := mkAppN (mkConst ``Sparkle.Core.Signal.Signal.pure [Level.zero]) #[dom, Ts[0]!, G]
    let mut l := pureG
    let mut r := pureG
    let mut p := mkAppN (mkConst ``J_refl) #[dom, c.R, Ts[0]!, pureG]
    for i in [0:n] do
      let (β, ra) := args[i]!
      let l' := mkAppN (mkConst ``Sparkle.Core.Signal.Signal.ap [Level.zero]) #[dom, β, Ts[i+1]!, l, ra.lhs]
      let r' := mkAppN (mkConst ``Sparkle.Core.Signal.Signal.ap [Level.zero]) #[dom, β, Ts[i+1]!, r, ra.rhs]
      p := mkAppN (mkConst ``J_ap) #[dom, c.R, β, Ts[i+1]!, l, r, ra.lhs, ra.rhs, p, ra.proof]
      l := l'
      r := r'
    return ⟨l, r, p⟩

/-- Generate (once) the lemma of hardware definition `c`. -/
partial def ensureLemma (c : Name) : MetaM Unit := do
  if (← getEnv).contains (lemmaName c) then return
  let ci ← getConstInfoDefn c
  let t0 ← IO.monoMsNow
  dbg s!"causal {c}: start"
  let (type, value) ← forallTelescope ci.type fun xs out => do
    let mut kinds : Array (Option (Expr × Expr)) := #[]
    for x in xs do kinds := kinds.push (← isSignalTy (← inferType x))
    let lv := ci.levelParams.map mkLevelParam
    let body := ci.value.beta xs
    withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
    withLocalDeclD `hR (mkApp (mkConst ``Mono) R) fun hR => do
    -- the right-hand copies of the signal parameters and their hypotheses
    let rec mk (i : Nat) (qs : Array Expr) (binders : Array Expr) (atoms : Array (FVarId × Atom)) :
        MetaM (Expr × Expr) := do
      if h : i < xs.size then
        match kinds[i]! with
        | none => mk (i + 1) (qs.push xs[i]) binders atoms
        | some (dom, α) =>
          let x := xs[i]
          withLocalDeclD ((← x.fvarId!.getUserName).appendAfter "'") (← inferType x) fun q => do
          withLocalDeclD `h (mkAppN (mkConst ``J) #[dom, R, α, x, q]) fun h => do
            mk (i + 1) (qs.push q) (binders ++ #[x, q, h]) (atoms.push (x.fvarId!, { rhs := q, proof := h, home := 0, dom, ty := α }))
      else
        let vl := mkAppN (mkConst c lv) xs
        let vr := mkAppN (mkConst c lv) qs
        let st0 : St := { ctxs := #[{ R := R, mono := hR, parent := none, impParent := mkConst ``True }], self := c,
                          atoms := Std.HashMap.ofList atoms.toList }
        let (concl, proof) ← (show WM (Expr × Expr) from do
          match ← isSignalTy out with
          | some (dom, α) =>
            let r ← walk body
            return (mkAppN (mkConst ``J) #[dom, R, α, vl, vr], r.proof)
          | none =>
            let outW ← whnfR out
            let S := outW.getAppFn.constName!
            let n := (getStructureFields (← getEnv) S).size
            let mut ps : Array (Expr × Expr) := #[]
            for j in [0:n] do
              let fl := Expr.proj S j vl
              let some (dom, α) ← isSignalTy (← inferType fl) | continue
              let r ← walkProj S j body #[]
              ps := ps.push (mkAppN (mkConst ``J) #[dom, R, α, fl, .proj S j vr], r.proof)
            if ps.isEmpty then throwError "causal: {c} has no signal field"
            let mut (P, p) := ps.back!
            for i in [0:ps.size - 1] do
              let (Pi, pi) := ps[ps.size - 2 - i]!
              p := mkAppN (mkConst ``And.intro) #[Pi, P, pi, p]
              P := mkApp2 (mkConst ``And) Pi P
            return (P, p)).run' st0
        dbg s!"causal {c}: walk done {(← IO.monoMsNow) - t0} ms"
        let nonsig := (List.range xs.size).toArray.filterMap fun i => if kinds[i]!.isNone then some xs[i]! else none
        let bs := nonsig ++ #[R, hR] ++ binders
        return (← lamAbs bs concl (pi := true), ← lamAbs bs proof)
    mk 0 #[] #[] #[]
  addDecl (.thmDecl { name := lemmaName c, levelParams := ci.levelParams, type, value })
  dbg s!"causal {c}: added {(← IO.monoMsNow) - t0} ms"
  if causal.trace.get (← getOptions) then
    logInfo m!"causal lemma {c}: {(← IO.monoMsNow) - t0} ms"

end

/-- `#causal_lemma c`: add the causality lemma `L.c` of the hardware definition `c` (kernel-checked). -/
elab "#causal_lemma " id:ident : command => Command.liftTermElabM do
  let c ← realizeGlobalConstNoOverload id
  ensureLemma c

/-- Close `∀ s1 s2, J dom (RL dom (fun _ => True) σ s1 s2) σ (N s1) (N s2)`: the loop body `N` is strictly causal.
    The proof term is built by the walker and checked by the kernel when the declaration is added. -/
elab "causal_body" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let gty ← whnfR (← g.getType)
  let .forallE n1 t1 b1 _ := gty | throwError "causal_body: expected `∀ s1 s2, J ..`"
  let v ← withLocalDeclD n1 t1 fun s1 => do
    let b1 := b1.instantiate1 s1
    let .forallE n2 t2 b2 _ := b1 | throwError "causal_body: expected `∀ s1 s2, J ..`"
    withLocalDeclD n2 t2 fun s2 => do
      let ty ← whnfR (b2.instantiate1 s2)
      unless ty.isAppOfArity ``J 5 do throwError "causal_body: the goal is not `J ..`"
      let RLe := ty.getArg! 1
      unless RLe.isAppOfArity ``RL 5 do throwError "causal_body: the context is not `RL ..`"
      let dom := RLe.getArg! 0; let R0 := RLe.getArg! 1; let σ := RLe.getArg! 2
      let A := ty.getArg! 3
      let st0 : St := { ctxs := #[{ R := R0, mono := mkConst ``mono_true, parent := none, impParent := mkConst ``True }] }
      let r ← (show WM Res from do
        let rl ← pushCtx { R := RLe, mono := mkAppN (mkConst ``mono_RL) #[dom, R0, σ, s1, s2, mkConst ``mono_true],
                           parent := some 0, impParent := mkAppN (mkConst ``imp_RL) #[dom, R0, σ, s1, s2] }
        let shc ← shOf rl
        let at1 : Atom := { rhs := s2, proof := mkAppN (mkConst ``J_atomRL) #[dom, R0, σ, s1, s2], home := shc, dom := dom, ty := σ }
        modify fun s => { s with atoms := s.atoms.insert s1.fvarId! at1 }
        let r ← withCtx rl (walk A)
        dbg s!"causal_body: {(← get).steps} steps"
        return r).run' st0
      lamAbs #[s1, s2] r.proof
  g.assign v
  return []

end Sparkle.IP.PQC.Proof.CausalWalk
