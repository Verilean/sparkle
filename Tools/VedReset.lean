import Tools.VedU1Contract
import Tools.VedU1ScriptSeq

/-!
# Synchronous reset for the U1 statement (`Tools.VedReset`)

Implements the statement of `notes/ved/VED-RESET.md` (revision 2): a run that starts from ANY
power-up state, holds the reset for the cycles `0..r`, and then runs, agrees with the source
(shifted by `r + 1`) on every cycle after the release.  Outputs during the reset cycles are not
specified.

* `DataOk`, `ResetPrefix`, `StateOk`, `ResetOn`, `ResetStmt`: the statement.
* The lemmas 1-5 of the note (`runSt_isSome` = lemma 1 (prefix runs), `runSt_reset_state` =
  lemma 2 (reset step), `runSt_agree` = lemma 3 (non-register values are not observed),
  `runSt_split_some` = lemma 4 (run split), `runSt_congr_seed` = lemma 5 (shift)).
* `resetStmt_of_u1 : U1Stmt c m f → ResetStmt c m f`.

`NoMemories` / `NoInstances` are not extra hypotheses: `U1Stmt` already contains
`ShapeStmt`, whose second clause is `memInstFree m.body = true`.
-/

namespace Tools.VedReset

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.IR.Reorder Tools.VedU1Contract

/-! ## The statement -/

/-- data inputs fit their widths (the first clause of InputsOk); the reset is free -/
def DataOk (c : Contract) (m : Module) (ins : Nat → String → Nat) : Prop :=
  ∀ t, ∀ p ∈ c.dataInputs, ins t p.name < 2 ^ declWidth m p.name

/-- reset held for cycles 0..r, released after -/
def ResetPrefix (c : Contract) (r : Nat) (ins : Nat → String → Nat) : Prop :=
  ∀ kr, c.clkRst = some kr → (∀ t ≤ r, ins t kr.2 ≠ 0) ∧ (∀ t, r < t → ins t kr.2 = 0)

/-- any power-up state: each register within its width; every other name arbitrary -/
def StateOk (m : Module) (s0 : String → Nat) : Prop :=
  ∀ q ∈ regsOf m.body, s0 q.1 < 2 ^ declWidth m q.1

def ResetOn (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty) : Prop :=
  ∀ s0, StateOk m s0 → ∀ r ins, DataOk c m ins → ResetPrefix c r ins → ∀ K, ∃ envs,
    runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) = some envs ∧
    ∀ t, r < t → t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
      env o.name = srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)

def ResetStmt (c : Contract) (m : Module) (f : c.table.Ty) : Prop :=
  ∀ b, b.Perm m.body → Sparkle.IR.Reorder.WO [] b → ResetOn c m b f

/-! ## Bodies of assignments and registers -/

/-- Assignments and registers only (no memory, no instance). -/
def IsPlain : Stmt → Prop
  | .assign .. => True
  | .register .. => True
  | _ => False

theorem memInstFree_iff : ∀ l : List Stmt, memInstFree l = true ↔ ∀ s ∈ l, IsPlain s
  | [] => by simp [memInstFree]
  | s :: rest => by
    have ih := memInstFree_iff rest
    cases s <;> simp [memInstFree, IsPlain, ih]

theorem memInstFree_perm {l l' : List Stmt} (hp : l.Perm l') (h : memInstFree l = true) :
    memInstFree l' = true :=
  (memInstFree_iff l').mpr (fun s hs => (memInstFree_iff l).mp h s (hp.mem_iff.mpr hs))

/-- Registers of a body, as a `filterMap`. -/
def regOf : Stmt → Option (String × String × String × Int)
  | .register o c (r, _) _ i => some (o, c, r, i)
  | _ => none

theorem regsOf_eq : ∀ l : List Stmt, regsOf l = l.filterMap regOf
  | [] => rfl
  | s :: rest => by
    have ih := regsOf_eq rest
    cases s <;> simp [regsOf, regOf, List.filterMap_cons, ih]

theorem regsOf_perm {l l' : List Stmt} (hp : l.Perm l') : (regsOf l).Perm (regsOf l') := by
  rw [regsOf_eq, regsOf_eq]; exact hp.filterMap regOf

theorem mem_regsOf {b : List Stmt} {o c : String} {rk : String × ResetKind} {e : Expr} {i : Int}
    (h : Stmt.register o c rk e i ∈ b) : (o, c, rk.1, i) ∈ regsOf b := by
  rw [regsOf_eq, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

theorem nextKeys_plain : ∀ b : List Stmt, (∀ s ∈ b, IsPlain s) →
    nextKeys b = (regsOf b).map (·.1)
  | [], _ => rfl
  | s :: rest, h => by
    have ih := nextKeys_plain rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hs := h s (List.mem_cons_self ..)
    cases s <;> simp_all [nextKeys, regsOf, IsPlain, List.flatMap_cons]

/-! ### `evalAssigns`, `regNexts`, `memNexts` on plain bodies -/

theorem memNexts_plain (we : WEnv) : ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) →
    ∀ (mems : MEnv) (env : Env), memNexts we b mems env = some mems
  | [], _, _, _ => rfl
  | s :: rest, h, mems, env => by
    have ih := memNexts_plain we rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) mems env
    have hs := h s (List.mem_cons_self ..)
    cases s with
    | assign l r => simpa [memNexts] using ih
    | register o c k e i => simpa [memNexts] using ih
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

/-- Names the combinational fold does not write keep their seed value. -/
theorem evalAssigns_frame (we : WEnv) (mems : MEnv) : ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) →
    ∀ (env e : Env), evalAssigns we mems b env = some e →
    ∀ n, n ∉ writesOf b → e n = env n
  | [], _, env, e, h, n, _ => by
    simp only [evalAssigns, Option.some.injEq] at h; subst h; rfl
  | s :: rest, hp, env, e, h, n, hn => by
    have hs := hp s (List.mem_cons_self ..)
    have hrest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    cases s with
    | assign l r =>
      simp only [writesOf, List.flatMap_cons, stmtWrites, List.cons_append, List.nil_append,
        List.mem_cons, not_or] at hn
      simp only [evalAssigns, Option.bind_eq_bind] at h
      cases hv : evalExpr we env r with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
        rw [hv] at h
        simp only [Option.bind_some] at h
        have := evalAssigns_frame we mems rest hrest _ e h n (by simpa [writesOf] using hn.2)
        rw [this]; simp [hn.1]
    | register o c k e' i =>
      simp only [writesOf, List.flatMap_cons, stmtWrites, List.nil_append] at hn
      simp only [evalAssigns] at h
      exact evalAssigns_frame we mems rest hrest env e h n hn
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

/-- Evaluation success of the combinational fold does not depend on the seed values. -/
theorem evalAssigns_isSome_env (we : WEnv) (mems : MEnv) :
    ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) → ∀ (env env' : Env),
    (evalAssigns we mems b env).isSome → (evalAssigns we mems b env').isSome
  | [], _, _, _, _ => rfl
  | s :: rest, hp, env, env', h => by
    have hs := hp s (List.mem_cons_self ..)
    have hrest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    cases s with
    | assign l r =>
      simp only [evalAssigns, Option.bind_eq_bind] at h ⊢
      have hiff := Tools.VedU1ScriptSeq.evalExpr_isSome_env we env env' r
      cases hv : evalExpr we env r with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
        rw [hv] at h
        simp only [Option.bind_some] at h
        rw [hv] at hiff
        cases hv' : evalExpr we env' r with
        | none => rw [hv'] at hiff; exact absurd hiff (by simp)
        | some v' =>
          simp only [Option.bind_some]
          exact evalAssigns_isSome_env we mems rest hrest _ _ h
    | register o c k e i =>
      simp only [evalAssigns] at h ⊢
      exact evalAssigns_isSome_env we mems rest hrest env env' h
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

theorem regNexts_isSome_env (we : WEnv) (mems : MEnv) :
    ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) → ∀ (env env' : Env),
    (regNexts we mems b env).isSome → (regNexts we mems b env').isSome
  | [], _, _, _, _ => rfl
  | s :: rest, hp, env, env', h => by
    have hs := hp s (List.mem_cons_self ..)
    have hrest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    cases s with
    | assign l r =>
      simp only [regNexts] at h ⊢
      exact regNexts_isSome_env we mems rest hrest env env' h
    | register o c k e i =>
      obtain ⟨rn, kd⟩ := k
      simp only [regNexts, Option.bind_eq_bind] at h ⊢
      have hiff := Tools.VedU1ScriptSeq.evalExpr_isSome_env we env env' e
      cases hv : evalExpr we env e with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
        rw [hv] at h hiff
        simp only [Option.bind_some] at h
        cases hv' : evalExpr we env' e with
        | none => rw [hv'] at hiff; exact absurd hiff (by simp)
        | some v' =>
          simp only [Option.bind_some]
          cases hr : regNexts we mems rest env with
          | none => rw [hr] at h; exact absurd h (by simp)
          | some l =>
            have := regNexts_isSome_env we mems rest hrest env env'
              (by rw [hr]; rfl)
            cases hr' : regNexts we mems rest env' with
            | none => rw [hr'] at this; exact absurd this (by simp)
            | some l' => rfl
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])


/-! ## Runs that also return the final state -/

/-- `runModule` with the memory state fixed to `M` (a module without memories never changes it)
and the final register state returned. -/
def runSt (we : WEnv) (body : List Stmt) (seed : Nat → (String → Nat) → Env) (M : MEnv) :
    Nat → (String → Nat) → Option (List Env × (String → Nat))
  | 0, st => some ([], st)
  | k + 1, st => do
    let (envF, nexts, _) ← stepModule we body (seed k st) M
    let (rest, st') ← runSt we body seed M k (applyNexts st nexts)
    some (envF :: rest, st')

theorem stepModule_mems_plain {we : WEnv} {body : List Stmt} (hp : ∀ s ∈ body, IsPlain s)
    {env0 : Env} {M : MEnv} {envF : Env} {n : List (String × Nat)} {M' : MEnv}
    (h : stepModule we body env0 M = some (envF, n, M')) : M' = M := by
  have := (stepModule_inv h).2.2
  rw [memNexts_plain we body hp M envF] at this
  exact (Option.some.inj this).symm

theorem runModule_eq_runSt (we : WEnv) (body : List Stmt) (hp : ∀ s ∈ body, IsPlain s)
    (seed : Nat → (String → Nat) → Env) (M : MEnv) :
    ∀ (k : Nat) (st : String → Nat),
      runModule we body seed k st M = (runSt we body seed M k st).map Prod.fst
  | 0, st => rfl
  | k + 1, st => by
    simp only [runModule, runSt, Option.bind_eq_bind]
    cases hs : stepModule we body (seed k st) M with
    | none => rfl
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      have hM := stepModule_mems_plain hp hs
      subst hM
      simp only [Option.bind_some]
      rw [runModule_eq_runSt we body hp seed M' k]
      cases runSt we body seed M' k (applyNexts st nexts) <;> rfl

theorem runSt_length (we : WEnv) (body : List Stmt) (seed : Nat → (String → Nat) → Env)
    (M : MEnv) : ∀ (k : Nat) (st : String → Nat) (es : List Env) (sf : String → Nat),
    runSt we body seed M k st = some (es, sf) → es.length = k
  | 0, st, es, sf, h => by simp only [runSt, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | k + 1, st, es, sf, h => by
    simp only [runSt, Option.bind_eq_bind] at h
    cases hs : stepModule we body (seed k st) M with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      rw [hs] at h
      simp only [Option.bind_some] at h
      cases hr : runSt we body seed M k (applyNexts st nexts) with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some q =>
        obtain ⟨rest, st'⟩ := q
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        simp [runSt_length we body seed M k _ rest st' hr]

/-- One cycle succeeds for one seed iff it succeeds for every seed (no memories). -/
theorem stepModule_isSome_env (we : WEnv) (body : List Stmt) (hp : ∀ s ∈ body, IsPlain s)
    (M : MEnv) {env0 env0' : Env} (h : (stepModule we body env0 M).isSome) :
    (stepModule we body env0' M).isSome := by
  obtain ⟨⟨envF, n, M'⟩, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hA, hR, _⟩ := stepModule_inv hs
  obtain ⟨envF', hA'⟩ := Option.isSome_iff_exists.mp
    (evalAssigns_isSome_env we M body hp env0 env0' (by rw [hA]; rfl))
  obtain ⟨n', hR'⟩ := Option.isSome_iff_exists.mp
    (regNexts_isSome_env we M body hp envF envF' (by rw [hR]; rfl))
  simp [stepModule, hA', hR', memNexts_plain we body hp M envF']


/-! ## Lemma 1: prefix runs

Evaluation success does not depend on values (`regNexts` evaluates every register input before it
looks at the reset), so one successful cycle makes every run succeed, whatever the seed and
whatever the state (arbitrary non-register names, free clock). -/

theorem runSt_isSome (we : WEnv) (body : List Stmt) (hp : ∀ s ∈ body, IsPlain s) (M : MEnv)
    (hstep : ∃ env0, (stepModule we body env0 M).isSome)
    (seed : Nat → (String → Nat) → Env) :
    ∀ (k : Nat) (st : String → Nat), (runSt we body seed M k st).isSome
  | 0, st => rfl
  | k + 1, st => by
    obtain ⟨env0, h0⟩ := hstep
    obtain ⟨⟨envF, nexts, M'⟩, hs⟩ := Option.isSome_iff_exists.mp
      (stepModule_isSome_env we body hp M (env0' := seed k st) h0)
    have ih := runSt_isSome we body hp M ⟨env0, h0⟩ seed k (applyNexts st nexts)
    obtain ⟨⟨rest, st'⟩, hr⟩ := Option.isSome_iff_exists.mp ih
    have hM := stepModule_mems_plain hp hs
    subst hM
    simp [runSt, hs, hr]

/-- One successful cycle exists when a run of positive length succeeds. -/
theorem step_of_runModule {we : WEnv} {body : List Stmt}
    {seed : Nat → (String → Nat) → Env} {k : Nat} {st : String → Nat} {M : MEnv}
    {es : List Env} (h : runModule we body seed (k + 1) st M = some es) :
    ∃ env0, (stepModule we body env0 M).isSome := by
  rw [runModule_first] at h
  cases hs : stepModule we body (seed k st) M with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some p => exact ⟨seed k st, by rw [hs]; rfl⟩

/-! ## Lemma 4: run split (oldest-first) -/

/-- A `(k + a)`-cycle run is the first `a` cycles (seeded with the later indices) followed by
the remaining `k` cycles from the state they leave. -/
theorem runSt_split_some (we : WEnv) (body : List Stmt) (seed : Nat → (String → Nat) → Env)
    (M : MEnv) (k : Nat) :
    ∀ (a : Nat) (st st1 st2 : String → Nat) (e1 e2 : List Env),
      runSt we body (fun j => seed (j + k)) M a st = some (e1, st1) →
      runSt we body seed M k st1 = some (e2, st2) →
      runSt we body seed M (k + a) st = some (e1 ++ e2, st2)
  | 0, st, st1, st2, e1, e2, h1, h2 => by
    simp only [runSt, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | a + 1, st, st1, st2, e1, e2, h1, h2 => by
    simp only [runSt, Option.bind_eq_bind] at h1
    cases hs : stepModule we body (seed (a + k) st) M with
    | none => rw [hs] at h1; exact absurd h1 (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      rw [hs] at h1
      simp only [Option.bind_some] at h1
      cases hr : runSt we body (fun j => seed (j + k)) M a (applyNexts st nexts) with
      | none => rw [hr] at h1; exact absurd h1 (by simp)
      | some q =>
        obtain ⟨rest, st'⟩ := q
        rw [hr] at h1
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have ih := runSt_split_some we body seed M k a _ _ _ _ _ hr h2
        have hk : k + (a + 1) = (k + a) + 1 := rfl
        rw [hk]
        simp only [runSt, Option.bind_eq_bind]
        have hka : seed (k + a) st = seed (a + k) st := by rw [Nat.add_comm k a]
        rw [hka, hs]
        simp only [Option.bind_some]
        rw [ih]
        rfl

/-! ## Lemma 5 (shift): the seed only matters below the run length -/

theorem runSt_congr_seed (we : WEnv) (body : List Stmt) (M : MEnv)
    (seed seed' : Nat → (String → Nat) → Env) :
    ∀ (k : Nat), (∀ j, j < k → ∀ st, seed j st = seed' j st) →
    ∀ (st : String → Nat), runSt we body seed M k st = runSt we body seed' M k st
  | 0, _, st => rfl
  | k + 1, h, st => by
    simp only [runSt]
    rw [h k (Nat.lt_succ_self k) st]
    have ih := runSt_congr_seed we body M seed seed' k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    simp only [ih]

/-! ## Lemma 2: the reset step -/

theorem regNexts_reset (we : WEnv) (mems : MEnv) :
    ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) → ∀ (env : Env) (l : List (String × Nat)),
    regNexts we mems b env = some l →
    (∀ o c rn k e i, Stmt.register o c (rn, k) e i ∈ b → env rn ≠ 0) →
    l = (regsOf b).map (fun q => (q.1, encodeInit q.2.2.2 (we q.1)))
  | [], _, env, l, h, _ => by
    simp only [regNexts, Option.some.injEq] at h; subst h; rfl
  | s :: rest, hp, env, l, h, hrst => by
    have hs := hp s (List.mem_cons_self ..)
    have hrest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    cases s with
    | assign x r =>
      simp only [regNexts] at h
      simpa [regsOf] using regNexts_reset we mems rest hrest env l h
        (fun o c rn k e i hm => hrst o c rn k e i (List.mem_cons_of_mem _ hm))
    | register o c rk e i =>
      obtain ⟨rn, kd⟩ := rk
      have hne := hrst o c rn kd e i (List.mem_cons_self ..)
      simp only [regNexts, Option.bind_eq_bind] at h
      cases hv : evalExpr we env e with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some vin =>
        rw [hv] at h
        simp only [Option.bind_some] at h
        cases hr : regNexts we mems rest env with
        | none => rw [hr] at h; exact absurd h (by simp)
        | some nexts =>
          rw [hr] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          subst h
          have := regNexts_reset we mems rest hrest env nexts hr
            (fun o c rn k e i hm => hrst o c rn k e i (List.mem_cons_of_mem _ hm))
          simp [regsOf, hne, this]
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

theorem applyNexts_cons (st : String → Nat) (k' : String) (v' : Nat)
    (rest : List (String × Nat)) (n : String) :
    applyNexts st ((k', v') :: rest) n = if k' = n then v' else applyNexts st rest n := by
  unfold applyNexts
  by_cases h : k' = n
  · simp [h]
  · simp [h]

theorem applyNexts_of_mem (st : String → Nat) :
    ∀ (P : List (String × Nat)), (P.map Prod.fst).Nodup →
    ∀ (k : String) (v : Nat), (k, v) ∈ P → applyNexts st P k = v
  | [], _, k, v, h => by simp at h
  | (k', v') :: rest, hn, k, v, h => by
    rw [applyNexts_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte]
      rcases List.mem_cons.mp h with he | he
      · exact (Prod.mk.inj he).2.symm
      · exact absurd ⟨(k', v), he, rfl⟩ hn.1
    · simp only [hk, ↓reduceIte]
      rcases List.mem_cons.mp h with he | he
      · exact absurd (Prod.mk.inj he).1.symm hk
      · exact applyNexts_of_mem st rest hn.2 k v he


theorem writesOf_assign (l : String) (r : Expr) (rest : List Stmt) :
    writesOf (Stmt.assign l r :: rest) = l :: writesOf rest := by
  simp [writesOf, stmtWrites]

theorem writesOf_register (o c : String) (rk : String × ResetKind) (e : Expr) (i : Int)
    (rest : List Stmt) : writesOf (Stmt.register o c rk e i :: rest) = writesOf rest := by
  simp [writesOf, stmtWrites]

/-- The facts about one well-ordered arrangement `b` of the module's statements that the reset
proof uses; all come from `U1Stmt` (`good_of_order`). -/
structure Good (c : Contract) (m : Module) (b : List Stmt) : Prop where
  plain : ∀ s ∈ b, IsPlain s
  wo : WO [] b
  self : ∀ s ∈ b, ∀ n ∈ stmtReads s, n ∉ stmtWrites s
  reads : ∀ s ∈ b, ∀ n ∈ allReads s,
    n ∈ m.inputs.map (·.name) ∨ n ∈ (regsOf b).map (·.1) ∨ n ∈ writesOf b
  outs : ∀ p ∈ c.outputs, p.name ∈ (regsOf b).map (·.1) ∨ p.name ∈ writesOf b
  wIn : ∀ n ∈ writesOf b, n ∉ m.inputs.map (·.name)
  keys : ((regsOf b).map (·.1)).Nodup
  rstIn : ∀ q ∈ regsOf b, q.2.2.1 ∈ m.inputs.map (·.name)
  clk : ∀ q ∈ regsOf b, c.clkRst = some (q.2.1, q.2.2.1)
  init : ∀ q ∈ regsOf b, st0 c m q.1 = encodeInit q.2.2.2 (declWidth m q.1)

/-- Names whose value a cycle can depend on: inputs and register outputs. -/
def Seen (m : Module) (b : List Stmt) (n : String) : Prop :=
  n ∈ m.inputs.map (·.name) ∨ n ∈ (regsOf b).map (·.1)

/-- Names the trace observes: the seen ones and the assigned wires. -/
def Obs (m : Module) (b : List Stmt) (n : String) : Prop :=
  Seen m b n ∨ n ∈ writesOf b

/-- Observational agreement of two cycle environments. -/
def ObsAgree (m : Module) (b : List Stmt) (e e' : Env) : Prop := ∀ n, Obs m b n → e n = e' n

theorem stmtReads_sub_allReads {s : Stmt} (hs : IsPlain s) {n : String}
    (h : n ∈ stmtReads s) : n ∈ allReads s := by
  cases s with
  | assign l r => simpa [allReads] using h
  | register o c k e i => simp [stmtReads] at h
  | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
  | inst _ _ _ => exact absurd hs (by simp [IsPlain])

theorem evalAssigns_agree (we : WEnv) (mems : MEnv) (S : String → Prop) :
    ∀ (done : List String) (b : List Stmt), WO done b → (∀ s ∈ b, IsPlain s) →
    (∀ s ∈ b, ∀ n ∈ stmtReads s, n ∉ stmtWrites s) →
    (∀ s ∈ b, ∀ n ∈ stmtReads s, S n ∨ n ∈ done ∨ n ∈ writesOf b) →
    ∀ (env env' e : Env), (∀ n, S n ∨ n ∈ done → env n = env' n) →
    evalAssigns we mems b env = some e →
    ∃ e', evalAssigns we mems b env' = some e' ∧
      ∀ n, S n ∨ n ∈ done ∨ n ∈ writesOf b → e n = e' n := by
  intro done b hwo
  induction hwo with
  | nil =>
    intro _ _ _ env env' e hag h
    simp only [evalAssigns, Option.some.injEq] at h
    subst h
    exact ⟨env', rfl, fun n hn => by
      rcases hn with hn | hn | hn
      · exact hag n (Or.inl hn)
      · exact hag n (Or.inr hn)
      · simp [writesOf] at hn⟩
  | @cons done s rest hok hreads hw hrest ih =>
    intro hplain hself hread env env' e hag h
    have hs := hplain s (List.mem_cons_self ..)
    have hplain' : ∀ x ∈ rest, IsPlain x := fun x hx => hplain x (List.mem_cons_of_mem _ hx)
    have hself' : ∀ x ∈ rest, ∀ n ∈ stmtReads x, n ∉ stmtWrites x :=
      fun x hx => hself x (List.mem_cons_of_mem _ hx)
    cases s with
    | assign l r =>
      have hw1 := writesOf_assign l r rest
      have hrefs : ∀ n ∈ refsOf r, env n = env' n := by
        intro n hn
        have hn' : n ∈ stmtReads (Stmt.assign l r) := hn
        have h1 := hread _ (List.mem_cons_self ..) n hn'
        have h2 := hself _ (List.mem_cons_self ..) n hn'
        have h3 := hreads n hn'
        rw [hw1] at h1
        simp only [stmtWrites, List.mem_singleton] at h2
        rcases h1 with h1 | h1 | h1
        · exact hag n (Or.inl h1)
        · exact hag n (Or.inr h1)
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1 h2
          · exact absurd h1 h3
      simp only [evalAssigns, Option.bind_eq_bind] at h
      cases hv : evalExpr we env r with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
        rw [hv] at h
        simp only [Option.bind_some] at h
        have hv' : evalExpr we env' r = some v := by
          rw [← evalExpr_congr we env env' r hrefs]; exact hv
        have hag' : ∀ n, S n ∨ n ∈ done ++ stmtWrites (Stmt.assign l r) →
            (fun n => if n = l then v else env n) n = (fun n => if n = l then v else env' n) n := by
          intro n hn
          by_cases hnl : n = l
          · simp [hnl]
          · simp only [hnl, ↓reduceIte]
            apply hag
            rcases hn with hn | hn
            · exact Or.inl hn
            · rcases List.mem_append.mp hn with hn | hn
              · exact Or.inr hn
              · simp only [stmtWrites, List.mem_singleton] at hn; exact absurd hn hnl
        have hread' : ∀ x ∈ rest, ∀ n ∈ stmtReads x,
            S n ∨ n ∈ done ++ stmtWrites (Stmt.assign l r) ∨ n ∈ writesOf rest := by
          intro x hx n hn
          have h1 := hread x (List.mem_cons_of_mem _ hx) n hn
          rw [hw1] at h1
          rcases h1 with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_append_left _ h1))
          · rcases List.mem_cons.mp h1 with h1 | h1
            · exact Or.inr (Or.inl (List.mem_append_right _ (by simp [stmtWrites, h1])))
            · exact Or.inr (Or.inr h1)
        obtain ⟨e', he', hagree⟩ := ih hplain' hself' hread' _ _ e hag' h
        refine ⟨e', ?_, ?_⟩
        · simp only [evalAssigns, Option.bind_eq_bind, hv', Option.bind_some]; exact he'
        · intro n hn
          apply hagree
          rw [hw1] at hn
          rcases hn with hn | hn | hn
          · exact Or.inl hn
          · exact Or.inr (Or.inl (List.mem_append_left _ hn))
          · rcases List.mem_cons.mp hn with hn | hn
            · exact Or.inr (Or.inl (List.mem_append_right _ (by simp [stmtWrites, hn])))
            · exact Or.inr (Or.inr hn)
    | register o c rk e0 i =>
      have hw1 := writesOf_register o c rk e0 i rest
      simp only [evalAssigns] at h
      have hag' : ∀ n, S n ∨ n ∈ done ++ stmtWrites (Stmt.register o c rk e0 i) →
          env n = env' n := by
        intro n hn
        apply hag
        simpa [stmtWrites] using hn
      have hread' : ∀ x ∈ rest, ∀ n ∈ stmtReads x,
          S n ∨ n ∈ done ++ stmtWrites (Stmt.register o c rk e0 i) ∨ n ∈ writesOf rest := by
        intro x hx n hn
        have h1 := hread x (List.mem_cons_of_mem _ hx) n hn
        rw [hw1] at h1
        simpa [stmtWrites] using h1
      obtain ⟨e', he', hagree⟩ := ih hplain' hself' hread' env env' e hag' h
      refine ⟨e', ?_, ?_⟩
      · simp only [evalAssigns]; exact he'
      · intro n hn
        apply hagree
        rw [hw1] at hn
        simpa [stmtWrites] using hn
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

theorem regNexts_congr (we : WEnv) (mems : MEnv) :
    ∀ (b : List Stmt), (∀ s ∈ b, IsPlain s) → ∀ (env env' : Env),
    (∀ o c rn k e i, Stmt.register o c (rn, k) e i ∈ b →
      env rn = env' rn ∧ ∀ n ∈ refsOf e, env n = env' n) →
    regNexts we mems b env = regNexts we mems b env'
  | [], _, _, _, _ => rfl
  | s :: rest, hp, env, env', h => by
    have hs := hp s (List.mem_cons_self ..)
    have hrest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have ih := regNexts_congr we mems rest hrest env env'
      (fun o c rn k e i hm => h o c rn k e i (List.mem_cons_of_mem _ hm))
    cases s with
    | assign l r => simpa [regNexts] using ih
    | register o c rk e i =>
      obtain ⟨rn, kd⟩ := rk
      obtain ⟨h1, h2⟩ := h o c rn kd e i (List.mem_cons_self ..)
      simp only [regNexts, Option.bind_eq_bind]
      rw [evalExpr_congr we env env' e h2, h1, ih]
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hs (by simp [IsPlain])
    | inst _ _ _ => exact absurd hs (by simp [IsPlain])

theorem applyNexts_agree (R : String → Prop) (s s' : String → Nat) (nx : List (String × Nat))
    (h : ∀ n, R n → s n = s' n) : ∀ n, R n → applyNexts s nx n = applyNexts s' nx n := by
  intro n hn
  unfold applyNexts
  cases nx.find? (fun p => p.1 == n) with
  | none => simpa using h n hn
  | some p => rfl

/-- Pointwise relation between two lists of the same length. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a b l l'} : R a b → Rel2 R l l' → Rel2 R (a :: l) (b :: l')

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : Rel2 R l l') : ∀ (t : Nat) (a : α), l[t]? = some a →
    ∃ a', l'[t]? = some a' ∧ R a a' := by
  induction h with
  | nil => intro t a ha; simp at ha
  | cons hr _ ih =>
    intro t a ha
    cases t with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ t => exact ih t a (by simpa using ha)


/-! ## Lemma 3: non-register values are not observed

Two runs of a well-ordered body with the same seeding, from states that agree on the REGISTERS
only, agree observationally: every input, register output and assigned wire of every cycle has
the same value, and the states after the run agree on the registers again.  This is not an
equality of the whole trace (names that are neither read nor written may differ). -/

theorem runSt_agree {c : Contract} {m : Module} {b : List Stmt} (G : Good c m b) (M : MEnv)
    (seed : Nat → (String → Nat) → Env)
    (hseed : ∀ j s s', (∀ n ∈ (regsOf b).map (·.1), s n = s' n) →
      ∀ n, Seen m b n → seed j s n = seed j s' n) :
    ∀ (k : Nat) (s s' : String → Nat) (es : List Env) (sf : String → Nat),
    (∀ n ∈ (regsOf b).map (·.1), s n = s' n) →
    runSt (declWidth m) b seed M k s = some (es, sf) →
    ∃ es' sf', runSt (declWidth m) b seed M k s' = some (es', sf') ∧
      Rel2 (ObsAgree m b) es es' ∧ ∀ n ∈ (regsOf b).map (·.1), sf n = sf' n
  | 0, s, s', es, sf, hag, h => by
    simp only [runSt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], s', rfl, Rel2.nil, hag⟩
  | k + 1, s, s', es, sf, hag, h => by
    simp only [runSt, Option.bind_eq_bind] at h
    cases hs : stepModule (declWidth m) b (seed k s) M with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      have hM := stepModule_mems_plain G.plain hs
      subst M'
      rw [hs] at h
      simp only [Option.bind_some] at h
      obtain ⟨hA, hR, _⟩ := stepModule_inv hs
      have hseen : ∀ n, Seen m b n → seed k s n = seed k s' n := hseed k s s' hag
      have hseen' : ∀ n, Seen m b n ∨ n ∈ ([] : List String) → seed k s n = seed k s' n := by
        intro n hn
        rcases hn with hn | hn
        · exact hseen n hn
        · simp at hn
      obtain ⟨envF', hA', hagE⟩ := evalAssigns_agree (declWidth m) M (Seen m b) [] b G.wo
        G.plain G.self
        (fun x hx n hn => by
          rcases G.reads x hx n (stmtReads_sub_allReads (G.plain x hx) hn) with h1 | h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h1))
        _ _ _ hseen' hA
      have hObs : ObsAgree m b envF envF' := by
        intro n hn
        apply hagE
        rcases hn with hn | hn
        · exact Or.inl hn
        · exact Or.inr (Or.inr hn)
      have hR' : regNexts (declWidth m) M b envF' = some nexts := by
        rw [← hR]
        symm
        apply regNexts_congr _ _ _ G.plain
        intro o c' rn kd e i hm
        have hq := mem_regsOf hm
        refine ⟨hObs rn (Or.inl (Or.inl (G.rstIn _ hq))), ?_⟩
        intro n hn
        apply hObs
        rcases G.reads _ hm n hn with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      have hs' : stepModule (declWidth m) b (seed k s') M = some (envF', nexts, M) := by
        simp [stepModule, hA', hR', memNexts_plain (declWidth m) b G.plain M envF']
      have hag2 := applyNexts_agree (fun n => n ∈ (regsOf b).map (·.1)) s s' nexts hag
      cases hr : runSt (declWidth m) b seed M k (applyNexts s nexts) with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some q =>
        obtain ⟨rest, st'⟩ := q
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨es', sf', hr', hrel, hsf⟩ :=
          runSt_agree G M seed hseed k _ _ rest st' hag2 hr
        refine ⟨envF' :: es', sf', ?_, Rel2.cons hObs hrel, hsf⟩
        simp [runSt, hs', hr']

/-! ## Lemma 2 (continued): the state after a cycle whose reset is held -/

theorem runSt_reset_state (we : WEnv) (body : List Stmt) (hp : ∀ s ∈ body, IsPlain s)
    (hkeys : ((regsOf body).map (·.1)).Nodup) (M : MEnv)
    (seed : Nat → (String → Nat) → Env)
    (hrst : ∀ st' o c rn k e i, Stmt.register o c (rn, k) e i ∈ body →
      seed 0 st' rn ≠ 0 ∧ rn ∉ writesOf body) :
    ∀ (a : Nat) (st : String → Nat) (es : List Env) (sf : String → Nat),
    runSt we body seed M (a + 1) st = some (es, sf) →
    ∀ q ∈ regsOf body, sf q.1 = encodeInit q.2.2.2 (we q.1)
  | 0, st, es, sf, h => by
    simp only [runSt, Option.bind_eq_bind] at h
    cases hs : stepModule we body (seed 0 st) M with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      rw [hs] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hA, hR, _⟩ := stepModule_inv hs
      have hl := regNexts_reset we M body hp envF nexts hR (by
        intro o c rn k e i hm
        obtain ⟨h1, h2⟩ := hrst st o c rn k e i hm
        rw [evalAssigns_frame we M body hp _ envF hA rn h2]
        exact h1)
      intro q hq
      rw [← h.2, hl]
      apply applyNexts_of_mem
      · simpa [List.map_map, Function.comp_def] using hkeys
      · exact List.mem_map.mpr ⟨q, hq, rfl⟩
  | a + 1, st, es, sf, h => by
    rw [runSt] at h
    simp only [Option.bind_eq_bind] at h
    cases hs : stepModule we body (seed (a + 1) st) M with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      have hM := stepModule_mems_plain hp hs
      subst M'
      rw [hs] at h
      simp only [Option.bind_some] at h
      cases hr : runSt we body seed M (a + 1) (applyNexts st nexts) with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some q =>
        obtain ⟨rest, st'⟩ := q
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact runSt_reset_state we body hp hkeys M seed hrst a _ rest st' hr


theorem lookup_of_mem : ∀ (l : List (String × Int)), (l.map Prod.fst).Nodup →
    ∀ (k : String) (v : Int), (k, v) ∈ l → l.lookup k = some v
  | [], _, k, v, h => by simp at h
  | (k', v') :: rest, hn, k, v, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [List.lookup]
    · have hne : k' ≠ k := fun hk => hn.1 ⟨(k, v), he, hk.symm⟩
      have hb : (k == k') = false := by simp [Ne.symm hne]
      have := lookup_of_mem rest hn.2 k v he
      simp [List.lookup, hb, this]

theorem contains_iff_mem (l : List String) (x : String) : l.contains x = true ↔ x ∈ l := by
  simp

theorem not_contains_iff (l : List String) (x : String) : (!l.contains x) = true ↔ x ∉ l := by
  simp

theorem good_of_order {c : Contract} {m : Module} {b : List Stmt} (hsh : ShapeCore c m)
    (hmf : memInstFree m.body = true) (h : OrderOk m b = true) : Good c m b := by
  simp only [OrderOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hwo⟩, hk⟩, hmem⟩, hself⟩, hreads⟩, hout⟩, hwin⟩, hrin⟩ := h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, contains_iff_mem,
    not_contains_iff] at hself hreads hout hwin hrin
  obtain ⟨_, _, _, _, hins, houts, _, hinits, hclk⟩ := hsh
  have hperm : b.Perm m.body := isPermOf_sound hp
  have hplain : ∀ s ∈ b, IsPlain s := (memInstFree_iff b).mp (memInstFree_perm hperm.symm hmf)
  have hregm : ∀ q, q ∈ regsOf b → q ∈ regsOf m.body :=
    fun q hq => (regsOf_perm hperm).mem_iff.mp hq
  have hclk' : ∀ q ∈ regsOf b, c.clkRst = some (q.2.1, q.2.2.1) :=
    fun q hq => hclk q (hregm q hq)
  have hkeys : ((regsOf b).map (·.1)).Nodup := by
    rw [← nextKeys_plain b hplain]; exact hk
  refine ⟨hplain, woCheck_sound _ _ hwo, hself, ?_, ?_, ?_, hkeys, ?_, hclk', ?_⟩
  · intro s hs n hn
    rcases hreads s hs n hn with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · intro p hp'
    rw [← houts] at hp'
    exact hout p hp'
  · intro n hn
    exact (hwin n hn).1
  · intro q hq
    have := hclk' q hq
    rw [hins]
    simp [clkRstPorts, this]
  · intro q hq
    have hmem : (q.1, q.2.2.2) ∈ c.inits := by
      rw [← hinits]; exact List.mem_map.mpr ⟨q, hregm q hq, rfl⟩
    have hnd : (c.inits.map Prod.fst).Nodup := by
      rw [← hinits]
      have hpm := (regsOf_perm hperm).symm.map (fun q => q.1)
      simp only [List.map_map, Function.comp_def] at hpm ⊢
      exact hpm.nodup_iff.mpr (by simpa [List.map_map, Function.comp_def] using hkeys)
    simp [st0, lookup_of_mem c.inits hnd q.1 q.2.2.2 hmem]


theorem seedFwd_input {m : Module} {K : Nat} {ins : Nat → String → Nat} {j : Nat}
    {st : String → Nat} {n : String} (h : (m.inputs.map (·.name)).contains n = true) :
    seedFwd m K ins j st n = ins (K - 1 - j) n := by
  simp only [seedFwd, h, ↓reduceIte]

theorem seedFwd_state {m : Module} {K : Nat} {ins : Nat → String → Nat} {j : Nat}
    {st : String → Nat} {n : String} (h : ¬ (m.inputs.map (·.name)).contains n = true) :
    seedFwd m K ins j st n = st n := by
  simp only [seedFwd]
  split
  next hh => exact absurd hh h
  next => rfl

/-! ## The theorem for one well-ordered arrangement -/

theorem resetOn_of_good {c : Contract} {m : Module} {b : List Stmt} {f : c.table.Ty}
    (G : Good c m b) (hout : OutputsOn c m b f) : ResetOn c m b f := by
  intro s0 _hs0 r ins hD hR K
  have hp := G.plain
  -- one successful cycle exists (the run of `OutputsOn` with the all-0 stream)
  have hstep : ∃ env0, (stepModule (declWidth m) b env0 (fun _ _ => 0)).isSome := by
    obtain ⟨envs, hrun, _⟩ := hout (fun _ _ => 0)
      ⟨fun t p _ => Nat.two_pow_pos _, fun _ _ _ => rfl⟩ 1
    exact step_of_runModule (k := 0) hrun
  by_cases hK : K ≤ r
  · -- short case: only the prefix, nothing to prove about the outputs
    obtain ⟨⟨es, sf⟩, hrs⟩ := Option.isSome_iff_exists.mp
      (runSt_isSome (declWidth m) b hp (fun _ _ => 0) hstep (seedFwd m K ins) K s0)
    refine ⟨es, ?_, fun t h1 h2 => absurd h2 (by omega)⟩
    rw [runModule_eq_runSt _ b hp _ _ K s0, hrs]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + (r + 1) := ⟨K - (r + 1), by omega⟩
    -- the prefix: cycles 0..r, seeded with the later indices
    obtain ⟨⟨e1, s1⟩, hpre⟩ := Option.isSome_iff_exists.mp
      (runSt_isSome (declWidth m) b hp (fun _ _ => 0) hstep
        (fun j => seedFwd m (k + (r + 1)) ins (j + k)) (r + 1) s0)
    have hlen := runSt_length _ _ _ _ _ _ _ _ hpre
    -- lemma 2: after the last reset cycle the registers hold their init
    have hreset := runSt_reset_state (declWidth m) b hp G.keys (fun _ _ => 0)
      (fun j => seedFwd m (k + (r + 1)) ins (j + k)) (by
        intro st' o c' rn kd e i hm
        have hq := mem_regsOf hm
        have hin : rn ∈ m.inputs.map (·.name) := G.rstIn _ hq
        refine ⟨?_, fun hw => G.wIn rn hw hin⟩
        have hnz := (hR _ (G.clk _ hq)).1 r (Nat.le_refl r)
        have hidx : k + (r + 1) - 1 - (0 + k) = r := by omega
        have hc : (m.inputs.map (·.name)).contains rn = true := (contains_iff_mem _ _).mpr hin
        rw [seedFwd_input hc, hidx]
        exact hnz) r s0 e1 s1 hpre
    have hag : ∀ n ∈ (regsOf b).map (·.1), st0 c m n = s1 n := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      rw [G.init q hq, hreset q hq]
    -- the suffix: what `OutputsOn` covers, with the shifted stream
    have hI : InputsOk c m (fun u => ins (u + r + 1)) :=
      ⟨fun t p hp' => hD _ p hp', fun t kr hkr => (hR kr hkr).2 _ (by omega)⟩
    obtain ⟨envs', hrun', hall⟩ := hout _ hI k
    rw [runModule_eq_runSt _ b hp _ _ k] at hrun'
    obtain ⟨⟨envs0, sf0⟩, hrs0⟩ := Option.isSome_iff_exists.mp (by
      cases h : runSt (declWidth m) b (seedFwd m k (fun u => ins (u + r + 1))) (fun _ _ => 0) k
          (st0 c m) with
      | none => rw [h] at hrun'; exact absurd hrun' (by simp)
      | some q => rfl : (runSt (declWidth m) b (seedFwd m k (fun u => ins (u + r + 1)))
          (fun _ _ => 0) k (st0 c m)).isSome)
    have hrs0' := hrs0
    rw [hrs0] at hrun'
    simp only [Option.map_some, Option.some.injEq] at hrun'
    subst hrun'
    -- lemma 3: from st0 to the post-reset state (registers agree, other names do not)
    have hseedF : ∀ j s s', (∀ n ∈ (regsOf b).map (·.1), s n = s' n) →
        ∀ n, Seen m b n → seedFwd m k (fun u => ins (u + r + 1)) j s n =
          seedFwd m k (fun u => ins (u + r + 1)) j s' n := by
      intro j s s' hss n hn
      by_cases hc : (m.inputs.map (·.name)).contains n = true
      · rw [seedFwd_input hc, seedFwd_input hc]
      · have hr' : n ∈ (regsOf b).map (·.1) := by
          rcases hn with hn | hn
          · exact absurd ((contains_iff_mem _ _).mpr hn) hc
          · exact hn
        rw [seedFwd_state hc, seedFwd_state hc, hss n hr']
    obtain ⟨es2, sf2, hr2, hrel, _⟩ := runSt_agree G (fun _ _ => 0)
      (seedFwd m k (fun u => ins (u + r + 1))) hseedF k (st0 c m) s1 _ sf0 hag hrs0'
    -- lemma 5: the seeds agree below the run length
    have hcong := runSt_congr_seed (declWidth m) b (fun _ _ => 0)
      (seedFwd m (k + (r + 1)) ins) (seedFwd m k (fun u => ins (u + r + 1))) k (by
        intro j hj st
        funext n
        have hidx : k + (r + 1) - 1 - j = k - 1 - j + r + 1 := by omega
        by_cases hc : (m.inputs.map (·.name)).contains n = true
        · rw [seedFwd_input hc, seedFwd_input hc, hidx]
        · rw [seedFwd_state hc, seedFwd_state hc]) s1
    have hr2' : runSt (declWidth m) b (seedFwd m (k + (r + 1)) ins) (fun _ _ => 0) k s1 =
        some (es2, sf2) := by rw [hcong]; exact hr2
    -- lemma 4: put the two parts together
    have hall' := runSt_split_some (declWidth m) b (seedFwd m (k + (r + 1)) ins) (fun _ _ => 0) k
      (r + 1) s0 s1 sf2 e1 es2 hpre hr2'
    refine ⟨e1 ++ es2, ?_, ?_⟩
    · rw [runModule_eq_runSt _ b hp _ _ _ s0, hall']; rfl
    · intro t ht1 ht2 o ho
      have h1 : e1.length ≤ t := by omega
      rw [List.getElem?_append_right h1, hlen]
      obtain ⟨env', hget, heq⟩ := hall (t - r - 1) (by omega) o ho
      obtain ⟨env'', hget'', hobs⟩ := forall₂_getElem? hrel _ _ hget
      refine ⟨env'', ?_, ?_⟩
      · have : t - (r + 1) = t - r - 1 := by omega
        rw [this]; exact hget''
      · rw [← heq]
        symm
        apply hobs
        rcases G.outs o ho with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2


/-- One checked arrangement is enough: `runModule_perm` carries the run to every other
well-ordered arrangement (the argument of `outputs_of_order`). -/
theorem resetStmt_of_order {c : Contract} {m : Module} {f : c.table.Ty} (b0 : List Stmt)
    (h : OrderOk m b0 = true) (hres : ResetOn c m b0 f) : ResetStmt c m f := by
  simp only [OrderOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hwo⟩, hk⟩, hmem⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro b hb hwob s0 hs r ins hD hR K
  obtain ⟨envs, hrun, hall⟩ := hres s0 hs r ins hD hR K
  refine ⟨envs, ?_, hall⟩
  rw [← runModule_perm (declWidth m) ((isPermOf_sound hp).trans hb.symm)
    (woCheck_sound _ _ hwo) hwob hmem hk]
  exact hrun

theorem order_facts {m : Module} {b : List Stmt} (h : OrderOk m b = true) :
    b.Perm m.body ∧ WO [] b := by
  simp only [OrderOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hwo⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨isPermOf_sound hp, woCheck_sound _ _ hwo⟩

/-- **Every accepted U1 statement has the synchronous reset statement.**  No hypothesis beyond
`U1Stmt`: `ShapeStmt` already says `memInstFree m.body = true` (no memories, no instances), and
`ShapeCore` ties every register to the contract's clock and reset. -/
theorem resetStmt_of_u1 {c : Contract} {m : Module} {f : c.table.Ty} (h : U1Stmt c m f) :
    ResetStmt c m f := by
  obtain ⟨_, ⟨hsh, hmf⟩, _, ⟨b0, hb0⟩, hout⟩ := h
  obtain ⟨hperm, hwo⟩ := order_facts hb0
  exact resetStmt_of_order b0 hb0 (resetOn_of_good (good_of_order hsh hmf hb0) (hout b0 hperm hwo))

#print axioms resetStmt_of_u1

end Tools.VedReset
