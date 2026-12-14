import Tools.ConeFoldSlices

/-!
# One-cycle facts of a flat body, one statement at a time (issue sparkle-gaa-u1, round 3)

`#ved_u1_deep` evaluates one cycle of the module body (`stepModule`) with ONE `simp` over the whole
statement list; for a body of 65 statements (the GAA pipeline) that single goal takes 492 s and
3.7 M heartbeats before any register goal starts.  This file gives the order-free alternative that the
cone mode of `Tools/VedU1Deep.lean` (option `sparkle.vedConeSplit`, default off) uses:

`step_cone`: for a body that `coneFlat` accepts (assignments and registers only, every assignment's
right-hand side in the total fragment, written names unique, no assignment reads its own name or a
name written later; register outputs unique), one cycle succeeds, and the combinational environment
`envF` it produces satisfies, WITHOUT unfolding the body,

* `envF n = env0 n` for every name the body does not write;
* for the statement at index `j`, `assign l r`: `evalExpr we envF r = some v` and `envF l = v`
  (the value of each wire, in terms of `envF` of its operands: a local equation per statement);
* for the statement at index `j`, `register o _ (rs, _) i init`: the next value of `o` is
  `if envF rs ≠ 0 then encodeInit init (we o) else mask (we o) v` with `evalExpr we envF i = some v`.

The script then evaluates every statement of a register's cone on its own (a few lines each, `envF`
of the operands as atoms) and rewrites the register goal with the equations: no goal holds the whole
body.  Nothing here is used unless the option is set.
-/

namespace Tools.VedU1Cone

open Sparkle.IR.AST Sparkle.IR.Semantics Sparkle.IR.Reorder Tools.ConeFold

register_option sparkle.vedConeSplit : Bool := {
  defValue := false
  descr := "#ved_u1_deep: evaluate one cycle per statement (cone mode) instead of one simp over the whole body"
}

register_option sparkle.vedStageMarks : Bool := {
  defValue := false
  descr := "#ved_u1_deep (cone mode): print the time, heartbeats and memory at each stage of the generated script to stderr"
}

/-- The register outputs of a body. -/
def regOuts : List Stmt → List String
  | [] => []
  | .register o .. :: rest => o :: regOuts rest
  | _ :: rest => regOuts rest

theorem mem_regOuts {o c rs i init} : ∀ {B : List Stmt}, Stmt.register o c rs i init ∈ B → o ∈ regOuts B
  | [], h => absurd h (by simp)
  | s :: rest, h => by
    cases h with
    | head => simp [regOuts]
    | tail _ h' =>
      have := mem_regOuts h'
      cases s <;> simp [regOuts, this]

/-- The flat fragment the cone mode handles (decidable; the kernel evaluates it). -/
def coneFlat : List Stmt → Bool
  | [] => true
  | .assign l r :: rest =>
    evalOk r && !(refsOf r).contains l && !(writesOf rest).contains l &&
      (refsOf r).all (fun n => !(writesOf rest).contains n) && coneFlat rest
  | .register o _ _ i _ :: rest => evalOk i && !(regOuts rest).contains o && coneFlat rest
  | _ => false

theorem memFree_of_coneFlat : ∀ (B : List Stmt), coneFlat B = true → memFree B
  | [], _ => trivial
  | .assign l r :: rest, h => by
    simp only [coneFlat, Bool.and_eq_true] at h
    exact memFree_of_coneFlat rest h.2
  | .register o c rs i iv :: rest, h => by
    simp only [coneFlat, Bool.and_eq_true] at h
    exact memFree_of_coneFlat rest h.2
  | .memory .. :: _, h => by simp [coneFlat] at h
  | .inst .. :: _, h => by simp [coneFlat] at h

theorem evalAssigns_cone (we : WEnv) (mems : MEnv) :
    ∀ (B : List Stmt) (env0 : Env), coneFlat B = true →
    ∃ envF, evalAssigns we mems B env0 = some envF ∧
      (∀ n, n ∉ writesOf B → envF n = env0 n) ∧
      (∀ l r, Stmt.assign l r ∈ B → ∃ v, evalExpr we envF r = some v ∧ envF l = v)
  | [], env0, _ => ⟨env0, rfl, fun n _ => rfl, fun l r h => absurd h (by simp)⟩
  | .assign l r :: rest, env0, h => by
    simp only [coneFlat, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem,
      decide_eq_true_eq, Bool.not_eq_true] at h
    obtain ⟨⟨⟨⟨hok, hself⟩, hrestW⟩, hreads⟩, hflat⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalOk_isSome we env0 r hok)
    obtain ⟨envF, hrun, hkeep, hprops⟩ :=
      evalAssigns_cone we mems rest (fun n => if n = l then v else env0 n) hflat
    have hl : l ∉ writesOf rest := by simpa using hrestW
    have hrd : ∀ n ∈ refsOf r, n ∉ writesOf rest := fun n hn => by simpa using hreads n hn
    have hwr : ∀ n, n ∈ writesOf (Stmt.assign l r :: rest) ↔ n = l ∨ n ∈ writesOf rest := by
      intro n; simp [writesOf, stmtWrites]
    refine ⟨envF, ?_, ?_, ?_⟩
    · simp only [evalAssigns, Option.bind_eq_bind, hv, Option.bind_some]
      exact hrun
    · intro n hn
      have hn' : n ∉ writesOf rest := fun hh => hn ((hwr n).2 (Or.inr hh))
      have hnl : n ≠ l := fun hh => hn ((hwr n).2 (Or.inl hh))
      rw [hkeep n hn']
      simp [hnl]
    · intro l' r' hm
      cases hm with
      | head =>
        refine ⟨v, ?_, ?_⟩
        · rw [← hv]
          refine evalExpr_congr we envF env0 r ?_
          intro n hn
          have h1 := hkeep n (hrd n hn)
          have hnl : n ≠ l := fun hh => by
            have : l ∈ refsOf r := hh ▸ hn
            simp [List.contains_iff_mem, this] at hself
          rw [h1]
          simp [hnl]
        · rw [hkeep l hl]; simp
      | tail _ hm => exact hprops l' r' hm
  | .register o c rs i iv :: rest, env0, h => by
    simp only [coneFlat, Bool.and_eq_true] at h
    obtain ⟨envF, hrun, hkeep, hprops⟩ := evalAssigns_cone we mems rest env0 h.2
    refine ⟨envF, ?_, ?_, ?_⟩
    · simpa only [evalAssigns] using hrun
    · intro n hn
      exact hkeep n (by simpa [writesOf, stmtWrites] using hn)
    · intro l' r' hm
      cases hm with
      | tail _ hm => exact hprops l' r' hm
  | .memory .. :: _, _, h => by simp [coneFlat] at h
  | .inst .. :: _, _, h => by simp [coneFlat] at h

theorem regNexts_cone (we : WEnv) (mems : MEnv) :
    ∀ (B : List Stmt) (env : Env), coneFlat B = true →
    ∃ nexts, regNexts we mems B env = some nexts ∧
      ∀ o c rs i init, Stmt.register o c rs i init ∈ B →
        ∃ v, evalExpr we env i = some v ∧
          ∀ st, applyNexts st nexts o =
            (if env rs.1 ≠ 0 then encodeInit init (we o) else mask (we o) v)
  | [], env, _ => ⟨[], rfl, fun o c rs i init h => absurd h (by simp)⟩
  | .assign l r :: rest, env, h => by
    simp only [coneFlat, Bool.and_eq_true] at h
    obtain ⟨nexts, hrun, hprops⟩ := regNexts_cone we mems rest env h.2
    refine ⟨nexts, ?_, ?_⟩
    · simpa only [regNexts] using hrun
    · intro o c rs i init hm
      cases hm with
      | tail _ hm => exact hprops o c rs i init hm
  | .register o c rs i iv :: rest, env, h => by
    simp only [coneFlat, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hok, hnd⟩, hflat⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalOk_isSome we env i hok)
    obtain ⟨nexts, hrun, hprops⟩ := regNexts_cone we mems rest env hflat
    refine ⟨(o, if env rs.1 ≠ 0 then encodeInit iv (we o) else mask (we o) v) :: nexts, ?_, ?_⟩
    · simp only [regNexts, Option.bind_eq_bind, hv, Option.bind_some, hrun]
    · intro o' c' rs' i' init' hm
      cases hm with
      | head =>
        refine ⟨v, hv, fun st => ?_⟩
        simp [applyNexts, List.find?]
      | tail _ hm =>
        obtain ⟨v', hv', hn⟩ := hprops o' c' rs' i' init' hm
        have hne : o' ≠ o := by
          intro hh
          subst hh
          have : o' ∈ regOuts rest := mem_regOuts hm
          simp_all
        refine ⟨v', hv', fun st => ?_⟩
        have := hn st
        simp only [applyNexts] at this ⊢
        have hb : (o == o') = false := by simpa using hne.symm
        simp only [List.find?, hb]
        exact this
  | .memory .. :: _, _, h => by simp [coneFlat] at h
  | .inst .. :: _, _, h => by simp [coneFlat] at h

/-- The two spellings of a Bool-as-Nat condition meet here: the circuit reads a wire that is `if c then 0 else 1`, the trace compares
that wire with `0` once more. -/
theorem ite01 (c : Prop) [Decidable c] [inst : Decidable ((if c then 0 else 1 : Nat) = 0)] :
    @ite Nat ((if c then 0 else 1 : Nat) = 0) inst 0 1 = (if c then 0 else 1 : Nat) := by
  by_cases h : c <;> simp [h]

/-- `%` goes through an `if` (the next-state goal of a register: the whole selected value is reduced modulo the register width,
and every branch is a register value that is already below it). -/
theorem ite_mod (c : Prop) [Decidable c] (a b m : Nat) :
    (if c then a else b) % m = if c then a % m else b % m := by
  by_cases h : c <;> simp [h]

/-- One cycle of a flat body: the equations of the combinational environment and of the register
updates, with no evaluation of the body. -/
theorem step_cone (we : WEnv) (B : List Stmt) (hB : coneFlat B = true) (env0 : Env) (mems : MEnv) :
    ∃ envF nexts, stepModule we B env0 mems = some (envF, nexts, mems) ∧
      (∀ n, n ∉ writesOf B → envF n = env0 n) ∧
      (∀ (j : Nat) l r, B[j]? = some (Stmt.assign l r) → ∃ v, evalExpr we envF r = some v ∧ envF l = v) ∧
      (∀ (j : Nat) o c rs i init, B[j]? = some (Stmt.register o c rs i init) →
        ∃ v, evalExpr we envF i = some v ∧
          ∀ st, applyNexts st nexts o =
            (if envF rs.1 ≠ 0 then encodeInit init (we o) else mask (we o) v)) := by
  obtain ⟨envF, hrun, hkeep, hasg⟩ := evalAssigns_cone we mems B env0 hB
  obtain ⟨nexts, hnx, hreg⟩ := regNexts_cone we mems B envF hB
  refine ⟨envF, nexts, ?_, hkeep, ?_, ?_⟩
  · simp only [stepModule, Option.bind_eq_bind, hrun, Option.bind_some, hnx,
      memNexts_memFree we B (memFree_of_coneFlat B hB)]
  · intro j l r hj
    exact hasg l r (List.mem_of_getElem? hj)
  · intro j o c rs i init hj
    exact hreg o c rs i init (List.mem_of_getElem? hj)

end Tools.VedU1Cone
