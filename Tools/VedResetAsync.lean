import Tools.VedReset

/-!
# Asynchronous reset, statement 1: the bridge after the release (`Tools.VedResetAsync`)

Implements statements 1 and 2 of `notes/ved/VED-RESET-ASYNC.md` (revision 2).  Statement 2
(outputs during the reset, `resetDuringAsync_of_u1`) is at the end of the file.

* `isAsyncReg`, `initOf`, `ResetAsserted`, `seedAsync`: an asynchronous register reads its encoded
  init in a cycle where the contract's reset is non-zero (the note's `seedAsync`).
* `ResetOnAsync`, `ResetStmtAsync`: `ResetOn` / `ResetStmt` with `seedAsync` in place of
  `seedFwd`.
* `resetStmtAsync_of_u1 : U1Stmt c m f → ResetStmtAsync c m f`.
* `seedAsync_eq_seedFwd`: for a module without asynchronous registers the two seedings agree.

The proof is the proof of `resetOn_of_good` with the seed changed.  The two seedings differ only
in reset cycles, on asynchronous register names.  Unit 1's lemmas are generic in the seed: the
prefix runs (`runSt_isSome`), and the reset step (`runSt_reset_state`) needs only that the reset
wire reads the stream (an input).  The register updates of a reset cycle do not depend on the
register values (the reset arm wins), so the state after the prefix is the same as in the
synchronous run.  From the release on, `seedAsync` equals `seedFwd` on the shifted stream, so the
rest (lemma 3 from `st0`, shift, split) is unit 1's.
-/

namespace Tools.VedResetAsync

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.IR.Reorder Tools.VedU1Contract
open Tools.VedReset

/-! ## Definitions -/

/-- `n` is the output of a register whose reset is asynchronous. -/
def isAsyncReg (m : Module) (n : String) : Bool :=
  m.body.any fun s => match s with
    | .register o _ (_, .asynchronous) _ _ => o == n
    | _ => false

/-- the init value of the register `n` (0 for a name that is not a register) -/
def initOf (m : Module) (n : String) : Int :=
  match (regsOf m.body).find? (fun q => q.1 == n) with
  | some q => q.2.2.2
  | none => 0

/-- the contract's reset is asserted at stream time `t` (no contract reset: vacuously asserted,
as in the note's `∀ kr, c.clkRst = some kr → ins t kr.2 ≠ 0`) -/
def ResetAsserted (c : Contract) (ins : Nat → String → Nat) (t : Nat) : Bool :=
  match c.clkRst with
  | none => true
  | some kr => ins t kr.2 != 0

theorem resetAsserted_iff (c : Contract) (ins : Nat → String → Nat) (t : Nat) :
    ResetAsserted c ins t = true ↔ ∀ kr, c.clkRst = some kr → ins t kr.2 ≠ 0 := by
  unfold ResetAsserted
  cases h : c.clkRst with
  | none => simp
  | some kr => simp

/-- cycle `t`'s starting environment under async reset: inputs from the stream; an asynchronous
register reads its encoded init when the reset is asserted in that cycle; everything else from
the state -/
def seedAsync (c : Contract) (m : Module) (K : Nat) (ins : Nat → String → Nat) :
    Nat → (String → Nat) → Env :=
  fun j st n =>
    if (m.inputs.map (·.name)).contains n then ins (K - 1 - j) n
    else if isAsyncReg m n && ResetAsserted c ins (K - 1 - j)
      then encodeInit (initOf m n) (declWidth m n)
    else st n

def ResetOnAsync (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty) : Prop :=
  ∀ s0, StateOk m s0 → ∀ r ins, DataOk c m ins → ResetPrefix c r ins → ∀ K, ∃ envs,
    runModule (declWidth m) b (seedAsync c m K ins) K s0 (fun _ _ => 0) = some envs ∧
    ∀ t, r < t → t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
      env o.name = srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)

def ResetStmtAsync (c : Contract) (m : Module) (f : c.table.Ty) : Prop :=
  ∀ b, b.Perm m.body → Sparkle.IR.Reorder.WO [] b → ResetOnAsync c m b f

/-! ## The seeding -/

theorem seedAsync_input {c : Contract} {m : Module} {K : Nat} {ins : Nat → String → Nat}
    {j : Nat} {st : String → Nat} {n : String} (h : (m.inputs.map (·.name)).contains n = true) :
    seedAsync c m K ins j st n = ins (K - 1 - j) n := by
  simp only [seedAsync, h, ↓reduceIte]

/-- a module without asynchronous registers: the two seedings are the same function -/
theorem seedAsync_eq_seedFwd (c : Contract) (m : Module) (K : Nat) (ins : Nat → String → Nat)
    (hna : ∀ n, isAsyncReg m n = false) : seedAsync c m K ins = seedFwd m K ins := by
  funext j st n
  simp only [seedAsync, seedFwd, hna n, Bool.false_and]
  simp

/-- a body with no asynchronous register has no asynchronous register output (checkable by
evaluation on a concrete module) -/
theorem isAsyncReg_false_of_all (m : Module)
    (h : (m.body.all fun s => match s with
      | .register _ _ (_, .asynchronous) _ _ => false
      | _ => true) = true) (n : String) : isAsyncReg m n = false := by
  unfold isAsyncReg
  cases hb : m.body.any (fun s => match s with
      | .register o _ (_, .asynchronous) _ _ => o == n
      | _ => false) with
  | false => rfl
  | true =>
    obtain ⟨s, hs, hsn⟩ := List.any_eq_true.mp hb
    have := (List.all_eq_true.mp h) s hs
    cases s with
    | register o ck rk e i =>
      obtain ⟨rn, kd⟩ := rk
      cases kd <;> simp_all
    | assign l r => simp at hsn
    | memory _ _ _ _ _ _ _ _ _ _ _ _ => simp at hsn
    | inst _ _ _ => simp at hsn

/-- a module without asynchronous registers: the async statement is the synchronous one -/
theorem resetOnAsync_iff_of_noAsync (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty)
    (hna : ∀ n, isAsyncReg m n = false) : ResetOnAsync c m b f ↔ ResetOn c m b f := by
  unfold ResetOnAsync ResetOn
  simp only [seedAsync_eq_seedFwd c m _ _ hna]

theorem resetStmtAsync_iff_of_noAsync (c : Contract) (m : Module) (f : c.table.Ty)
    (hna : ∀ n, isAsyncReg m n = false) : ResetStmtAsync c m f ↔ ResetStmt c m f := by
  unfold ResetStmtAsync ResetStmt
  simp only [resetOnAsync_iff_of_noAsync c m _ f hna]

/-- an asynchronous register of the module is a register of the arrangement `b`, so (`Good`) the
contract has a reset -/
theorem clkRst_of_async {c : Contract} {m : Module} {b : List Stmt} (G : Good c m b)
    (hperm : b.Perm m.body) {n : String} (h : isAsyncReg m n = true) :
    ∃ kr, c.clkRst = some kr := by
  unfold isAsyncReg at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.mp h
  cases s with
  | register o ck rk e i =>
    have hb : Stmt.register o ck rk e i ∈ b := hperm.mem_iff.mpr hs
    exact ⟨(ck, rk.1), G.clk _ (mem_regsOf hb)⟩
  | assign l r => simp at hsn
  | memory _ _ _ _ _ _ _ _ _ _ _ _ => simp at hsn
  | inst _ _ _ => simp at hsn

/-- from the release on, `seedAsync` reads the state like `seedFwd` -/
theorem seedAsync_release {c : Contract} {m : Module} {b : List Stmt} (G : Good c m b)
    (hperm : b.Perm m.body) {K : Nat} {ins : Nat → String → Nat} {j : Nat}
    (hrel : ∀ kr, c.clkRst = some kr → ins (K - 1 - j) kr.2 = 0) (st : String → Nat) :
    seedAsync c m K ins j st = seedFwd m K ins j st := by
  funext n
  by_cases hc : (m.inputs.map (·.name)).contains n = true
  · rw [seedAsync_input hc, seedFwd_input hc]
  · rw [seedFwd_state hc]
    simp only [seedAsync, hc]
    have : (isAsyncReg m n && ResetAsserted c ins (K - 1 - j)) = false := by
      cases ha : isAsyncReg m n with
      | false => rfl
      | true =>
        obtain ⟨kr, hkr⟩ := clkRst_of_async G hperm ha
        have hn : ResetAsserted c ins (K - 1 - j) = false := by
          simp [ResetAsserted, hkr, hrel kr hkr]
        simp [hn]
    simp [this]

/-! ## The theorem for one well-ordered arrangement -/

theorem resetOnAsync_of_good {c : Contract} {m : Module} {b : List Stmt} {f : c.table.Ty}
    (G : Good c m b) (hperm : b.Perm m.body) (hout : OutputsOn c m b f) :
    ResetOnAsync c m b f := by
  intro s0 _hs0 r ins hD hR K
  have hp := G.plain
  have hstep : ∃ env0, (stepModule (declWidth m) b env0 (fun _ _ => 0)).isSome := by
    obtain ⟨envs, hrun, _⟩ := hout (fun _ _ => 0)
      ⟨fun t p _ => Nat.two_pow_pos _, fun _ _ _ => rfl⟩ 1
    exact step_of_runModule (k := 0) hrun
  by_cases hK : K ≤ r
  · obtain ⟨⟨es, sf⟩, hrs⟩ := Option.isSome_iff_exists.mp
      (runSt_isSome (declWidth m) b hp (fun _ _ => 0) hstep (seedAsync c m K ins) K s0)
    refine ⟨es, ?_, fun t h1 h2 => absurd h2 (by omega)⟩
    rw [runModule_eq_runSt _ b hp _ _ K s0, hrs]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + (r + 1) := ⟨K - (r + 1), by omega⟩
    -- the prefix: cycles 0..r (the async seeding differs from the sync one only here)
    obtain ⟨⟨e1, s1⟩, hpre⟩ := Option.isSome_iff_exists.mp
      (runSt_isSome (declWidth m) b hp (fun _ _ => 0) hstep
        (fun j => seedAsync c m (k + (r + 1)) ins (j + k)) (r + 1) s0)
    have hlen := runSt_length _ _ _ _ _ _ _ _ hpre
    -- lemma 2: the reset arm wins, so the registers hold their init (async or not)
    have hreset := runSt_reset_state (declWidth m) b hp G.keys (fun _ _ => 0)
      (fun j => seedAsync c m (k + (r + 1)) ins (j + k)) (by
        intro st' o c' rn kd e i hm
        have hq := mem_regsOf hm
        have hin : rn ∈ m.inputs.map (·.name) := G.rstIn _ hq
        refine ⟨?_, fun hw => G.wIn rn hw hin⟩
        have hnz := (hR _ (G.clk _ hq)).1 r (Nat.le_refl r)
        have hidx : k + (r + 1) - 1 - (0 + k) = r := by omega
        have hc : (m.inputs.map (·.name)).contains rn = true := (contains_iff_mem _ _).mpr hin
        rw [seedAsync_input hc, hidx]
        exact hnz) r s0 e1 s1 hpre
    have hag : ∀ n ∈ (regsOf b).map (·.1), st0 c m n = s1 n := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      rw [G.init q hq, hreset q hq]
    -- the suffix is unit 1's: `seedAsync` = `seedFwd` from the release on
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
    have hcong := runSt_congr_seed (declWidth m) b (fun _ _ => 0)
      (seedAsync c m (k + (r + 1)) ins) (seedFwd m k (fun u => ins (u + r + 1))) k (by
        intro j hj st
        have hidx : k + (r + 1) - 1 - j = k - 1 - j + r + 1 := by omega
        rw [seedAsync_release G hperm (by
          intro kr hkr
          rw [hidx]
          exact (hR kr hkr).2 _ (by omega))]
        funext n
        by_cases hc : (m.inputs.map (·.name)).contains n = true
        · rw [seedFwd_input hc, seedFwd_input hc, hidx]
        · rw [seedFwd_state hc, seedFwd_state hc]) s1
    have hr2' : runSt (declWidth m) b (seedAsync c m (k + (r + 1)) ins) (fun _ _ => 0) k s1 =
        some (es2, sf2) := by rw [hcong]; exact hr2
    have hall' := runSt_split_some (declWidth m) b (seedAsync c m (k + (r + 1)) ins)
      (fun _ _ => 0) k (r + 1) s0 s1 sf2 e1 es2 hpre hr2'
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

/-- One checked arrangement is enough (`runModule_perm`, as in `resetStmt_of_order`). -/
theorem resetStmtAsync_of_order {c : Contract} {m : Module} {f : c.table.Ty} (b0 : List Stmt)
    (h : OrderOk m b0 = true) (hres : ResetOnAsync c m b0 f) : ResetStmtAsync c m f := by
  simp only [OrderOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hwo⟩, hk⟩, hmem⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro b hb hwob s0 hs r ins hD hR K
  obtain ⟨envs, hrun, hall⟩ := hres s0 hs r ins hD hR K
  refine ⟨envs, ?_, hall⟩
  rw [← runModule_perm (declWidth m) ((isPermOf_sound hp).trans hb.symm)
    (woCheck_sound _ _ hwo) hwob hmem hk]
  exact hrun

/-- **Statement 1 of the async note: every accepted U1 statement has the reset statement for the
asynchronous seeding.**  No hypothesis beyond `U1Stmt`. -/
theorem resetStmtAsync_of_u1 {c : Contract} {m : Module} {f : c.table.Ty} (h : U1Stmt c m f) :
    ResetStmtAsync c m f := by
  obtain ⟨_, ⟨hsh, hmf⟩, _, ⟨b0, hb0⟩, hout⟩ := h
  obtain ⟨hperm, hwo⟩ := order_facts hb0
  exact resetStmtAsync_of_order b0 hb0
    (resetOnAsync_of_good (good_of_order hsh hmf hb0) hperm (hout b0 hperm hwo))

#print axioms resetStmtAsync_of_u1

/-! # Statement 2: outputs during the reset

For a module whose registers are ALL asynchronous (reset by the contract's reset) and whose
assignments never read the reset wire (`ResetUnread`), in every reset cycle `t ≤ r` each output
equals the source at cycle 0 of the comparison stream `insT t` (the stream shifted to `t`, the reset
set to 0).  Register inputs may read the reset: in a reset cycle the next state is the init
whatever the input, and the outputs of the cycle read only the assignments.

Not claimed: the next state or the future trace of the async run against the reset-0 run (see
`evalAssigns_resetUnread` for the exact observational form of the soundness lemma). -/

open Sparkle.IR.Reorder (refsOf)

/-- no `assign` right-hand side mentions the reset wire `rst` (register inputs may) -/
def ResetUnread (m : Module) (rst : String) : Bool :=
  m.body.all fun s => match s with
    | .assign _ e => !(refsOf e).contains rst
    | _ => true

/-- every register is asynchronous and is reset by the contract's reset (and clocked by its
clock) -/
def AllAsync (c : Contract) (m : Module) : Bool :=
  m.body.all fun s => match s with
    | .register _ ck (rn, .asynchronous) _ _ => c.clkRst == some (ck, rn)
    | .register .. => false
    | _ => true

/-- the comparison stream of the reset cycle `t`: the stream shifted to `t`, the reset wire 0 -/
def insT (rst : String) (ins : Nat → String → Nat) (t : Nat) : Nat → String → Nat :=
  fun u n => if n = rst then 0 else ins (u + t) n

theorem stmtReads_ne_of_unread {m : Module} {b : List Stmt} {rst : String}
    (hU : ResetUnread m rst = true) (hperm : b.Perm m.body) (hp : ∀ s ∈ b, IsPlain s) :
    ∀ s ∈ b, ∀ n ∈ stmtReads s, n ≠ rst := by
  intro s hs n hn hne
  have hsm := hperm.mem_iff.mp hs
  have hall := List.all_eq_true.mp hU s hsm
  cases s with
  | assign l e =>
    simp only [stmtReads] at hn
    subst hne
    simp at hall
    exact hall hn
  | register o ck rk e i => simp [stmtReads] at hn
  | memory _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd (hp _ hs) (by simp [IsPlain])
  | inst _ _ _ => exact absurd (hp _ hs) (by simp [IsPlain])

/-- **Soundness of `ResetUnread`** (observational, not equality of the environments).  Two starting
environments that agree on the seen names other than the reset wire give, for the assignments of a
well-ordered body, evaluations that both succeed and agree on every assigned wire and on every seen
name other than the reset.  The environments may differ on the reset wire and on every name that
is neither seen nor assigned; the outputs and the wires they need are among the agreeing names. -/
theorem evalAssigns_resetUnread {c : Contract} {m : Module} {b : List Stmt} (G : Good c m b)
    (hperm : b.Perm m.body) {rst : String} (hU : ResetUnread m rst = true) (M : MEnv)
    (env env' e : Env) (hag : ∀ n, Seen m b n → n ≠ rst → env n = env' n)
    (h : evalAssigns (declWidth m) M b env = some e) :
    ∃ e', evalAssigns (declWidth m) M b env' = some e' ∧
      ∀ n, (Seen m b n ∧ n ≠ rst) ∨ n ∈ writesOf b → e n = e' n := by
  have hne := stmtReads_ne_of_unread hU hperm G.plain
  obtain ⟨e', he', hagr⟩ := evalAssigns_agree (declWidth m) M (fun n => Seen m b n ∧ n ≠ rst)
    [] b G.wo G.plain G.self
    (fun x hx n hn => by
      rcases G.reads x hx n (stmtReads_sub_allReads (G.plain x hx) hn) with h1 | h1 | h1
      · exact Or.inl ⟨Or.inl h1, hne x hx n hn⟩
      · exact Or.inl ⟨Or.inr h1, hne x hx n hn⟩
      · exact Or.inr (Or.inr h1))
    env env' e (fun n hn => by
      rcases hn with hn | hn
      · exact hag n hn.1 hn.2
      · simp at hn) h
  refine ⟨e', he', fun n hn => hagr n ?_⟩
  rcases hn with hn | hn
  · exact Or.inl hn
  · exact Or.inr (Or.inr hn)

theorem runSt_get (we : WEnv) (body : List Stmt) (hp : ∀ s ∈ body, IsPlain s)
    (seed : Nat → (String → Nat) → Env) (M : MEnv) :
    ∀ (k : Nat) (st : String → Nat) (es : List Env) (sf : String → Nat),
    runSt we body seed M k st = some (es, sf) → ∀ t, t < k →
    ∃ st_t env nexts, es[t]? = some env ∧
      stepModule we body (seed (k - 1 - t) st_t) M = some (env, nexts, M)
  | 0, st, es, sf, h, t, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, st, es, sf, h, t, ht => by
    simp only [runSt, Option.bind_eq_bind] at h
    cases hs : stepModule we body (seed k st) M with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨envF, nexts, M'⟩ := p
      have hM := stepModule_mems_plain hp hs
      subst M'
      rw [hs] at h
      simp only [Option.bind_some] at h
      cases hr : runSt we body seed M k (applyNexts st nexts) with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some q =>
        obtain ⟨rest, st'⟩ := q
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases t with
        | zero => exact ⟨st, envF, nexts, rfl, by simpa using hs⟩
        | succ t =>
          obtain ⟨st_t, env, nx, hg, hst⟩ := runSt_get we body hp seed M k _ rest st' hr t
            (by omega)
          refine ⟨st_t, env, nx, by simpa using hg, ?_⟩
          have : k + 1 - 1 - (t + 1) = k - 1 - t := by omega
          rw [this]; exact hst

theorem find?_regs_of_nodup :
    ∀ (L : List (String × String × String × Int)), (L.map (·.1)).Nodup →
    ∀ q ∈ L, L.find? (fun p => p.1 == q.1) = some q
  | [], _, q, h => by simp at h
  | p :: rest, hn, q, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with rfl | hq
    · simp
    · have hne : ¬ (p.1 = q.1) := fun he => hn.1 ⟨q, hq, he.symm⟩
      have := find?_regs_of_nodup rest hn.2 q hq
      simp [hne, this]

theorem initOf_eq {c : Contract} {m : Module} {b : List Stmt} (G : Good c m b)
    (hperm : b.Perm m.body) {q : String × String × String × Int} (hq : q ∈ regsOf b) :
    initOf m q.1 = q.2.2.2 := by
  have hqm : q ∈ regsOf m.body := (regsOf_perm hperm).mem_iff.mp hq
  have hnd : ((regsOf m.body).map (·.1)).Nodup :=
    ((regsOf_perm hperm).map (fun q => q.1)).nodup_iff.mp G.keys
  unfold initOf
  rw [find?_regs_of_nodup _ hnd q hqm]

theorem isAsyncReg_of_regsOf {c : Contract} {m : Module} {b : List Stmt}
    (hperm : b.Perm m.body) (hA : AllAsync c m = true) {q : String × String × String × Int}
    (hq : q ∈ regsOf b) : isAsyncReg m q.1 = true := by
  rw [regsOf_eq, List.mem_filterMap] at hq
  obtain ⟨s, hs, hsq⟩ := hq
  have hsm := hperm.mem_iff.mp hs
  have hall := List.all_eq_true.mp hA s hsm
  cases s with
  | register o ck rk e i =>
    obtain ⟨rn, kd⟩ := rk
    simp only [regOf, Option.some.injEq] at hsq
    cases kd with
    | synchronous => simp at hall
    | asynchronous =>
      unfold isAsyncReg
      refine List.any_eq_true.mpr ⟨_, hsm, ?_⟩
      subst hsq
      simp
  | assign l r => simp [regOf] at hsq
  | memory _ _ _ _ _ _ _ _ _ _ _ _ => simp [regOf] at hsq
  | inst _ _ _ => simp [regOf] at hsq

theorem outputs_ne_rst {c : Contract} (h : CorrStmt c) {clk rst : String}
    (hc : c.clkRst = some (clk, rst)) : ∀ o ∈ c.outputs, o.name ≠ rst := by
  intro o ho he
  obtain ⟨_, _, _, hnd, _⟩ := h
  have hon : o.name ∈ c.outNames := by
    unfold Contract.outputs at ho
    obtain ⟨⟨n, p⟩, hmem, rfl⟩ := List.mem_map.mp ho
    exact (List.of_mem_zip hmem).1
  have hrst : rst ∈ clkRstNames c := by simp [clkRstNames, hc]
  have h2 := (List.nodup_append.mp hnd).2.2
  exact h2 o.name (List.mem_append_right _ hon) rst hrst he

/-- Statement 2 for one well-ordered arrangement `b` -/
def DuringOn (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty) (rst : String) : Prop :=
  ∀ s0, StateOk m s0 → ∀ r ins, DataOk c m ins → ResetPrefix c r ins → ∀ K, ∃ envs,
    runModule (declWidth m) b (seedAsync c m K ins) K s0 (fun _ _ => 0) = some envs ∧
    ∀ t, t ≤ r → t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
      env o.name = srcOf c f (insT rst ins t) o.name 0

theorem duringOn_of_good {c : Contract} {m : Module} {b : List Stmt} {f : c.table.Ty}
    {clk rst : String} (hc : c.clkRst = some (clk, rst)) (hne : ∀ o ∈ c.outputs, o.name ≠ rst)
    (G : Good c m b) (hperm : b.Perm m.body) (hA : AllAsync c m = true)
    (hU : ResetUnread m rst = true) (hout : OutputsOn c m b f) : DuringOn c m b f rst := by
  intro s0 _hs0 r ins hD hR K
  have hp := G.plain
  have hstep : ∃ env0, (stepModule (declWidth m) b env0 (fun _ _ => 0)).isSome := by
    obtain ⟨envs, hrun, _⟩ := hout (fun _ _ => 0)
      ⟨fun t p _ => Nat.two_pow_pos _, fun _ _ _ => rfl⟩ 1
    exact step_of_runModule (k := 0) hrun
  obtain ⟨⟨es, sf⟩, hrs⟩ := Option.isSome_iff_exists.mp
    (runSt_isSome (declWidth m) b hp (fun _ _ => 0) hstep (seedAsync c m K ins) K s0)
  refine ⟨es, by rw [runModule_eq_runSt _ b hp _ _ K s0, hrs]; rfl, ?_⟩
  intro t htr htK o ho
  obtain ⟨st_t, env, nexts, hget, hst⟩ := runSt_get (declWidth m) b hp _ _ K s0 es sf hrs t htK
  refine ⟨env, hget, ?_⟩
  -- the comparison run: one cycle from `st0` on `insT`
  have hI : InputsOk c m (insT rst ins t) :=
    ⟨fun u p hp' => by
      by_cases h : p.name = rst
      · simp only [insT, h, ↓reduceIte]; exact Nat.two_pow_pos _
      · simp only [insT, h, ↓reduceIte]; exact hD _ p hp',
     fun u kr hkr => by
      rw [hc] at hkr
      cases hkr
      simp [insT]⟩
  obtain ⟨envs', hrun', hall⟩ := hout _ hI 1
  obtain ⟨env', hget', heq'⟩ := hall 0 (by omega) o ho
  rw [runModule_eq_runSt _ b hp _ _ 1] at hrun'
  simp only [runSt, Option.bind_eq_bind] at hrun'
  cases hs' : stepModule (declWidth m) b (seedFwd m 1 (insT rst ins t) 0 (st0 c m))
      (fun _ _ => 0) with
  | none => rw [hs'] at hrun'; exact absurd hrun' (by simp)
  | some p =>
    obtain ⟨envF', nx', M'⟩ := p
    rw [hs'] at hrun'
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hrun'
    have hM := stepModule_mems_plain hp hs'
    subst hM
    subst hrun'
    have henv' : envF' = env' := by simpa using hget'
    subst henv'
    obtain ⟨hA1, _, _⟩ := stepModule_inv hst
    obtain ⟨hB1, _, _⟩ := stepModule_inv hs'
    -- the two starting environments
    have hasync : ∀ n, n ∈ (regsOf b).map (·.1) → ¬ (m.inputs.map (·.name)).contains n = true →
        seedAsync c m K ins (K - 1 - t) st_t n = st0 c m n := by
      intro n hn hc'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      have hasr := isAsyncReg_of_regsOf (c := c) hperm hA hq
      have hass : ResetAsserted c ins (K - 1 - (K - 1 - t)) = true := by
        have h1 : K - 1 - (K - 1 - t) = t := by omega
        rw [h1]
        exact (resetAsserted_iff c ins t).mpr (fun kr hkr => by
          rw [hc] at hkr; cases hkr; exact (hR _ hc).1 t htr)
      simp only [seedAsync, hc', Bool.false_eq_true, ↓reduceIte, hasr, hass, Bool.and_self]
      rw [G.init q hq, initOf_eq G hperm hq]
    have hag : ∀ n, Seen m b n → n ≠ rst →
        seedAsync c m K ins (K - 1 - t) st_t n = seedFwd m 1 (insT rst ins t) 0 (st0 c m) n := by
      intro n hn hnr
      by_cases hc' : (m.inputs.map (·.name)).contains n = true
      · rw [seedAsync_input hc', seedFwd_input hc']
        have h1 : K - 1 - (K - 1 - t) = t := by omega
        simp [insT, hnr, h1]
      · have hr' : n ∈ (regsOf b).map (·.1) := by
          rcases hn with hn | hn
          · exact absurd ((contains_iff_mem _ _).mpr hn) hc'
          · exact hn
        rw [seedFwd_state hc', hasync n hr' hc']
    obtain ⟨e', he', hagr⟩ := evalAssigns_resetUnread G hperm hU _ _ _ _ hag hA1
    rw [hB1] at he'
    have he'' : envF' = e' := (Option.some.inj he')
    rw [← heq', he'']
    apply hagr
    rcases G.outs o ho with h2 | h2
    · exact Or.inl ⟨Or.inr h2, hne o ho⟩
    · exact Or.inr h2

/-- One checked arrangement is enough (`runModule_perm`). -/
theorem duringOn_of_order {c : Contract} {m : Module} {f : c.table.Ty} {rst : String}
    (b0 : List Stmt) (h : OrderOk m b0 = true) (hres : DuringOn c m b0 f rst) :
    ∀ b, b.Perm m.body → Sparkle.IR.Reorder.WO [] b → DuringOn c m b f rst := by
  simp only [OrderOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hwo⟩, hk⟩, hmem⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro b hb hwob s0 hs r ins hD hR K
  obtain ⟨envs, hrun, hall⟩ := hres s0 hs r ins hD hR K
  refine ⟨envs, ?_, hall⟩
  rw [← runModule_perm (declWidth m) ((isPermOf_sound hp).trans hb.symm)
    (woCheck_sound _ _ hwo) hwob hmem hk]
  exact hrun

/-- **Statement 2 of the async note: the outputs during the reset.**  Hypotheses: the contract's
reset is `rst` (with clock `clk`); `U1Stmt`; every register asynchronous and reset by it
(`AllAsync`); no assignment reads the reset (`ResetUnread`).  Then for every well-ordered
arrangement `b`, every start state, every stream with data in range and the reset held for the
cycles `0..r`, every run length `K`, every reset cycle `t ≤ r` with `t < K` and every output:
the output equals the source at cycle 0 on the comparison stream (reset 0, shifted to `t`). -/
theorem resetDuringAsync_of_u1 {c : Contract} {m : Module} {f : c.table.Ty} {clk rst : String}
    (hc : c.clkRst = some (clk, rst)) (h : U1Stmt c m f) (hA : AllAsync c m = true)
    (hU : ResetUnread m rst = true) :
    ∀ b, b.Perm m.body → Sparkle.IR.Reorder.WO [] b →
    ∀ s0, StateOk m s0 → ∀ r ins, DataOk c m ins → ResetPrefix c r ins → ∀ K, ∃ envs,
      runModule (declWidth m) b (seedAsync c m K ins) K s0 (fun _ _ => 0) = some envs ∧
      ∀ t, t ≤ r → t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
        env o.name = srcOf c f (fun u n => if n = rst then 0 else ins (u + t) n) o.name 0 := by
  obtain ⟨hcorr, ⟨hsh, hmf⟩, _, ⟨b0, hb0⟩, hout⟩ := h
  obtain ⟨hperm, hwo⟩ := order_facts hb0
  exact duringOn_of_order b0 hb0
    (duringOn_of_good hc (outputs_ne_rst hcorr hc) (good_of_order hsh hmf hb0) hperm hA hU
      (hout b0 hperm hwo)) 

#print axioms resetDuringAsync_of_u1

end Tools.VedResetAsync
