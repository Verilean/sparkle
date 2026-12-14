/-
  The GENERAL Signal↔IR theorem — the deep-embedding track (E0–E2).

  `#verify_elab` proves the Signal↔IR link per circuit, by generating a
  proof each time.  This file proves it ONCE, for every circuit in a
  closed deep grammar:

      CExpr Γ w      typed deep expressions (de Bruijn context Γ of
                     widths; const/var/add/sub/mux/eq in v0)
      Cdo Γr Γi w    a circuit: register inits, one next-state
                     expression per register, one output expression

  and four theorems, each a single induction / composition:

      CExpr.compile_correct   evalExpr (compile e) = (denote e).toNat
      Cdo.stateSig_eq         the Signal-level loop fixpoint equals the
                              spec recurrence  (via `loop_trace`, once)
      Cdo.irState_eq          the IR-side recurrence equals the spec
      Cdo.elab_general        the capstone: for EVERY deep circuit,
                              every input stream, every cycle, the
                              Signal output equals the compiled output
                              cone under the PROVEN `evalExpr`

  The only per-circuit obligation is injectivity of the slot names —
  decidable, discharged by `decide` on concrete circuits.

  What remains for full CompCert-shape (E3): reifying the `circuit do`
  surface syntax into `Cdo` values inside the macro, so user-written
  circuits are instances by construction; and growing the expression
  grammar op by op (each op = one constructor + three cases).  Circuits
  outside the grammar (e.g. arbitrary Lean functions under `.map`)
  keep the per-instance `#verify_elab` fallback.
-/

import Tools.DeepNoNative
import Sparkle.IR.Semantics
import Tools.VerifyElab
import Tools.ConcatNorm
import Tools.ConeFoldMem
import Tools.ConeFoldRT
import Tools.DeepFinArms
import Tools.DeepHelpers
import Tools.DeepNestedState
import Tools.VedU2HierBudget
open Sparkle.IR.AST Sparkle.IR.Semantics
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core

/-! E0: typed deep expression embedding.  Context Γ = widths of the
    variables in scope (registers ++ inputs), de Bruijn indexed. -/

inductive CExpr : List Nat → Nat → Type where
  | const {Γ} (w : Nat) (v : Nat) : CExpr Γ w
  | var   {Γ} (i : Fin Γ.length) : CExpr Γ (Γ.get i)
  | add   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | sub   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | mux   {Γ w} (c : CExpr Γ 1) (t e : CExpr Γ w) : CExpr Γ w
  | eq    {Γ w} (a b : CExpr Γ w) : CExpr Γ 1
  | and   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | or    {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | xor   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | mul   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | shl   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | shr   {Γ w} (a b : CExpr Γ w) : CExpr Γ w
  | lt    {Γ w} (a b : CExpr Γ w) : CExpr Γ 1
  | le    {Γ w} (a b : CExpr Γ w) : CExpr Γ 1
  | cat   {Γ w₁ w₂} (a : CExpr Γ w₁) (b : CExpr Γ w₂) :
      CExpr Γ (w₁ + w₂)
  | slt   {Γ w} (a b : CExpr Γ w) : CExpr Γ 1
  | sle   {Γ w} (a b : CExpr Γ w) : CExpr Γ 1
  | slice {Γ w} (a : CExpr Γ w) (hi lo : Nat) :
      CExpr Γ (hi - lo + 1)
  | not   {Γ w} (a : CExpr Γ w) : CExpr Γ w
  | neg   {Γ w} (a : CExpr Γ w) : CExpr Γ w

/-- Shallow denotation: BitVec values for the variables, BitVec out. -/
abbrev CEnv (Γ : List Nat) := ∀ i : Fin Γ.length, BitVec (Γ.get i)

def CExpr.denote {Γ w} (ρ : CEnv Γ) : CExpr Γ w → BitVec w
  | .const _ v => BitVec.ofNat _ v
  | .var i => ρ i
  | .add a b => a.denote ρ + b.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .mux c t e => if c.denote ρ = 1#1 then t.denote ρ else e.denote ρ
  | .eq a b => if a.denote ρ = b.denote ρ then 1#1 else 0#1
  | .and a b => a.denote ρ &&& b.denote ρ
  | .or a b => a.denote ρ ||| b.denote ρ
  | .xor a b => a.denote ρ ^^^ b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .shl a b => a.denote ρ <<< (b.denote ρ).toNat
  | .shr a b => a.denote ρ >>> (b.denote ρ).toNat
  | .lt a b => if a.denote ρ < b.denote ρ then 1#1 else 0#1
  | .le a b => if a.denote ρ ≤ b.denote ρ then 1#1 else 0#1
  | .cat a b => a.denote ρ ++ b.denote ρ
  | .slt a b => if (a.denote ρ).toInt < (b.denote ρ).toInt
      then 1#1 else 0#1
  | .sle a b => if (a.denote ρ).toInt ≤ (b.denote ρ).toInt
      then 1#1 else 0#1
  | .slice a hi lo => (a.denote ρ).extractLsb' lo (hi - lo + 1)
  | .not a => ~~~(a.denote ρ)
  | .neg a => -(a.denote ρ)

/-- Compilation to the IR, with a naming of the context slots. -/
def CExpr.compile {Γ w} (names : Fin Γ.length → String) :
    CExpr Γ w → Expr
  | .const w v => .const (Int.ofNat v) w
  | .var i => .ref (names i)
  | .add a b => .op .add [a.compile names, b.compile names]
  | .sub a b => .op .sub [a.compile names, b.compile names]
  | .mux c t e => .op .mux [c.compile names, t.compile names,
      e.compile names]
  | .eq a b => .op .eq [a.compile names, b.compile names]
  | .and a b => .op .and [a.compile names, b.compile names]
  | .or a b => .op .or [a.compile names, b.compile names]
  | .xor a b => .op .xor [a.compile names, b.compile names]
  | .mul a b => .op .mul [a.compile names, b.compile names]
  | .shl a b => .op .shl [a.compile names, b.compile names]
  | .shr a b => .op .shr [a.compile names, b.compile names]
  | .lt a b => .op .lt_u [a.compile names, b.compile names]
  | .le a b => .op .le_u [a.compile names, b.compile names]
  | .cat a b => .concat [a.compile names, b.compile names]
  | .slt a b => .op .lt_s [a.compile names, b.compile names]
  | .sle a b => .op .le_s [a.compile names, b.compile names]
  | .slice a hi lo => .slice (a.compile names) hi lo
  | .not a => .op .not [a.compile names]
  | .neg a => .op .neg [a.compile names]

/-- The IR's signed reading of a bit pattern IS `BitVec.toInt`. -/
theorem toSigned_toNat {w : Nat} (x : BitVec w) :
    Sparkle.IR.Semantics.toSigned w x.toNat = x.toInt := by
  unfold Sparkle.IR.Semantics.toSigned
  rw [BitVec.toInt_eq_toNat_cond]
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h
    have h0 : x.toNat = 0 := by have := x.isLt; omega
    simp [h0]
  · have h2 : 2 ^ w = 2 ^ (w - 1) * 2 := by
      have hp := Nat.pow_succ 2 (w - 1)
      have h1 : (w - 1).succ = w := Nat.succ_pred_eq_of_pos h
      rw [h1] at hp
      exact hp
    have hx := x.isLt
    split <;> split <;> omega

/-- NOT is XOR with all-ones, at the `toNat` level — bridges
    `evalOp`'s not-formula to `BitVec.not`. -/
theorem toNat_not_xor {w : Nat} (x : BitVec w) :
    x.toNat ^^^ (2 ^ w - 1) = (~~~x).toNat := by
  have h : ~~~x = x ^^^ BitVec.allOnes w := by
    ext i h
    simp
  rw [h, BitVec.toNat_xor, BitVec.toNat_allOnes]

/-- Compiled expressions carry their type-level width — the companion
    fact that pins `evalOp`'s node mask. -/
theorem CExpr.compile_width {Γ w} (names : Fin Γ.length → String)
    (we : WEnv) (hw : ∀ i, we (names i) = Γ.get i) :
    ∀ e : CExpr Γ w,
      Sparkle.IR.Semantics.widthOf we (e.compile names) = w := by
  intro e
  induction e with
  | const w v => simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | var i => simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, hw]
  | add a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | sub a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | mux c t e ihc iht ihe =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iht, ihe]
  | eq a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | and a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | or a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | xor a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | mul a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | shl a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha, ihb]
  | shr a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha]
  | lt a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | le a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | cat a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf,
      Sparkle.IR.Semantics.widthOf.go, iha, ihb]
  | slt a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | sle a b iha ihb =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | slice a hi lo iha =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf]
  | not a iha =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha]
  | neg a iha =>
    simp [CExpr.compile, Sparkle.IR.Semantics.widthOf, iha]

/-- E1, THE general theorem: for any deep expression, the compiled IR
    under the PROVEN semantics computes the denotation — one structural
    induction, all circuits in the grammar at once. -/
theorem CExpr.compile_correct {Γ w} (names : Fin Γ.length → String)
    (we : WEnv) (env : Env) (ρ : CEnv Γ)
    (hw : ∀ i, we (names i) = Γ.get i)
    (hv : ∀ i : Fin Γ.length, env (names i) = (ρ i).toNat) :
    ∀ e : CExpr Γ w,
      evalExpr we env (e.compile names) = some (e.denote ρ).toNat := by
  intro e
  induction e with
  | const w v =>
    simp only [CExpr.compile, CExpr.denote, evalExpr, mask,
      BitVec.toNat_ofNat, Int.add_emod_right, ← Int.natCast_pow,
      ← Int.natCast_emod, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Option.some_inj, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  | var i =>
    simp [CExpr.compile, CExpr.denote, evalExpr, hv]
  | add a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask, BitVec.toNat_add,
      CExpr.compile_width names we hw]
  | sub a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask, BitVec.toNat_sub,
      CExpr.compile_width names we hw, Nat.add_comm]
  | mux c t e ihc iht ihe =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      ihc, iht, ihe, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw]
    by_cases hc : denote ρ c = 1#1
    · simp [hc]
    · have h0 : (denote ρ c).toNat = 0 := by
        have hlt := (denote ρ c).isLt
        have h1 : (denote ρ c).toNat ≠ 1 := fun h =>
          hc (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      simp [hc, h0]
  | eq a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw]
    by_cases he : denote ρ a = denote ρ b
    · simp [he]
    · have hne : (denote ρ a).toNat ≠ (denote ρ b).toNat := fun h =>
        he (BitVec.eq_of_toNat_eq h)
      simp [he, hne]
  | and a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, ← BitVec.toNat_and]
  | or a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, ← BitVec.toNat_or]
  | xor a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, ← BitVec.toNat_xor]
  | mul a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask, BitVec.toNat_mul,
      CExpr.compile_width names we hw]
  | shl a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      BitVec.toNat_shiftLeft, CExpr.compile_width names we hw]
  | shr a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      BitVec.toNat_ushiftRight, CExpr.compile_width names we hw]
  | lt a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw]
    by_cases hlt : denote ρ a < denote ρ b
    · simp [hlt, BitVec.lt_def.mp hlt]
    · have : ¬ (denote ρ a).toNat < (denote ρ b).toNat := fun h =>
        hlt (BitVec.lt_def.mpr h)
      simp [hlt, this]
  | le a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw]
    by_cases hle : denote ρ a ≤ denote ρ b
    · simp [hle, BitVec.le_def.mp hle]
    · have : ¬ (denote ρ a).toNat ≤ (denote ρ b).toNat := fun h =>
        hle (BitVec.le_def.mpr h)
      simp [hle, this]
  | cat a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList,
      Sparkle.IR.Semantics.evalExpr.go, iha, ihb, mask,
      CExpr.compile_width names we hw, BitVec.toNat_append,
      BitVec.toNat_mod_cancel]
  | slt a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, toSigned_toNat]
    by_cases hlt : (denote ρ a).toInt < (denote ρ b).toInt
    · simp [hlt]
    · simp [hlt]
  | sle a b iha ihb =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, ihb, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, toSigned_toNat]
    by_cases hle : (denote ρ a).toInt ≤ (denote ρ b).toInt
    · simp [hle]
    · simp [hle]
  | slice a hi lo iha =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, iha,
      mask, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  | not a iha =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, toNat_not_xor,
      BitVec.toNat_mod_cancel, BitVec.toNat_not]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)
  | neg a iha =>
    simp [CExpr.compile, CExpr.denote, evalExpr, evalList, evalOp,
      iha, Sparkle.IR.Semantics.widthOf, mask,
      CExpr.compile_width names we hw, BitVec.toNat_neg,
      BitVec.toNat_mod_cancel]

/-! E2: the statement layer.  A deep circuit = register widths Γr,
    input widths Γi, one next-state expression per register, one
    output expression — all over the joined context Γr ++ Γi. -/

structure Cdo (Γr Γi : List Nat) (wOut : Nat) where
  inits : CEnv Γr
  next  : ∀ i : Fin Γr.length, CExpr (Γr ++ Γi) (Γr.get i)
  out   : CExpr (Γr ++ Γi) wOut

/-- Join a register valuation and an input valuation. -/
def CEnv.join {Γr Γi : List Nat} (ρr : CEnv Γr) (ρi : CEnv Γi) :
    CEnv (Γr ++ Γi) := fun i =>
  if h : i.val < Γr.length then
    have hw : (Γr ++ Γi).get i = Γr.get ⟨i.val, h⟩ :=
      List.getElem_append_left h
    hw ▸ ρr ⟨i.val, h⟩
  else
    have hj : i.val - Γr.length < Γi.length := by
      have := i.isLt; simp [List.length_append] at this; omega
    have hw : (Γr ++ Γi).get i = Γi.get ⟨i.val - Γr.length, hj⟩ := by
      simp [List.getElem_append_right (by omega : Γr.length ≤ i.val)]
    hw ▸ ρi ⟨i.val - Γr.length, hj⟩

/-- The Nat-level state recurrence (the SPEC side). -/
def Cdo.stateAt {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inp : Nat → CEnv Γi) : Nat → CEnv Γr
  | 0 => c.inits
  | t+1 => fun i =>
    (c.next i).denote (CEnv.join (c.stateAt inp t) (inp t))

/-- Output value at cycle t. -/
def Cdo.outAt {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inp : Nat → CEnv Γi) (t : Nat) : BitVec wOut :=
  c.out.denote (CEnv.join (c.stateAt inp t) (inp t))

/-! E2b: the Signal-level semantics of a `Cdo`, and the ONCE-proven
    bridge to the spec recurrence, via `loop_trace`. -/

instance {Γ : List Nat} : Inhabited (CEnv Γ) := ⟨fun _ => default⟩

variable {dom : Sparkle.Core.Domain.DomainConfig}

/-- The loop body: registers delay by one, next-state from the deep
    expressions over the previous state and the inputs. -/
def Cdo.loopF {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr) →
    Sparkle.Core.Signal.Signal dom (CEnv Γr) :=
  fun live => ⟨fun t => match t with
    | 0 => c.inits
    | t+1 => fun i => (c.next i).denote
        (CEnv.join (live.val t) (fun j => (inpS j).val t))⟩

/-- Signal-level register state = the pure loop fixpoint. -/
def Cdo.stateSig {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr) :=
  Sparkle.Core.Signal.Signal.loop (c.loopF inpS)

/-- ONCE: the Signal state equals the spec recurrence at every cycle. -/
theorem Cdo.stateSig_eq {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    (c.stateSig (dom := dom) inpS).val t
      = c.stateAt (fun t j => (inpS j).val t) t := by
  unfold Cdo.stateSig
  rw [loop_trace_at _ (fun s => c.stateAt (fun t j => (inpS j).val t) s)
    ?hstep]
  case hstep =>
    intro u pre hpre
    cases u with
    | zero => rfl
    | succ n =>
      show (fun i => (c.next i).denote
          (CEnv.join (pre.val n) (fun j => (inpS j).val n))) = _
      rw [hpre n (Nat.lt_succ_self n)]
      rfl

/-! E2a: compilation to the IR and the general spec↔IR theorem. -/

/-- A total map from names, built as an if-chain over an index list —
    the same shape `#verify_elab` generates.  Injectivity of `names`
    is a hypothesis here; concrete circuits discharge it by `decide`. -/
def chainMap {n : Nat} (names : Fin n → String) (val : Fin n → Nat) :
    List (Fin n) → String → Nat
  | [], _ => 0
  | i :: rest, s =>
    if names i == s then val i else chainMap names val rest s

theorem chainMap_lookup {n : Nat} (names : Fin n → String)
    (val : Fin n → Nat)
    (hinj : ∀ i j, names i = names j → i = j) :
    ∀ (l : List (Fin n)) (i : Fin n), i ∈ l →
      chainMap names val l (names i) = val i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons j rest ih =>
    intro i hi
    by_cases hj : names j == names i
    · have : j = i := hinj _ _ (by simpa using hj)
      subst this
      simp [chainMap]
    · have hne : i ≠ j := fun h => by subst h; simp at hj
      simp only [chainMap, hj, if_neg (by simpa using hj)]
      exact ih i (by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm (fun h => hne h.symm)
        · exact h)

/-- Width and value environments for a valuation over the context. -/
def weOfC {n : Nat} (names : Fin n → String) (Γget : Fin n → Nat) :
    WEnv := chainMap names Γget (List.finRange n)

def envOfC {n : Nat} (names : Fin n → String) (v : Fin n → Nat) :
    Env := chainMap names v (List.finRange n)

theorem weOfC_names {n} (names) (Γget : Fin n → Nat)
    (hinj : ∀ i j, names i = names j → i = j) (i : Fin n) :
    weOfC names Γget (names i) = Γget i :=
  chainMap_lookup names Γget hinj _ i (List.mem_finRange i)

theorem envOfC_names {n} (names) (v : Fin n → Nat)
    (hinj : ∀ i j, names i = names j → i = j) (i : Fin n) :
    envOfC names v (names i) = v i :=
  chainMap_lookup names v hinj _ i (List.mem_finRange i)

/-- `toNat` is invariant under width-cast. -/
theorem toNat_cast {a b : Nat} (h : a = b) (x : BitVec a) :
    (h ▸ x).toNat = x.toNat := by cases h; rfl

/-- The joined valuation at the Nat level. -/
def natJoin {Γr Γi : List Nat} (r : Fin Γr.length → Nat)
    (x : Fin Γi.length → Nat) : Fin (Γr ++ Γi).length → Nat := fun j =>
  if h : j.val < Γr.length then r ⟨j.val, h⟩
  else x ⟨j.val - Γr.length, by
    have := j.isLt; simp [List.length_append] at this; omega⟩

/-- `natJoin` at an index in the RIGHT block is the right function.
    MEASURED 2026-09-19 on crc16: the wire readers `{f}_sdeep_envAt_w*`
    closed this by a bare `rfl`, and the kernel decided it by lazy delta
    — unfolding `CdoW.irWires`, the whole wire recurrence — at 19.3 s per
    reader, 16 readers, 44 % of the circuit's type-checking time, with a
    30 k-node proof term (the 5.3 M-node trace theorem takes the same
    time: the cost was reduction, not term size).  The same statement
    through this lemma: 6 ms.  Standard axioms either way. -/
theorem natJoin_right {Γr Γi : List Nat} (r : Fin Γr.length → Nat) (x : Fin Γi.length → Nat)
    (k : Nat) (hk : k < Γi.length) (h : Γr.length + k < (Γr ++ Γi).length) :
    natJoin r x ⟨Γr.length + k, h⟩ = x ⟨k, hk⟩ := by
  unfold natJoin
  rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

theorem natJoin_eq_join {Γr Γi : List Nat} (ρr : CEnv Γr) (ρi : CEnv Γi)
    (j : Fin (Γr ++ Γi).length) :
    natJoin (fun i => (ρr i).toNat) (fun i => (ρi i).toNat) j
      = (CEnv.join ρr ρi j).toNat := by
  unfold natJoin CEnv.join
  by_cases h : j.val < Γr.length <;> simp [h, toNat_cast]

/- ---- envOfC as a stepModule seed: boundedness and the "not a
        register/input" default (deep-bridge replay) ---- -/

theorem chainMap_bounded {n : Nat} (names : Fin n → String)
    (val : Fin n → Nat) (we : WEnv)
    (hv : ∀ i, val i < 2 ^ we (names i)) :
    ∀ (l : List (Fin n)) (s : String), chainMap names val l s < 2 ^ we s
  | [], s => by simp [chainMap]; exact Nat.two_pow_pos _
  | i :: rest, s => by
    simp only [chainMap]
    split
    · rename_i h
      have h' : names i = s := by simpa using h
      rw [← h']
      exact hv i
    · exact chainMap_bounded names val we hv rest s

/-- A `chainMap`-built environment is width-bounded when every listed
    valuation is (unlisted names read 0). -/
theorem envOfC_bounded {n : Nat} (names : Fin n → String)
    (val : Fin n → Nat) (we : WEnv)
    (hv : ∀ i, val i < 2 ^ we (names i)) :
    ∀ s, envOfC names val s < 2 ^ we s :=
  fun s => chainMap_bounded names val we hv _ s

theorem chainMap_notin {n : Nat} (names : Fin n → String)
    (val : Fin n → Nat) (s : String) (hs : ∀ i, names i ≠ s) :
    ∀ (l : List (Fin n)), chainMap names val l s = 0
  | [] => rfl
  | i :: rest => by
    simp only [chainMap]
    rw [if_neg (by simpa using hs i)]
    exact chainMap_notin names val s hs rest

/-- Names outside the register/input family read 0. -/
theorem envOfC_notin {n : Nat} (names : Fin n → String)
    (val : Fin n → Nat) (s : String) (hs : ∀ i, names i ≠ s) :
    envOfC names val s = 0 :=
  chainMap_notin names val s hs _

/-- The IR-side state recurrence: each register's compiled cone under
    the PROVEN `evalExpr`, in the compiled module's environments. -/
def Cdo.irState {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (names : Fin (Γr ++ Γi).length → String)
    (inp : Nat → CEnv Γi) : Nat → Fin Γr.length → Nat
  | 0 => fun i => (c.inits i).toNat
  | t+1 => fun i =>
    (evalExpr (weOfC names (fun j => (Γr ++ Γi).get j))
      (envOfC names (natJoin (c.irState names inp t)
        (fun j => (inp t j).toNat)))
      ((c.next i).compile names)).getD 0

/-- `irState` reads only `next` and `inits`: the per-port `Cdo`s of a
    struct-returning circuit (same registers, different `out`) share
    one IR recurrence.  (`wOut` may differ, so two output widths.) -/
theorem Cdo.irState_congr {Γr Γi wOut wOut'} (c : Cdo Γr Γi wOut)
    (c' : Cdo Γr Γi wOut')
    (names : Fin (Γr ++ Γi).length → String) (inp : Nat → CEnv Γi)
    (hn : c.next = c'.next) (hi : c.inits = c'.inits) :
    c.irState names inp = c'.irState names inp := by
  funext t
  induction t with
  | zero => funext i; simp [Cdo.irState, hi]
  | succ t ih => funext i; simp only [Cdo.irState, ih, hn]

/-- **E2a, general**: the IR recurrence equals the spec, for EVERY deep
    circuit — one induction, `compile_correct` doing the per-register
    step. -/
theorem Cdo.irState_eq {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (names : Fin (Γr ++ Γi).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) (i : Fin Γr.length) :
    c.irState names inp t i = (c.stateAt inp t i).toNat := by
  induction t generalizing i with
  | zero => rfl
  | succ n ih =>
    show (evalExpr _ _ ((c.next i).compile names)).getD 0 = _
    rw [CExpr.compile_correct names _ _
      (CEnv.join (c.stateAt inp n) (inp n))
      (fun j => weOfC_names names _ hinj j)
      (fun j => by
        rw [envOfC_names names _ hinj j, ← natJoin_eq_join]
        congr 1
        funext k
        exact ih k)]
    · rfl

/-- The Signal-level OUTPUT of a deep circuit. -/
def Cdo.outSig {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (BitVec wOut) :=
  ⟨fun t => c.out.denote
    (CEnv.join ((c.stateSig inpS).val t) (fun j => (inpS j).val t))⟩

/-- **THE GENERAL SIGNAL↔IR THEOREM (E2 capstone).**  For EVERY deep
    circuit, every input stream, and every cycle: the Signal-level
    output equals the compiled output cone under the PROVEN IR
    semantics, evaluated at the IR-side state recurrence.  One proof;
    no per-instance obligations beyond `decide`-able name injectivity. -/
theorem Cdo.elab_general {Γr Γi wOut} (c : Cdo Γr Γi wOut)
    (names : Fin (Γr ++ Γi).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    ((c.outSig (dom := dom) inpS).val t).toNat
      = (evalExpr (weOfC names (fun j => (Γr ++ Γi).get j))
          (envOfC names (natJoin
            (c.irState names (fun t j => (inpS j).val t) t)
            (fun j => ((inpS j).val t).toNat)))
          (c.out.compile names)).getD 0 := by
  rw [CExpr.compile_correct names _ _
    (CEnv.join (c.stateAt (fun t j => (inpS j).val t) t)
      (fun j => (inpS j).val t))
    (fun j => weOfC_names names _ hinj j)
    (fun j => by
      rw [envOfC_names names _ hinj j]
      refine Eq.trans ?_ (natJoin_eq_join _ _ j)
      congr 1
      funext k
      exact c.irState_eq names hinj _ t k)]
  show ((c.outSig (dom := dom) inpS).val t).toNat
      = (c.out.denote _).toNat
  unfold Cdo.outSig
  simp only [c.stateSig_eq inpS t]

/-! E2m: deep circuits WITH synchronous memories.

A `Signal.memory` in a `circuit do` body lowers to an IR `.memory`
statement: contents (state, updated by the write port after the cycle)
plus a read-data wire that LATCHES `contents[readAddr]` at the clock
edge (read-old — the IR's `syncReadLatches`, the Verilog `always_ff`,
and `Signal.memState`).  `CdoM` extends `Cdo` with a memory context:
a state slot's next value is either a combinational cone or such a
latch, and every memory carries one write port.  A
`Signal.memoryComboRead` reads the contents combinationally instead
(`comboReads`, same cycle, read-old): its read-data wire is not state
but a READ SLOT — one more context entry for the cones (`Γc`), valued
from the contents at the address cone (which lives over registers and
inputs only).  Cones never read a memory directly (only its latch or
read slot), so `CExpr`, `compile` and `compile_correct` are unchanged;
only the state recurrence and the cone environment change. -/

/-- (address width, data width) -/
abbrev MemSig := Nat × Nat

/-- Memory contents: one array per memory. -/
abbrev CMem (Γm : List MemSig) :=
  ∀ k : Fin Γm.length, BitVec (Γm.get k).1 → BitVec (Γm.get k).2

instance {Γm : List MemSig} : Inhabited (CMem Γm) := ⟨fun _ _ => default⟩

/-- Next value of a state slot of width `w`. -/
inductive NextM (Γ : List Nat) (Γm : List MemSig) : Nat → Type where
  | cone {w : Nat} (e : CExpr Γ w) : NextM Γ Γm w
  | latch (k : Fin Γm.length) (addr : CExpr Γ (Γm.get k).1) : NextM Γ Γm (Γm.get k).2

def NextM.denote {Γ : List Nat} {Γm : List MemSig} {w : Nat}
    (ρ : CEnv Γ) (μ : CMem Γm) : NextM Γ Γm w → BitVec w
  | .cone e => e.denote ρ
  | .latch k a => μ k (a.denote ρ)

/-- The IR cone of a cone slot (fidelity checks); a latch has none. -/
def NextM.compileCone {Γ : List Nat} {Γm : List MemSig} {w : Nat}
    (names : Fin Γ.length → String) : NextM Γ Γm w → Option Expr
  | .cone e => some (e.compile names)
  | .latch _ _ => none

/-! E2m-replay: the IR-side view of a `CdoM` step.

`Cdo.irState` is DEFINED through `evalExpr`, so the memory-free replay
reads a register's next value off it by unfolding.  `CdoM.irState` is
`toNat` of the BitVec recurrence; the lemmas below give the replay the
same three facts through `compile_correct`: a cone slot's next value is
its compiled cone's IR evaluation, a latch slot's is the contents at the
IR-evaluated address, and the contents after a cycle — seen through
`CMem.natView`, the `MEnv` view where in-range indices read the array
and out-of-range ones 0 — are exactly `memWritePorts`' single
enabled-port update. -/

/-- The latch slot's memory and address (a cone slot has none). -/
def NextM.latchAddr? {Γ : List Nat} {Γm : List MemSig} {w : Nat} :
    NextM Γ Γm w → Option (Σ k : Fin Γm.length, CExpr Γ (Γm.get k).1)
  | .cone _ => none
  | .latch k a => some ⟨k, a⟩

/-- A cone slot's next value, read off the IR evaluation of its compiled
    cone (the `NextM` analogue of `Cdo.irState`'s defining clause). -/
theorem NextM.toNat_denote_cone {Γ : List Nat} {Γm : List MemSig} {w : Nat}
    (nx : NextM Γ Γm w) (names : Fin Γ.length → String)
    (we : WEnv) (env : Env) (ρ : CEnv Γ) (μ : CMem Γm)
    (hw : ∀ i, we (names i) = Γ.get i)
    (hv : ∀ i : Fin Γ.length, env (names i) = (ρ i).toNat)
    {ir : Expr} {v : Nat}
    (hc : nx.compileCone names = some ir)
    (h : evalExpr we env ir = some v) :
    (nx.denote ρ μ).toNat = v := by
  cases nx with
  | cone e =>
    simp only [NextM.compileCone, Option.some.injEq] at hc
    subst hc
    rw [CExpr.compile_correct names we env ρ hw hv e] at h
    exact Option.some.inj h
  | latch k a => simp [NextM.compileCone] at hc

/-- A latch slot's next value: the contents at the (IR-evaluated) address. -/
theorem NextM.toNat_denote_latch {Γ : List Nat} {Γm : List MemSig} {w : Nat}
    (nx : NextM Γ Γm w) (names : Fin Γ.length → String)
    (we : WEnv) (env : Env) (ρ : CEnv Γ) (μ : CMem Γm)
    (hw : ∀ i, we (names i) = Γ.get i)
    (hv : ∀ i : Fin Γ.length, env (names i) = (ρ i).toNat)
    (k : Fin Γm.length) (a : CExpr Γ (Γm.get k).1) {v : Nat}
    (hl : nx.latchAddr? = some ⟨k, a⟩)
    (h : evalExpr we env (a.compile names) = some v) :
    (nx.denote ρ μ).toNat = (μ k (BitVec.ofNat _ v)).toNat := by
  cases nx with
  | cone e => simp [NextM.latchAddr?] at hl
  | latch k' a' =>
    simp only [NextM.latchAddr?, Option.some.injEq, Sigma.mk.injEq] at hl
    obtain ⟨hk, ha⟩ := hl
    subst hk
    cases eq_of_heq ha
    simp only [NextM.denote]
    rw [CExpr.compile_correct names we env ρ hw hv _] at h
    rw [← Option.some.inj h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A combinational read port: the memory and the address cone (over the
    registers and inputs — a read address never reads another
    combinational read, v1). -/
structure CRead (Γ : List Nat) (Γm : List MemSig) where
  k : Fin Γm.length
  addr : CExpr Γ (Γm.get k).1

structure CdoM (Γr Γi : List Nat) (Γm : List MemSig) (Γc : List Nat) (wOut : Nat) where
  inits  : CEnv Γr
  minits : CMem Γm
  /-- the combinational read ports, one context slot each -/
  reads  : Fin Γc.length → CRead (Γr ++ Γi) Γm
  hreads : ∀ c, (Γm.get (reads c).k).2 = Γc.get c
  next   : ∀ i : Fin Γr.length, NextM (Γr ++ Γi ++ Γc) Γm (Γr.get i)
  writes : ∀ k : Fin Γm.length,
    CExpr (Γr ++ Γi ++ Γc) (Γm.get k).1 × CExpr (Γr ++ Γi ++ Γc) (Γm.get k).2
      × CExpr (Γr ++ Γi ++ Γc) 1
  out    : CExpr (Γr ++ Γi ++ Γc) wOut

/-- The combinational reads, this cycle: contents at the address. -/
def CdoM.readsEnv {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (ρ0 : CEnv (Γr ++ Γi)) (μ : CMem Γm) : CEnv Γc :=
  fun j => (c.hreads j) ▸ μ (c.reads j).k ((c.reads j).addr.denote ρ0)

/-- The full cone environment: registers, inputs, then the reads. -/
def CdoM.fullEnv {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (ρ0 : CEnv (Γr ++ Γi)) (μ : CMem Γm) : CEnv (Γr ++ Γi ++ Γc) :=
  CEnv.join ρ0 (c.readsEnv ρ0 μ)

def CdoM.memUpd {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (ρ : CEnv (Γr ++ Γi ++ Γc)) (μ : CMem Γm) : CMem Γm := fun k =>
  let wa := (c.writes k).1
  let wd := (c.writes k).2.1
  let we := (c.writes k).2.2
  fun addr =>
    if we.denote ρ = 1#1 ∧ addr = wa.denote ρ then wd.denote ρ else μ k addr

def CdoM.stateAt {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) : Nat → CEnv Γr × CMem Γm
  | 0 => (c.inits, c.minits)
  | t+1 =>
    let st := c.stateAt inp t
    let ρ := c.fullEnv (CEnv.join st.1 (inp t)) st.2
    (fun i => (c.next i).denote ρ st.2, c.memUpd ρ st.2)

def CdoM.loopF {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr × CMem Γm) →
    Sparkle.Core.Signal.Signal dom (CEnv Γr × CMem Γm) :=
  fun live => ⟨fun t => match t with
    | 0 => (c.inits, c.minits)
    | t+1 =>
      let ρ := c.fullEnv (CEnv.join (live.val t).1 (fun j => (inpS j).val t)) (live.val t).2
      (fun i => (c.next i).denote ρ (live.val t).2, c.memUpd ρ (live.val t).2)⟩

def CdoM.stateSig {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr × CMem Γm) :=
  Sparkle.Core.Signal.Signal.loop (c.loopF inpS)

theorem CdoM.stateSig_eq {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    (c.stateSig (dom := dom) inpS).val t
      = c.stateAt (fun t j => (inpS j).val t) t := by
  unfold CdoM.stateSig
  rw [loop_trace_at _ (fun s => c.stateAt (fun t j => (inpS j).val t) s)
    ?hstep]
  case hstep =>
    intro u pre hpre
    cases u with
    | zero => rfl
    | succ n =>
      show (fun i => (c.next i).denote
            (c.fullEnv (CEnv.join (pre.val n).1 (fun j => (inpS j).val n)) (pre.val n).2) (pre.val n).2,
          c.memUpd (c.fullEnv (CEnv.join (pre.val n).1 (fun j => (inpS j).val n)) (pre.val n).2) (pre.val n).2)
        = _
      rw [hpre n (Nat.lt_succ_self n)]
      rfl

def CdoM.outSig {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (BitVec wOut) :=
  ⟨fun t => c.out.denote
    (c.fullEnv (CEnv.join ((c.stateSig inpS).val t).1 (fun j => (inpS j).val t))
      ((c.stateSig inpS).val t).2)⟩

def CdoM.irState {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) : Fin Γr.length → Nat :=
  fun i => ((c.stateAt inp t).1 i).toNat

/-- The IR-side view of the combinational reads at cycle `t`. -/
def CdoM.irReads {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) : Fin Γc.length → Nat :=
  fun j => (c.readsEnv (CEnv.join (c.stateAt inp t).1 (inp t)) (c.stateAt inp t).2 j).toNat

/-- The IR seed at cycle `t`: registers, inputs, reads. -/
def CdoM.irEnv {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) : Fin (Γr ++ Γi ++ Γc).length → Nat :=
  natJoin (natJoin (c.irState inp t) (fun j => (inp t j).toNat)) (c.irReads inp t)

/-- The IR seed is the `toNat` of the full deep environment, slot by slot. -/
theorem CdoM.irEnv_eq {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) (j : Fin (Γr ++ Γi ++ Γc).length) :
    c.irEnv inp t j
      = (c.fullEnv (CEnv.join (c.stateAt inp t).1 (inp t)) (c.stateAt inp t).2 j).toNat := by
  have h1 : natJoin (c.irState inp t) (fun j => (inp t j).toNat)
      = fun i => ((CEnv.join (c.stateAt inp t).1 (inp t)) i).toNat := by
    funext i; rw [← natJoin_eq_join]; rfl
  show natJoin (natJoin (c.irState inp t) (fun j => (inp t j).toNat)) (c.irReads inp t) j = _
  rw [h1]
  exact natJoin_eq_join _ _ j

theorem CdoM.envOfC_irEnv {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) (j : Fin (Γr ++ Γi ++ Γc).length) :
    envOfC names (c.irEnv inp t) (names j)
      = (c.fullEnv (CEnv.join (c.stateAt inp t).1 (inp t)) (c.stateAt inp t).2 j).toNat := by
  rw [envOfC_names names _ hinj j]
  exact c.irEnv_eq inp t j

theorem CdoM.elab_general {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    ((c.outSig (dom := dom) inpS).val t).toNat
      = (evalExpr (weOfC names (fun j => (Γr ++ Γi ++ Γc).get j))
          (envOfC names (c.irEnv (fun t j => (inpS j).val t) t))
          (c.out.compile names)).getD 0 := by
  rw [CExpr.compile_correct names _ _
    (c.fullEnv (CEnv.join (c.stateAt (fun t j => (inpS j).val t) t).1
      (fun j => (inpS j).val t)) (c.stateAt (fun t j => (inpS j).val t) t).2)
    (fun j => weOfC_names names _ hinj j)
    (c.envOfC_irEnv names hinj _ t)]
  show ((c.outSig (dom := dom) inpS).val t).toNat
      = (c.out.denote _).toNat
  unfold CdoM.outSig
  simp only [c.stateSig_eq inpS t]

theorem CdoM.irState_zero {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (i : Fin Γr.length) :
    c.irState inp 0 i = (c.inits i).toNat := rfl

theorem CdoM.irState_succ_cone {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) (i : Fin Γr.length) {ir : Expr} {v : Nat}
    (hc : (c.next i).compileCone names = some ir)
    (h : evalExpr (weOfC names (fun j => (Γr ++ Γi ++ Γc).get j))
      (envOfC names (c.irEnv inp t)) ir = some v) :
    c.irState inp (t + 1) i = v :=
  NextM.toNat_denote_cone (c.next i) names _ _ _ (c.stateAt inp t).2
    (fun j => weOfC_names names _ hinj j) (c.envOfC_irEnv names hinj inp t) hc h

theorem CdoM.irState_succ_latch {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) (i : Fin Γr.length)
    (k : Fin Γm.length) (a : CExpr (Γr ++ Γi ++ Γc) (Γm.get k).1) {v : Nat}
    (hl : (c.next i).latchAddr? = some ⟨k, a⟩)
    (h : evalExpr (weOfC names (fun j => (Γr ++ Γi ++ Γc).get j))
      (envOfC names (c.irEnv inp t)) (a.compile names) = some v) :
    c.irState inp (t + 1) i = ((c.stateAt inp t).2 k (BitVec.ofNat _ v)).toNat :=
  NextM.toNat_denote_latch (c.next i) names _ _ _ (c.stateAt inp t).2
    (fun j => weOfC_names names _ hinj j) (c.envOfC_irEnv names hinj inp t) k a hl h

theorem CdoM.toNat_denote {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) {w : Nat} (e : CExpr (Γr ++ Γi ++ Γc) w) {v : Nat}
    (h : evalExpr (weOfC names (fun j => (Γr ++ Γi ++ Γc).get j))
      (envOfC names (c.irEnv inp t)) (e.compile names) = some v) :
    (e.denote (c.fullEnv (CEnv.join (c.stateAt inp t).1 (inp t)) (c.stateAt inp t).2)).toNat = v := by
  rw [CExpr.compile_correct names _ _ _ (fun j => weOfC_names names _ hinj j)
    (c.envOfC_irEnv names hinj inp t) e] at h
  exact Option.some.inj h

/-- A read address's `toNat` at the deep state: read addresses live over
    registers and inputs only, compiled with the names restricted to that
    prefix (`names0`). -/
theorem CdoM.toNat_denote0 {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (names : Fin (Γr ++ Γi ++ Γc).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (names0 : Fin (Γr ++ Γi).length → String)
    (h0 : ∀ i : Fin (Γr ++ Γi).length, names0 i
      = names ⟨i.val, by have := i.isLt; simp only [List.length_append] at *; omega⟩)
    (inp : Nat → CEnv Γi) (t : Nat) {w : Nat} (e : CExpr (Γr ++ Γi) w) {v : Nat}
    (h : evalExpr (weOfC names (fun j => (Γr ++ Γi ++ Γc).get j))
      (envOfC names (c.irEnv inp t)) (e.compile names0) = some v) :
    (e.denote (CEnv.join (c.stateAt inp t).1 (inp t))).toNat = v := by
  rw [CExpr.compile_correct names0 _ _ (CEnv.join (c.stateAt inp t).1 (inp t))
    (fun i => by
      rw [h0 i, weOfC_names names _ hinj]
      exact List.getElem_append_left _)
    (fun i => by
      rw [h0 i, envOfC_names names _ hinj]
      show natJoin (natJoin (c.irState inp t) (fun j => (inp t j).toNat)) (c.irReads inp t) ⟨i.val, _⟩ = _
      unfold natJoin
      rw [dif_pos i.isLt]
      exact natJoin_eq_join _ _ i) e] at h
  exact Option.some.inj h

/-- The IR (`MEnv`) view of one memory's contents: in-range indices read
    the array, out-of-range ones 0 (the IR never writes them). -/
def CMem.natView {Γm : List MemSig} (μ : CMem Γm) (k : Fin Γm.length) (i : Nat) : Nat :=
  if i < 2 ^ (Γm.get k).1 then (μ k (BitVec.ofNat _ i)).toNat else 0

theorem CdoM.stateAt_succ_mem {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) :
    (c.stateAt inp (t + 1)).2
      = c.memUpd (c.fullEnv (CEnv.join (c.stateAt inp t).1 (inp t)) (c.stateAt inp t).2)
          (c.stateAt inp t).2 := rfl

theorem CdoM.memUpd_natView {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (ρ : CEnv (Γr ++ Γi ++ Γc)) (μ : CMem Γm) (k : Fin Γm.length) {av dv ev : Nat}
    (hwa : ((c.writes k).1.denote ρ).toNat = av)
    (hwd : ((c.writes k).2.1.denote ρ).toNat = dv)
    (hwe : ((c.writes k).2.2.denote ρ).toNat = ev) (i : Nat) :
    (c.memUpd ρ μ).natView k i
      = if ev ≠ 0 then
          (if i = mask (Γm.get k).1 av then mask (Γm.get k).2 dv else μ.natView k i)
        else μ.natView k i := by
  have hav : av < 2 ^ (Γm.get k).1 := hwa ▸ BitVec.isLt _
  have hdv : dv < 2 ^ (Γm.get k).2 := hwd ▸ BitVec.isLt _
  have hev : ev < 2 := hwe ▸ BitVec.isLt _
  have hen : ((c.writes k).2.2.denote ρ = 1#1) ↔ ev ≠ 0 := by
    rw [BitVec.toNat_eq, hwe]
    show _ ↔ ev ≠ 0
    simp only [BitVec.toNat_ofNat, Nat.pow_one]
    omega
  simp only [CMem.natView, CdoM.memUpd, mask, Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt hdv]
  by_cases hi : i < 2 ^ (Γm.get k).1
  · rw [if_pos hi, if_pos hi]
    have haddr : (BitVec.ofNat (Γm.get k).1 i = (c.writes k).1.denote ρ) ↔ i = av := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, hwa]
    by_cases he : ev ≠ 0
    · rw [if_pos he]
      by_cases hia : i = av
      · rw [if_pos hia, if_pos ⟨hen.mpr he, haddr.mpr hia⟩, hwd]
      · rw [if_neg hia, if_neg (fun h => hia (haddr.mp h.2))]
    · rw [if_neg he, if_neg (fun h => he (hen.mp h.1))]
  · have : ¬ i = av := by omega
    rw [if_neg hi, if_neg this, ite_self, if_neg hi]

/-- The IR's synchronous read: the latched `mask dw (mems name (mask aw
    av))` is the contents at the address `av` (in the deep view). -/
theorem CMem.natView_latch {Γm : List MemSig} (μ : CMem Γm) (k : Fin Γm.length)
    {aw dw : Nat} (haw : (Γm.get k).1 = aw) (hdw : (Γm.get k).2 = dw) (av : Nat) :
    mask dw (μ.natView k (mask aw av)) = (μ k (BitVec.ofNat _ av)).toNat := by
  subst haw; subst hdw
  simp only [CMem.natView, mask]
  erw [if_pos (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-- The IR's combinational read at the deep seed: `mask dw (mems name
    (mask aw av))` with `av` the address's value is the read slot's
    value. -/
theorem CdoM.irReads_eq {Γr Γi Γm Γc wOut} (c : CdoM Γr Γi Γm Γc wOut)
    (inp : Nat → CEnv Γi) (t : Nat) (j : Fin Γc.length) {aw dw : Nat}
    (haw : (Γm.get (c.reads j).k).1 = aw) (hdw : (Γm.get (c.reads j).k).2 = dw) {av : Nat}
    (hav : (((c.reads j).addr).denote (CEnv.join (c.stateAt inp t).1 (inp t))).toNat = av) :
    mask dw (((c.stateAt inp t).2).natView (c.reads j).k (mask aw av)) = c.irReads inp t j := by
  rw [CMem.natView_latch _ _ haw hdw, ← hav, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [CdoM.irReads, CdoM.readsEnv, toNat_cast]

theorem CdoM.stateAt_congr {Γr Γi Γm Γc wOut wOut'} (c : CdoM Γr Γi Γm Γc wOut)
    (c' : CdoM Γr Γi Γm Γc wOut') (inp : Nat → CEnv Γi)
    (hn : c.next = c'.next) (hi : c.inits = c'.inits)
    (hw : c.writes = c'.writes) (hm : c.minits = c'.minits)
    (hr : c.reads = c'.reads) :
    c.stateAt inp = c'.stateAt inp := by
  obtain ⟨i1, m1, r1, h1, n1, w1, o1⟩ := c
  obtain ⟨i2, m2, r2, h2, n2, w2, o2⟩ := c'
  simp only at hn hi hw hm hr
  subst hn hi hw hm hr
  have hh : h1 = h2 := rfl
  subst hh
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [CdoM.stateAt, ih]
    rfl

theorem CdoM.irState_congr {Γr Γi Γm Γc wOut wOut'} (c : CdoM Γr Γi Γm Γc wOut)
    (c' : CdoM Γr Γi Γm Γc wOut') (inp : Nat → CEnv Γi)
    (hn : c.next = c'.next) (hi : c.inits = c'.inits)
    (hw : c.writes = c'.writes) (hm : c.minits = c'.minits)
    (hr : c.reads = c'.reads) :
    c.irState inp = c'.irState inp := by
  funext t i
  simp only [CdoM.irState, CdoM.stateAt_congr c c' inp hn hi hw hm hr]

theorem CdoM.irEnv_congr {Γr Γi Γm Γc wOut wOut'} (c : CdoM Γr Γi Γm Γc wOut)
    (c' : CdoM Γr Γi Γm Γc wOut') (inp : Nat → CEnv Γi)
    (hn : c.next = c'.next) (hi : c.inits = c'.inits)
    (hw : c.writes = c'.writes) (hm : c.minits = c'.minits)
    (hr : c.reads = c'.reads) :
    c.irEnv inp = c'.irEnv inp := by
  have hs := CdoM.stateAt_congr c c' inp hn hi hw hm hr
  obtain ⟨i1, m1, r1, h1, n1, w1, o1⟩ := c
  obtain ⟨i2, m2, r2, h2, n2, w2, o2⟩ := c'
  simp only at hn hi hw hm hr
  subst hn hi hw hm hr
  have hh : h1 = h2 := rfl
  subst hh
  funext t
  unfold CdoM.irEnv CdoM.irState CdoM.irReads CdoM.readsEnv
  rw [hs]


/-! E3: reifying elaborated circuits into `Cdo` values.

The meta side lives here: turn an inlined IR cone back into a `CExpr`
term (well-defined on the compiler's image — the cones `#verify_elab`
already computes), so a circuit's deep value can be GENERATED and the
general theorem applied, leaving only the Signal-side bridge as a
per-instance proof. -/

/-! # CdoW — deep circuits with a binding layer of shared wires

Prototype for cone sharing (step 3 of the staged plan).  `Cdo` has one
fully-inlined cone per register; on `crc16CcittHW` that cone is 16 M
chars and its bridge term 64 M.  `CdoW` adds an ordered list of WIRE
slots `Γw`: each wire has a small cone over registers, inputs and the
EARLIER wires; registers' next cones and the output refer to wires.
Everything is stated over the joined context `(Γr ++ Γi) ++ Γw`, so
`CExpr`, `compile` and `compile_correct` are reused unchanged.

Wire evaluation is a fuel recursion in slot order (`wiresAt n` has the
first `n` wires set, the rest 0).  No ordering side condition is needed
for the SEMANTICS — a wire that read a later wire would just read 0 —
the ordering only matters when linking to the IR fold, where it is a
per-instance decidable fact about the reified cones. -/

structure CdoW (Γr Γi Γw : List Nat) (wOut : Nat) where
  inits : CEnv Γr
  wires : ∀ j : Fin Γw.length, CExpr ((Γr ++ Γi) ++ Γw) (Γw.get j)
  next  : ∀ i : Fin Γr.length, CExpr ((Γr ++ Γi) ++ Γw) (Γr.get i)
  out   : CExpr ((Γr ++ Γi) ++ Γw) wOut

variable {Γr Γi Γw : List Nat} {wOut : Nat}

/-- The first `n` wires evaluated in order; unset wires read 0. -/
def CdoW.wiresAt (c : CdoW Γr Γi Γw wOut) (ρ : CEnv (Γr ++ Γi)) :
    Nat → CEnv Γw
  | 0 => fun _ => 0
  | n+1 => fun j =>
    if j.val = n then (c.wires j).denote (CEnv.join ρ (c.wiresAt ρ n))
    else c.wiresAt ρ n j

/-- All wires evaluated. -/
def CdoW.wenv (c : CdoW Γr Γi Γw wOut) (ρ : CEnv (Γr ++ Γi)) : CEnv Γw :=
  c.wiresAt ρ Γw.length

/-- The full cone environment: registers, inputs, then the wires. -/
def CdoW.full (c : CdoW Γr Γi Γw wOut) (ρ : CEnv (Γr ++ Γi)) :
    CEnv ((Γr ++ Γi) ++ Γw) :=
  CEnv.join ρ (c.wenv ρ)

/-- Spec-side state recurrence. -/
def CdoW.stateAt (c : CdoW Γr Γi Γw wOut) (inp : Nat → CEnv Γi) :
    Nat → CEnv Γr
  | 0 => c.inits
  | t+1 => fun i =>
    (c.next i).denote (c.full (CEnv.join (c.stateAt inp t) (inp t)))

variable {dom : Sparkle.Core.Domain.DomainConfig}

def CdoW.loopF (c : CdoW Γr Γi Γw wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr) →
    Sparkle.Core.Signal.Signal dom (CEnv Γr) :=
  fun live => ⟨fun t => match t with
    | 0 => c.inits
    | t+1 => fun i => (c.next i).denote
        (c.full (CEnv.join (live.val t) (fun j => (inpS j).val t)))⟩

def CdoW.stateSig (c : CdoW Γr Γi Γw wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (CEnv Γr) :=
  Sparkle.Core.Signal.Signal.loop (c.loopF inpS)

theorem CdoW.stateSig_eq (c : CdoW Γr Γi Γw wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    (c.stateSig (dom := dom) inpS).val t
      = c.stateAt (fun t j => (inpS j).val t) t := by
  unfold CdoW.stateSig
  rw [loop_trace_at _
    (fun s => c.stateAt (fun t j => (inpS j).val t) s) ?hstep]
  case hstep =>
    intro u pre hpre
    cases u with
    | zero => rfl
    | succ n =>
      show (fun i => (c.next i).denote
          (c.full (CEnv.join (pre.val n) (fun j => (inpS j).val n)))) = _
      rw [hpre n (Nat.lt_succ_self n)]
      rfl

def CdoW.outSig (c : CdoW Γr Γi Γw wOut)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) :
    Sparkle.Core.Signal.Signal dom (BitVec wOut) :=
  ⟨fun t => c.out.denote
    (c.full (CEnv.join ((c.stateSig inpS).val t) (fun j => (inpS j).val t)))⟩

/-! ## IR side -/

/-- The IR-side wire recurrence: compiled wire cones under the proven
    `evalExpr`, in slot order, over the register/input valuation `ρn`. -/
def CdoW.irWiresAt (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (ρn : Fin (Γr ++ Γi).length → Nat) : Nat → Fin Γw.length → Nat
  | 0 => fun _ => 0
  | n+1 => fun j =>
    if j.val = n then
      (evalExpr (weOfC names (fun k => ((Γr ++ Γi) ++ Γw).get k))
        (envOfC names (natJoin ρn (c.irWiresAt names ρn n)))
        ((c.wires j).compile names)).getD 0
    else c.irWiresAt names ρn n j

def CdoW.irWires (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (ρn : Fin (Γr ++ Γi).length → Nat) : Fin Γw.length → Nat :=
  c.irWiresAt names ρn Γw.length

/-- IR-side state recurrence: each register's compiled (shared) cone at
    the register/input valuation extended with the IR wire values. -/
def CdoW.irState (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (inp : Nat → CEnv Γi) : Nat → Fin Γr.length → Nat
  | 0 => fun i => (c.inits i).toNat
  | t+1 => fun i =>
    let ρn := natJoin (c.irState names inp t) (fun j => (inp t j).toNat)
    (evalExpr (weOfC names (fun k => ((Γr ++ Γi) ++ Γw).get k))
      (envOfC names (natJoin ρn (c.irWires names ρn)))
      ((c.next i).compile names)).getD 0

/-- Wires: IR recurrence = spec recurrence, in order. -/
theorem CdoW.irWiresAt_eq (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (ρ : CEnv (Γr ++ Γi)) (n : Nat) (j : Fin Γw.length) :
    c.irWiresAt names (fun k => (ρ k).toNat) n j = (c.wiresAt ρ n j).toNat := by
  induction n generalizing j with
  | zero => simp [CdoW.irWiresAt, CdoW.wiresAt]
  | succ n ih =>
    simp only [CdoW.irWiresAt, CdoW.wiresAt]
    by_cases hj : j.val = n
    · rw [if_pos hj, if_pos hj]
      rw [CExpr.compile_correct names _ _ (CEnv.join ρ (c.wiresAt ρ n))
        (fun k => weOfC_names names _ hinj k)
        (fun k => by
          rw [envOfC_names names _ hinj k, ← natJoin_eq_join]
          congr 1
          funext m
          exact ih m)]
      rfl
    · rw [if_neg hj, if_neg hj]
      exact ih j

theorem CdoW.irWires_eq (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (ρ : CEnv (Γr ++ Γi)) (j : Fin Γw.length) :
    c.irWires names (fun k => (ρ k).toNat) j = (c.wenv ρ j).toNat :=
  c.irWiresAt_eq names hinj ρ Γw.length j

/-- The IR-side full environment agrees with the spec's `full`. -/
theorem CdoW.natJoin_full (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (ρ : CEnv (Γr ++ Γi)) (k : Fin ((Γr ++ Γi) ++ Γw).length) :
    natJoin (fun m => (ρ m).toNat) (c.irWires names (fun m => (ρ m).toNat)) k
      = (c.full ρ k).toNat := by
  unfold CdoW.full
  rw [← natJoin_eq_join]
  congr 1
  funext j
  exact c.irWires_eq names hinj ρ j

/-- Registers: IR recurrence = spec recurrence. -/
theorem CdoW.irState_eq (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inp : Nat → CEnv Γi) (t : Nat) (i : Fin Γr.length) :
    c.irState names inp t i = (c.stateAt inp t i).toNat := by
  induction t generalizing i with
  | zero => rfl
  | succ n ih =>
    show (evalExpr _ (envOfC names (natJoin
        (natJoin (c.irState names inp n) (fun j => (inp n j).toNat))
        (c.irWires names (natJoin (c.irState names inp n) (fun j => (inp n j).toNat)))))
        ((c.next i).compile names)).getD 0 = _
    have hρ : natJoin (c.irState names inp n) (fun j => (inp n j).toNat)
        = fun m => (CEnv.join (c.stateAt inp n) (inp n) m).toNat := by
      funext m
      rw [← natJoin_eq_join]
      congr 1
      funext k
      exact ih k
    rw [hρ]
    rw [CExpr.compile_correct names _ _
      (c.full (CEnv.join (c.stateAt inp n) (inp n)))
      (fun k => weOfC_names names _ hinj k)
      (fun k => by
        rw [envOfC_names names _ hinj k]
        exact c.natJoin_full names hinj _ k)]
    rfl

/-- **The general Signal ↔ IR theorem for deep circuits WITH shared
    wires.**  Same shape as `Cdo.elab_general`; the cones are small. -/
theorem CdoW.elab_general (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String)
    (hinj : ∀ i j, names i = names j → i = j)
    (inpS : ∀ j : Fin Γi.length,
      Sparkle.Core.Signal.Signal dom (BitVec (Γi.get j))) (t : Nat) :
    ((c.outSig (dom := dom) inpS).val t).toNat
      = (evalExpr (weOfC names (fun k => ((Γr ++ Γi) ++ Γw).get k))
          (envOfC names (natJoin
            (natJoin (c.irState names (fun t j => (inpS j).val t) t)
              (fun j => ((inpS j).val t).toNat))
            (c.irWires names (natJoin (c.irState names (fun t j => (inpS j).val t) t)
              (fun j => ((inpS j).val t).toNat)))))
          (c.out.compile names)).getD 0 := by
  -- (no `let` in the statement: `rw [← CdoW.elab_general …]` must match
  -- syntactically; a `let` there made `rw` fall back to defeq and unfold
  -- the recurrences — measured as a 4 M-heartbeat timeout)
  have hρ : natJoin (c.irState names (fun t j => (inpS j).val t) t)
      (fun j => ((inpS j).val t).toNat)
      = fun m => (CEnv.join (c.stateAt (fun t j => (inpS j).val t) t)
          (fun j => (inpS j).val t) m).toNat := by
    funext m
    refine Eq.trans ?_ (natJoin_eq_join _ _ m)
    congr 1
    funext k
    exact c.irState_eq names hinj _ t k
  rw [hρ]
  rw [CExpr.compile_correct names _ _
    (c.full (CEnv.join (c.stateAt (fun t j => (inpS j).val t) t)
      (fun j => (inpS j).val t)))
    (fun k => weOfC_names names _ hinj k)
    (fun k => by
      rw [envOfC_names names _ hinj k]
      exact c.natJoin_full names hinj _ k)]
  show ((c.outSig (dom := dom) inpS).val t).toNat = (c.out.denote _).toNat
  unfold CdoW.outSig
  simp only [c.stateSig_eq inpS t]

/-! ### Wire recurrence: stability in the fuel and the one-step view (used by the replay) -/
theorem CdoW.irWiresAt_stable {Γr Γi Γw : List Nat} {wOut : Nat} (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String) (ρ : Fin (Γr ++ Γi).length → Nat) :
    ∀ (n : Nat) (j : Fin Γw.length), j.val < n →
      c.irWiresAt names ρ n j = c.irWiresAt names ρ (j.val + 1) j := by
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j hj
    by_cases h : j.val = n
    · subst h; rfl
    · have hlt : j.val < n := by omega
      show (if j.val = n then _ else c.irWiresAt names ρ n j) = _
      rw [if_neg h]
      exact ih j hlt

theorem CdoW.irWires_eq_at {Γr Γi Γw : List Nat} {wOut : Nat} (c : CdoW Γr Γi Γw wOut)
    (names : Fin ((Γr ++ Γi) ++ Γw).length → String) (ρ : Fin (Γr ++ Γi).length → Nat)
    (j : Fin Γw.length) :
    c.irWires names ρ j
      = (evalExpr (weOfC names (fun k => ((Γr ++ Γi) ++ Γw).get k))
          (envOfC names (natJoin ρ (c.irWiresAt names ρ j.val)))
          ((c.wires j).compile names)).getD 0 := by
  unfold CdoW.irWires
  rw [c.irWiresAt_stable names ρ Γw.length j j.isLt]
  show (if j.val = j.val then _ else _) = _
  rw [if_pos rfl]



/-- G1 glue for the SHARED route: a compiled reification evaluates like an
    elaborated cone whose inlining stopped at the names in `sl`, under
    the reification's width env, provided the two width envs agree on
    `sl`.  All arguments are closed per instance and discharged by
    `native_decide` / `decide`; this states the generic step once. -/
theorem g1_shared (dm : Sparkle.IR.Optimize.DefMap) (wt : Std.HashMap String Nat)
    (weC weM : Sparkle.IR.Semantics.WEnv) (sl : List String)
    (lhs cone coneRaw eIn : Sparkle.IR.AST.Expr)
    (hnorm : lhs = Tools.ConcatNorm.concatNorm 10000 cone)
    (hns : Tools.ConeFold.noSingle cone = true)
    (hinl : Tools.ConeFold.inlineConeT dm (sl.foldl (fun h x => h.insert x true) {}) 10000 eIn = .ok coneRaw)
    (hres : cone = Tools.ConeFold.resolveSlicesT wt 10000 coneRaw)
    (hag : ∀ n ∈ sl, weC n = weM n) (env : Sparkle.IR.Semantics.Env) :
    Sparkle.IR.Semantics.evalExpr weC env lhs = Sparkle.IR.Semantics.evalExpr weM env cone := by
  rw [hnorm, Tools.ConeFold.concatNorm_eval _ env 10000 cone hns]
  refine Tools.ConeFold.evalExpr_we_congr _ weM env cone ?_
  intro n hn
  have h1 : n ∈ Sparkle.IR.Reorder.refsOf (Tools.ConeFold.resolveSlicesT wt 10000 coneRaw) := by
    rw [← hres]; exact hn
  have href := Tools.ConeFold.inlineConeT_refs dm _ 10000 eIn coneRaw hinl n
    (Tools.ConeFold.resolveSlicesT_refs wt 10000 coneRaw n h1)
  have hmem : n ∈ sl := by
    rcases Tools.ConeFold.stopFold_mem sl {} n href with h | h
    · exact h
    · simp at h
  exact hag n hmem

namespace Tools.DeepElab
open Lean Elab Tactic Meta

/-- Select the cone-sharing (`CdoW`) route of `#verify_elab_deep`.  Also
enabled by the environment variable `SPARKLE_DEEP_SHARE=1`; the option
form is what committed tests use (`set_option sparkle.deepShare true in`). -/
register_option sparkle.deepShare : Bool := {
  defValue := false
  descr := "#verify_elab_deep: use the cone-sharing (CdoW) route (v1: memory-free, single-port)"
}

/-- Bool-input fan-out closers of `#verify_elab_deep` (opt in; default off, so that no existing row changes): for a circuit with at least
three registers and a Bool input port, the trace proof uses `congrArg` instead of `congr 1`, one more Signal-to-`val` pass on the
output side, and, under `sparkle.deepNoNative`, the `ved_bv_close4` closer before `ved_bv_close`.  See `notes/gaa/u1-fanout-report.md`. -/
register_option sparkle.deepFanOut : Bool := {
  defValue := false
  descr := "#verify_elab_deep: Bool-input fan-out closers (>= 3 registers and a Bool input port); opt in"
}

/-- Heartbeat limit (thousands) of the inlined route's trace theorem; 0 = the fixed 1 600 000. -/
register_option sparkle.deepTraceHeartbeats : Nat := {
  defValue := 0
  descr := "#verify_elab_deep: heartbeat limit (thousands) of the inlined route's trace theorem (0 = 1600)"
}

/-- H2d: skip the per-port IR replay (the `signal_run` chain).  The hierarchical checker
(`#ved_u2_hier`) reads only the trace theorem, the reifications and the exported loop state of the
open parent, never the replay; on a real IP the replay is minutes per port.  The capstone trace
theorem, its fidelity theorems and their audit are unchanged ("IR replay skipped" is the message
the irregular-register case already prints). -/
register_option sparkle.deepNoReplay : Bool := {
  defValue := false
  descr := "#verify_elab_deep: skip the per-port IR replay (trace theorem and fidelity facts only)"
}

/-- H2d: no native decision procedure (`bv_decide`) in the trace proofs.  The hierarchical checker's capstone depends on the
trace theorem and the strict audit admits the three standard axioms only. -/
register_option sparkle.deepNoNative : Bool := {
  defValue := false
  descr := "#verify_elab_deep: the trace closers do not use bv_decide (no native axiom)"
}

/-- Multi-circuit (ved.compose.multiCircuit): in the top loop's succ case, apply the previous-cycle state fact `hpre n` once
more after `appendFix` (the `++` rewrite exposes `(pre.val n).snd…` occurrences the stage-1 simp could not yet see).  Default off. -/
register_option sparkle.deepRepre : Bool := {
  defValue := false
  descr := "#verify_elab_deep: re-apply the previous-cycle state fact after appendFix in the top loop's succ case"
}

theorem bv1_and_eq_one (a b : BitVec 1) : (a &&& b = 1#1) ↔ (a = 1#1 ∧ b = 1#1) := by
  rcases bv1_cases a with h | h <;> rcases bv1_cases b with h' | h' <;> subst h <;> subst h' <;> decide
theorem bv1_or_eq_one (a b : BitVec 1) : (a ||| b = 1#1) ↔ (a = 1#1 ∨ b = 1#1) := by
  rcases bv1_cases a with h | h <;> rcases bv1_cases b with h' | h' <;> subst h <;> subst h' <;> decide
theorem bv1_not_eq_one (a : BitVec 1) : (~~~a = 1#1) ↔ ¬ a = 1#1 := by
  rcases bv1_cases a with h | h <;> subst h <;> decide
theorem bv1_ite_eq_one (p : Prop) [Decidable p] : ((if p then 1#1 else 0#1) = 1#1) ↔ p := by
  by_cases h : p <;> simp [h]

open Lean Meta Elab Tactic in
/-- Like `ved_cases_bv1`, but splits every `BitVec 1` variable on EVERY open goal (the original acts on the main goal only). -/
elab "ved_cases_bv1_all" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut names : Array Name := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``BitVec 1 && (ty.getArg! 0).nat? == some 1 then names := names.push d.userName
  for n in names do
    evalTactic (← `(tactic| all_goals (try (rcases bv1_cases $(mkIdent n) with h | h <;> subst h))))

/-- Multi-circuit closer (option `sparkle.deepRepre`): first normalise the `BitVec 1` bit forms (`&&& ||| ~~~ if.. 1#1 0#1` compared with
`1#1`) to propositions, so that the specification's `if` tree and the implementation's become the same tree (no case split); then,
for what is left, split one `if` at a time and simplify each branch immediately (the original `ved_bv_close` splits all `if`s first). -/
macro "ved_bv_norm" : tactic =>
  `(tactic| simp only [cond_eq_ite, bv1_and_eq_one, bv1_or_eq_one, bv1_not_eq_one, bv1_ite_eq_one, not_or, not_and, and_assoc])
macro "ved_bv_close2" : tactic =>
  `(tactic| (((repeat' apply And.intro) <;> (try simp only [cond_eq_ite]) <;> (try ved_bv_ctx) <;> (try ved_cases_bv1_all) <;>
      (repeat' (split <;> (try simp_all))) <;> (try simp_all) <;> (try bv_omega)); done))
macro "ved_bv_close3" : tactic => `(tactic| ((try ved_bv_norm) <;> ved_bv_close2))

/-- `ved_fan_budget n t`: `t` with a local heartbeat budget of `n` thousand (never above what is left of the ambient one); running
out makes `t` fail like any other tactic failure, so a `first | … | t` alternative falls through. -/
elab "ved_fan_budget " n:num t:tactic : tactic => do
  let hb ← IO.getNumHeartbeats
  let loc := n.getNat * 1000
  let r ← withTheReader Core.Context (fun c =>
      let left := c.maxHeartbeats - (hb - c.initHeartbeats)
      { c with maxHeartbeats := if c.maxHeartbeats == 0 then loc else max 1 (min left loc), initHeartbeats := hb }) do
    tryCatchRuntimeEx (do evalTactic t; pure true) fun e =>
      if e.isRuntime then pure false else throw e
  unless r do throwError "ved_fan_budget: local heartbeat budget exhausted"

/-- Closer for a Bool-input fan-out step goal (several registers written under the same Bool-derived conditions): the `BitVec 1` bit
forms are normalised to propositions first (as `ved_bv_close3`), then one `if` is split at a time with the branch simplified at once,
and the implications `simp_all` leaves are introduced and closed.  `ved_bv_close` splits every `if` of the goal before simplifying,
which is exponential in the number of repeated conditions. -/
macro "ved_bv_close4" : tactic =>
  `(tactic| (((repeat' apply And.intro) <;> (try ved_bv_norm) <;> (try ved_bv_ctx) <;>
      (repeat' (split <;> (try simp_all))) <;> (try simp_all) <;> (try (intros; simp_all)) <;> (try bv_omega)); done))

/-- H2d: attempt the remaining ports after one whose block throws (see the port loop of `#verify_elab_deep`). -/
register_option sparkle.deepContinue : Bool := {
  defValue := false
  descr := "#verify_elab_deep: report a failing port and continue with the next one"
}

/-- H3-open: prove only the named ports of a struct-valued circuit (comma-separated; empty = all).  The hierarchical checker
reads one port of the open parent (the declaration's own); a struct of ten ports is ten deep proofs. -/
register_option sparkle.deepPorts : String := {
  defValue := ""
  descr := "#verify_elab_deep: only these ports of a struct-valued circuit (comma-separated)"
}

/-- Connect14: export the loop state theorem also for a port whose output is a bare input of the deep circuit (a child's output
in an open parent: its cone reads no register).  There the capstone's `congr 1` closes the goal by `rfl`, and, were it split, the
big `simp only [outFOf, ..]` of the capstone removes the loop from the goal, so `topProof`'s `generalize` finds no loop and no
`_deep_state` is exported.  With the option the capstone goal is split by `congrArg` (no `rfl` attempt) and, when the loop is gone after
that `simp`, the state theorem is proved and exported BEFORE it (`ved_have_export` of the same top loop), the rest being the
output side.  Statements are unchanged; a port whose goal keeps the loop takes the ordinary path.  Default off. -/
register_option sparkle.deepExportState : Bool := {
  defValue := false
  descr := "#verify_elab_deep: a port that is a bare input of the deep circuit still proves the loop state (and exports it)"
}

/-- Connect14: `ved_has_loop` fails unless the main goal still contains a `Signal.loop`. -/
syntax (name := vedHasLoop) "ved_has_loop" : tactic

open Lean Elab Tactic in
@[tactic vedHasLoop] def evalVedHasLoop : Tactic := fun _ => do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => e.isAppOf ``Sparkle.Core.Signal.Signal.loop).isSome do
    throwError "ved_has_loop: no Signal.loop in the goal"

open Lean Elab Tactic Meta in
/-- `fix_ite_inst`: give every `ite`/`dite` of the goal the `Decidable` instance synthesized for ITS condition.  Since 4.3x
`dsimp`-style rewriting of a condition no longer visits the instance argument, so after the stage-1 `simp` the condition
mentions `(loop f).val t` while the instance still mentions the unreduced `mkRegList (loop f) ..`; `rw` then abstracts the
loop term in the condition only and its motive is not type correct.  The new goal is definitionally the old one (the
kernel checks it). -/
elab "fix_ite_inst" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt' ← Meta.transform tgt (post := fun e => do
    if (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) then
      let args := e.getAppArgs
      let i? ← (try some <$> synthInstance (mkApp (mkConst ``Decidable) args[1]!) catch _ => pure none)
      match i? with
      | some i => if i == args[2]! then return .done e else return .done (mkAppN e.getAppFn (args.set! 2 i))
      | none => return .done e
    else return .done e)
  if tgt' != tgt then replaceMainGoal [← g.replaceTargetDefEq tgt']

open Lean Elab Tactic Meta in
/-- `sparkle_clear_values`: `clear_value *` without the per-hypothesis `isTypeCorrect` of core's `MVarId.clearValue`.
On Lean 4.36 that check (now at `implicit` transparency) exhausted the heartbeat budget on the first `let` of crc16's
shared route (73 s; 5 ms without it, 4.32.1: within budget).  The kernel checks the final proof term, so a clearing that
made the context ill-typed would be rejected there, not accepted. -/
elab "sparkle_clear_values" : tactic => do
  let mut g ← popMainGoal
  let toClear ← g.withContext do pure <| (← getLocalHyps).map Expr.fvarId!
  let mut succeeded := false
  for fvarId in toClear.reverse do
    unless ← g.withContext fvarId.isLetVar do continue
    try
      g.checkNotAssigned `clear_value
      let tag ← g.getTag
      let (_, g2) ← g.withRevertedFrom fvarId fun mvarId' fvars => mvarId'.withContext do
        let tgt ← mvarId'.getType
        unless tgt.isLet do throwError "Tactic `clear_value` failed, `{Expr.fvar fvarId}` is not a local definition."
        let tgt' ← instantiateMVars (Expr.forallE tgt.letName! tgt.letType! tgt.letBody! .default)
        let m ← mkFreshExprSyntheticOpaqueMVar tgt' tag
        mvarId'.assign <| .app m tgt.letValue!
        return ((), fvars.map .some, m.mvarId!)
      g := g2
      succeeded := true
    catch _ => pure ()
  unless succeeded do throwError "Tactic `clear_value` failed to clear any values."
  pushGoal g

/-- `signal_lets tv [extra,*]` — the DSL half of the linear (cone-sharing)
trace recipe, generically.

1. Extracts every `let`/`have` in the goal (core `extractLets`: descends
   into subterms and under binders, merges syntactically equal values),
   so the `circuit do` body's wire chain becomes local definitions
   `w := v` instead of a term that stage-1 `simp` would zeta-expand to
   exponential size.
2. For each extracted definition of `Signal` type it adds
   `hval_w : (v).val tv = w.val tv`, then pushes `.val` through the Signal
   operators on the LEFT (the `sigval_*` set plus the `extra` lemmas,
   e.g. the loop prefix `hpre m …`); the right-hand side `w.val tv` is an
   atom for `bv_decide`, and the left mentions only earlier definitions'
   atoms and the inputs.  The chain of equations is linear in the number
   of wires; nothing is ever substituted back into the goal. -/
syntax (name := signalLets) "signal_lets" term:max (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| signal_lets $tv:term $[[$extra:term,*]]?) => do
    let g ← getMainGoal
    -- diagnostic (SPARKLE_SL_CHECK=1): after each phase, type-check the partial
    -- proof of the ORIGINAL goal to localise a leaked free variable
    let checkPhase (phase : String) : TacticM Unit := do
      if (← IO.getEnv "SPARKLE_SL_CHECK").isSome then
        let prf ← instantiateMVars (mkMVar g)
        try
          g.withContext (Lean.Meta.check prf)
          logInfo m!"signal_lets check OK after {phase}"
        catch e =>
          logInfo m!"signal_lets check FAILED after {phase}: {e.toMessageData}"
    -- accessible names for every extracted definition (the circuit-do
    -- binders are anonymous); more names than lets is harmless
    let given := (List.range 256).map fun k => Name.mkSimple s!"sl_{k}"
    let ((fvars, _), g') ← g.extractLets given {}
    replaceMainGoal [g']
    checkPhase "extractLets"
    let extraTs : Array Term := match extra with
      | some xs => xs.getElems
      | none => #[]
    let mut sigIds : Array Ident := #[]
    for fv in fvars do
      let decl ← g'.withContext (fv.getDecl)
      let some v := decl.value? | continue
      let ty ← g'.withContext (instantiateMVars decl.type)
      let wId := mkIdent decl.userName
      unless ty.isAppOf ``Sparkle.Core.Signal.Signal do
        -- a non-Signal binding (the register pack): small, unfold it in place
        evalTactic (← `(tactic| all_goals (try simp only [$wId:ident])))
        evalTactic (← `(tactic| all_goals (try subst $wId:ident)))
        continue
      sigIds := sigIds.push wId
      let hId := mkIdent (Name.mkSimple s!"hval_{decl.userName}")
      -- build `(v).val tv = w.val tv` and its `rfl` proof as EXPRESSIONS: no
      -- delaboration / re-elaboration (which logged unknown-identifier
      -- errors with recovery on crc16, turning the theorem into sorryAx)
      let gcur ← getMainGoal
      let gnext? ← gcur.withContext do
        try
          let tvE ← Lean.Elab.Term.elabTerm tv (some (mkConst ``Nat))
          let lhs ← mkAppM ``Sparkle.Core.Signal.Signal.val #[v, tvE]
          let rhs ← mkAppM ``Sparkle.Core.Signal.Signal.val #[.fvar fv, tvE]
          let eqTy ← mkEq lhs rhs
          let prf ← mkEqRefl lhs
          let g2 ← gcur.assert hId.getId eqTy prf
          let (_, g3) ← g2.intro1P
          pure (some g3)
        catch e =>
          -- a binding whose value cannot be stated in the current context is
          -- reported (with its value) and skipped, not turned into a sorry
          logInfo m!"signal_lets: no equation for {decl.userName} := {v} — {e.toMessageData}"
          pure none
      let some gnext := gnext? | continue
      replaceMainGoal [gnext]
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Sparkle.Core.Signal.Signal.map, sigval_add, sigval_sub, sigval_mul, sigval_and, sigval_or, sigval_xor, sigval_shl, sigval_shr, sigval_append, sigval_add_c, sigval_sub_c, sigval_mul_c, sigval_and_c, sigval_or_c, sigval_xor_c, sigval_shl_c, sigval_shr_c, sigval_append_c, sigval_c_add, sigval_c_sub, sigval_c_mul, sigval_c_and, sigval_c_or, sigval_c_xor, sigval_c_shl, sigval_c_shr, sigval_c_append, sigval_and_b, sigval_or_b, sigval_xor_b, sigval_not, sigval_not_b, sigval_neg, sigval_mux, sigval_beq, sigval_pure, $[$extraTs:term],*] at $hId:ident))
      -- widths like `8 + 8` (from `++`) are not literals; bv_decide abstracts
      -- terms at such widths as opaque atoms (measured on crc16: the two
      -- equations of the widened byte became Boolean atoms and cut the chain).
      -- Normalise inside the equation's types.
      evalTactic (← `(tactic| all_goals (try dsimp (config := { failIfUnchanged := false }) only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at $hId:ident)))
    -- 3. Make the extracted definitions OPAQUE (`clear_value *`): otherwise
    --    bv_decide zeta-expands a let-bound `w` inside the goal into the fully
    --    nested DSL term and abstracts it as ONE atom unrelated to the
    --    `w.val tv` atoms of the equations — a spurious counterexample
    --    (measured on crc16).  `generalize … at *` was tried first and
    --    trivialised the equations of constant signals.
    checkPhase "equations"
    evalTactic (← `(tactic| all_goals (try sparkle_clear_values)))
    checkPhase "clear_value"
    -- 4. and the bindings' own types: `Signal dom (BitVec (8 + 8))` → literal width
    for wId in sigIds do
      let decl ← (← getMainGoal).withContext do
        let lctx ← getLCtx
        pure (lctx.findFromUserName? wId.getId)
      let some d := decl | continue
      let ty ← (← getMainGoal).withContext (instantiateMVars d.type)
      match ty.getAppArgs with
      | #[_, bv] =>
        match bv.getAppArgs with
        | #[w] =>
          if !w.isRawNatLit && (w.nat?).isNone then
            let some n ← (← getMainGoal).withContext ((Lean.Meta.evalNat w).run) | continue
            evalTactic (← `(tactic| all_goals (try change Sparkle.Core.Signal.Signal _ (BitVec $(Lean.quote n)) at $wId:ident)))
        | _ => pure ()
      | _ => pure ()
    checkPhase "change"


/-- `sparkle_opaque e => a` — `generalize e = a at *` whose abstraction SURVIVES into
the kernel-checked proof term.  Core `generalize` assigns the goal to
`(fun a … => ?body) e …`, and `instantiateMVars` beta-reduces that redex, so the
final proof mentions `e` again wherever `a` was used: for the trace theorem this
put the IR atoms `rw{k} args m` (definitions of large height) back into
`bv_decide`'s reflection hypotheses, where the kernel's lazy delta unfolds them
(measured on crc16, 2026-09-21: ~1 s per wire equation, 16 s of the theorem's
kernel time).  Here the goal is closed by `letFun e (fun a => ?body)` — a
constant application, which `instantiateMVars` leaves alone and which the kernel
checks with `a` as an opaque local.  Every hypothesis whose type mentions `e` is
reverted first and re-introduced after, as `generalize … at *` does.  No equation
`e = a` is kept (bv_decide would reflect it and re-import the definition).

The binder token is `=>`, not `as`: `as` is not a reserved keyword, so
declaring it in a `syntax` rule would reserve it GLOBALLY and break every
existing `let as := …` binding (36 of them in this repo — it broke
`DeepElabReifyDemo`'s `innerAcc` on CI, 2026-09-22). -/
syntax (name := sparkleOpaque) "sparkle_opaque " term:max " => " ident : tactic

elab_rules : tactic
  | `(tactic| sparkle_opaque $e:term => $a:ident) => withMainContext do
    let e ← instantiateMVars (← Lean.Elab.Term.elabTerm e none)
    let g ← getMainGoal
    let lctx ← getLCtx
    let mut hyps : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if (← kabstract ty e).hasLooseBVars then hyps := hyps.push d.fvarId
    let (fvars, g) ← g.revert hyps (preserveOrder := true)
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let tAbs ← kabstract target e
      unless tAbs.hasLooseBVars do
        throwError "sparkle_opaque: {e} does not occur in the goal"
      let α ← inferType e
      let u ← getLevel α
      let β := Lean.mkLambda a.getId .default α tAbs
      let g'' ← withLocalDeclD a.getId α fun av => do
        let goalTy := tAbs.instantiate1 av
        let v ← getLevel goalTy
        let g' ← mkFreshExprSyntheticOpaqueMVar goalTy
        let f ← mkLambdaFVars #[av] g'
        g.assign (mkApp4 (mkConst ``letFun [u, v]) α β e f)
        pure g'.mvarId!
      let (_, g3) ← g''.introNP fvars.size
      replaceMainGoal [g3]

/-- `ved_have_export h : T := (tacs) hL => n` — `have h : T := by tacs`, and ALSO the theorem `n`
stating `T` with the loop variable replaced by its definition.  Used by the deep route's top loop: after
`generalize hL : loopTerm = L`, `T` is `∀ u, L.val u = pack u` and the proof only uses `hL` to unfold `L`;
the theorem `n : ∀ (params), ∀ u, loopTerm.val u = pack u` is the STATE meaning of the circuit's loop
(the open-call composition needs the loop's state as a Signal fact, not only the output's).  `n` is
kernel-checked like every other generated theorem; if `n` already exists (another alternative of the
`first` combinator exported it) nothing is added. -/
syntax (name := vedHaveExport) "ved_have_export " ident " : " term " := " "(" tacticSeq ")" ident " => " ident : tactic

/-- `deep_tick "label"`: measurement only.  Appends `[monotonic ms] label` to the file named by `SPARKLE_DEEP_TACTIC_TICK`;
without that variable it does nothing.  The generator inserts it only when the variable is set (default: never), so the
generated proofs are unchanged. -/
syntax (name := deepTick) "deep_tick " str : tactic

open Lean Elab Tactic in
@[tactic deepTick] def evalDeepTick : Tactic := fun stx => do
  match stx with
  | `(tactic| deep_tick $s:str) =>
    if let some f ← IO.getEnv "SPARKLE_DEEP_TACTIC_TICK" then
      let ms ← IO.monoMsNow
      IO.FS.withFile f .append fun h => h.putStrLn s!"[{ms}] {s.getString}"
      -- measurement only (`SPARKLE_DEEP_DUMP=file`): the open goals at the tick labelled `succ: genLines ...`
      if let some d := (← IO.getEnv "SPARKLE_DEEP_DUMP") then
        if s.getString.startsWith "succ: genLines" then
          let gs ← getGoals
          let mut out := s!"== {s.getString}: {gs.length} goals\n"
          for g in gs do
            let ty ← instantiateMVars (← g.getType)
            let mut seen : Std.HashSet Lean.Expr := {}
            let mut stack := #[ty]
            while !stack.isEmpty do
              let e := stack.back!
              stack := stack.pop
              unless seen.contains e do
                seen := seen.insert e
                match e with
                | .app f a => stack := (stack.push f).push a
                | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
                | .letE _ t v b _ => stack := ((stack.push t).push v).push b
                | .mdata _ b | .proj _ _ b => stack := stack.push b
                | _ => pure ()
            let pp ← g.withContext do (Lean.Meta.ppExpr ty)
            out := out ++ s!"-- goal: dag={seen.size} tree={ty.sizeWithoutSharing} depth={ty.approxDepth} ctx={(← g.getDecl).lctx.size}\n{(toString pp).take 400000}\n"
            for ld in (← g.getDecl).lctx do
              unless ld.isImplementationDetail do
                out := out ++ s!"-- ctx: {ld.userName} : {← g.withContext do (Lean.Meta.ppExpr ld.type)}\n"
          IO.FS.withFile d .append fun h => h.putStr out
  | _ => throwUnsupportedSyntax

/-- Local variables the expression mentions, with those their types mention (transitively). -/
partial def vedCollectFVars (e : Lean.Expr) (acc : Std.HashSet Lean.FVarId) :
    Lean.MetaM (Std.HashSet Lean.FVarId) := do
  let mut acc := acc
  for x in (Lean.collectFVars {} e).fvarIds do
    unless acc.contains x do
      acc := acc.insert x
      acc ← vedCollectFVars (← x.getType) acc
  return acc

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| ved_have_export $h:ident : $ty:term := ($tacs:tacticSeq) $hL:ident => $nm:ident) => withMainContext do
    let T ← instantiateMVars (← Lean.Elab.Term.elabType ty)
    let pfM ← mkFreshExprSyntheticOpaqueMVar T
    let saved ← getGoals
    setGoals [pfM.mvarId!]
    evalTactic tacs
    unless (← getGoals).isEmpty do throwError "ved_have_export: the proof left goals"
    setGoals saved
    let pf ← instantiateMVars pfM
    -- the exported theorem
    unless (← getEnv).contains ((← getCurrNamespace) ++ nm.getId) do
      let hLd ← getLocalDeclFromUserName hL.getId
      let some (_, lhs, rhs) := (← instantiateMVars hLd.type).eq?
        | throwError "ved_have_export: {hL} is not an equation"
      unless rhs.isFVar do throwError "ved_have_export: the right side of {hL} is not a variable"
      let T' := T.replaceFVar rhs lhs
      let lam ← mkLambdaFVars #[rhs, hLd.toExpr] pf
      let pf' := (mkApp2 lam lhs (← mkEqRefl lhs)).headBeta
      -- close over the remaining local variables (the circuit's parameters), in context order
      let need ← vedCollectFVars pf' (← vedCollectFVars T' {})
      let xs := (← getLCtx).foldl (init := (#[] : Array Lean.Expr)) fun acc d =>
        if need.contains d.fvarId then acc.push d.toExpr else acc
      if xs.contains rhs || xs.contains hLd.toExpr then
        throwError "ved_have_export: the exported statement still mentions the loop variable"
      let ty2 ← mkForallFVars xs T'
      let val2 ← mkLambdaFVars xs pf'
      addDecl (Declaration.thmDecl { name := (← getCurrNamespace) ++ nm.getId, levelParams := [], type := ty2, value := val2 })
    let g ← getMainGoal
    let g' ← g.assert h.getId T pf
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

end Tools.DeepElab

namespace Tools.DeepElab

open Lean Elab Command

/-- Build the `CExpr Γ w` term for an inlined cone.  `slot` maps a ref
    name to its context index; widths are checked by the elaborator
    when the generated definition elaborates. -/
partial def toCExpr (slot : String → Option Nat) :
    Sparkle.IR.AST.Expr → CommandElabM Term
  | .const v w => do
    if v < 0 then throwError "#verify_elab_deep: negative const"
    `(CExpr.const $(quote w) $(quote v.toNat))
  | .ref n => do
    match slot n with
    | some i => `(CExpr.var ⟨$(quote i), by decide⟩)
    | none => throwError "#verify_elab_deep: unknown ref {n}"
  | .op .add [a, b] => do
    `(CExpr.add $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .sub [a, b] => do
    `(CExpr.sub $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .mux [c, t, e] => do
    `(CExpr.mux $(← toCExpr slot c) $(← toCExpr slot t)
        $(← toCExpr slot e))
  | .op .eq [a, b] => do
    `(CExpr.eq $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .and [a, b] => do
    `(CExpr.and $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .or [a, b] => do
    `(CExpr.or $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .xor [a, b] => do
    `(CExpr.xor $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .mul [a, b] => do
    `(CExpr.mul $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .shl [a, b] => do
    `(CExpr.shl $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .shr [a, b] => do
    `(CExpr.shr $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .lt_u [a, b] => do
    `(CExpr.lt $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .le_u [a, b] => do
    `(CExpr.le $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .lt_s [a, b] => do
    `(CExpr.slt $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .le_s [a, b] => do
    `(CExpr.sle $(← toCExpr slot a) $(← toCExpr slot b))
  | .op .gt_s [a, b] => do
    `(CExpr.slt $(← toCExpr slot b) $(← toCExpr slot a))
  | .op .ge_s [a, b] => do
    `(CExpr.sle $(← toCExpr slot b) $(← toCExpr slot a))
  | .slice e hi lo => do
    `(CExpr.slice $(← toCExpr slot e) $(quote hi) $(quote lo))
  | .op .not [a] => do
    `(CExpr.not $(← toCExpr slot a))
  | .op .neg [a] => do
    `(CExpr.neg $(← toCExpr slot a))
  -- gt/ge reify as their lt/le mirror (`evalOp` defines them so)
  | .op .gt_u [a, b] => do
    `(CExpr.lt $(← toCExpr slot b) $(← toCExpr slot a))
  | .op .ge_u [a, b] => do
    `(CExpr.le $(← toCExpr slot b) $(← toCExpr slot a))
  -- n-ary concat becomes right-nested binary cats (widths add up
  -- identically; the capstone theorem is about the COMPILED form)
  | .concat [a] => toCExpr slot a
  | .concat (a :: rest) => do
    `(CExpr.cat $(← toCExpr slot a)
        $(← toCExpr slot (.concat rest)))
  | .op o args => throwError
      "#verify_elab_deep: operator {o.toString}/{args.length} outside the deep grammar"
  | e => throwError "#verify_elab_deep: {repr e} outside the deep grammar"

/-- The literal-width SHALLOW term of an inlined cone: the same tree
    `toCExpr` builds, but written directly as a BitVec expression over
    the register readers (`rdOf i`) and the input values (`inOf j`),
    constructor-for-constructor the way `CExpr.denote` unfolds each
    node.  `denote (toCExpr e) ρ` and `toShallow e` are therefore
    definitionally equal — `rfl` proves the per-register step lemmas —
    while every width in the shallow term is a literal.  Mirror
    `toCExpr` exactly (n-ary concat nesting, gt/ge mirroring): a
    divergence makes those `rfl`s fail loudly, never silently. -/
partial def toShallow (slot : String → Option Nat) (nR nI : Nat)
    (rdOf : Nat → CommandElabM Term) (inOf : Nat → CommandElabM Term)
    (rdcOf : Nat → CommandElabM Term) :
    Sparkle.IR.AST.Expr → CommandElabM Term
  | .const v w => do
    if v < 0 then throwError "#verify_elab_deep: negative const"
    `((BitVec.ofNat $(quote w) $(quote v.toNat)))
  | .ref n => do
    match slot n with
    | some i =>
      if i < nR then rdOf i
      else if i < nR + nI then inOf (i - nR)
      else rdcOf (i - nR - nI)
    | none => throwError "#verify_elab_deep: unknown ref {n}"
  | .op .add [a, b] => do `(($(← go a) + $(← go b)))
  | .op .sub [a, b] => do `(($(← go a) - $(← go b)))
  | .op .mux [c, t, e] => do
    let c ← go c; let t ← go t; let e ← go e
    `((if $c = 1#1 then $t else $e))
  | .op .eq [a, b] => do
    let a ← go a; let b ← go b
    `((if $a = $b then 1#1 else 0#1))
  | .op .and [a, b] => do `(($(← go a) &&& $(← go b)))
  | .op .or [a, b] => do `(($(← go a) ||| $(← go b)))
  | .op .xor [a, b] => do `(($(← go a) ^^^ $(← go b)))
  | .op .mul [a, b] => do `(($(← go a) * $(← go b)))
  | .op .shl [a, b] => do `(($(← go a) <<< ($(← go b)).toNat))
  | .op .shr [a, b] => do `(($(← go a) >>> ($(← go b)).toNat))
  | .op .lt_u [a, b] => do
    let a ← go a; let b ← go b
    `((if $a < $b then 1#1 else 0#1))
  | .op .le_u [a, b] => do
    let a ← go a; let b ← go b
    `((if $a ≤ $b then 1#1 else 0#1))
  | .op .lt_s [a, b] => do
    let a ← go a; let b ← go b
    `((if ($a).toInt < ($b).toInt then 1#1 else 0#1))
  | .op .le_s [a, b] => do
    let a ← go a; let b ← go b
    `((if ($a).toInt ≤ ($b).toInt then 1#1 else 0#1))
  | .op .gt_s [a, b] => do
    let a ← go a; let b ← go b
    `((if ($b).toInt < ($a).toInt then 1#1 else 0#1))
  | .op .ge_s [a, b] => do
    let a ← go a; let b ← go b
    `((if ($b).toInt ≤ ($a).toInt then 1#1 else 0#1))
  | .slice e hi lo => do
    `((($(← go e)).extractLsb' $(quote lo) $(quote (hi - lo + 1))))
  | .op .not [a] => do `((~~~$(← go a)))
  | .op .neg [a] => do `((-$(← go a)))
  | .op .gt_u [a, b] => do
    let a ← go a; let b ← go b
    `((if $b < $a then 1#1 else 0#1))
  | .op .ge_u [a, b] => do
    let a ← go a; let b ← go b
    `((if $b ≤ $a then 1#1 else 0#1))
  | .concat [a] => go a
  | .concat (a :: rest) => do `(($(← go a) ++ $(← go (.concat rest))))
  | .op o args => throwError
      "#verify_elab_deep: operator {o.toString}/{args.length} outside the deep grammar"
  | e => throwError "#verify_elab_deep: {repr e} outside the deep grammar"
where go := toShallow slot nR nI rdOf inOf rdcOf

/-- One `runCircuitH` node of the definition (the top-level `circuit do`
    or a NESTED one reached through a helper / an inline sub-circuit):
    its register slots as the Signal side sees them.  `widths`/`inits`
    are the IR-side signature used to locate the node's register block
    among the flattened module's registers. -/
structure LoopNode where
  isBool : Array Bool
  widths : Array Nat
  inits  : Array Nat
  /-- element types, as syntax (`BitVec 8`, `Bool`) -/
  tys    : Array Term
  isTop  : Bool
  deriving Inhabited

end Tools.DeepElab

namespace Tools.DeepElab

open Lean Elab Command
open Tools.VerifyElab (theRegisters dataInputs resolveSlicesW)
open Tools.SVParser.VerifyEmit (inlineCone widthTable)
open Sparkle.IR.Optimize (buildDefMap)

/-- Body order for the deep route's IR.  `topoSortBody` puts every
    memory statement first — right for a synchronous read (its data is
    state) but wrong for a combinational read whose address is a local
    wire: `evalAssigns` evaluates `comboReads` in the environment at the
    statement's position, so the read must come after its address's
    definers and before its data's readers.  Synchronous memories first,
    then the combinational items (assignments AND combinational reads)
    in dependency order (Kahn, stable), then the registers. -/
def deepOrderBody (body : List Sparkle.IR.AST.Stmt) : List Sparkle.IR.AST.Stmt := Id.run do
  let sorted := Tools.SVParser.Lower.topoSortBody body
  let mut syncMems : Array Sparkle.IR.AST.Stmt := #[]
  let mut items : Array Sparkle.IR.AST.Stmt := #[]
  let mut regs : Array Sparkle.IR.AST.Stmt := #[]
  let mut others : Array Sparkle.IR.AST.Stmt := #[]
  for st in sorted do
    match st with
    | .memory _ _ _ _ _ _ _ _ _ true _ _ => items := items.push st
    | .memory .. => syncMems := syncMems.push st
    | .assign .. => items := items.push st
    | .register .. => regs := regs.push st
    | _ => others := others.push st
  let defOf : Sparkle.IR.AST.Stmt → Option String := fun st => match st with
    | .assign l _ => some l
    | .memory _ _ _ _ _ _ _ _ rd _ _ _ => some rd
    | _ => none
  let depsOf : Sparkle.IR.AST.Stmt → List String := fun st => match st with
    | .assign _ r => Sparkle.IR.Reorder.refsOf r
    | .memory _ _ _ _ _ _ _ ra _ _ _ _ => Sparkle.IR.Reorder.refsOf ra
    | _ => []
  let defined : Std.HashMap String Bool := items.foldl (init := {}) fun h st =>
    match defOf st with | some n => h.insert n true | none => h
  let mut emitted : Std.HashMap String Bool := {}
  let mut remaining := items.toList
  let mut ordered : Array Sparkle.IR.AST.Stmt := #[]
  let mut fuel := items.size + 1
  while !remaining.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let ready? := remaining.find? fun st =>
      (depsOf st).all fun n => !defined.contains n || emitted.contains n
    match ready? with
    | some st =>
      remaining := remaining.erase st
      ordered := ordered.push st
      if let some n := defOf st then emitted := emitted.insert n true
    | none => break
  -- a cycle (never for an elaborated body): keep the remainder as is
  return syncMems.toList ++ ordered.toList ++ remaining ++ regs.toList ++ others.toList

/-- `gen_occ e = x` — `generalize e = x`, but FAILING when `e` (with its
    `_` holes) does not occur in the goal.  Plain `generalize` of a
    non-occurring pattern succeeds vacuously and leaves the holes as
    unassigned metavariables in the proof term — the kernel then rejects
    the whole theorem ("declaration has metavariables") with no tactic
    error to point at.  The generated bridge abstracts every state reader
    under `try`, and a reader can be absent from a goal (a latch of a
    second memory, say), so the vacuous case is real. -/
elab "gen_occ " e:term:51 " = " x:ident : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let tgt ← Lean.instantiateMVars (← goal.getType)
    let e ← Lean.Elab.Tactic.elabTerm e none
    let abst ← Lean.Meta.kabstract tgt e
    unless abst.hasLooseBVars do
      throwError "gen_occ: pattern does not occur in the goal"
    let e ← Lean.instantiateMVars e
    if e.hasMVar then
      throwError "gen_occ: pattern still has metavariables after matching"
    let (_, goal') ← goal.generalize #[{ expr := e, xName? := x.getId, hName? := none }]
    Lean.Elab.Tactic.replaceMainGoal [goal']

/-- `gen_loop h : e = x` — `generalize h : e = x`, matching the pattern at DEFAULT transparency.  Core `generalize`
    matches at `instances` transparency; on Lean 4.36 a loop whose type lists are spelled `[a] ++ [b, c]` (the circuit
    body's own) is then no instance of the pattern with `[a, b, c]` and the generalization is vacuous, which leaves the
    pattern's `_` holes unassigned in the proof.  Fails when the pattern does not occur. -/
elab "gen_loop " h:ident " : " e:term:51 " = " x:ident : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let e ← Lean.Elab.Tactic.elabTerm e none
    let tgt ← Lean.instantiateMVars (← goal.getType)
    let abst ← Lean.Meta.withTransparency .default (Lean.Meta.kabstract tgt e)
    unless abst.hasLooseBVars do
      throwError "gen_loop: pattern does not occur in the goal"
    let e ← Lean.instantiateMVars e
    if e.hasMVar then
      throwError "gen_loop: pattern still has metavariables after matching"
    let (_, goal') ← goal.generalize #[{ expr := e, xName? := x.getId, hName? := some h.getId }] .default
    Lean.Elab.Tactic.replaceMainGoal [goal']

set_option maxHeartbeats 1000000 in
-- the generator is one long `do` block; its desugaring exceeds the
-- default recursion depth
set_option maxRecDepth 65536 in
/-- `#verify_elab_deep f` — reify `f`'s elaborated circuit into a deep
    `Cdo` value and certify it through the GENERAL theorem
    `Cdo.elab_general`.  The only per-circuit proof left is the
    Signal-side bridge (the validated recipe); everything about the IR
    is the one general theorem.  v0 scope: BitVec inputs. -/
elab "#verify_elab_deep" id:ident : command =>
  -- the sorryAx audit inspects each generated theorem right after its
  -- elabCommand; under async proof elaboration the tactic errors (and
  -- the recovery sorry) land only later, and a failed bridge would be
  -- reported PROVEN — so everything here elaborates synchronously
  withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  -- Every generated theorem is elaborated and kernel-checked
  -- SYNCHRONOUSLY (`set_option Elab.async false in`): the sorryAx /
  -- kernel audit below reads the constant right after its command, and
  -- an asynchronously elaborated theorem is not there yet (the audit
  -- then silently passed, or reported a kernel-rejected proof PROVEN).
  -- every generated declaration: synchronous (a failed or kernel-rejected
  -- one is then ABSENT, so the audit's lookup throws) and with the
  -- recursion depth raised — a `match i with | ⟨0, _⟩ … | ⟨17, _⟩` over
  -- `Fin 18` (a real IP's 13 registers + 5 inputs) exhausts the default
  -- depth in the match compiler ("Missing cases")
  -- Progress trace that survives a hang.  `IO.eprintln` inside a command
  -- is captured by the frontend's stream isolation and only surfaces
  -- when the command ENDS (measured: a run killed by timeout leaves an
  -- empty log even after an explicit flush), so the STAGE markers also
  -- append to the file named by SPARKLE_DEEP_TRACE when it is set.
  -- The message is a THUNK: several markers report the `repr` size of
  -- multi-megabyte terms, and an eager `s!"…"` would compute those
  -- strings even with tracing disabled.
  let deepTrace (msg : Unit → String) : CommandElabM Unit := do
    if let some f ← IO.getEnv "SPARKLE_DEEP_TRACE" then
      -- monotonic milliseconds first, so an external memory sampler can be
      -- correlated with the stage boundaries (memory study, 2026-09-20)
      let ms ← IO.monoMsNow
      IO.FS.withFile f .append fun h => h.putStrLn s!"[{ms}] {msg ()}"
  -- Every generated declaration goes through here.  Under
  -- SPARKLE_DEEP_TRACE each error message a declaration logs is
  -- attributed to it in the trace file: an error raised AFTER a proof's
  -- goals are closed (a trailing tactic) leaves a complete, sorry-free
  -- term — the audit passes, the build still fails — and the message's
  -- position is the whole command, so nothing else names the culprit.
  let elabSync (c : Lean.TSyntax `command) : CommandElabM Unit := do
    let before := (← get).messages.toList.length
    elabCommand (← `(set_option maxRecDepth 65536 in
      set_option Elab.async false in $c:command))
    if (← IO.getEnv "SPARKLE_DEEP_TRACE").isSome then
      let msgs := (← get).messages.toList
      for msg in msgs.drop before do
        if msg.severity == .error then
          let nm := match c.raw.find? (fun s => s.isOfKind ``Lean.Parser.Command.declId) with
            | some d => toString d[0].getId
            | none => c.raw.getKind.toString
          let txt ← msg.data.toString
          deepTrace fun _ => s!"#verify_elab_deep ERROR in {nm}: {txt.take 400}"
  let declName ← liftTermElabM <|
    Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    deepTrace fun _ => s!"#verify_elab_deep STAGE start: {declName}"
  let design ← liftTermElabM
    (Sparkle.Compiler.Elab.synthesizeHierarchical declName)
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: synthesis returned ({design.modules.length} modules)"
  let m ← match design.modules with
    | [m] => pure m
    | _ => throwError "#verify_elab_deep: single-module designs only"
  let regsOnly := theRegisters m
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep STAGE ok: synthesis + single module"
    -- streamed too: logInfo is buffered until the command ends, so a
    -- hang after this point would otherwise leave no trace
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: synthesis + single module"
  -- Synchronous single-port memories (`Signal.memory`): contents state
  -- plus a read latch.  The latch wire becomes a STATE SLOT after the
  -- registers (init 0; its "cone" is the read address, a `.latch`).
  let memsRaw := m.body.filterMap fun st => match st with
    | .memory name aw dw _ wa wd we ra rd cr ew er =>
      some (name, aw, dw, wa, wd, we, ra, rd, cr, ew.length + er.length)
    | _ => none
  for (name, _, _, _, _, _, _, _, _, extra) in memsRaw do
    if extra != 0 then throwError "#verify_elab_deep: memory {name}: multi-port memories are outside the deep grammar"
  -- all memories, in body order (`Γm` index = position here)
  let mems : List (String × Nat × Nat × Sparkle.IR.AST.Expr × Sparkle.IR.AST.Expr
      × Sparkle.IR.AST.Expr × Sparkle.IR.AST.Expr × String) :=
    memsRaw.map fun (name, aw, dw, wa, wd, we, ra, rd, _, _) => (name, aw, dw, wa, wd, we, ra, rd)
  let memCr : List Bool := memsRaw.map fun (_, _, _, _, _, _, _, _, cr, _) => cr
  let memClks : List String := m.body.filterMap fun st => match st with
    | .memory _ _ _ clk _ _ _ _ _ _ _ _ => some clk
    | _ => none
  let hasMem := !mems.isEmpty
  let nM := mems.length
  -- synchronous reads: a latch STATE slot per memory (after the
  -- registers); combinational reads (`Signal.memoryComboRead`): a READ
  -- slot per memory (after the inputs), valued from the contents
  let syncIdx : List Nat := (List.range nM).filter fun kk => !memCr[kk]!
  let comboIdx : List Nat := (List.range nM).filter fun kk => memCr[kk]!
  let nC := comboIdx.length
  let hasCombo := nC > 0
  let nReg := regsOnly.length
  let regs : List (String × Sparkle.IR.AST.Expr × Int) :=
    regsOnly ++ syncIdx.map fun kk =>
      let (_, _, _, _, _, _, ra, rd) := mems[kk]!
      (rd, ra, (0 : Int))
  let nR := regs.length
  if nR == 0 then throwError "#verify_elab_deep: no registers"
  let ins := dataInputs m
  let nI := ins.length
  let wt := widthTable m
  let regWs := (regsOnly.map fun (n, _, _) => wt.getD n 0)
    ++ syncIdx.map fun kk => (mems[kk]!).2.2.1
  let inWs := ins.map fun (_, w) => w
  -- read slots: (memory index, read-data wire, read address, widths)
  let combos : List (Nat × String × Sparkle.IR.AST.Expr × Nat × Nat) := comboIdx.map fun kk =>
    let (_, aw, dw, _, _, _, ra, rd) := mems[kk]!
    (kk, rd, ra, aw, dw)
  let comboWs := combos.map fun (_, _, _, _, dw) => dw
  let stopAt : Std.HashMap String Bool :=
    (ins.foldl (fun (h : Std.HashMap String Bool) (n, _) =>
      h.insert n true) {})
    |> regs.foldl (fun h (n, _, _) => h.insert n true)
    |> combos.foldl (fun h (_, rd, _, _, _) => h.insert rd true)
  let dm := buildDefMap m.body
  let slotIdx : String → Option Nat := fun s =>
    match (regs.map (·.1)).idxOf? s with
    | some i => some i
    | none => match (ins.map (·.1)).idxOf? s with
      | some j => some (nR + j)
      | none => (combos.map (·.2.1)).idxOf? s |>.map (· + nR + nI)
  let conesIR ← regs.mapM fun (n, input, _) => do
    match Tools.ConeFold.inlineConeT dm stopAt 10000 input with
    | .ok c => pure (Tools.ConeFold.resolveSlicesT wt 10000 c)
    | .error e => throwError "#verify_elab_deep: cone of {n}: {e}"
  let cones ← conesIR.mapM (toCExpr slotIdx)
  -- write ports (address, data, enable) per memory, as resolved cones
  let memConesIR ← mems.mapM fun (name, _, _, wa, wd, we, _, _) => do
    let cone (e : Sparkle.IR.AST.Expr) : CommandElabM Sparkle.IR.AST.Expr :=
      match Tools.ConeFold.inlineConeT dm stopAt 10000 e with
      | .ok c => pure (Tools.ConeFold.resolveSlicesT wt 10000 c)
      | .error err => throwError "#verify_elab_deep: write port of memory {name}: {err}"
    pure (← cone wa, ← cone wd, ← cone we)
  let memCs ← memConesIR.mapM fun (wa, wd, we) => do
    pure (← toCExpr slotIdx wa, ← toCExpr slotIdx wd, ← toCExpr slotIdx we)
  -- combinational read addresses: resolved cones over registers and
  -- inputs ONLY (a read address reading another combinational read is
  -- outside v1 — the read slots are valued before the cones see them)
  let comboConesIR ← combos.mapM fun (_, rd, ra, _, _) => do
    match Tools.ConeFold.inlineConeT dm stopAt 10000 ra with
    | .ok c =>
      let c := Tools.ConeFold.resolveSlicesT wt 10000 c
      for (_, rd', _, _, _) in combos do
        if (Sparkle.IR.Reorder.refsOf c).contains rd' then
          throwError "#verify_elab_deep: the read address of {rd} reads the combinational read {rd'} — outside the deep grammar (v1)"
      pure c
    | .error e => throwError "#verify_elab_deep: read address of {rd}: {e}"
  let comboCs ← comboConesIR.mapM (toCExpr slotIdx)
  -- ALL output ports.  A struct-returning `circuit do` flattens its
  -- fields into one port per field, named after the field; each port
  -- gets its own Cdo (sharing the register cones) and its own theorem.
  if m.outputs.isEmpty then
    throwError "#verify_elab_deep: no outputs"
  let outPorts : List (String × Nat) := m.outputs.map fun p =>
    (p.name, wt.getD p.name p.ty.bitWidth)
  let outIRs ← outPorts.mapM fun (n, _) => do
    match Tools.ConeFold.inlineConeT dm stopAt 10000 (.ref n) with
    | .ok c => pure (Tools.ConeFold.resolveSlicesT wt 10000 c)
    | .error e => throwError "#verify_elab_deep: output cone {n}: {e}"
  let outCs ← outIRs.mapM (toCExpr slotIdx)
  -- names / syntax scaffolding
  let base := declName.componentsRev.headD (Name.mkSimple "x") |>.toString
  -- HYGIENE: the user's parameters are spliced into the generated proof
  -- text as plain identifiers, so every generated binder (u, m, L, hL, s,
  -- n, ...) must be distinct from them.  Generated binders get a reserved
  -- prefix (`mkBinder`), lengthened until no parameter name starts with it;
  -- generated declaration names (`mkDecl`) keep their spelling.
  let userParamNames : List String := ins.map fun (n, _) =>
    match n.dropPrefix? "_gen_" with
    | some sub => sub.toString | none => n
  let hygPfx : String := Id.run do
    let mut p := "ved_"
    while userParamNames.any (·.startsWith p) do p := p ++ "v_"
    pure p
  let mkU (s : String) : Ident := mkIdent (Name.mkSimple s)
  -- generated constant / declaration names: spelling kept (downstream
  -- tools read `<base>_deep_*`); roles are chosen at each call site, never
  -- inferred from the spelling
  let mkDecl (s : String) : Ident := mkU s
  -- local binders (lambda / intro / have / match variables): ALWAYS prefixed
  let mkBinder (s : String) : Ident := mkU (hygPfx ++ s)
  let nmId := mkDecl s!"{base}_nm"
  let regWsT : Array Term := regWs.toArray.map fun w => quote w
  let inWsT : Array Term := inWs.toArray.map fun w => quote w
  let ΓrT : Term ← `([$regWsT,*])
  let ΓiT : Term ← `([$inWsT,*])
  let memSigT : Array Term ← mems.toArray.mapM fun (_, aw, dw, _, _, _, _, _) =>
    `((($(quote aw), $(quote dw)) : Nat × Nat))
  let ΓmT : Term ← `([$memSigT,*])
  let comboWsT : Array Term := comboWs.toArray.map fun w => quote w
  let ΓcT : Term ← `(([$comboWsT,*] : List Nat))
  -- param binders from the DSL signature
  let paramOf (n : String) : String :=
    match n.dropPrefix? "_gen_" with
    | some sub => sub.toString | none => n
  let paramIds : Array Ident :=
    (ins.map fun (n, _) => mkU (paramOf n)).toArray
  -- Parameter types from the DSL signature.  A generic
  -- `{dom : DomainConfig}` binder is instantiated at `defaultDomain`
  -- BEFORE delaboration — the remaining types would otherwise mention
  -- a free `dom` and the generated statement could not elaborate.
  let (paramTys, paramIsBool, retTy) ← liftTermElabM do
    let info ← getConstInfo declName
    let rec walk (ty : Lean.Expr) (tys : Array Term)
        (bools : Array Bool) (fuel : Nat := 64) :
        Lean.Elab.TermElabM (Array Term × Array Bool × Lean.Expr) := do
      match fuel with
      | 0 => pure (tys, bools, ty)
      | fuel + 1 =>
      match ty with
      | .forallE _ dty body _ =>
        if dty.isConstOf ``Sparkle.Core.Domain.DomainConfig then
          walk (body.instantiate1
            (Lean.mkConst ``Sparkle.Core.Domain.defaultDomain))
            tys bools fuel
        else
          if dty.hasFVar then
            throwError "#verify_elab_deep: parameter type mentions an earlier binder (dependent DSL signature): {dty}"
          let stx ← Lean.PrettyPrinter.delab dty
          let isB := (← Lean.Meta.whnf dty).getAppArgs.any
            fun a => a.isConstOf ``Bool
          Lean.Meta.withLocalDeclD `p dty fun x =>
            walk (body.instantiate1 x) (tys.push stx) (bools.push isB)
              fuel
      | _ => pure (tys, bools, ty)
    walk info.type #[] #[]
  -- Output shape: a `Signal dom τ` return is single-port (τ decides
  -- the Bool encoding); anything else must be a structure whose
  -- fields ARE the ports (matched by name), each field a Signal.
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep STAGE ok: param types + retTy"
    -- streamed too: logInfo is buffered until the command ends, so a
    -- hang after this point would otherwise leave no trace
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: param types + retTy"
  let retHead := retTy.getAppFn
  let structName? : Option Name ←
    if retHead.isConstOf ``Sparkle.Core.Signal.Signal then pure none
    else match retHead with
      | .const n _ => pure (some n)
      | _ => throwError
          "#verify_elab_deep: unsupported return type {retTy}"
  -- per-port: (projection ident?, Bool-encoded?)
  let portMeta : List (Option Ident × Bool) ←
    match structName? with
    | none => do
      if outPorts.length != 1 then
        throwError "#verify_elab_deep: Signal return but {outPorts.length} ports"
      let isB := Option.isSome <| retTy.find? (·.isConstOf ``Bool)
      pure [(none, isB)]
    | some sn => do
      let env ← getEnv
      outPorts.mapM fun (pn, _) => do
        let projN := sn ++ Name.mkSimple pn
        let some ci := env.find? projN
          | throwError "#verify_elab_deep: output port {pn} has no field {projN} in {sn}"
        let isB := Option.isSome <| ci.type.find? (·.isConstOf ``Bool)
        pure (some ⟨Lean.mkCIdentFrom Lean.Syntax.missing projN
          (canonical := true)⟩, isB)
  let paramBinders ← (paramIds.zip paramTys).mapM fun (pid, ty) => do
    `(Lean.Parser.Term.bracketedBinderF| ($pid : $ty))
  let appArgs : Array Term := paramIds.map fun p => ⟨p.raw⟩
  -- shared arms: register inits and next-state cones
  let initArms ← (List.range nR).toArray.mapM fun i => do
    let (_, _, init) := regs[i]!
    `(Lean.Parser.Term.matchAltExpr|
      | ⟨$(quote i), _⟩ => BitVec.ofNat _ $(quote init.toNat))
  let initArms ← finTailArm initArms nR
  let nextArms ← (List.range nR).toArray.mapM fun i => do
    `(Lean.Parser.Term.matchAltExpr|
      | ⟨$(quote i), _⟩ => $(cones[i]!))
  let nextArms ← finTailArm nextArms nR
  -- CdoM form: register slots are cones, latch slots read their memory
  let nextArmsM ← (List.range nR).toArray.mapM fun i => do
    if i < nReg then
      `(Lean.Parser.Term.matchAltExpr|
        | ⟨$(quote i), _⟩ => NextM.cone $(cones[i]!))
    else
      `(Lean.Parser.Term.matchAltExpr|
        | ⟨$(quote i), _⟩ => NextM.latch ⟨$(quote syncIdx[i - nReg]!), by decide⟩ $(cones[i]!))
  let nextArmsM ← finTailArm nextArmsM nR
  let writesArms ← (List.range nM).toArray.mapM fun k => do
    let (wa, wd, we) := memCs[k]!
    `(Lean.Parser.Term.matchAltExpr|
      | ⟨$(quote k), _⟩ => ($wa, $wd, $we))
  -- read slots: memory index and address cone; the width side condition
  -- (`hreads`) is `rfl` slot by slot
  let readsArms ← (List.range nC).toArray.mapM fun c => do
    let (kk, _, _, _, _) := combos[c]!
    `(Lean.Parser.Term.matchAltExpr|
      | ⟨$(quote c), _⟩ => ⟨⟨$(quote kk), by decide⟩, $(comboCs[c]!)⟩)
  let hreadsArms ← (List.range nC).toArray.mapM fun c => do
    `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote c), _⟩ => rfl)
  let readsFn : Term ← if nC == 0 then `(fun c => Fin.elim0 c)
    else `(fun c => match c with $readsArms:matchAlt*)
  let hreadsFn : Term ← if nC == 0 then `(fun c => Fin.elim0 c)
    else `(fun c => match c with $hreadsArms:matchAlt*)
  -- the cone context: registers, inputs, then the read slots (CdoM)
  let ΓAllT : Term ← if hasMem then `(($ΓrT ++ $ΓiT ++ $ΓcT : List Nat))
    else `(($ΓrT ++ $ΓiT : List Nat))
  -- slot names
  let nmArms ← (List.range (nR + nI + nC)).toArray.mapM fun i => do
    let s := if i < nR then (regs[i]!).1
      else if i < nR + nI then (ins[i - nR]!).1
      else (combos[i - nR - nI]!).2.1
    `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote i), _⟩ => $(quote s))
  -- The arms match on the `Fin` PATTERN (`⟨i, _⟩`) with NO catch-all.
  -- Both alternatives were tried and both break the bridge: matching on
  -- `i.val` stops `nm ⟨i, _⟩` from iota-reducing (the pointwise reader
  -- proofs are `rfl` on it), and appending `| _ => ""` defeats the
  -- `simp` that discharges the "n is none of the slots" reader.  The
  -- consequence is a hard slot ceiling: past 15 arms the match compiler
  -- stops enumerating `Fin` literals and reports the tail as a missing
  -- case, so a circuit with ≥ 16 state slots + inputs (the memcached
  -- engine: 13 + 5) cannot be reified yet.  The fix is a name table
  -- that is not a `match` at all (a `List String` with `getD`, whose
  -- lookups reduce by `decide`) — a separate change.
  -- UPDATE (H2d): a final arm `⟨k + N, h⟩` closes the "tail" of the `Fin`
  -- by contradiction with the bound, so past ~16 arms the match compiler
  -- no longer has to (its contradiction search has a fixed fuel of 16,
  -- which is the "Missing cases" ceiling).  The literal arms are
  -- unchanged, so `nm ⟨i, _⟩` still iota-reduces for every slot.
  let nmArms ← finTailArm nmArms (nR + nI + nC)
  elabSync (← `(def $nmId :
      Fin (($ΓAllT).length) → String := fun i =>
    match i with $nmArms:matchAlt*))
  -- the names restricted to registers and inputs (read addresses are
  -- compiled with these) and their agreement with `nm`
  let nm0Id := mkDecl s!"{base}_nm0"
  let nm0EqId := mkDecl s!"{base}_nm0_eq"
  if hasCombo then
    let nm0Arms ← (List.range (nR + nI)).toArray.mapM fun i => do
      let s := if i < nR then (regs[i]!).1 else (ins[i - nR]!).1
      `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote i), _⟩ => $(quote s))
    let nm0Arms ← finTailArm nm0Arms (nR + nI)
    elabSync (← `(def $nm0Id :
        Fin (($ΓrT ++ $ΓiT : List Nat).length) → String := fun i =>
      match i with $nm0Arms:matchAlt*))
    elabSync (← `(theorem $nm0EqId : ∀ i : Fin (($ΓrT ++ $ΓiT : List Nat).length),
        $nm0Id i = $nmId ⟨i.val, by have := i.isLt; simp only [List.length_append] at *; omega⟩ := by
      decide))
  -- the input family from the params
  let inpRhs : Array Term ← (List.range nI).toArray.mapM fun j => do
    let pj : Ident := paramIds.getD j (mkBinder "unreachable")
    if paramIsBool.getD j false then
      -- a Bool signal enters the deep circuit as its 1-bit encoding
      `((Sparkle.Core.Signal.Signal.map
          (fun b => bif b then (1 : BitVec 1) else 0) $pj))
    else
      `(($pj))
  let inpSArms ← (List.range nI).toArray.mapM fun j => do
    `(Lean.Parser.Term.matchAltExpr|
      | ⟨$(quote j), _⟩ => $(inpRhs[j]!))
  -- H3-open: a parent with more than 15 inputs (sha512BlockHW: 25 data inputs + the oracle)
  let inpSArms ← finTailArm inpSArms nI
  -- The input family is a NAMED def: a `fun j => match j with …`
  -- term spliced into several places elaborates a fresh auxiliary
  -- matcher constant at each site, so the same state read appears in
  -- syntactically different forms and abstracts into different
  -- variables (kabstract's keyed matching cannot cross matcher
  -- constants).  One def = one matcher = one form everywhere.
  let inpId := mkDecl s!"{base}_inp"
  if nI == 0 then
    elabSync (← `(def $inpId :
        ∀ j : Fin ($ΓiT : List Nat).length,
          Sparkle.Core.Signal.Signal
            Sparkle.Core.Domain.defaultDomain
            (BitVec (($ΓiT : List Nat).get j)) :=
      fun j => nomatch j))
  else
    elabSync (← `(def $inpId $paramBinders* :
        ∀ j : Fin ($ΓiT : List Nat).length,
          Sparkle.Core.Signal.Signal
            Sparkle.Core.Domain.defaultDomain
            (BitVec (($ΓiT : List Nat).get j)) :=
      fun j => match j with $inpSArms:matchAlt*))
  let inpS : Term ← if nI == 0 then `(($inpId))
    else `(($inpId $appArgs*))
  -- rfl application lemmas: `inp args j = <arm>` for each literal j.
  -- The def's match does not iota-reduce on an OfNat-form scrutinee
  -- and simp cannot rewrite inside a match scrutinee, so residual
  -- `(inp args j).val t` conditions in the bridge are rewritten by
  -- these instead of unfolding the def
  -- the lemmas are stated at the `.val t` level, all the way to the
  -- encoded VALUE (`bif (p.val t) then 1#1 else 0#1` for Bool inputs,
  -- `p.val t` otherwise): a term-level `inp k = Signal.map …` RHS
  -- stops at the map and the split hypotheses' contradictions
  -- (`p.val n = true` vs `¬(inp k).val n = 1`) never connect
  let inpValRhs : Array (Lean.TSyntax `term → Lean.Elab.Command.CommandElabM Term) :=
    (List.range nI).toArray.map fun j tv => do
      let pj : Ident := paramIds.getD j (mkBinder "unreachable")
      if paramIsBool.getD j false then
        `((bif ($pj).val $tv then (1 : BitVec 1) else 0))
      else
        `((($pj).val $tv))
  let inpAtIds : Array Ident ← (List.range nI).toArray.flatMapM fun j => do
    let rhs ← inpValRhs[j]! (← `(tv))
    let atId := mkDecl s!"{base}_inp_at_{j}"
    elabSync (← `(theorem $atId $paramBinders* (tv : Nat) :
      ($inpId $appArgs* $(quote j)).val tv = $rhs := rfl))
    -- the applied index appears in BOTH OfNat-literal and Fin.mk
    -- forms depending on which normalization reached it; cover both
    let atMkId := mkDecl s!"{base}_inp_at_mk_{j}"
    elabSync (← `(theorem $atMkId $paramBinders* (tv : Nat) :
      ($inpId $appArgs* ⟨$(quote j), by decide⟩).val tv = $rhs := rfl))
    pure #[atId, atMkId]
  -- Helper Signal functions called from the body (e.g. a private
  -- `crc32StepSig`) inline on the IR side but stay FOLDED on the
  -- Signal side unless the bridge unfolds them.  Collect the def's
  -- transitive Signal/Circuit-typed dependencies outside the core
  -- namespaces and splice them (preresolved, so private mangled
  -- names hit the environment directly) into the top-level unfold.
  let helperIds : Array Ident ← liftTermElabM do
    let names := Tools.DeepHelpers.helperConsts (← getEnv) declName
    pure <| names.map fun n =>
      -- preresolved constant ident: resolves even for private names
      ⟨Lean.mkCIdentFrom Lean.Syntax.missing n (canonical := true)⟩
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep helpers: {helperIds.map (·.getId)}"
  -- ===== loop nodes: the top `runCircuitH` and every NESTED one =====
  -- The IR flattens nested `circuit do`s into one register list, but the
  -- Signal side keeps one `Signal.loop` per `runCircuitH` node — and
  -- `runCircuitH` evaluates its body TWICE (next-state and output), so a
  -- nested circuit's registers appear twice in the IR (the copies are
  -- identical recurrences).  Each node's slot signature (width, init,
  -- Bool-ness) locates its candidate register blocks in the IR; the
  -- Signal-side proof tries the candidates.
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep STAGE ok: helpers collected"
    -- streamed too: logInfo is buffered until the command ends, so a
    -- hang after this point would otherwise leave no trace
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: helpers collected"
  let (loopNodes, headChain) ← liftTermElabM do
    let env ← getEnv
    -- open a definition's leading lambdas; a `DomainConfig` binder is
    -- instantiated at `defaultDomain` (the statement's domain), the rest
    -- become fvars
    let rec openLams (e : Lean.Expr) (fuel : Nat)
        (k : Lean.Expr → Lean.MetaM (Array LoopNode)) :
        Lean.MetaM (Array LoopNode) := do
      match fuel, e with
      | fuel + 1, .lam n ty b bi =>
        if ty.isConstOf ``Sparkle.Core.Domain.DomainConfig then
          openLams (b.instantiate1
            (Lean.mkConst ``Sparkle.Core.Domain.defaultDomain)) fuel k
        else
          Lean.Meta.withLocalDecl n bi ty fun x => openLams (b.instantiate1 x) fuel k
      | _, _ => k e
    let rec openLams' (e : Lean.Expr) (fuel : Nat)
        (k : Lean.Expr → Lean.MetaM (Array LoopNode × Array Name)) :
        Lean.MetaM (Array LoopNode × Array Name) := do
      match fuel, e with
      | fuel + 1, .lam n ty b bi =>
        if ty.isConstOf ``Sparkle.Core.Domain.DomainConfig then
          openLams' (b.instantiate1
            (Lean.mkConst ``Sparkle.Core.Domain.defaultDomain)) fuel k
        else
          Lean.Meta.withLocalDecl n bi ty fun x => openLams' (b.instantiate1 x) fuel k
      | _, _ => k e
    -- the head application of a body (through lets and outer apps)
    let rec findRC (e : Lean.Expr) (fuel : Nat) : Option Lean.Expr :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        let e := e.headBeta
        match e with
        | .letE _ _ v body _ => findRC (body.instantiate1 v) fuel
        -- `have x := v; body` is NOT a `letE`: it elaborates to
        -- `letFun`, an application of `letFun` whose body is a lambda.
        -- Missing this made the walk stop at the `have` and report
        -- `unknown free variable` downstream instead of finding the
        -- loop — the register-init-from-a-value-parameter defect.
        | _ =>
          if e.getAppFn.isConstOf ``letFun then
            match e.getAppArgs with
            | #[_, _, v, body] => findRC (body.headBeta.instantiate1 v) fuel
            | _ => none
          else
          if e.getAppFn.isConstOf ``Sparkle.Core.runCircuitH then some e
          else match e with
            | .app f _ => findRC f fuel
            | _ => none
    -- every saturated runCircuitH application in a term (DAG-aware)
    let collect (root : Lean.Expr) : Array Lean.Expr := Id.run do
      let mut seen : Std.HashSet Lean.Expr := {}
      let mut acc : Array Lean.Expr := #[]
      let mut work : List Lean.Expr := [root]
      let mut fuel := 200000
      while fuel > 0 do
        fuel := fuel - 1
        match work with
        | [] => break
        | e :: rest =>
          work := rest
          if seen.contains e then continue
          seen := seen.insert e
          if e.isAppOf ``Sparkle.Core.runCircuitH && e.getAppNumArgs ≥ 8 then
            acc := acc.push e
          match e with
          | .app f a => work := f :: a :: work
          | .lam _ t b _ | .forallE _ t b _ => work := t :: b :: work
          | .letE _ t v b _ => work := t :: v :: b :: work
          | .mdata _ b | .proj _ _ b => work := b :: work
          | _ => pure ()
      return acc
    let elemTys (αs : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
      let mut e ← Lean.Meta.whnf αs
      let mut acc := #[]
      for _ in [0:64] do
        match e.getAppFnArgs with
        | (``List.cons, #[_, hd, tl]) =>
          acc := acc.push hd
          e ← Lean.Meta.whnf tl
        | _ => break
      return acc
    -- A closed initial value that is not syntactically `BitVec.ofNat _ lit`
    -- (`BitVec.zero 8`, a named constant `q 1 2`, `decide …`): evaluate it
    -- to a Nat by default-transparency whnf of `toNat`, then have the KERNEL
    -- check `init = BitVec.ofNat w v` / `init = Bool.true|false` by `Eq.refl`
    -- (a throwaway `addDecl`).  The evaluator is not trusted: a wrong value
    -- fails the kernel check and the init is refused.  Free variables and
    -- metavariables are refused (`topFail` names the reason).
    let evalInit (a : Lean.Expr) (isBool : Bool) (w : Nat) : Lean.MetaM (Option Nat) := do
      let a ← Lean.instantiateMVars a
      if a.hasFVar || a.hasMVar || a.hasLevelMVar then return none
      let v? ← try
          if isBool then
            let r ← Lean.Meta.withDefault (Lean.Meta.whnf a)
            match r.getAppFnArgs with
            | (``Bool.true, _) => pure (some 1)
            | (``Bool.false, _) => pure (some 0)
            | _ => pure none
          else
            let r ← Lean.Meta.withDefault (Lean.Meta.whnf (← Lean.Meta.mkAppM ``BitVec.toNat #[a]))
            match r.rawNatLit? with
            | some n => pure (some n)
            | none => Lean.Meta.evalNat r
        catch _ => pure none
      let some v := v? | return none
      let rhs : Lean.Expr := if isBool then
          (if v == 1 then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false)
        else Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit w) (Lean.mkRawNatLit v)
      let ty ← Lean.Meta.inferType a
      let lvl ← Lean.Meta.getLevel ty
      let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [lvl]) ty a rhs
      let pf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [lvl]) ty a
      let ok ← try
          -- synchronous kernel check (`Elab.async` would defer a theorem's
          -- kernel check and the failure would never reach this `catch`)
          Lean.withoutModifyingEnv <| withOptions (fun o => o.setBool `Elab.async false) do
            Lean.addDecl (Lean.Declaration.thmDecl
              { name := `_ved_init_check, levelParams := [], type := eqTy, value := pf })
            pure true
        catch _ => pure false
      return if ok then some v else none
    let initVals (h : Lean.Expr) (isBools : Array Bool) (ws : Array Nat) :
        Lean.MetaM (Option (Array Nat)) := do
      let mut e ← Lean.Meta.whnf h
      let mut acc : Array Nat := #[]
      for j in [0:ws.size] do
        match e.getAppFnArgs with
        | (``Prod.mk, #[_, _, a, rest]) =>
          -- reducible whnf only: default transparency would unfold
          -- `BitVec.ofNat` itself into its `ofFin` body
          let a ← Lean.Meta.whnfR a
          let v? ← match a.getAppFnArgs with
            | (``BitVec.ofNat, #[_, v]) => Lean.Meta.evalNat v
            | (``Bool.true, _) => pure (some 1)
            | (``Bool.false, _) => pure (some 0)
            | _ => pure none
          let v? ← match v? with
            | some v => pure (some v)
            | none => evalInit a isBools[j]! ws[j]!
          match v? with
          | some v => acc := acc.push v
          | none => return none
          e ← Lean.Meta.whnf rest
        | _ => return none
      return some acc
    let nodeOf (rc : Lean.Expr) (isTop : Bool) : Lean.MetaM (Option LoopNode) := do
      let args := rc.getAppArgs
      let αs := args[1]!
      let inits := args[6]!
      if αs.hasLooseBVars || inits.hasLooseBVars then return none
      let tysE ← elemTys αs
      let mut isBool := #[]
      let mut widths := #[]
      let mut tys := #[]
      for ty in tysE do
        if ty.isConstOf ``Bool then
          isBool := isBool.push true; widths := widths.push 1
        else
          let ty' ← Lean.Meta.whnf ty
          match ty'.getAppFnArgs with
          | (``BitVec, #[w]) =>
            match ← Lean.Meta.evalNat w with
            | some n => isBool := isBool.push false; widths := widths.push n
            | none => return none
          | _ => return none
        if ty.hasFVar then
          throwError "#verify_elab_deep: loop element type mentions a local binder: {ty}"
        tys := tys.push (← Lean.PrettyPrinter.delab ty)
      let some inits ← initVals inits isBool widths
        | if isTop && (inits.hasFVar || inits.hasMVar) then
            throwError "#verify_elab_deep: the top-level circuit's initial values depend on a parameter or local variable; they must be closed ({inits})"
          return none
      return some { isBool, widths, inits, tys, isTop }
    let mut nodes : Array LoopNode := #[]
    -- the definition itself: head node = top, the rest nested.  A
    -- SPECIALIZED WRAPPER (`def accK15 d := accK 0x0F#8 d`, the pattern
    -- for circuits with non-Signal value parameters) has no runCircuitH
    -- at its head: follow the head application by delta-unfolding
    -- (arguments substituted, so the inner circuit's `inits` are
    -- closed) and remember the unfolded constants for the proof
    let rec headChain (e : Lean.Expr) (acc : Array Name) (fuel : Nat) :
        Lean.MetaM (Option Lean.Expr × Array Name) := do
      match fuel with
      | 0 => pure (none, acc)
      | fuel + 1 =>
        match findRC e 64 with
        | some rc => pure (some rc, acc)
        | none =>
          let e := e.headBeta
          match e.getAppFn with
          | .const c _ =>
            let base := (privateToUserName? c).getD c
            if (`Sparkle.Core).isPrefixOf base || (`Sparkle.IR).isPrefixOf base then
              pure (none, acc)
            else match ← Lean.Meta.unfoldDefinition? e with
              | some e' => headChain e' (acc.push c) fuel
              | none => pure (none, acc)
          | _ => pure (none, acc)
    let root ← getConstInfo declName
    let mut chain : Array Name := #[]
    if let some val := root.value? then
      -- ANALYSE INSIDE THE SCOPE.  `openLams` opens the definition's
      -- lambdas with `withLocalDecl`, so every expression collected in
      -- the callback may mention those fvars.  Returning them and
      -- calling `nodeOf` afterwards analysed them OUTSIDE their local
      -- context; only validated `LoopNode`s (closed literal widths and
      -- inits, plus delaborated types) may cross the boundary.
      let (ns, ch) ← openLams' val 64 fun body => do
        let (top?, ch) ← headChain body #[] 16
        let all := collect body
        let mut acc : Array LoopNode := #[]
        if let some t := top? then
          if let some n ← nodeOf t true then acc := acc.push n
        for a in all do
          -- the top application itself is collected too: that echo is not a nested node
          if top?.any (· == a) then continue
          if let some n ← nodeOf a false then acc := acc.push n
        pure (acc, ch)
      chain := ch
      nodes := nodes ++ ns
    -- the helpers: every runCircuitH inside is nested
    for hid in helperIds do
      match env.find? hid.getId.eraseMacroScopes with
      | some (.defnInfo v) =>
        let ns ← openLams v.value 64 fun body => do
          let mut acc : Array LoopNode := #[]
          -- a helper unfolded to reach the top (specialized wrapper): its head
          -- application is the top circuit again, not a nested node
          let headRC := if chain.any (fun c => c == hid.getId.eraseMacroScopes || (privateToUserName? c).getD c == hid.getId.eraseMacroScopes)
            then findRC body 64 else none
          for a in collect body do
            if headRC.any (· == a) then continue
            if let some n ← nodeOf a false then acc := acc.push n
          pure acc
        nodes := nodes ++ ns
      | _ => pure ()
    -- dedupe by signature (a helper instantiated twice is one node)
    let mut out : Array LoopNode := #[]
    for n in nodes do
      if out.any (fun m => m.isTop == n.isTop && m.isBool == n.isBool
          && m.widths == n.widths && m.inits == n.inits) then continue
      out := out.push n
    pure (out, chain)
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    for n in loopNodes do
      logInfo m!"#verify_elab_deep loop node (top={n.isTop}): widths {n.widths} inits {n.inits} bool {n.isBool}"
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep STAGE ok: loop nodes discovered"
    -- streamed too: logInfo is buffered until the command ends, so a
    -- hang after this point would otherwise leave no trace
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: loop nodes discovered"
  let some topNode := loopNodes.find? (·.isTop)
    | throwError "#verify_elab_deep: could not locate the top-level runCircuitH (register types / initial values must be closed literals)"
  -- the top application itself (an echo) is already excluded from the nested nodes at discovery;
  -- a nested node with the top's own signature is a genuine inner circuit
  let nestedNodes := loopNodes.filter fun n => !n.isTop
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome && !headChain.isEmpty then
    logInfo m!"#verify_elab_deep head chain: {headChain}"
  -- candidate register blocks of a node: contiguous IR registers whose
  -- (width, init) signature matches slot for slot
  let blocksFor (n : LoopNode) : List Nat :=
    let k := n.widths.size
    (List.range (nR + 1 - k)).filter fun s =>
      (List.range k).all fun j =>
        regWs[s + j]! == n.widths[j]! &&
        (regs[s + j]!).2.2.toNat == n.inits[j]!
  let sigOk (n : LoopNode) (idx : Array Nat) : Bool :=
    idx.size == n.widths.size &&
      (List.range idx.size).all fun j =>
        regWs[idx[j]!]! == n.widths[j]! && (regs[idx[j]!]!).2.2.toNat == n.inits[j]!
  -- H2d: the top circuit's registers are not always one contiguous IR block: the registers of a
  -- NESTED circuit created in between (a parser evaluated lazily inside the `circuit do`) sit in the
  -- middle of them.  Besides the contiguous blocks, the candidates are the registers LEFT OVER when
  -- one contiguous block of each nested node is taken out (in IR order, signature-checked).
  let topBlocks : List (Array Nat) := Id.run do
    let contig := (blocksFor topNode).map fun b => (Array.range topNode.widths.size).map (b + ·)
    let mut picks : List (List (Nat × Nat)) := [[]]   -- (start, size) of the removed nested blocks
    for n in nestedNodes do
      let mut next : List (List (Nat × Nat)) := []
      for pk in picks do
        for b in blocksFor n do
          if pk.all (fun (s, k) => b + n.widths.size ≤ s || s + k ≤ b) then
            next := next ++ [pk ++ [(b, n.widths.size)]]
      picks := (next.take 64)
    let mut out := contig
    unless nestedNodes.isEmpty do
      for pk in picks do
        let rest := ((Array.range nR).filter fun i => !pk.any fun (s, k) => s ≤ i && i < s + k)
        if rest.size == topNode.widths.size && sigOk topNode rest && !out.contains rest then
          out := out ++ [rest]
    return out
  if topBlocks.isEmpty then
    throwError "#verify_elab_deep: no IR register block matches the top-level circuit's registers {topNode.widths} / {topNode.inits} (IR registers {regWs} / {(List.range nR).map fun i => (regs[i]!).2.2.toNat})"
  -- fidelity quoting (see the FIDELITY comment below)
  let quoteIR (e : Sparkle.IR.AST.Expr) : CommandElabM Term := do
    match Lean.Parser.runParserCategory (← getEnv) `term
        (toString (repr e)) with
    | .ok stx => pure ⟨stx⟩
    | .error err => throwError "#verify_elab_deep: fidelity quote: {err}"
  if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
    logInfo m!"#verify_elab_deep STAGE ok: pre-port setup (nm, inp, cones)"
    -- streamed too: logInfo is buffered until the command ends, so a
    -- hang after this point would otherwise leave no trace
    deepTrace fun _ => s!"#verify_elab_deep STAGE ok: pre-port setup (nm, inp, cones)"
  -- ================= SHARED ROUTE (cone sharing; behind SPARKLE_DEEP_SHARE=1) =================
  -- v1 scope: memory-free, single-port, no nested loops.  Mirrors
  -- Tests/Verification/ConeSharingProto.lean / ConeSharingReplay.lean:
  -- the reification is a `CdoW` whose wire slots are the wires read more
  -- than once, every cone is one definition deep, and the trace proof is
  -- the linear recipe (`signal_lets` + wire equations as hypotheses).
  -- The shared route lives in its own `let rec` closure.  MEASURED
  -- 2026-09-19: `compilation (LCNF base)` is superlinear in a function's
  -- body size, and with this block inline `#verify_elab_deep` cost 598 s
  -- of LCNF time on its own (elaboration of the whole module: 1.1 s).
  -- Splitting it out is a pure restructuring — same code, same order,
  -- same obligations.
  let rec sharedRoute : Unit → CommandElabM Unit := fun _ => do
      -- every generated declaration of this route elaborates under the trace
      -- theorem's heartbeat limit: a per-wire `rfl` lemma on 16-bit cones
      -- exceeded the 200 000 default on crc16 (logged, not thrown — the
      -- downstream failure surfaced as "closers exhausted")
      let elabSyncS (c : Lean.TSyntax `command) : CommandElabM Unit := do
        -- per-declaration markers for the memory/time studies (TODO C3): name,
        -- monotonic ms and this process's RSS before and after, into the
        -- SPARKLE_DEEP_TRACE file; nothing is computed when tracing is off
        let traceOn := (← IO.getEnv "SPARKLE_DEEP_TRACE").isSome
        let declName : String := match c.raw.find? (·.isIdent) with
          | some s => s.getId.toString | none => "?"
        let rssKb : IO Nat := do
          let st ← IO.FS.readFile "/proc/self/status"
          let v := ((st.splitOn "\n").findSome? fun l =>
            if l.startsWith "VmRSS:" then some (((l.drop 6).trimAscii.toString.replace " kB" "").replace "\t" "") else none).getD "0"
          return v.trimAscii.toString.toNat!
        let r0 ← if traceOn then rssKb else pure 0
        deepTrace fun _ => s!"#verify_elab_deep DECL {declName} begin rss_kb={r0}"
        elabSync (← `(set_option maxHeartbeats 1600000 in $c:command))
        let r1 ← if traceOn then rssKb else pure 0
        deepTrace fun _ => s!"#verify_elab_deep DECL {declName} end rss_kb={r1}"
      if hasMem || hasCombo then
        throwError "#verify_elab_deep (shared route): memories are not supported yet (v1 is memory-free)"
      if outPorts.length != 1 then
        throwError "#verify_elab_deep (shared route): single-port circuits only (v1; {outPorts.length} ports)"
      let (proj?, isBoolOut) := portMeta.head!
      if isBoolOut then
        throwError "#verify_elab_deep (shared route): Bool-typed outputs are not supported yet (v1)"
      if !nestedNodes.isEmpty then
        throwError "#verify_elab_deep (shared route): nested circuit-do loops are not supported yet (v1)"
      let bodyO := deepOrderBody m.body
      -- shared wires: defined by a non-alias assign and read at least twice
      -- (alias reads do not count — an alias is naming, not a use)
      -- an alias is naming, not a use: a bare reference, or the elaborator's
      -- full-width slice of a slot (`slice (ref r) (w-1) 0` with `w` r's
      -- width — printed as the bare name and dropped by the reparse)
      let isAlias : Sparkle.IR.AST.Expr → Bool := fun e => match e with
        | .ref _ => true
        | .slice (.ref r) hi 0 => hi + 1 == wt.getD r 0
        | _ => false
      let mut cnt : Std.HashMap String Nat := {}
      for st in bodyO do
        match st with
        | .assign _ r => if !isAlias r then for n in Sparkle.IR.Reorder.refsOf r do cnt := cnt.insert n (cnt.getD n 0 + 1)
        | .register _ _ _ input _ => for n in Sparkle.IR.Reorder.refsOf input do cnt := cnt.insert n (cnt.getD n 0 + 1)
        | _ => pure ()
      let shared : List String := bodyO.filterMap fun st => match st with
        | .assign l r => if !isAlias r && cnt.getD l 0 ≥ 2 then some l else none
        | _ => none
      let nW := shared.length
      let regNs : List String := regs.map (·.1)
      let inNs : List String := ins.map (·.1)
      let slotNames : List String := regNs ++ inNs ++ shared
      let stopS : Std.HashMap String Bool := slotNames.foldl (fun h x => h.insert x true) {}
      let slotS : String → Option Nat := fun s => slotNames.idxOf? s
      let coneOf2 (stop : Std.HashMap String Bool) (e : Sparkle.IR.AST.Expr) (what : String) :
          CommandElabM (Sparkle.IR.AST.Expr × Sparkle.IR.AST.Expr) := do
        match Tools.ConeFold.inlineConeT dm stop 10000 e with
        | .ok c => pure (c, Tools.ConeFold.resolveSlicesT wt 10000 c)
        | .error err => throwError "#verify_elab_deep (shared route): cone of {what}: {err}"
      let regCones2 ← regs.mapM fun (n, input, _) => coneOf2 stopS input n
      -- a wire's own cone inlines ITS definition: its stop set excludes the wire
      let wireCones2 ← shared.mapM fun w => coneOf2 (stopS.erase w) (.ref w) w
      let (portName, wOut) := outPorts.head!
      let outCone2 ← coneOf2 stopS (.ref portName) portName
      let regConesIR := regCones2.map (·.2)
      let wireConesIR := wireCones2.map (·.2)
      let outConeIR := outCone2.2
      let regCs ← regConesIR.mapM (toCExpr slotS)
      let wireCs ← wireConesIR.mapM (toCExpr slotS)
      let outC ← toCExpr slotS outConeIR
      let wireWs : List Nat := shared.map fun w => wt.getD w 0
      deepTrace fun _ => s!"#verify_elab_deep STAGE shared: {nW} shared wires {shared}; cones reg={regConesIR.map fun c => (repr c).pretty.length} wires={wireConesIR.map fun c => (repr c).pretty.length} out={(repr outConeIR).pretty.length}"
      -- ---- names / contexts ----
      let wireWsT : Array Term := wireWs.toArray.map fun w => quote w
      let ΓwT : Term ← `(([$wireWsT,*] : List Nat))
      let ΓAllS : Term ← `((($ΓrT ++ $ΓiT) ++ $ΓwT : List Nat))
      let snmLId := mkDecl s!"{base}_snmL"
      let snmId := mkDecl s!"{base}_snm"
      let sdeepId := mkDecl s!"{base}_sdeep"
      let wlId := mkDecl s!"{base}_swl"
      let wlOkId := mkDecl s!"{base}_swlOk"
      let nameTs : Array Term := slotNames.toArray.map fun n => quote n
      elabSyncS (← `(def $snmLId : List String := [$nameTs,*]))
      elabSyncS (← `(def $snmId : Fin ($ΓAllS).length → String := fun i => ($snmLId).getD i.val ""))
      -- F2: the name table's injectivity ONCE, by KERNEL decide (Fin × Fin over a
      -- literal list of string literals); it is the side condition of
      -- `CdoW.elab_general` in the trace AND the replay's `hinj`
      let hinjId := mkDecl s!"{base}_sdeep_hinj"
      elabSyncS (← `(theorem $hinjId : ∀ a b : Fin ($ΓAllS).length, $snmId a = $snmId b → a = b := by decide))
      -- ---- the CdoW ----
      let sigTs : Array Term ← (List.range nW).toArray.mapM fun k => do
        `((⟨$(quote wireWs[k]!), $(wireCs[k]!)⟩ : Σ w : Nat, CExpr $ΓAllS w))
      elabSyncS (← `(def $wlId : List (Σ w : Nat, CExpr $ΓAllS w) := [$sigTs,*]))
      elabSyncS (← `(theorem $wlOkId : ∀ j : Fin ($ΓwT).length,
          (($wlId).getD j.val ⟨0, CExpr.const 0 0⟩).1 = ($ΓwT).get j := by decide))
      let snextArms ← (List.range nR).toArray.mapM fun i => do
        `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote i), _⟩ => $(regCs[i]!))
      let snextArms ← finTailArm snextArms nR
      elabSyncS (← `(def $sdeepId : CdoW $ΓrT $ΓiT $ΓwT $(quote wOut) where
        inits := fun i => match i with $initArms:matchAlt*
        wires := fun j => ($wlOkId j) ▸ (($wlId).getD j.val ⟨0, CExpr.const 0 0⟩).2
        next := fun i => match i with $snextArms:matchAlt*
        out := $outC))
      -- ---- readers (registers, wires), their equations, the output ----
      let sId := mkBinder "s"
      let inpFam : Term ← `((fun t j => (($inpS) j).val t))
      let rdIdsS : Array Ident := (List.range nR).toArray.map fun i => mkDecl s!"{base}_sdeep_rd{i}"
      let rwIdsS : Array Ident := (List.range nW).toArray.map fun k => mkDecl s!"{base}_sdeep_rw{k}"
      let ρSId := mkDecl s!"{base}_sdeep_rho"
      for i in List.range nR do
        let rdId := rdIdsS[i]!
        elabSyncS (← `(def $rdId $paramBinders* ($sId : Nat) : BitVec $(quote regWs[i]!) :=
          CdoW.stateAt $sdeepId $inpFam $sId ⟨$(quote i), by decide⟩))
      elabSyncS (← `(def $ρSId $paramBinders* ($sId : Nat) : CEnv ($ΓrT ++ $ΓiT) :=
        CEnv.join (CdoW.stateAt $sdeepId $inpFam $sId) (fun j => (($inpS) j).val $sId)))
      for k in List.range nW do
        let rwId := rwIdsS[k]!
        elabSyncS (← `(def $rwId $paramBinders* ($sId : Nat) : BitVec $(quote wireWs[k]!) :=
          CdoW.wenv $sdeepId ($ρSId $appArgs* $sId) ⟨$(quote k), by decide⟩))
      let shallowS (tv : Term) (e : Sparkle.IR.AST.Expr) : CommandElabM Term :=
        toShallow slotS nR nI
          (fun i => do let rdId : Ident := rdIdsS[i]!; `(($rdId $appArgs* $tv)))
          (fun j => inpValRhs[j]! tv)
          (fun k => do let rwId : Ident := rwIdsS[k]!; `(($rwId $appArgs* $tv))) e
      let rwEqIds : Array Ident := (List.range nW).toArray.map fun k => mkDecl s!"{base}_sdeep_rw{k}_eq"
      for k in List.range nW do
        let rhs ← shallowS (← `($sId)) wireConesIR[k]!
        elabSyncS (← `(theorem $(rwEqIds[k]!) $paramBinders* ($sId : Nat) :
          $(rwIdsS[k]!) $appArgs* $sId = $rhs := rfl))
      let rdZeroS : Array Ident := (List.range nR).toArray.map fun i => mkDecl s!"{base}_sdeep_rd{i}_zero"
      let rdSuccS : Array Ident := (List.range nR).toArray.map fun i => mkDecl s!"{base}_sdeep_rd{i}_succ"
      for i in List.range nR do
        let (_, _, init) := regs[i]!
        elabSyncS (← `(theorem $(rdZeroS[i]!) $paramBinders* :
          $(rdIdsS[i]!) $appArgs* 0 = BitVec.ofNat $(quote regWs[i]!) $(quote init.toNat) := rfl))
        let rhs ← shallowS (← `($sId)) regConesIR[i]!
        elabSyncS (← `(theorem $(rdSuccS[i]!) $paramBinders* ($sId : Nat) :
          $(rdIdsS[i]!) $appArgs* ($sId + 1) = $rhs := rfl))
      let outSId := mkDecl s!"{base}_sdeep_outS"
      let outRhs ← shallowS (← `($sId)) outConeIR
      elabSyncS (← `(theorem $outSId $paramBinders* ($sId : Nat) :
          (CdoW.outSig $sdeepId $inpS).val $sId = $outRhs := by
        show CExpr.denote _ _ = _
        rw [CdoW.stateSig_eq]
        rfl))
      deepTrace fun _ => s!"#verify_elab_deep STAGE shared: readers + equations emitted"
      -- ---- the trace theorem (linear recipe) ----
      let thId := mkDecl s!"{base}_sdeep_trace"
      let declIdent : Ident := mkIdent declName
      -- struct outputs project their field; the def unfolds through its first
      -- equation (a plain `simp only [f]` would reduce past the projection)
      let lhsSig : Term ← match proj? with
        | some pj => `(($pj ($declIdent $appArgs*)))
        | none => `(($declIdent $appArgs*))
      let eq1Id : Ident := mkIdent (declName ++ `eq_1)
      let unfoldTac : Lean.TSyntax `tactic ← match proj? with
        | some _ => `(tactic| rw [$eq1Id:ident])
        | none => `(tactic| simp -zeta only [$declIdent:ident, $[$helperIds:ident],*])
      let chainUnfoldS : Array (Lean.TSyntax `tactic) ← headChain.mapM fun c => do
        let eqId : Ident := mkIdent (c ++ `eq_1)
        `(tactic| rw [$eqId:ident])
      let projRwS : Lean.TSyntax `tactic ← match proj? with
        | some pj => `(tactic| erw [runCircuitH_proj_eq $pj])
        | none => `(tactic| erw [runCircuitH_eq])
      let outUnfoldS : Array Term := match proj? with
        | some pj => #[(⟨pj.raw⟩ : Term)]
        | none => #[]
      -- one NON-EMPTY splice: an empty tactic-array splice between two tactics
      -- silently dropped the remainder of the script (measured: the goal was
      -- left exactly as after the unfold, with no error from any later tactic)
      let headTacs : Array (Lean.TSyntax `tactic) := #[unfoldTac] ++ chainUnfoldS ++ #[projRwS]
      let goalDump : Lean.TSyntax `tactic ← if (← IO.getEnv "SPARKLE_DEEP_GOALS").isSome
        then `(tactic| trace_state) else `(tactic| skip)
      -- with goal dumps on, run the closer bare so its own diagnosis surfaces
      let stepCloser : Lean.TSyntax `tactic ← if (← IO.getEnv "SPARKLE_DEEP_GOALS").isSome
        then `(tactic| all_goals bv_decide)
        else `(tactic| all_goals (first | bv_decide | fail "#verify_elab_deep (shared route): step case closers exhausted"))
      let helperTs : Array Term := helperIds.map fun i => (⟨i.raw⟩ : Term)
      -- lemma lists as QUOTATIONS: identifiers inside a quotation are resolved
      -- in this file's scope (Sparkle.Core… open); a runtime `mkIdent` resolves
      -- in the CALLER's scope, which need not open those namespaces — measured
      -- on crc16 ("Unknown identifier packRegister/mkHolds" aborted the simp)
      let sigvalSet : Array Term := #[← `(sigval_add), ← `(sigval_sub), ← `(sigval_mul), ← `(sigval_and), ← `(sigval_or), ← `(sigval_xor), ← `(sigval_shl), ← `(sigval_shr), ← `(sigval_append), ← `(sigval_add_c), ← `(sigval_sub_c), ← `(sigval_mul_c), ← `(sigval_and_c), ← `(sigval_or_c), ← `(sigval_xor_c), ← `(sigval_shl_c), ← `(sigval_shr_c), ← `(sigval_append_c), ← `(sigval_c_add), ← `(sigval_c_sub), ← `(sigval_c_mul), ← `(sigval_c_and), ← `(sigval_c_or), ← `(sigval_c_xor), ← `(sigval_c_shl), ← `(sigval_c_shr), ← `(sigval_c_append), ← `(sigval_and_b), ← `(sigval_or_b), ← `(sigval_xor_b), ← `(sigval_not), ← `(sigval_not_b), ← `(sigval_neg), ← `(sigval_mux), ← `(sigval_beq), ← `(sigval_pure)]
      let plumbing : Array Term := #[← `(packRegister), ← `(Signal.register), ← `(Signal.memStep), ← `(Circuit.next), ← `(Circuit.pure'), ← `(Circuit.bind), ← `(mkHolds), ← `(Signal.map), ← `(Signal.mux), ← `(bundle2), ← `(Signal.pure), ← `(Functor.map), ← `(Seq.seq), ← `(Signal.ap), ← `(Signal.seq)]
      let retTyS : Term ← liftTermElabM (Lean.PrettyPrinter.delab retTy)
      let topTys := topNode.tys
      -- the register pack at time tv: (rd0, (rd1, … ()))
      let packAt (tv : Term) : CommandElabM Term := do
        let mut acc : Term ← `(())
        for j in (List.range nR).reverse do
          let rdId : Ident := rdIdsS[j]!
          let slot ← `($rdId $appArgs* $tv)
          let slot ← if topNode.isBool[j]! then `(($slot == 1#1)) else pure slot
          acc ← `(($slot, $acc))
        pure acc
      let uId := mkBinder "u"; let mId := mkBinder "m"; let LId := mkBinder "L"; let hLId := mkBinder "hL"
      let hLtId := mkBinder "hLt"; let preId := mkBinder "pre"; let hpreId := mkBinder "hpre"
      let packU ← packAt (← `($uId)); let packS ← packAt (← `($sId))
      let fIdsM : Array Ident := (List.range nW).toArray.map fun k => mkBinder s!"fm{k}"
      let fIdsT : Array Ident := (List.range nW).toArray.map fun k => mkBinder s!"ft{k}"
      let hpreApp : Term ← `($hpreId $mId (Nat.lt_succ_self $mId))
      let inpAtTs : Array Term := inpAtIds.map fun i => (⟨i.raw⟩ : Term)
      let extrasM : Array Term := #[hpreApp, ← `(mkRegList)] ++ helperTs ++ outUnfoldS
      let postM : Array Term := plumbing ++ outUnfoldS ++ sigvalSet ++ inpAtTs ++ #[hpreApp]
      let rdSuccRws : Array (Lean.TSyntax `tactic) ← rdSuccS.mapM fun r => `(tactic| all_goals (try rw [$r:ident]))
      -- the wire equations as hypotheses, under `all_goals`: when an earlier
      -- simp already closed the goal (crc16's output IS its register once the
      -- full-width slice alias is inlined), a bare `have` raises "No goals to
      -- be solved" AFTER the proof is complete — the term is sorry-free, the
      -- audit passes, and the build still fails (measured 2026-09-14)
      let wireHypsM : Array (Lean.TSyntax `tactic) ← (List.range nW).toArray.mapM fun k => do
        let fId : Ident := fIdsM[k]!; let eqId : Ident := rwEqIds[k]!
        `(tactic| all_goals (have $fId:ident := $eqId $appArgs* $mId))
      let wireHypsT : Array (Lean.TSyntax `tactic) ← (List.range nW).toArray.mapM fun k => do
        let fId : Ident := fIdsT[k]!; let eqId : Ident := rwEqIds[k]!
        `(tactic| all_goals (have $fId:ident := $eqId $appArgs* t))
      -- KERNEL cost of bv_decide's reflection proof: each hypothesis is closed by a
      -- defeq `eval atoms E ≡ hyp`.  The IR atoms `rw{k} args m` / `rd{i} args m` are
      -- DEFINITIONS of large height, so the kernel's lazy delta unfolds them (the
      -- whole symbolic `CdoW.wenv`/`stateAt` evaluation) while matching — measured on
      -- crc16 (2026-09-21): the 16 IR-side wire equations cost ~1 s each in the kernel,
      -- the DSL-side ones (atoms are fvars) ~0.  Generalizing the atoms to variables
      -- first (no equation kept, so bv_decide never sees the definitions) removes it;
      -- `sparkle_opaque`, not `generalize`, because the latter's abstraction is
      -- beta-reduced away by `instantiateMVars` before the kernel sees the proof.
      let genAtomsAt (tv : Term) (tag : String) : CommandElabM (Array (Lean.TSyntax `tactic)) := do
        let mut acc : Array (Lean.TSyntax `tactic) := #[]
        for k in List.range nW do
          let rwId : Ident := rwIdsS[k]!; let aId := mkBinder s!"aw{k}{tag}"
          acc := acc.push (← `(tactic| all_goals (try sparkle_opaque ($rwId $appArgs* $tv) => $aId:ident)))
        for i in List.range nR do
          let rdId : Ident := rdIdsS[i]!; let aId := mkBinder s!"ar{i}{tag}"
          acc := acc.push (← `(tactic| all_goals (try sparkle_opaque ($rdId $appArgs* $tv) => $aId:ident)))
        pure acc
      let genAtomsM ← genAtomsAt (← `($mId)) "m"
      let genAtomsT ← genAtomsAt (← `(t)) "t"
      let genBvT : Array (Lean.TSyntax `tactic) := genAtomsT ++ #[← `(tactic| bv_decide)]
      let extrasT : Array Term := #[(⟨hLtId.raw⟩ : Term)] ++ helperTs ++ outUnfoldS
      let postT : Array Term := outUnfoldS ++ sigvalSet ++ inpAtTs
      let preOutT : Array Term := #[← `(outFOf)] ++ plumbing ++ outUnfoldS ++ #[(⟨hLtId.raw⟩ : Term)]
      let outA : Array (Lean.TSyntax `tactic) := #[
        ← `(tactic| simp -zeta only [$[$preOutT:term],*]),
        goalDump,
        ← `(tactic| signal_lets t [$[$extrasT:term],*]),
        ← `(tactic| all_goals (try simp only [$[$postT:term],*]))]
        ++ wireHypsT ++ genAtomsT ++ #[← `(tactic| all_goals bv_decide)]
      let outB : Array (Lean.TSyntax `tactic) := #[
        ← `(tactic| simp only [$[$preOutT:term],*]),
        goalDump,
        ← `(tactic| all_goals (try simp only [$[$postT:term],*]))]
        ++ wireHypsT ++ #[← `(tactic| all_goals (first | rfl | ($[$genBvT:tactic]*) | fail "#verify_elab_deep (shared route): output closers exhausted"))]
      let irSt : Term ← `(CdoW.irState $sdeepId $snmId $inpFam t)
      let ρnT : Term ← `(natJoin $irSt (fun j => ((($inpS) j).val t).toNat))
      let thmCmd ← `(theorem $thId $paramBinders* (t : Nat) :
          (($lhsSig).val t).toNat
            = (Sparkle.IR.Semantics.evalExpr (weOfC $snmId (fun k => ($ΓAllS).get k))
                (envOfC $snmId (natJoin $ρnT (CdoW.irWires $sdeepId $snmId $ρnT)))
                (CExpr.compile $snmId (CdoW.out $sdeepId))).getD 0 := by
        rw [← CdoW.elab_general $sdeepId $snmId $hinjId $inpS t]
        refine congrArg BitVec.toNat ?_
        $[$headTacs:tactic]*
        simp -zeta only [outFOf, mkHolds, Signal.map, $[$outUnfoldS:term],*]
        gen_loop $hLId : Signal.loop (loopFOf
          (dom := Sparkle.Core.Domain.defaultDomain)
          (αs := [$topTys,*]) (ρ := $retTyS) _ _) = $LId
        have $hLtId : ∀ ($uId : Nat), ($LId).val $uId = $packU := by
          intro $uId:ident
          rw [← $hLId:ident]
          refine loop_trace_at _ (fun $sId => $packS) ?_ $uId
          intro $uId:ident $preId:ident $hpreId:ident
          cases $uId:ident with
          | zero =>
            simp -zeta [loopFOf, packRegister, Signal.register, Signal.memStep, Circuit.next,
              Circuit.pure', Circuit.bind, mkHolds, Signal.map, Signal.mux, bundle2, Signal.pure,
              Functor.map, Seq.seq, Signal.ap, Signal.seq, $[$inpAtTs:term],*]
            all_goals (try simp only [$[$rdZeroS:ident],*])
            all_goals (first | rfl | bv_decide | (simp; done) | fail "#verify_elab_deep (shared route): zero case closers exhausted")
          | succ $mId =>
            simp -zeta only [loopFOf, packRegister, Signal.register, Signal.memStep, Circuit.next,
              Circuit.pure', Circuit.bind, mkHolds, Signal.map, Signal.mux, bundle2, Signal.pure,
              Functor.map, Seq.seq, Signal.ap, Signal.seq, $hpreApp:term]
            signal_lets $mId [$[$extrasM:term],*]
            $goalDump:tactic
            all_goals (try simp only [$[$postM:term],*])
            -- the reader equations `rd{i}_succ` are proven by `rfl`, so `simp only`
            -- would use them as DEFINITIONAL rewrites (no proof term, an `id`
            -- ascription) and the kernel re-derives the whole `CdoW.stateAt`
            -- unfolding at every use site (measured on crc16, 2026-09-21: 6.1 s
            -- and +0.31 GB per re-derivation, ~22 s of the trace theorem's kernel
            -- time).  `rw` rewrites WITH the theorem, which the kernel checked once.
            $[$rdSuccRws:tactic]*
            $[$wireHypsM:tactic]*
            all_goals (try simp only [Prod.mk.injEq, and_true])
            all_goals (try (rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩))
            $goalDump:tactic
            $[$genAtomsM:tactic]*
            $goalDump:tactic
            $stepCloser:tactic
        rw [$outSId:ident]
        -- OUTPUT half, two recipes.  (A) zeta OFF + signal_lets: linear when the
        -- output chain re-uses wires (shareX).  It fails when the register
        -- `match` cannot reduce with zeta off (the pack sits behind mkRegList's
        -- own lets — crc16), so (B) zeta ON without extraction: the next-chain
        -- expands only LINEARLY when no helper body is unfolded, and the output
        -- of such circuits is small (a register read).
        first
          | ($[$outA:tactic]*)
          | ($[$outB:tactic]*))
      if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
        logInfo m!"{thmCmd}"
      deepTrace fun _ => s!"#verify_elab_deep STAGE shared: trace theorem begin"
      elabSyncS (← `(set_option maxHeartbeats 1600000 in $thmCmd:command))
      -- audit: the theorem must exist, with no sorryAx
      let full ← liftCoreM <| Lean.resolveGlobalConstNoOverload thId
      let axs ← liftCoreM <| Lean.collectAxioms full
      if axs.contains ``sorryAx then
        throwError "#verify_elab_deep (shared route) {declName}: generated proof {thId.getId} FAILED (sorryAx) — see the errors above"
      -- ================= SHARED ROUTE, stage 2: the IR replay =================
      -- Mirrors Tests/Verification/ConeSharingReplay.lean, generically.
      let rec sharedReplay : Unit → CommandElabM (Ident × Array (Ident × String)) := fun _ => do
        deepTrace fun _ => s!"#verify_elab_deep STAGE shared: replay begin"
        let P (x : String) : Ident := mkDecl s!"{base}_sdeep_{x}"
        let bodyId := P "body"; let weMId := P "weM"; let wtLId := P "wtL"; let wtMId := P "wtM"
        let stopLId := P "stopL"; let stopAtMId := P "stopAtM"; let dmId := P "dm"
        let stopLwId := P "stopLw"; let stopAtMwId := P "stopAtMw"
        -- constants
        liftCoreM <| addAndCompile <| .defnDecl {
          name := bodyId.getId, levelParams := []
          type := mkApp (mkConst ``List [levelZero]) (mkConst ``Sparkle.IR.AST.Stmt)
          value := toExpr bodyO, hints := .abbrev, safety := .safe }
        liftCoreM <| Lean.enableRealizationsForConst bodyId.getId
        let weBody ← do
          let mut acc ← `((0 : Nat))
          for (n, w) in wt.toList do
            acc ← `(if n == $(quote n) then $(quote w) else $acc)
          pure acc
        elabSyncS (← `(def $weMId : Sparkle.IR.Semantics.WEnv := fun n => $weBody))
        liftCoreM <| addAndCompile <| .defnDecl {
          name := wtLId.getId, levelParams := []
          type := mkApp (mkConst ``List [levelZero])
            (mkApp2 (mkConst ``Prod [levelZero, levelZero]) (mkConst ``String) (mkConst ``Nat))
          value := toExpr wt.toList, hints := .abbrev, safety := .safe }
        liftCoreM <| Lean.enableRealizationsForConst wtLId.getId
        elabSyncS (← `(def $wtMId : Std.HashMap String Nat :=
          ($wtLId).foldl (fun m p => m.insert p.1 p.2) {}))
        -- F2: the width-table fact ONCE, by KERNEL decide (list-shaped: the
        -- table is a literal association list, `weM` an if-chain), instead of
        -- one native_decide per settled/step lemma (6 sites per body on shareX4)
        let hwtId := P "hwt"
        elabSyncS (← `(theorem $hwtId : ∀ p ∈ $wtLId, $weMId p.1 = p.2 := by decide))
        -- F2: the slot-width fact ONCE (kernel decide) — it was a native_decide
        -- `have` inside both `seed_bounded` and `envSt_bounded`
        let hagKId := P "hagK"
        elabSyncS (← `(theorem $hagKId : ∀ k : Fin ($ΓAllS).length, $weMId ($snmId k) = ($ΓAllS).get k := by decide))
        elabSyncS (← `(def $stopLId : List String := [$nameTs,*]))
        elabSyncS (← `(def $stopAtMId : Std.HashMap String Bool := Tools.ConeFold.stopOfL $stopLId))
        elabSyncS (← `(def $stopLwId (w : String) : List String := ($stopLId).erase w))
        elabSyncS (← `(def $stopAtMwId (w : String) : Std.HashMap String Bool :=
          Tools.ConeFold.stopOfL ($stopLwId w)))
        elabSyncS (← `(def $dmId : Sparkle.IR.Optimize.DefMap := Sparkle.IR.Optimize.buildDefMap $bodyId))
        let addExprC (id : Ident) (e : Sparkle.IR.AST.Expr) : CommandElabM Unit := do
          liftCoreM <| addAndCompile <| .defnDecl {
            name := id.getId, levelParams := []
            type := mkConst ``Sparkle.IR.AST.Expr
            value := toExpr e, hints := .abbrev, safety := .safe }
          liftCoreM <| Lean.enableRealizationsForConst id.getId
        let craw (x : String) : Ident := P s!"coneRaw_{x}"
        let cres (x : String) : Ident := P s!"cone_{x}"
        let defCone (x : String) : CommandElabM Unit := do
          let rid := craw x; let cid := cres x
          elabSyncS (← `(def $cid : Sparkle.IR.AST.Expr := Tools.ConeFold.resolveSlicesT $wtMId 10000 $rid))
        for i in List.range nR do
          addExprC (craw s!"r{i}") regCones2[i]!.1; defCone s!"r{i}"
        for k in List.range nW do
          addExprC (craw s!"w{k}") wireCones2[k]!.1; defCone s!"w{k}"
        addExprC (craw "out") outCone2.1; defCone "out"
        let weCT : Term ← `(weOfC $snmId (fun k => ($ΓAllS).get k))
        -- G1 glue per slot
        let hagId := P "hag"
        elabSyncS (← `(theorem $hagId : ∀ n ∈ $stopLId, $weCT n = $weMId n := by decide))
        -- F2 (G1 glue): the four obligations of `g1_shared` by the KERNEL.
        -- MEASURED 2026-09-20 on shareX4 slot 3 / crc16 slot 15: `concatNorm`,
        -- `noSingle`, `CExpr.compile` and the CdoW slot cone all reduce in the
        -- kernel as they are (axioms: propext / none), so nothing new is
        -- implemented — `hres` is the cone constant's definition (`rfl`),
        -- `hinl` is the per-slot kernel theorem the replay also uses (emitted
        -- here, before the glue; the replay skips re-emitting it), and
        -- `hnorm`/`hns` are `decide` after rewriting the cone to the
        -- structural resolver (`resolveSlicesT_list`).  21 / 2 / 1 / 0 ms per
        -- slot against 4-6 / 1 ms for `native_decide`; standard axioms.
        let hresL (x : String) : Ident := P s!"hresL_{x}"
        let hinlOrigOf (x : String) (stopLT : Term) (rootT : Term) : CommandElabM Ident := do
          let id := P s!"hinl_{x}"
          elabSyncS (← `(theorem $(hresL x) : $(cres x)
              = Tools.ConeFold.resolveSlicesS (Tools.ConeFold.assocGetR $wtLId) 10000 $(craw x) :=
            Tools.ConeFold.resolveSlicesT_list $wtLId 10000 $(craw x)))
          -- F2 step 11: the original side's `widthOk` for `rtBridgeK_eval`, once per
          -- slot (body-independent), kernel `decide` through the resolver rewrite
          elabSyncS (← `(theorem $(P s!"wokO_{x}") :
              Tools.ConeFold.widthOk $weMId (Tools.ConeFold.rtNorm $weMId $(cres x)) = true := by
            rw [$(hresL x):ident]; decide))
          elabSyncS (← `(theorem $id :
              Tools.ConeFold.inlineConeT (Sparkle.IR.Optimize.buildDefMap $bodyId)
                  (Tools.ConeFold.stopOfL $stopLT) 10000 $rootT = .ok $(craw x) :=
            Tools.ConeFold.inlineConeT_of_listS $bodyId $stopLT 10000 $rootT $(craw x) (by decide)))
          pure id
        let g1 (x : String) (lhs : Term) (eIn : Term) (sl : Term) (hagT : Term) : CommandElabM Unit := do
          let g1Id := P s!"coneEval_{x}"
          let hinlId ← hinlOrigOf x sl eIn
          elabSyncS (← `(theorem $g1Id (env : Sparkle.IR.Semantics.Env) :
              Sparkle.IR.Semantics.evalExpr $weCT env $lhs
                = Sparkle.IR.Semantics.evalExpr $weMId env $(cres x) :=
            g1_shared $dmId $wtMId $weCT $weMId $sl _ $(cres x) $(craw x) $eIn
              (by rw [$(hresL x):ident]; decide) (by rw [$(hresL x):ident]; decide) $hinlId rfl $hagT env))
        for i in List.range nR do
          let (rn, input, _) := regs[i]!
          let inQ ← quoteIR input
          g1 s!"r{i}" (← `(CExpr.compile $snmId (CdoW.next $sdeepId ⟨$(quote i), by decide⟩))) inQ (← `($stopLId)) (← `($hagId))
        for k in List.range nW do
          let w := shared[k]!
          g1 s!"w{k}" (← `(CExpr.compile $snmId (CdoW.wires $sdeepId ⟨$(quote k), by decide⟩)))
            (← `(Sparkle.IR.AST.Expr.ref $(quote w))) (← `($stopLwId $(quote w)))
            (← `((fun n hn => $hagId n (List.mem_of_mem_erase hn))))
        g1 "out" (← `(CExpr.compile $snmId (CdoW.out $sdeepId))) (← `(Sparkle.IR.AST.Expr.ref $(quote portName))) (← `($stopLId)) (← `($hagId))
        deepTrace fun _ => s!"#verify_elab_deep STAGE shared: G1 glue emitted"
        -- the seed and its readers
        let inpFId := P "inpF"; let ρnId := P "rhoN"; let envAtId := P "envAt"; let hinjId := P "hinj"
        let ρnEqId := P "rhoN_eq"; let seedBndId := P "seed_bounded"; let nmMemId := P "nm_mem_stop"; let otherId := P "envAt_other"
        elabSyncS (← `(def $inpFId $paramBinders* : Nat → CEnv $ΓiT := fun t j => (($inpS) j).val t))
        elabSyncS (← `(def $ρnId $paramBinders* (t : Nat) : Fin ($ΓrT ++ $ΓiT : List Nat).length → Nat :=
          natJoin (CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) t) (fun j => ((($inpS) j).val t).toNat)))
        elabSyncS (← `(def $envAtId $paramBinders* (t : Nat) : Sparkle.IR.Semantics.Env :=
          envOfC $snmId (natJoin ($ρnId $appArgs* t) (CdoW.irWires $sdeepId $snmId ($ρnId $appArgs* t)))))
        elabSyncS (← `(theorem $ρnEqId $paramBinders* (t : Nat) :
            $ρnId $appArgs* t = fun m => (CEnv.join (CdoW.stateAt $sdeepId ($inpFId $appArgs*) t) ($inpFId $appArgs* t) m).toNat := by
          funext m
          unfold $ρnId
          refine Eq.trans ?_ (natJoin_eq_join _ _ m)
          congr 1
          funext k
          exact CdoW.irState_eq $sdeepId $snmId $hinjId ($inpFId $appArgs*) t k))
        elabSyncS (← `(theorem $seedBndId $paramBinders* (t : Nat) : ∀ n, $envAtId $appArgs* t n < 2 ^ $weMId n := by
          intro n
          unfold $envAtId
          apply envOfC_bounded
          intro k
          have hag := $hagKId
          rw [hag k, $ρnEqId $appArgs* t, CdoW.natJoin_full $sdeepId $snmId $hinjId]
          exact BitVec.isLt _))
        -- pointwise readers of the seed
        let rdAt (x : String) : Ident := P s!"envAt_{x}"
        for i in List.range nR do
          let (rn, _, _) := regs[i]!
          elabSyncS (← `(theorem $(rdAt s!"r{i}") $paramBinders* (t : Nat) :
              $envAtId $appArgs* t $(quote rn) = CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) t ⟨$(quote i), by decide⟩ := by
            show envOfC $snmId _ ($snmId ⟨$(quote i), by decide⟩) = _
            rw [envOfC_names $snmId _ $hinjId]
            rfl))
        for j in List.range nI do
          let (inn, _) := ins[j]!
          elabSyncS (← `(theorem $(rdAt s!"i{j}") $paramBinders* (t : Nat) :
              $envAtId $appArgs* t $(quote inn) = ((($inpS) ⟨$(quote j), by decide⟩).val t).toNat := by
            show envOfC $snmId _ ($snmId ⟨$(quote (nR + j)), by decide⟩) = _
            rw [envOfC_names $snmId _ $hinjId]
            rfl))
        for k in List.range nW do
          let w := shared[k]!
          elabSyncS (← `(theorem $(rdAt s!"w{k}") $paramBinders* (t : Nat) :
              $envAtId $appArgs* t $(quote w) = CdoW.irWires $sdeepId $snmId ($ρnId $appArgs* t) ⟨$(quote k), by decide⟩ := by
            show envOfC $snmId _ ($snmId ⟨$(quote (nR + nI + k)), by decide⟩) = _
            rw [envOfC_names $snmId _ $hinjId]
            -- not `rfl`: see `natJoin_right` (19.3 s → 6 ms per reader)
            exact natJoin_right _ _ $(quote k) (by decide) _))
        elabSyncS (← `(theorem $nmMemId : ∀ k : Fin ($ΓAllS).length, $snmId k ∈ $stopLId := by decide))
        elabSyncS (← `(theorem $otherId $paramBinders* (t : Nat) (n : String) (h : n ∉ $stopLId) :
            $envAtId $appArgs* t n = 0 := by
          unfold $envAtId
          apply envOfC_notin
          intro k hk
          exact h (hk ▸ $nmMemId k)))
        deepTrace fun _ => s!"#verify_elab_deep STAGE shared: seed + readers emitted"
        -- ===== body-independent plumbing: the state-indexed seed, and the
        -- Signal value as the output cone at the seed (shared by every
        -- body the chain is replayed over) =====
        let stvId := P "stv"; let ρnSId := P "rhoNS"; let envStId := P "envSt"; let st0Id := P "st0"
        let stvArms ← (List.range nR).toArray.mapM fun i => do
          let (rn, _, _) := regs[i]!
          `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote i), _⟩ => st $(quote rn) % 2 ^ $(quote regWs[i]!))
        let stvArms ← finTailArm stvArms nR
        elabSyncS (← `(def $stvId (st : String → Nat) : Fin ($ΓrT : List Nat).length → Nat := fun j => match j with $stvArms:matchAlt*))
        elabSyncS (← `(def $ρnSId $paramBinders* (t : Nat) (st : String → Nat) : Fin ($ΓrT ++ $ΓiT : List Nat).length → Nat :=
          natJoin ($stvId st) (fun j => ((($inpS) j).val t).toNat)))
        elabSyncS (← `(def $envStId $paramBinders* (t : Nat) (st : String → Nat) : Sparkle.IR.Semantics.Env :=
          envOfC $snmId (natJoin ($ρnSId $appArgs* t st) (CdoW.irWires $sdeepId $snmId ($ρnSId $appArgs* t st)))))
        let st0Body ← do
          let mut acc ← `((0 : Nat))
          for i in (List.range nR).reverse do
            let (rn, _, _) := regs[i]!
            acc ← `(if n == $(quote rn) then (CdoW.inits $sdeepId ⟨$(quote i), by decide⟩).toNat else $acc)
          pure acc
        elabSyncS (← `(def $st0Id : String → Nat := fun n => $st0Body))
        let bvArms ← (List.range nR).toArray.mapM fun i => do
          let (rn, _, _) := regs[i]!
          `(Lean.Parser.Term.matchAltExpr| | ⟨$(quote i), _⟩ => BitVec.ofNat $(quote regWs[i]!) (st $(quote rn)))
        let bvArms ← finTailArm bvArms nR
        let ρnSEqId := P "rhoNS_eq"; let envStBndId := P "envSt_bounded"; let henvId := P "henv"
        -- Nat index `kv < nR`: nR two-way splits with a focused bullet each, then
        -- the impossible tail closes by omega
        let natSeq (bullets : Array (Lean.TSyntax `tactic)) (v : Ident) : CommandElabM (Array (Lean.TSyntax `tactic)) := do
          let mut out : Array (Lean.TSyntax `tactic) := #[]
          for b in bullets do
            out := out.push (← `(tactic| rcases $v:ident with _ | $v:ident))
            out := out.push (← `(tactic| · $b:tactic))
          out := out.push (← `(tactic| exfalso))
          out := out.push (← `(tactic| omega))
          pure out
        let stvCases ← (List.range nR).toArray.mapM fun _ => do
          `(tactic| simp [$stvId:ident])
        let kvId := mkBinder "kv"; let hkId := mkBinder "hk"; let jvId := mkBinder "jv"; let hjId := mkBinder "hj"
        let stvSeq ← natSeq stvCases kvId
        elabSyncS (← `(theorem $ρnSEqId $paramBinders* (t : Nat) (st : String → Nat) :
            $ρnSId $appArgs* t st = fun m => (CEnv.join
              ((fun j => match j with $bvArms:matchAlt*) : CEnv $ΓrT) ($inpFId $appArgs* t) m).toNat := by
          funext m
          unfold $ρnSId
          refine Eq.trans ?_ (natJoin_eq_join _ _ m)
          congr 1
          funext k
          rcases k with ⟨$kvId:ident, $hkId:ident⟩
          simp only [List.length_cons, List.length_nil] at $hkId:ident
          $[$stvSeq:tactic]*))
        elabSyncS (← `(theorem $envStBndId $paramBinders* (t : Nat) (st : String → Nat) :
            ∀ n, $envStId $appArgs* t st n < 2 ^ $weMId n := by
          intro n
          unfold $envStId
          apply envOfC_bounded
          intro k
          have hag := $hagKId
          rw [hag k, $ρnSEqId $appArgs* t st, CdoW.natJoin_full $sdeepId $snmId $hinjId]
          exact BitVec.isLt _))
        -- henv: st agrees with the spec recurrence ⇒ the seeds coincide
        let hstBinders ← (List.range nR).toArray.mapM fun i => do
          let (rn, _, _) := regs[i]!
          let hId := mkBinder s!"hst{i}"
          `(Lean.Parser.Term.bracketedBinderF| ($hId : st $(quote rn) = CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) t ⟨$(quote i), by decide⟩))
        let hstvCases ← (List.range nR).toArray.mapM fun i => do
          let (rn, _, _) := regs[i]!
          let hId := mkBinder s!"hst{i}"
          `(tactic| (show st $(quote rn) % 2 ^ $(quote regWs[i]!) = _; rw [$hId:ident]; exact Nat.mod_eq_of_lt (Eq.mpr (congrArg (· < 2 ^ _) (CdoW.irState_eq $sdeepId $snmId $hinjId _ _ _)) (BitVec.isLt _))))
        let hstvSeq ← natSeq hstvCases jvId
        elabSyncS (← `(theorem $henvId $paramBinders* (t : Nat) (st : String → Nat) $hstBinders* :
            $envStId $appArgs* t st = $envAtId $appArgs* t := by
          have hstv : $stvId st = CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) t := by
            funext j
            rcases j with ⟨$jvId:ident, $hjId:ident⟩
            simp only [List.length_cons, List.length_nil] at $hjId:ident
            $[$hstvSeq:tactic]*
          unfold $envStId $envAtId $ρnSId $ρnId
          rw [hstv]))
        -- the M4 width function (`weOf wofM = weM` definitionally) and the
        -- Signal value as the output cone at the seed
        let wofMId := P "wofM"; let weOfEqId := P "weOf_eq"
        elabSyncS (← `(def $wofMId : String → Option Nat := fun n => some ($weMId n)))
        elabSyncS (← `(theorem $weOfEqId : Tools.SVParser.EmitSem.weOf $wofMId = $weMId := rfl))
        let sigMId := P "signalM"
        let g1Out : Ident := P "coneEval_out"
        elabSyncS (← `(theorem $sigMId $paramBinders* (t : Nat) :
            (($lhsSig).val t).toNat
              = (Sparkle.IR.Semantics.evalExpr $weMId ($envAtId $appArgs* t) $(cres "out")).getD 0 := by
          rw [$thId $appArgs* t]
          show (Sparkle.IR.Semantics.evalExpr _ (envOfC $snmId (natJoin ($ρnId $appArgs* t) (CdoW.irWires $sdeepId $snmId ($ρnId $appArgs* t))))
            (CExpr.compile $snmId (CdoW.out $sdeepId))).getD 0 = _
          rw [$g1Out:ident]
          rfl))
        let ihProjsSt : Array Term ← (List.range nR).toArray.mapM fun i => do
          let mut t : Term ← `(ihc)
          for _ in List.range i do t ← `(($t).2)
          if i + 1 < nR then `(($t).1) else pure t
        -- `hm : n = a ∨ n = b ∨ …` handled as a SEQUENCE of two-way splits, each
        -- followed by a focused bullet (no alternative patterns needed)
        let hmId := mkBinder "hm"; let nId := mkBinder "n"; let hnId := mkBinder "hn"; let hsubId := mkBinder "hsub"
        let splitSeq (bullets : Array (Lean.TSyntax `tactic)) : CommandElabM (Array (Lean.TSyntax `tactic)) := do
          let mut out : Array (Lean.TSyntax `tactic) := #[]
          let cnt := bullets.size
          for idx in List.range cnt do
            let b := bullets[idx]!
            if idx + 1 < cnt then
              out := out.push (← `(tactic| rcases $hmId:ident with $hmId:ident | $hmId:ident))
              out := out.push (← `(tactic| · (subst $hmId:ident; $b:tactic)))
            else
              out := out.push (← `(tactic| subst $hmId:ident))
              out := out.push b
          pure out
        -- the state-trace conjunction (over the ORIGINAL register order — it
        -- states the spec recurrence, whichever body is folded)
        let stateConj ← do
          let mut conjs : Array Term := #[]
          for i in List.range nR do
            let (rn, _, _) := regs[i]!
            conjs := conjs.push (← `(st $(quote rn) = CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) t ⟨$(quote i), by decide⟩))
          let mut acc : Term := conjs.back!
          for c in conjs.pop.reverse do
            acc ← `($c ∧ $acc)
          pure acc
        let ihProjs : Array Term ← (List.range nR).toArray.mapM fun i => do
          let mut t : Term ← `(ihc)
          for _ in List.range i do t ← `(($t).2)
          if i + 1 < nR then `(($t).1) else pure t
        -- F2 (resolveSlicesT): the refs-membership facts `hsub` — one per slot,
        -- BODY-INDEPENDENT (the cone is the original's and the slot names are
        -- the same for every replayed body), so proven ONCE here and referenced
        -- from all three replays.  Kernel `decide` on the STRUCTURAL resolver
        -- over the list width table (Tools/ConeFoldRT.lean: `resolveSlicesS`,
        -- `resolveSlicesT_list`), no `native_decide`.  Measured 2026-09-19:
        -- shareX4 slot 27 ms, crc16 slot 60 ms, standard axioms.
        let allNamesH : Array Term := slotNames.toArray.map fun n => quote n
        let hsubOf (x : String) (names : Array Term) : CommandElabM Unit := do
          let id := P s!"hsub_{x}"
          elabSyncS (← `(theorem $id : ∀ m ∈ Sparkle.IR.Reorder.refsOf $(cres x), m ∈ [$names,*] := by
            have h : $(cres x) = Tools.ConeFold.resolveSlicesS (Tools.ConeFold.assocGetR $wtLId) 10000 $(craw x) :=
              Tools.ConeFold.resolveSlicesT_list $wtLId 10000 $(craw x)
            rw [h]
            decide))
        for k in List.range nW do
          hsubOf s!"w{k}" ((slotNames.take (nR + nI + k)).toArray.map fun n => quote n)
        for i in List.range nR do hsubOf s!"r{i}" allNamesH
        hsubOf "out" allNamesH
        -- ===== the replay over ONE body =====
        -- `tag = ""` replays the elaborator's own body (`{base}_sdeep_body`,
        -- whose cones ARE the CdoW's).  A non-empty tag replays another body
        -- — `optimizeModule m` ("Opt"), or what the shipping parser reads
        -- back from the printed text ("RT") — whose per-slot cones, after
        -- `rtNorm ∘ stripMask` (Tools/ConeFoldRT.lean), are SYNTACTICALLY the
        -- normalised original cones (one `native_decide` per cone,
        -- `{base}_sdeep_maskEq{tag}_*`); `rtBridge_eval` then makes them
        -- evaluate alike on the settled environment, and the rest of the
        -- chain is the same text with `{tag}` appended to every
        -- body-dependent name.  Registers are matched BY NAME (the replayed
        -- body may list them in another order or re-root one at another
        -- input wire); the spec recurrence's slot order is the original's.
        -- MEASURED 2026-09-19 (per-closure recompilation, synchronous):
        -- `sharedReplay` alone cost 361.6 s of LCNF time — the module's
        -- largest item — because `replayOver` and `sharedBridge` were plain
        -- `let` lambdas inlined into its body.  `let rec` lifts each into
        -- its own compilation unit.  Pure restructuring.
        let rec replayOver (tag : String) (bodyX : List Sparkle.IR.AST.Stmt)
            (regsX : List (String × Sparkle.IR.AST.Expr × Int)) : CommandElabM Ident := do
          let Q (x : String) : Ident := P s!"{x}{tag}"
          let masked := tag != ""
          let bodyXId := Q "body"
          let crawX (x : String) : Ident := Q s!"coneRaw_{x}"
          let cresX (x : String) : Ident := Q s!"cone_{x}"
          let meqX (x : String) : Ident := Q s!"maskEq_{x}"
          let rinOf (rn : String) : CommandElabM String := do
            match regsX.find? (·.1 == rn) with
            | some (_, .ref r, _) => pure r
            | _ => throwError "#verify_elab_deep (shared route{tag}): register {rn}'s input is not a wire reference"
          let rstNamesX : List String := (regsX.filterMap fun (rn, _, _) =>
            bodyX.findSome? fun st => match st with
              | .register out _ (rstName, _) _ _ => if out == rn then some rstName else none
              | _ => none).eraseDups
          if masked then
            liftCoreM <| addAndCompile <| .defnDecl {
              name := bodyXId.getId, levelParams := []
              type := mkApp (mkConst ``List [levelZero]) (mkConst ``Sparkle.IR.AST.Stmt)
              value := toExpr bodyX, hints := .abbrev, safety := .safe }
            liftCoreM <| Lean.enableRealizationsForConst bodyXId.getId
            let dmX := Sparkle.IR.Optimize.buildDefMap bodyX
            let coneX (stop : Std.HashMap String Bool) (e : Sparkle.IR.AST.Expr) (what : String) :
                CommandElabM Sparkle.IR.AST.Expr := do
              match Tools.ConeFold.inlineConeT dmX stop 10000 e with
              | .ok c => pure c
              | .error err => throwError "#verify_elab_deep (shared route{tag}): cone of {what}: {err}"
            let defX (x : String) (c : Sparkle.IR.AST.Expr) : CommandElabM Unit := do
              addExprC (crawX x) c
              elabSyncS (← `(def $(cresX x) : Sparkle.IR.AST.Expr := Tools.ConeFold.resolveSlicesT $wtMId 10000 $(crawX x)))
              -- F2 step 11: `stripMaskK` (guard `widthOk`, not the well-founded
              -- `sfragCheck` that stalled the kernel on shareX4's Opt cones); the
              -- replayed cone rewritten to the structural resolver, then `decide`
              elabSyncS (← `(theorem $(Q s!"hresL_{x}") : $(cresX x)
                  = Tools.ConeFold.resolveSlicesS (Tools.ConeFold.assocGetR $wtLId) 10000 $(crawX x) :=
                Tools.ConeFold.resolveSlicesT_list $wtLId 10000 $(crawX x)))
              elabSyncS (← `(theorem $(meqX x) :
                  Tools.ConeFold.rtNorm $weMId (Tools.ConeFold.stripMaskK $wofMId $(cresX x))
                    = Tools.ConeFold.rtNorm $weMId $(cres x) := by
                rw [$(Q s!"hresL_{x}"):ident, $(hresL x):ident]; decide))
              elabSyncS (← `(theorem $(Q s!"wokX_{x}") :
                  Tools.ConeFold.widthOk $weMId (Tools.ConeFold.rtNorm $weMId (Tools.ConeFold.stripMaskK $wofMId $(cresX x))) = true := by
                rw [$(Q s!"hresL_{x}"):ident]; decide))
            for i in List.range nR do
              let rin ← rinOf (regs[i]!).1
              defX s!"r{i}" (← coneX stopS (.ref rin) s!"register {i}")
            for k in List.range nW do
              let w := shared[k]!
              defX s!"w{k}" (← coneX (stopS.erase w) (.ref w) w)
            defX "out" (← coneX stopS (.ref portName) portName)
            deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: body + cones + mask equations emitted"
          -- settled-environment facts
          let hrunBinder ← `(Lean.Parser.Term.bracketedBinderF| (hrun : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0) $bodyXId ($envAtId $appArgs* t) = some env1))
          let env1Binder ← `(Lean.Parser.Term.bracketedBinderF| {env1 : Sparkle.IR.Semantics.Env})
          let xB : Array (Lean.TSyntax ``Lean.Parser.Term.bracketedBinder) := #[env1Binder, hrunBinder]
          -- MEASURED 2026-09-19: `woCheck [] body` over the 94-statement original
          -- body is 6.8 s per kernel `decide`, and the SAME proposition (same
          -- `done = []`, same body constant) was re-proven at every settled and
          -- step lemma; `memFree` at 7 kinds of site, `noSelfRead` at 2.  Each is
          -- now ONE theorem per replayed body (orig / Opt / RT stay distinct —
          -- they are different body constants) and the sites reference it.
          let hWOId := Q "hWO"; let hMFId := Q "hMF"; let hNSRId := Q "hNSR"
          -- `decide +kernel`: the default `decide` evaluates `woCheck` TWICE — once
          -- in the elaborator (Meta whnf) and once more when the kernel checks
          -- the proof; the kernel-only form keeps the proof (`of_decide_eq_true
          -- (Eq.refl true)`, no extra axiom) and drops the elaborator pass.
          -- Measured on crc16 (2026-09-22): 6.9 s → 3.3 s for this declaration.
          elabSyncS (← `(theorem $hWOId : Sparkle.IR.Reorder.WO [] $bodyXId :=
            Sparkle.IR.Reorder.woCheck_sound [] $bodyXId (by decide +kernel)))
          elabSyncS (← `(theorem $hMFId : Tools.ConeFold.memFree $bodyXId :=
            Tools.ConeFold.memFreeCheck_sound _ (by decide)))
          elabSyncS (← `(theorem $hNSRId : Tools.ConeFold.noSelfRead $bodyXId :=
            Tools.ConeFold.noSelfReadCheck_sound _ (by decide)))
          -- MEASURED 2026-09-20 (memory timeline): the 17 per-stop-set `hwfCheckL`
          -- kernel walks over the 94-statement original body were 87 s and
          -- +0.75 GB of crc16's peak.  `bodyWidthOk` (already needed by
          -- `evalAssigns_bounded`) is strictly stronger, so it is proven ONCE per
          -- body here and every hwfL fact is an instance of
          -- `hwfCheckL_of_bodyWidthOk` — same `weM`, same body constant.
          let hBWOId := Q "hBWO"
          elabSyncS (← `(theorem $hBWOId : Tools.ConeFold.bodyWidthOk $weMId $bodyXId = true := by decide))
          -- F2 (stop set): `hwfCheck` reads the stop set only through `contains`,
          -- which the kernel cannot reduce on a `Std.HashMap` (measured: even
          -- `stopAtM.contains "…" = true` fails `decide`).  So the CHECK runs on
          -- the LIST (kernel `decide`) and one agreement fact per stop set
          -- (`native_decide`, over the body's assign targets only) carries it to
          -- the proven `hwfCheck_sound`.  Net per body: the per-wire and shared
          -- hwfCheck sites (nW + 2 on a body) become nW + 2 agreement facts, so
          -- the count is unchanged — what changes is WHAT is trusted: a
          -- lookup-agreement fact instead of a walk over every statement.
          let hwfOf (tagS : String) (stopT : Term) (stopLT : Term) : CommandElabM Ident := do
            let id := Q s!"hwfL_{tagS}"
            let cmd ← `(theorem $id : ∀ n rhs,
                (Sparkle.IR.Optimize.buildDefMap $bodyXId).get? n = some rhs →
                ($stopT).contains n = false → Sparkle.IR.Semantics.widthOf $weMId rhs = $weMId n :=
              Tools.ConeFold.hwfCheck_sound $weMId $stopT $bodyXId
                (Tools.ConeFold.hwfCheckL_to_hwfCheck $weMId $stopLT $bodyXId
                  -- lookup agreement: the proven general theorem (`stopOfL l` IS the
                  -- map constant, `stopOfL stopL` / `stopOfL (stopLw w)`), no evaluation
                  (fun n _ => Tools.ConeFold.stopOfL_contains_elem $stopLT n)
                  (Tools.ConeFold.hwfCheckL_of_bodyWidthOk $weMId $stopLT $bodyXId $hBWOId)))
            elabSyncS cmd
            pure id
          let hwfSharedId ← hwfOf "stop" (← `($stopAtMId)) (← `($stopLId))
          -- F2: the cone equation `inlineConeT … = .ok coneRaw` by KERNEL
          -- decide, via the structural walk (Tools/ConeFoldRT.lean).  Each
          -- distinct (stop set, root) pair is proven ONCE as a named theorem
          -- and referenced; there is no `native_decide` fallback — a failure
          -- is an error, like every other obligation on this route.
          let hinlOf (tagS : String) (stopLT : Term) (rootT : Term) (coneT : Term) :
              CommandElabM Ident := do
            let id := Q s!"hinl_{tagS}"
            -- the original body's cone equations are emitted before the G1 glue
            -- (which reuses them); do not emit them twice.  Decided by the body
            -- tag, not by an environment lookup: a simple-name `contains` misses
            -- declarations made inside a `namespace` (measured: duplicate
            -- `hinl_w*` in ConeSharingGen, none in the namespace-free crc16 test)
            if tag == "" then
              pure id
            else
              let cmd ← `(theorem $id :
                  Tools.ConeFold.inlineConeT (Sparkle.IR.Optimize.buildDefMap $bodyXId)
                      (Tools.ConeFold.stopOfL $stopLT) 10000 $rootT = .ok $coneT :=
                Tools.ConeFold.inlineConeT_of_listS $bodyXId $stopLT 10000 $rootT $coneT (by decide))
              elabSyncS cmd
              pure id
          let mut hwfWireIds : Array Ident := #[]
          for k in List.range nW do
            let w := shared[k]!
            hwfWireIds := hwfWireIds.push
              (← hwfOf s!"w{k}" (← `($stopAtMwId $(quote w))) (← `($stopLwId $(quote w))))
          deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: hwfL facts emitted"
          let hb1Id := Q "hb1_of"
          elabSyncS (← `(theorem $hb1Id $paramBinders* (t : Nat) $xB* :
              ∀ n, env1 n < 2 ^ $weMId n :=
            Tools.ConeFold.evalAssigns_bounded $weMId _ $bodyXId _ env1
              $hMFId $hBWOId ($seedBndId $appArgs* t) hrun))
          let frameOf (x : String) (nameS : String) : CommandElabM Unit := do
            let fId := Q s!"frame_{x}"
            elabSyncS (← `(theorem $fId $paramBinders* (t : Nat) $xB* :
                env1 $(quote nameS) = $envAtId $appArgs* t $(quote nameS) :=
              Tools.ConeFold.evalAssigns_frame $weMId _ $bodyXId _ env1 hrun
                $hMFId _ (by decide)))
          for i in List.range nR do frameOf s!"r{i}" (regs[i]!).1
          for j in List.range nI do frameOf s!"i{j}" (ins[j]!).1
          for (r, idx) in rstNamesX.toArray.zipIdx do frameOf s!"rst{idx}" r
          deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: hb1 + frames emitted"
          -- from the replayed body's cone (as `shared_cone_agrees_at_settled`
          -- states it) to the ORIGINAL cone: definitional for the elaborator's
          -- body, `rtBridge_eval` + the mask equation otherwise
          let toOrig (x : String) (hb : Term) : CommandElabM (Array (Lean.TSyntax `tactic)) := do
            if masked then
              pure #[← `(tactic| have hm : Sparkle.IR.Semantics.evalExpr $weMId env1 $(cres x)
                    = Sparkle.IR.Semantics.evalExpr $weMId env1 $(cresX x) :=
                  Tools.ConeFold.rtBridgeK_eval $wofMId env1 $hb $(cresX x) $(cres x) $(meqX x)
                    $(Q s!"wokX_{x}") $(P s!"wokO_{x}")),
                ← `(tactic| rw [hm])]
            else pure #[]
          -- a case bullet closing `envA n = env1 n` (or its symm) for slot name #idx
          let slotBullet (idx : Nat) (kAt : Nat) (symm : Bool) : CommandElabM (Lean.TSyntax `tactic) := do
            -- idx < nR: register; nR ≤ idx < nR+nI: input; else wire idx-nR-nI (< kAt)
            if idx < nR then
              let fId := Q s!"frame_r{idx}"; let rId := rdAt s!"r{idx}"
              if symm then `(tactic| exact ($fId $appArgs* t hrun).symm)
              else `(tactic| (rw [$fId $appArgs* t hrun, $rId:ident]; show envOfC $snmId _ ($snmId ⟨$(quote idx), by decide⟩) = _; rw [envOfC_names $snmId _ $hinjId]; rfl))
            else if idx < nR + nI then
              let j := idx - nR
              let fId := Q s!"frame_i{j}"; let rId := rdAt s!"i{j}"
              if symm then `(tactic| exact ($fId $appArgs* t hrun).symm)
              else `(tactic| (rw [$fId $appArgs* t hrun, $rId:ident]; show envOfC $snmId _ ($snmId ⟨$(quote idx), by decide⟩) = _; rw [envOfC_names $snmId _ $hinjId]; rfl))
            else
              let j := idx - nR - nI
              let wId := Q s!"wire_w{j}"; let rId := rdAt s!"w{j}"
              if symm then `(tactic| exact ($wId $appArgs* t hrun).symm)
              else `(tactic| (
                rw [$wId $appArgs* t hrun, $rId:ident]
                show envOfC $snmId _ ($snmId ⟨$(quote idx), by decide⟩) = _
                rw [envOfC_names $snmId _ $hinjId]
                -- MEASURED 2026-09-19 on crc16's wire_w15: closing this right-block
                -- natJoin projection by `show` (different heads on the two sides)
                -- made the kernel lazy-delta-unfold `irWiresAt … k` — 16.8 s for
                -- the bullet of wire 0 alone, 18.7 s for the lemma.  Keeping the
                -- head `natJoin` on both sides via the generic lemma: 246 ms for
                -- all 15 bullets.
                refine (natJoin_right _ _ $(quote j) (by decide) _).trans ?_
                rw [CdoW.irWiresAt_stable $sdeepId $snmId ($ρnId $appArgs* t) $(quote kAt) ⟨$(quote j), by decide⟩ (by decide)]
                unfold CdoW.irWires
                rw [CdoW.irWiresAt_stable $sdeepId $snmId ($ρnId $appArgs* t) ($ΓwT).length ⟨$(quote j), by decide⟩ (by decide)]))
          -- per wire, in slot order
          for k in List.range nW do
            let w := shared[k]!
            let setId := Q s!"settled_w{k}"; let wireId := Q s!"wire_w{k}"
            let rdW : Ident := rdAt s!"w{k}"; let g1W : Ident := P s!"coneEval_w{k}"
            let conv ← toOrig s!"w{k}" (← `($hb1Id $appArgs* t hrun))
            let setTacs : Array (Lean.TSyntax `tactic) :=
              #[← `(tactic| have h : Sparkle.IR.Semantics.evalExpr $weMId env1
                    (Tools.ConeFold.resolveSlicesT $wtMId 10000 $(crawX s!"w{k}")) = some (env1 $(quote w)) :=
                  Tools.ConeFold.shared_cone_agrees_at_settled $weMId (fun _ _ => 0) ($stopAtMwId $(quote w)) $wtMId
                    $hWOId
                    $hMFId $hNSRId hrun
                    $(hwfWireIds[k]!)
                    (Tools.ConeFold.hwt_of_assoc $weMId $wtLId $hwtId) ($hb1Id $appArgs* t hrun)
                    (fuel := 10000) (e := .ref $(quote w)) (e' := $(crawX s!"w{k}"))
                    (hinl := $(← hinlOf s!"w{k}" (← `($stopLwId $(quote w))) (← `(Sparkle.IR.AST.Expr.ref $(quote w))) (← `($(crawX s!"w{k}"))))) 10000
                    (v := env1 $(quote w)) (by simp [Sparkle.IR.Semantics.evalExpr]))]
              ++ conv ++ #[← `(tactic| exact h)]
            elabSyncS (← `(theorem $setId $paramBinders* (t : Nat) $xB* :
                Sparkle.IR.Semantics.evalExpr $weMId env1 $(cres s!"w{k}") = some (env1 $(quote w)) := by
              $[$setTacs:tactic]*))
            deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: settled w{k}"
            let nEarlier := nR + nI + k
            let earlierNames : Array Term := (slotNames.take nEarlier).toArray.map fun n => quote n
            let bullets ← (List.range nEarlier).toArray.mapM fun idx => slotBullet idx k false
            let seqTacs ← splitSeq bullets
            elabSyncS (← `(theorem $wireId $paramBinders* (t : Nat) $xB* :
                env1 $(quote w) = $envAtId $appArgs* t $(quote w) := by
              have hs := $setId $appArgs* t hrun
              rw [$rdW $appArgs* t, CdoW.irWires_eq_at, $g1W:ident]
              have hc : Sparkle.IR.Semantics.evalExpr $weMId
                  (envOfC $snmId (natJoin ($ρnId $appArgs* t) (CdoW.irWiresAt $sdeepId $snmId ($ρnId $appArgs* t) $(quote k))))
                  $(cres s!"w{k}")
                  = Sparkle.IR.Semantics.evalExpr $weMId env1 $(cres s!"w{k}") := by
                apply Sparkle.IR.Reorder.evalExpr_congr
                intro $nId:ident $hnId:ident
                have $hsubId:ident := $(P s!"hsub_w{k}")
                have $hmId:ident := $hsubId $nId $hnId
                simp only [List.mem_cons, List.not_mem_nil, or_false] at $hmId:ident
                $[$seqTacs:tactic]*
              rw [hc, hs]
              rfl))
            deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: wire w{k}"
          deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: wire lemmas emitted"
          -- steps at the seed (register inputs, output)
          let allNames : Array Term := slotNames.toArray.map fun n => quote n
          let bulletsAll ← (List.range slotNames.length).toArray.mapM fun idx => slotBullet idx nW true
          let seqAll ← splitSeq bulletsAll
          let stepOf (x : String) (eIn : String) : CommandElabM Unit := do
            let sId := Q s!"step_{x}"
            let conv ← toOrig x (← `($hb1Id $appArgs* t hrun))
            let tacs : Array (Lean.TSyntax `tactic) :=
              #[← `(tactic| have h : Sparkle.IR.Semantics.evalExpr $weMId env1
                    (Tools.ConeFold.resolveSlicesT $wtMId 10000 $(crawX x)) = some v :=
                  Tools.ConeFold.shared_cone_agrees_at_settled $weMId (fun _ _ => 0) $stopAtMId $wtMId
                    $hWOId
                    $hMFId $hNSRId hrun
                    $hwfSharedId
                    (Tools.ConeFold.hwt_of_assoc $weMId $wtLId $hwtId) ($hb1Id $appArgs* t hrun)
                    (fuel := 10000) (e := .ref $(quote eIn)) (e' := $(crawX x))
                    (hinl := $(← hinlOf x (← `($stopLId)) (← `(Sparkle.IR.AST.Expr.ref $(quote eIn))) (← `($(crawX x))))) 10000 hv),
                ← `(tactic| have hc : Sparkle.IR.Semantics.evalExpr $weMId ($envAtId $appArgs* t) $(cres x)
                    = Sparkle.IR.Semantics.evalExpr $weMId env1 $(cres x) := by
                  apply Sparkle.IR.Reorder.evalExpr_congr
                  intro $nId:ident $hnId:ident
                  have $hsubId:ident := $(P s!"hsub_{x}")
                  have $hmId:ident := $hsubId $nId $hnId
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at $hmId:ident
                  $[$seqAll:tactic]*),
                ← `(tactic| rw [hc])]
              ++ conv ++ #[← `(tactic| exact h)]
            elabSyncS (← `(theorem $sId $paramBinders* (t : Nat) $xB* (v : Nat)
                (hv : Sparkle.IR.Semantics.evalExpr $weMId env1 (.ref $(quote eIn)) = some v) :
                Sparkle.IR.Semantics.evalExpr $weMId ($envAtId $appArgs* t) $(cres x) = some v := by
              $[$tacs:tactic]*))
          let mut rinX : Array String := #[]
          for i in List.range nR do
            let rin ← rinOf (regs[i]!).1
            rinX := rinX.push rin
            stepOf s!"r{i}" rin
          stepOf "out" portName
          -- the register phase (nexts listed in the replayed body's register order)
          let regstepId := Q "regstep"
          let origIdx (rn : String) : Nat := ((regs.map (·.1)).idxOf? rn).getD 0
          let nextsItems : Array Term ← regsX.toArray.mapM fun (rn, _, _) => do
            `(($(quote rn), CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) (t + 1) ⟨$(quote (origIdx rn)), by decide⟩))
          let mut pre : Array (Lean.TSyntax `tactic) := #[]
          let mut rws : Array Term := #[]
          for i in List.range nR do
            let rin := rinX[i]!
            let hnextId := mkBinder s!"hnext{i}"; let hbId := mkBinder s!"hb{i}"
            let g1R : Ident := P s!"coneEval_r{i}"
            pre := pre.push (← `(tactic| have $hnextId:ident : CdoW.irState $sdeepId $snmId ($inpFId $appArgs*) (t + 1) ⟨$(quote i), by decide⟩ = env1 $(quote rin) := by
              show (Sparkle.IR.Semantics.evalExpr $weCT (envOfC $snmId (natJoin ($ρnId $appArgs* t) (CdoW.irWires $sdeepId $snmId ($ρnId $appArgs* t))))
                (CExpr.compile $snmId (CdoW.next $sdeepId ⟨$(quote i), by decide⟩))).getD 0 = _
              rw [$g1R:ident]
              show (Sparkle.IR.Semantics.evalExpr $weMId ($envAtId $appArgs* t) $(cres s!"r{i}")).getD 0 = _
              rw [$(Q s!"step_r{i}") $appArgs* t hrun (env1 $(quote rin)) (by simp [Sparkle.IR.Semantics.evalExpr])]
              rfl))
            pre := pre.push (← `(tactic| have $hbId:ident : env1 $(quote rin) < 2 ^ $(quote regWs[i]!) := $hb1Id $appArgs* t hrun _))
            rws := rws.push (← `(Nat.mod_eq_of_lt $hbId)); rws := rws.push (← `($hnextId))
          -- after simp the index literal is normalised (`⟨0, _⟩` → `0`), so the
          -- rewrite by hnext may not fire syntactically; close up to defeq
          let mut nextClosers : Array (Lean.TSyntax `tactic) := #[]
          for i in List.range nR do
            let hnextId := mkBinder s!"hnext{i}"
            nextClosers := nextClosers.push (← `(tactic| all_goals (try exact ($hnextId:ident).symm)))
            nextClosers := nextClosers.push (← `(tactic| all_goals (try exact $hnextId:ident)))
          let mut hrsts : Array (Lean.TSyntax `tactic) := #[]
          let mut hrstTs : Array Term := #[]
          for (r, idx) in rstNamesX.toArray.zipIdx do
            let hId := mkBinder s!"hrst{idx}"
            hrsts := hrsts.push (← `(tactic| have $hId:ident : env1 $(quote r) = 0 := by
              rw [$(Q s!"frame_rst{idx}") $appArgs* t hrun]; exact $otherId $appArgs* t $(quote r) (by decide)))
            hrstTs := hrstTs.push (← `($hId))
          elabSyncS (← `(theorem $regstepId $paramBinders* (t : Nat) $xB* :
              Sparkle.IR.Semantics.regNexts $weMId (fun _ _ => 0) $bodyXId env1 = some [$nextsItems,*] := by
            $[$pre:tactic]*
            $[$hrsts:tactic]*
            simp only [$bodyXId:ident, Sparkle.IR.Semantics.regNexts, Sparkle.IR.Semantics.evalExpr,
              Option.bind_eq_bind, Option.bind_some, $[$hrstTs:term],*, ne_eq, not_true_eq_false, ↓reduceIte]
            simp [Sparkle.IR.Semantics.mask, $weMId:ident, $[$rws:term],*]
            all_goals (repeat' (apply And.intro))
            $[$nextClosers:tactic]*))
          deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: steps + regstep emitted"
          -- state trace: stepIter's state equals the spec recurrence
          let stateTraceId := Q "state_trace"
          elabSyncS (← `(theorem $stateTraceId $paramBinders* : ∀ (t : Nat) {st : String → Nat},
              Tools.ConeFold.stepIter $weMId $bodyXId ($envStId $appArgs*) $st0Id t = some st → $stateConj := by
            intro t
            induction t with
            | zero =>
              intro st h
              simp only [Tools.ConeFold.stepIter, Option.some_inj] at h
              subst h
              simp [$st0Id:ident, CdoW.irState]
            | succ t ih =>
              intro st' h
              simp only [Tools.ConeFold.stepIter, Option.bind_eq_bind] at h
              cases hprev : Tools.ConeFold.stepIter $weMId $bodyXId ($envStId $appArgs*) $st0Id t with
              | none => rw [hprev] at h; simp at h
              | some st =>
                rw [hprev] at h
                simp only [Option.bind_some] at h
                have ihc := ih hprev
                rw [$henvId $appArgs* t st $ihProjs*] at h
                simp only [Sparkle.IR.Semantics.stepModule, Option.bind_eq_bind] at h
                cases hrun : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0) $bodyXId ($envAtId $appArgs* t) with
                | none => rw [hrun] at h; simp at h
                | some env1 =>
                  rw [hrun] at h
                  simp only [Option.bind_some] at h
                  rw [$regstepId $appArgs* t hrun,
                    Tools.ConeFold.memNexts_memFree $weMId $bodyXId $hMFId] at h
                  simp only [Option.bind_some, Option.some_inj] at h
                  subst h
                  simp [Sparkle.IR.Semantics.applyNexts]))
          -- fold; runModule forms
          let sigFoldId := Q "signal_fold"; let sigRunModId := Q "signal_runModule"; let sigRunId := Q "signal_run"
          elabSyncS (← `(theorem $sigFoldId $paramBinders* (t : Nat) {st : String → Nat} {env1 : Sparkle.IR.Semantics.Env}
              (hstep : Tools.ConeFold.stepIter $weMId $bodyXId ($envStId $appArgs*) $st0Id t = some st)
              (hrun : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0) $bodyXId ($envStId $appArgs* t st) = some env1) :
              (($lhsSig).val t).toNat = env1 $(quote portName) := by
            have ihc := $stateTraceId $appArgs* t hstep
            rw [$henvId $appArgs* t st $ihProjsSt*] at hrun
            have hout := $(Q "step_out") $appArgs* t hrun (env1 $(quote portName)) (by simp [Sparkle.IR.Semantics.evalExpr])
            rw [$sigMId $appArgs* t, hout]
            rfl))
          elabSyncS (← `(theorem $sigRunModId $paramBinders* (K : Nat) {envs : List Sparkle.IR.Semantics.Env}
              (hrunM : Sparkle.IR.Semantics.runModule $weMId $bodyXId (fun td s => $envStId $appArgs* (K - 1 - td) s) K $st0Id (fun _ _ => 0) = some envs) :
              ∀ t, t < K → ∃ env1, envs[t]? = some env1 ∧ (($lhsSig).val t).toNat = env1 $(quote portName) := by
            intro t ht
            have henvs' : Sparkle.IR.Semantics.runModule $weMId $bodyXId (fun td s => $envStId $appArgs* (0 + (K - 1 - td)) s) K $st0Id (fun _ _ => 0) = some envs := by
              rw [Tools.ConeFold.runModule_seed_congr $weMId $bodyXId K (fun td s => $envStId $appArgs* (0 + (K - 1 - td)) s)
                (fun td s => $envStId $appArgs* (K - 1 - td) s) (fun td htd => by simp only [Nat.zero_add])]
              exact hrunM
            obtain ⟨st', env1, hsi, hev, hget⟩ :=
              Tools.ConeFold.runModule_stepIter $weMId $bodyXId $hMFId ($envStId $appArgs*) K 0 $st0Id envs henvs' t ht
            refine ⟨env1, hget, ?_⟩
            have hsi' : Tools.ConeFold.stepIter $weMId $bodyXId ($envStId $appArgs*) $st0Id t = some st' := by
              rw [Tools.ConeFold.stepIter_seed_congr $weMId $bodyXId ($envStId $appArgs*) (fun tt s => $envStId $appArgs* (0 + tt) s) $st0Id t
                (fun tt htt => by simp only [Nat.zero_add])]
              exact hsi
            have hev' : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0) $bodyXId ($envStId $appArgs* t st') = some env1 := by
              have h0 : (0 : Nat) + t = t := by omega
              rw [← h0]
              exact hev
            exact $sigFoldId $appArgs* t hsi' hev'))
          elabSyncS (← `(theorem $sigRunId $paramBinders* (K : Nat) :
              ∃ envs, Sparkle.IR.Semantics.runModule $weMId $bodyXId (fun td s => $envStId $appArgs* (K - 1 - td) s) K $st0Id (fun _ _ => 0) = some envs
                ∧ ∀ t, t < K → ∃ env1, envs[t]? = some env1 ∧ (($lhsSig).val t).toNat = env1 $(quote portName) := by
            obtain ⟨envs, henvs⟩ := Option.isSome_iff_exists.mp
              (Tools.ConeFold.runModule_isSome $weMId $bodyXId $hMFId (by decide)
                (fun td s => $envStId $appArgs* (K - 1 - td) s) K $st0Id)
            exact ⟨envs, henvs, $sigRunModId $appArgs* K henvs⟩))
          deepTrace fun _ => s!"#verify_elab_deep STAGE shared{tag}: replay chain emitted"
          pure sigRunId
        -- ===== the elaborator's body =====
        let sigRunId ← replayOver "" bodyO regs
        -- ===== the bodies the printed Verilog is about =====
        -- Pre-checked in the generator so a body outside the bridge fragment
        -- is reported with its reason (a failed obligation inside the proofs
        -- would surface only as sorryAx).  A skipped bridge is a WARNING and
        -- is absent from the PROVEN line — never reported as proven.
        let extras : IO.Ref (Array (Ident × String)) ← IO.mkRef #[]
        let weF : Sparkle.IR.Semantics.WEnv := fun n => wt.getD n 0
        let wofF : String → Option Nat := fun n => some (weF n)
        let normOf (c : Sparkle.IR.AST.Expr) : Sparkle.IR.AST.Expr := Tools.ConeFold.rtNorm weF (Tools.ConeFold.stripMaskK wofF c)
        let rec sharedBridge (tag : String) (mx : Sparkle.IR.AST.Module) (withSv : Bool) : CommandElabM (Option Ident) := do
          let bodyX := mx.body
          let regsX := theRegisters mx
          let dmX := Sparkle.IR.Optimize.buildDefMap bodyX
          let skip (why : String) : CommandElabM (Option Ident) := do
            logWarning m!"#verify_elab_deep {declName}: {tag} bridge SKIPPED — {why}"
            pure none
          -- register identities by name; inputs are wire references; resets are not slots
          if regsX.length != regs.length then return ← skip s!"the replayed body has {regsX.length} registers, the elaborator's {regs.length}"
          for (rn, _, init) in regs do
            match regsX.find? (·.1 == rn) with
            | none => return ← skip s!"register {rn} is missing from the replayed body"
            | some (_, inputX, initX) =>
              if init != initX then return ← skip s!"register {rn}'s initial value changed ({init} → {initX})"
              match inputX with
              | .ref _ => pure ()
              | _ => return ← skip s!"register {rn}'s input is not a wire reference in the replayed body"
          let rstsX : List String := bodyX.filterMap fun st => match st with
            | .register _ _ (rstName, _) _ _ => some rstName
            | _ => none
          if rstsX.any (fun r => slotNames.contains r) then return ← skip "a reset wire is a state slot"
          -- the fold-side checkers the replay discharges
          unless Sparkle.IR.Reorder.woCheck [] bodyX do return ← skip "the replayed body is not well-ordered (woCheck)"
          unless Tools.ConeFold.memFreeCheck bodyX do return ← skip "the replayed body has memories"
          unless Tools.ConeFold.noSelfReadCheck bodyX do return ← skip "the replayed body has a self-reading assign"
          unless Tools.ConeFold.bodyEvalOk bodyX do return ← skip "the replayed body is outside evalOk"
          unless Tools.ConeFold.bodyWidthOk weF bodyX do return ← skip "the replayed body fails bodyWidthOk (a mux false arm wider than its true arm, or an assign not at its wire's width)"
          unless Tools.ConeFold.hwfCheck weF stopS bodyX do return ← skip "the replayed body fails hwfCheck at the slot stop set"
          for w in shared do
            unless Tools.ConeFold.hwfCheck weF (stopS.erase w) bodyX do return ← skip s!"the replayed body fails hwfCheck at the stop set of wire {w}"
          -- every slot cone of the replayed body normalises to the original's
          let coneEq (stop : Std.HashMap String Bool) (e : Sparkle.IR.AST.Expr) (orig : Sparkle.IR.AST.Expr) (what : String) :
              CommandElabM (Option String) := do
            match Tools.ConeFold.inlineConeT dmX stop 10000 e with
            | .error err => pure (some s!"cone of {what} in the replayed body: {err}")
            | .ok c =>
              let nX := normOf (Tools.ConeFold.resolveSlicesT wt 10000 c)
              let nO := Tools.ConeFold.rtNorm weF orig
              if nX != nO then pure (some s!"cone of {what} differs after normalisation ({(repr nX).pretty.length} vs {(repr nO).pretty.length} chars)")
              else if !(Tools.ConeFold.widthOk weF nX && Tools.ConeFold.widthOk weF nO) then pure (some s!"cone of {what} fails widthOk")
              else pure none
          for i in List.range nR do
            let (rn, _, _) := regs[i]!
            let some (_, .ref rin, _) := regsX.find? (·.1 == rn) | return ← skip "unreachable"
            if let some why ← coneEq stopS (.ref rin) regConesIR[i]! s!"register {rn}" then return ← skip why
          for k in List.range nW do
            let w := shared[k]!
            if let some why ← coneEq (stopS.erase w) (.ref w) wireConesIR[k]! s!"wire {w}" then return ← skip why
          if let some why ← coneEq stopS (.ref portName) outConeIR s!"output {portName}" then return ← skip why
          -- the replay
          let sigRunX ← replayOver tag bodyX regsX
          extras.modify (·.push (sigRunX, s!"Signal ≡ runModule of the {tag} body"))
          if withSv then
            -- the M4 forward semantics of the emission of this body (needs the
            -- sequential fragment check; reported per statement when it fails)
            let wofSeq := Tools.SVParser.EmitSem.weOf wofF
            match bodyX.find? (fun st => !Tools.SVParser.EmitSem.seqCheck wofF wofSeq [st]) with
            | some st =>
              let nm := match st with | .assign l _ => l | .register o _ _ _ _ => o | _ => "?"
              logWarning m!"#verify_elab_deep {declName}: {tag} SV-semantics theorem SKIPPED — statement `{nm}` of the {tag} body is outside the M4 sequential fragment (seqCheck); see docs/RefusalLedger.md (M4 residual fragment)"
            | none =>
              let sigSvId := P s!"signal_sv{tag}"; let sigRunModX := P s!"signal_runModule{tag}"; let bodyXId := P s!"body{tag}"
              elabSyncS (← `(theorem $sigSvId $paramBinders* :
                  ∃ pairs regs mprog,
                  Tools.SVParser.EmitSem.emitAssigns $wofMId $bodyXId = some pairs
                  ∧ Tools.SVParser.EmitSem.emitRegs $wofMId $bodyXId = some regs
                  ∧ Tools.SVParser.EmitSem.emitMemWrites $wofMId $bodyXId = some mprog
                  ∧ ∀ (K : Nat) (envs : List Sparkle.IR.Semantics.Env),
                      Tools.SVParser.EmitSem.runModuleSV $wofMId pairs regs mprog
                        (fun td s => $envStId $appArgs* (K - 1 - td) s) K $st0Id (fun _ _ => 0) = some envs →
                      ∀ t, t < K → ∃ env1, envs[t]? = some env1 ∧ (($lhsSig).val t).toNat = env1 $(quote portName) := by
                have hchk : Tools.SVParser.EmitSem.seqCheck $wofMId (Tools.SVParser.EmitSem.weOf $wofMId) $bodyXId = true := by
                  native_decide
                have hbnd : ∀ (K t : Nat) (st : String → Nat),
                    Sparkle.IR.Semantics.Bounded (Tools.SVParser.EmitSem.weOf $wofMId) ($envStId $appArgs* (K - 1 - t) st) := by
                  intro K t st
                  rw [$weOfEqId:ident]
                  exact $envStBndId $appArgs* (K - 1 - t) st
                obtain ⟨pairs, regs, mprog, h1, h2, h3, _⟩ :=
                  Tools.SVParser.EmitSem.certified_forward_trace_module hchk
                    (fun td s => $envStId $appArgs* (1 - 1 - td) s) (hbnd 1)
                refine ⟨pairs, regs, mprog, h1, h2, h3, ?_⟩
                intro K envs hSV t ht
                obtain ⟨pairs', regs', mprog', h1', h2', h3', heq⟩ :=
                  Tools.SVParser.EmitSem.certified_forward_trace_module hchk
                    (fun td s => $envStId $appArgs* (K - 1 - td) s) (hbnd K)
                rw [h1] at h1'
                rw [h2] at h2'
                rw [h3] at h3'
                cases h1'
                cases h2'
                cases h3'
                have hrunM := heq K $st0Id (fun _ _ => 0)
                rw [$weOfEqId:ident, hSV] at hrunM
                exact $sigRunModX $appArgs* K hrunM t ht))
              extras.modify (·.push (sigSvId, s!"Signal ≡ Verilog-subset semantics of the emission of the {tag} body"))
          pure (some sigRunX)
        -- (1) the OPTIMIZED body — the module `toVerilog (optimizeModule m)` prints
        let mo := Sparkle.IR.Optimize.optimizeModule m
        let _ ← sharedBridge "Opt" mo true
        -- (2) the printed text, read back by the shipping parser+lowerer
        -- (evaluated by native_decide in `{base}_sdeep_text_parses` — the
        -- parser is trusted as an executable oracle on THIS text, not proven)
        let text := Sparkle.Backend.Verilog.toVerilog mo
        match Tools.SVParser.Lower.parseAndLowerHierarchical text with
        | .error e =>
          logWarning m!"#verify_elab_deep {declName}: text bridge SKIPPED — the printed Verilog did not re-parse: {e}"
        | .ok dRT =>
          let bodyRT := dRT.modules.foldl (fun acc lm => acc ++ lm.body) []
          match dRT.modules.head? with
          | none => logWarning m!"#verify_elab_deep {declName}: text bridge SKIPPED — empty design"
          | some mrt0 =>
            let mrt := { mrt0 with body := bodyRT }
            if let some _ ← sharedBridge "RT" mrt false then
              let textId := P "text"; let parsesId := P "text_parses"; let bodyRTId := P "bodyRT"
              liftCoreM <| addAndCompile <| .defnDecl {
                name := textId.getId, levelParams := []
                type := mkConst ``String
                value := toExpr text, hints := .abbrev, safety := .safe }
              liftCoreM <| Lean.enableRealizationsForConst textId.getId
              elabSyncS (← `(theorem $parsesId :
                  (Tools.SVParser.Lower.parseAndLowerHierarchical $textId).map
                      (fun d => d.modules.foldl (fun acc (lm : Sparkle.IR.AST.Module) => acc ++ lm.body) [])
                    = .ok $bodyRTId := by native_decide))
              extras.modify (·.push (parsesId, "the shipping parser+lowerer maps the printed text to the RT body"))
        pure (sigRunId, ← extras.get)
      -- diagnostic: stop after the trace theorem (its audit passed above) so
      -- the trace and the replay/bridges can be measured separately
      if (← IO.getEnv "SPARKLE_DEEP_TRACE_ONLY").isSome then
        logInfo m!"#verify_elab_deep {declName}: SPARKLE_DEEP_TRACE_ONLY — trace {thId.getId} PROVEN, replay and bridges NOT run"
        return
      let (sigRunId, extras) ← sharedReplay ()
      -- audit: exists, no sorryAx, only decision-procedure auxiliaries beyond
      -- the standard axioms — for the replay AND every bridge theorem
      let isAux (a : Name) : Bool := a == `Lean.ofReduceBool ||
        (match a with
         | .str (.str (.str _ "_native") "native_decide") ax => ax.startsWith "ax_"
         | .str (.str (.str _ "_native") "bv_decide") ax => ax.startsWith "ax_"
         | _ => false)
      let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
      let audit (id : Ident) (what : String) : CommandElabM Nat := do
        let full ← liftCoreM <| Lean.resolveGlobalConstNoOverload id
        let axs ← liftCoreM <| Lean.collectAxioms full
        if axs.contains ``sorryAx then
          throwError "#verify_elab_deep (shared route) {declName}: {what} {id.getId} FAILED (sorryAx) — see the errors above"
        for a in axs do
          unless std.contains a || isAux a do
            throwError "#verify_elab_deep (shared route) {declName}: {what} {id.getId} depends on unexpected axiom {a}"
        pure (axs.foldl (fun c a => if isAux a then c + 1 else c) 0)
      let nAux ← audit sigRunId "replay"
      let mut bridgeMsg : String := ""
      for (id, what) in extras do
        let n ← audit id "bridge theorem"
        bridgeMsg := bridgeMsg ++ s!"; {id.getId} PROVEN ({what}; axioms: standard + {n} decision-procedure auxiliaries)"
      logInfo m!"#verify_elab_deep {declName}: PROVEN via CdoW.elab_general — {thId.getId} (SHARED route: {nR} registers, {nI} inputs, {nW} shared wires); IR replay {sigRunId.getId} PROVEN (axioms: standard + {nAux} decision-procedure auxiliaries){bridgeMsg}"
  if (← IO.getEnv "SPARKLE_DEEP_SHARE").isSome || sparkle.deepShare.get (← getOptions) then
    sharedRoute ()
    return

  -- ================= per-output-port generation =================
  let jobs := ((outPorts.zip portMeta).zip (outCs.zip outIRs))
  let mut portIdx := 0
  let mut deep0Id : Ident := mkDecl s!"{base}_deep"
  -- MEASURED 2026-09-19: `compilation (LCNF base)` is superlinear in one
  -- function's body size — extracting the shared route cut this module
  -- 1042 s -> 598 s with no change to logic or obligations, and this
  -- 1931-line region is what remains.  Same restructuring: the loop body
  -- becomes a closure, the loop keeps the `deep0Id` accumulator.
  let rec portBlock (k : Nat) (portName : String) (wOut : Nat) (proj? : Option Ident)
      (isBoolOut : Bool) (outC : Term) (outIR : Sparkle.IR.AST.Expr)
      (deep0IdIn : Ident) : CommandElabM Ident := do
    -- `k` and `deep0Id` come in as parameters (the loop keeps the state)
    let mut deep0Id := deep0IdIn
    let suffix := if structName?.isSome then s!"_{portName}" else ""
    let deepId := mkDecl s!"{base}{suffix}_deep"
    if k == 0 then deep0Id := deepId
    let thId := mkDecl s!"{base}{suffix}_deep_trace"
    let stateThId := mkDecl s!"{base}{suffix}_deep_state"
    let nextEqId := mkDecl s!"{base}{suffix}_deep_next"
    let initsEqId := mkDecl s!"{base}{suffix}_deep_inits"
    let outEqId := mkDecl s!"{base}{suffix}_deep_out"
    let writesEqId := mkDecl s!"{base}{suffix}_deep_writes"
    let minitsEqId := mkDecl s!"{base}{suffix}_deep_minits"
    let readsEqId := mkDecl s!"{base}{suffix}_deep_reads"
    if hasMem then
      deepTrace fun _ => s!"#verify_elab_deep STAGE port {k}: reifying _deep (next-arms syntax chars={(nextArmsM.map fun a => (toString a).length).foldl (· + ·) 0})"
      elabSync (← `(def $deepId : CdoM $ΓrT $ΓiT $ΓmT $ΓcT $(quote wOut) where
        inits := fun i => match i with $initArms:matchAlt*
        minits := fun _ _ => 0
        reads := $readsFn
        hreads := $hreadsFn
        next := fun i => match i with $nextArmsM:matchAlt*
        writes := fun k => match k with $writesArms:matchAlt*
        out := $outC))
      if hasCombo then
        elabSync (← `(theorem $readsEqId :
          CdoM.reads $deepId = $readsFn := rfl))
      elabSync (← `(theorem $nextEqId :
        CdoM.next $deepId = fun i => match i with $nextArmsM:matchAlt* := rfl))
      elabSync (← `(theorem $initsEqId :
        CdoM.inits $deepId = fun i => match i with $initArms:matchAlt* := rfl))
      elabSync (← `(theorem $writesEqId :
        CdoM.writes $deepId = fun k => match k with $writesArms:matchAlt* := rfl))
      elabSync (← `(theorem $minitsEqId :
        CdoM.minits $deepId = fun _ _ => 0 := rfl))
      elabSync (← `(theorem $outEqId : CdoM.out $deepId = $outC := rfl))
    else
      deepTrace fun _ => s!"#verify_elab_deep STAGE port {k}: reifying _deep (Cdo; next-arms syntax chars={(nextArms.map fun a => (toString a).length).foldl (· + ·) 0})"
      elabSync (← `(def $deepId : Cdo $ΓrT $ΓiT $(quote wOut) where
        inits := fun i => match i with $initArms:matchAlt*
        next := fun i => match i with $nextArms:matchAlt*
        out := $outC))
      -- projection equations (rfl): rewrite `f_deep.next` etc. WITHOUT
      -- ever exposing the anonymous structure literal — a literal that
      -- appears in some hypotheses but not others (the pack references
      -- the NAME) leaves simp_all unable to see two forms of one fact
      elabSync (← `(theorem $nextEqId :
        Cdo.next $deepId = fun i => match i with $nextArms:matchAlt* := rfl))
      elabSync (← `(theorem $initsEqId :
        Cdo.inits $deepId = fun i => match i with $initArms:matchAlt* := rfl))
      elabSync (← `(theorem $outEqId : Cdo.out $deepId = $outC := rfl))
    -- FIDELITY: the compiled reification IS the elaborated cone.
    -- Without this the capstone talks about `compile (toCExpr cone)`,
    -- an intended-identical but unverified twin of the elaborator's
    -- actual IR.  toCExpr's normalizations (n-ary concat → nested
    -- cats, gt/ge → mirrored lt/le) make it fail LOUDLY where compile
    -- can't reproduce the original.  Register cones are checked once
    -- (they're shared syntax across the per-port Cdos).
    let fidIds ← if k == 0 then
        (List.range nR).toArray.filterMapM fun i => do
          let fidId := mkDecl s!"{base}{suffix}_deep_fidelity_r{i}"
          let coneQ ← quoteIR (Tools.ConcatNorm.concatNorm 10000 conesIR[i]!)
          if hasMem then
            if i < nReg then
              elabSync (← `(theorem $fidId :
                NextM.compileCone $nmId (CdoM.next $deepId ⟨$(quote i), by decide⟩)
                  = some $coneQ := by
                simp only [$nextEqId:ident, NextM.compileCone, CExpr.compile, $nmId:ident]
                all_goals (first | rfl | (simp; done) | (simp; rfl))))
              pure (some fidId)
            else
              -- latch slot: the reified read address compiles back to the
              -- elaborated address cone, and the slot IS that latch
              -- the address is ascribed the memory's address width (the
              -- type the slot's `latchAddr?` carries), so the replay's
              -- rewrites match syntactically
              let kk := syncIdx[i - nReg]!
              let compT ← `(@CExpr.compile $ΓAllT
                (($ΓmT : List MemSig).get ⟨$(quote kk), by decide⟩).1
                $nmId $(cones[i]!))
              elabSync (← `(theorem $fidId :
                $compT = $coneQ := by
                simp only [CExpr.compile, $nmId:ident]
                all_goals (first | rfl | (simp; done) | (simp; rfl))))
              let fidLId := mkDecl s!"{base}{suffix}_deep_fidelity_latch{i}"
              elabSync (← `(theorem $fidLId :
                NextM.latchAddr? (CdoM.next $deepId ⟨$(quote i), by decide⟩)
                  = some ⟨⟨$(quote kk), by decide⟩, $(cones[i]!)⟩ := by
                first
                  | rfl
                  | (simp only [$nextEqId:ident, NextM.latchAddr?])))
              pure (some fidId)
          else
            elabSync (← `(theorem $fidId :
              CExpr.compile $nmId (Cdo.next $deepId ⟨$(quote i), by decide⟩)
                = $coneQ := by
              simp only [$nextEqId:ident, CExpr.compile, $nmId:ident]
              -- residual `Expr.const v (Γr.get ⟨i, _⟩) = Expr.const v w`
              -- width shapes: closed, so `rfl`; simp alone strands
              -- `Fin.val` of literals ≥ 3 (no `Fin.val_three`)
              all_goals (first | rfl | (simp; done) | (simp; rfl))))
            pure (some fidId)
      else pure #[]
    let fidLIds : Array Ident := if k == 0 && hasMem then
        (List.range nR).toArray.filterMap fun i =>
          if i < nReg then none else some (mkDecl s!"{base}{suffix}_deep_fidelity_latch{i}")
      else #[]
    -- read-address fidelity (combinational reads): the reified address
    -- compiles (with the register/input names) back to the elaborated cone
    let fidCIds ← if k == 0 && hasCombo then
        (List.range nC).toArray.mapM fun c => do
          let (kk, _, _, _, _) := combos[c]!
          let fidId := mkDecl s!"{base}{suffix}_deep_fidelity_c{c}"
          let coneQ ← quoteIR (Tools.ConcatNorm.concatNorm 10000 comboConesIR[c]!)
          let compT ← `(@CExpr.compile ($ΓrT ++ $ΓiT)
            (($ΓmT : List MemSig).get ⟨$(quote kk), by decide⟩).1
            $nm0Id $(comboCs[c]!))
          elabSync (← `(theorem $fidId : $compT = $coneQ := by
            simp only [CExpr.compile, $nm0Id:ident]
            all_goals (first | rfl | (simp; done) | (simp; rfl))))
          pure fidId
      else pure #[]
    -- write-port fidelity (memories): the reified address/data/enable
    -- cones compile back to the elaborated ones
    let fidMemIds ← if k == 0 && hasMem then
        (List.range nM).toArray.flatMapM fun kk => do
          let (waIR, wdIR, weIR) := memConesIR[kk]!
          let mk (tag : String) (ir : Sparkle.IR.AST.Expr) (proj : Term) : CommandElabM Ident := do
            let fid := mkDecl s!"{base}{suffix}_deep_fidelity_m{kk}_{tag}"
            let q ← quoteIR (Tools.ConcatNorm.concatNorm 10000 ir)
            elabSync (← `(theorem $fid :
              CExpr.compile $nmId $proj = $q := by
              simp only [$writesEqId:ident, CExpr.compile, $nmId:ident]
              all_goals (first | rfl | (simp; done) | (simp; rfl))))
            pure fid
          let a ← mk "wa" waIR (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).1))
          let d ← mk "wd" wdIR (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.1))
          let e ← mk "we" weIR (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.2))
          pure #[a, d, e]
      else pure #[]
    let fidOutId := mkDecl s!"{base}{suffix}_deep_fidelity_out"
    let outQ ← quoteIR (Tools.ConcatNorm.concatNorm 10000 outIR)
    if hasMem then
      elabSync (← `(theorem $fidOutId :
        CExpr.compile $nmId (CdoM.out $deepId) = $outQ := by
        simp only [$outEqId:ident, CExpr.compile, $nmId:ident]
        all_goals (first | rfl | (simp; done) | (simp; rfl))))
    else
      elabSync (← `(theorem $fidOutId :
        CExpr.compile $nmId (Cdo.out $deepId) = $outQ := by
        simp only [$outEqId:ident, CExpr.compile, $nmId:ident]
        all_goals (first | rfl | (simp; done) | (simp; rfl))))
    -- ===== deep-side seam glue (G1) =====
    -- The capstone / Cdo.irState evaluate cones as
    -- `evalExpr (weOfC …) env (CExpr.compile nm (next/out))`; these
    -- lemmas rewrite each such term to plain `evalExpr weM env cone`
    -- over the RESOLVED cone constant and the FULL width-table env —
    -- fidelity ∘ concatNorm_eval (singleton-freedom by native_decide)
    -- ∘ evalExpr_we_congr (the cone's refs are stop-set names, where
    -- the register+input-keyed weOfC agrees with weM).  This lands the
    -- deep conclusions on exactly the expressions and width env the
    -- ConeFold bridge theorems consume.
    -- For a memory-bearing body the combinational seam facts are stated
    -- over the body WITHOUT its memory statements (`stripSyncMem`: a
    -- synchronous memory is a no-op for `evalAssigns`), which is
    -- memory-free and hence inside the seam theorems' premises; the
    -- state step (regstep/memstep) keeps the full body.
    let weMId := mkDecl s!"{base}_deep_weM"
    let bodyId := mkDecl s!"{base}_deep_body"
    let stopLId := mkDecl s!"{base}_deep_stopL"
    let stopAtMId := mkDecl s!"{base}_deep_stopAtM"
    let wtLId := mkDecl s!"{base}_deep_wtL"
    let wtMId := mkDecl s!"{base}_deep_wtM"
    let bodyCId := mkDecl s!"{base}_deep_bodyC"
    let bodyC : Term ← if hasCombo then `($bodyCId)
      else if hasMem then `(Tools.ConeFold.stripSyncMem $bodyId)
      else `($bodyId)
    -- with combinational reads: the body without ANY memory statement
    -- (`bodyC`), and for each combinational read, in body order, the
    -- prefix/suffix around its statement in the successively stripped
    -- body (`_deep_bodyP{c}` / `_deep_bodyQ{c}`)
    let topoBody := deepOrderBody m.body
    let comboSplits : List (List Sparkle.IR.AST.Stmt × List Sparkle.IR.AST.Stmt) := Id.run do
      let mut cur := Tools.ConeFold.stripSyncOnly topoBody
      let mut out := []
      for (_, rd, _, _, _) in combos do
        let idx := cur.findIdx fun st => match st with
          | .memory _ _ _ _ _ _ _ _ rd' _ _ _ => rd' == rd
          | _ => false
        let pre := cur.take idx
        let post := cur.drop (idx + 1)
        out := out ++ [(pre, post)]
        cur := pre ++ post
      return out
    let bodyCList : List Sparkle.IR.AST.Stmt :=
      (Tools.ConeFold.stripSyncMem topoBody).filter fun st => match st with
        | .memory .. => false
        | _ => true
    let addStmtList (id : Ident) (l : List Sparkle.IR.AST.Stmt) : CommandElabM Unit := do
      liftCoreM <| addAndCompile <| .defnDecl {
        name := id.getId, levelParams := []
        type := mkApp (mkConst ``List [levelZero]) (mkConst ``Sparkle.IR.AST.Stmt)
        value := toExpr l, hints := .abbrev, safety := .safe }
      liftCoreM <| Lean.enableRealizationsForConst id.getId
    let outT0 : Term ← if hasMem then `(CdoM.out $deepId) else `(Cdo.out $deepId)
    let addExprConst (id : Ident) (e : Sparkle.IR.AST.Expr) : CommandElabM Unit := do
      deepTrace fun _ => s!"#verify_elab_deep STAGE addExprConst {id.getId} repr-chars={(repr e).pretty.length}"
      liftCoreM <| addAndCompile <| .defnDecl {
        name := id.getId, levelParams := []
        type := mkConst ``Sparkle.IR.AST.Expr
        value := toExpr e, hints := .abbrev, safety := .safe }
      liftCoreM <| Lean.enableRealizationsForConst id.getId
      deepTrace fun _ => s!"#verify_elab_deep STAGE ok: addExprConst {id.getId}"
    -- one G1 lemma: `lhs` is the compiled reification (or its literal),
    -- `hnormTac` proves `lhs = concatNorm cone`, `eIn` the IR expression
    -- whose cone `coneRaw` is (the inlining hypothesis is recomputed)
    let mkG1 (g1Id : Ident) (lhs : Term) (hnormTac : Lean.TSyntax `tactic)
        (coneRawId coneId : Ident) (eIn : Term) : CommandElabM Unit := do
      deepTrace fun _ => s!"#verify_elab_deep STAGE G1 {g1Id.getId} begin (lhs chars={(toString lhs).length})"
      elabSync (← `(theorem $g1Id (env : Sparkle.IR.Semantics.Env) :
          Sparkle.IR.Semantics.evalExpr
              (weOfC $nmId (fun j => ($ΓAllT).get j))
              env $lhs
            = Sparkle.IR.Semantics.evalExpr $weMId env $coneId := by
        have hnorm : $lhs = Tools.ConcatNorm.concatNorm 10000 $coneId := by
          $hnormTac:tactic
        have hinl : Tools.ConeFold.inlineConeT
            (Sparkle.IR.Optimize.buildDefMap $bodyC) $stopAtMId 10000
            $eIn = .ok $coneRawId := by native_decide
        have hres : $coneId
            = Tools.ConeFold.resolveSlicesT $wtMId 10000 $coneRawId := by
          native_decide
        have hag : ∀ n ∈ $stopLId,
            (weOfC $nmId (fun j => ($ΓAllT).get j)) n
              = $weMId n := by native_decide
        rw [hnorm,
          Tools.ConeFold.concatNorm_eval _ env 10000 $coneId
            (by native_decide)]
        refine Tools.ConeFold.evalExpr_we_congr _ $weMId env $coneId ?_
        intro n hn
        have h1 : n ∈ Sparkle.IR.Reorder.refsOf
            (Tools.ConeFold.resolveSlicesT $wtMId 10000 $coneRawId) := by
          rw [← hres]; exact hn
        have href := Tools.ConeFold.inlineConeT_refs
          (Sparkle.IR.Optimize.buildDefMap $bodyC) $stopAtMId 10000
          $eIn $coneRawId hinl n
          (Tools.ConeFold.resolveSlicesT_refs $wtMId 10000 $coneRawId
            n h1)
        have hmem : n ∈ $stopLId := by
          rcases Tools.ConeFold.stopFold_mem $stopLId {} n href
            with h | h
          · exact h
          · simp at h
        exact hag n hmem))
      deepTrace fun _ => s!"#verify_elab_deep STAGE ok: G1 {g1Id.getId}"
    if k == 0 then
      let weBody ← do
        let mut acc ← `((0 : Nat))
        for (n, w) in wt.toList do
          acc ← `(if n == $(quote n) then $(quote w) else $acc)
        pure acc
      elabSync (← `(def $weMId : Sparkle.IR.Semantics.WEnv :=
        fun n => $weBody))
      liftCoreM <| addAndCompile <| .defnDecl {
        name := bodyId.getId, levelParams := []
        type := mkApp (mkConst ``List [levelZero])
          (mkConst ``Sparkle.IR.AST.Stmt)
        value := toExpr (deepOrderBody m.body),
        hints := .abbrev, safety := .safe }
      liftCoreM <| Lean.enableRealizationsForConst bodyId.getId
      if hasCombo then
        addStmtList bodyCId bodyCList
        for c in List.range nC do
          let (pre, post) := comboSplits[c]!
          addStmtList (mkDecl s!"{base}_deep_bodyP{c}") pre
          addStmtList (mkDecl s!"{base}_deep_bodyQ{c}") post
      let stopL : List String := (ins.map (·.1)) ++ (regs.map (·.1))
        ++ (combos.map (·.2.1))
      liftCoreM <| addAndCompile <| .defnDecl {
        name := stopLId.getId, levelParams := []
        type := mkApp (mkConst ``List [levelZero]) (mkConst ``String)
        value := toExpr stopL, hints := .abbrev, safety := .safe }
      liftCoreM <| Lean.enableRealizationsForConst stopLId.getId
      elabSync (← `(def $stopAtMId : Std.HashMap String Bool :=
        ($stopLId).foldl (fun h n => h.insert n true) {}))
      liftCoreM <| addAndCompile <| .defnDecl {
        name := wtLId.getId, levelParams := []
        type := mkApp (mkConst ``List [levelZero])
          (mkApp2 (mkConst ``Prod [levelZero, levelZero])
            (mkConst ``String) (mkConst ``Nat))
        value := toExpr wt.toList, hints := .abbrev, safety := .safe }
      liftCoreM <| Lean.enableRealizationsForConst wtLId.getId
      elabSync (← `(def $wtMId : Std.HashMap String Nat :=
        ($wtLId).foldl (fun m p => m.insert p.1 p.2) {}))
      for i in List.range nR do
        let (rn, input, _) := regs[i]!
        let sanit := Sparkle.Backend.Verilog.sanitizeName rn
        let coneRawId := mkDecl s!"{base}_deep_coneRaw_{sanit}"
        let coneId := mkDecl s!"{base}_deep_cone_{sanit}"
        let regInId := mkDecl s!"{base}_deep_regIn_{sanit}"
        let craw ← match Tools.ConeFold.inlineConeT dm stopAt 10000 input with
          | .ok c => pure c
          | .error e => throwError "#verify_elab_deep bridge: cone of {rn}: {e}"
        addExprConst coneRawId craw
        addExprConst coneId conesIR[i]!
        addExprConst regInId input
        let fidId := fidIds[i]!
        let g1Id := mkDecl s!"{base}_deep_coneEval_r{i}"
        if !hasMem then
          mkG1 g1Id (← `(CExpr.compile $nmId (Cdo.next $deepId ⟨$(quote i), by decide⟩)))
            (← `(tactic| (rw [$fidId:ident]; native_decide))) coneRawId coneId (← `($regInId))
        else if i < nReg then
          -- cone slot of a CdoM: fidelity is `compileCone … = some lit`,
          -- so G1 is stated over the literal itself
          let coneQ ← quoteIR (Tools.ConcatNorm.concatNorm 10000 conesIR[i]!)
          mkG1 g1Id coneQ (← `(tactic| native_decide)) coneRawId coneId (← `($regInId))
        else
          -- latch slot: over the compiled read address (ascribed as in
          -- its fidelity theorem)
          let compT ← `(@CExpr.compile $ΓAllT
            (($ΓmT : List MemSig).get ⟨$(quote syncIdx[i - nReg]!), by decide⟩).1
            $nmId $(cones[i]!))
          mkG1 g1Id compT
            (← `(tactic| (rw [$fidId:ident]; native_decide))) coneRawId coneId (← `($regInId))
      -- write ports: address / data / enable cones of every memory
      if hasMem then
        for kk in List.range nM do
          let (name, _, _, waIR, wdIR, weIR, _, _) := mems[kk]!
          let (waC, wdC, weC) := memConesIR[kk]!
          let portG1 (tag : String) (portIR coneIR : Sparkle.IR.AST.Expr) (proj : Term) :
              CommandElabM Unit := do
            let coneRawId := mkDecl s!"{base}_deep_coneRaw_m{kk}_{tag}"
            let coneId := mkDecl s!"{base}_deep_cone_m{kk}_{tag}"
            let portInId := mkDecl s!"{base}_deep_portIn_m{kk}_{tag}"
            let craw ← match Tools.ConeFold.inlineConeT dm stopAt 10000 portIR with
              | .ok c => pure c
              | .error e => throwError "#verify_elab_deep bridge: write port {tag} of memory {name}: {e}"
            addExprConst coneRawId craw
            addExprConst coneId coneIR
            addExprConst portInId portIR
            let fidId := mkDecl s!"{base}{suffix}_deep_fidelity_m{kk}_{tag}"
            let g1Id := mkDecl s!"{base}_deep_coneEval_m{kk}_{tag}"
            mkG1 g1Id (← `(CExpr.compile $nmId $proj))
              (← `(tactic| (rw [$fidId:ident]; native_decide))) coneRawId coneId (← `($portInId))
          portG1 "wa" waIR waC (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).1))
          portG1 "wd" wdIR wdC (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.1))
          portG1 "we" weIR weC (← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.2))
        -- read addresses (combinational reads)
        for c in List.range nC do
          let (kk, rd, raIR, _, _) := combos[c]!
          let coneRawId := mkDecl s!"{base}_deep_coneRaw_c{c}"
          let coneId := mkDecl s!"{base}_deep_cone_c{c}"
          let portInId := mkDecl s!"{base}_deep_portIn_c{c}"
          let craw ← match Tools.ConeFold.inlineConeT dm stopAt 10000 raIR with
            | .ok cc => pure cc
            | .error e => throwError "#verify_elab_deep bridge: read address of {rd}: {e}"
          addExprConst coneRawId craw
          addExprConst coneId comboConesIR[c]!
          addExprConst portInId raIR
          let fidId := mkDecl s!"{base}{suffix}_deep_fidelity_c{c}"
          let g1Id := mkDecl s!"{base}_deep_coneEval_c{c}"
          let compT ← `(@CExpr.compile ($ΓrT ++ $ΓiT)
            (($ΓmT : List MemSig).get ⟨$(quote kk), by decide⟩).1
            $nm0Id $(comboCs[c]!))
          mkG1 g1Id compT (← `(tactic| (rw [$fidId:ident]; native_decide)))
            coneRawId coneId (← `($portInId))
    -- per-port: the output cone's G1
    let outConeRawId := mkDecl s!"{base}{suffix}_deep_coneRaw_out"
    let outConeId := mkDecl s!"{base}{suffix}_deep_cone_out"
    let outRawIR ← match Tools.ConeFold.inlineConeT dm stopAt 10000
        (.ref portName) with
      | .ok c => pure c
      | .error e => throwError "#verify_elab_deep bridge: out cone: {e}"
    addExprConst outConeRawId outRawIR
    addExprConst outConeId outIR
    let g1OutId := mkDecl s!"{base}{suffix}_deep_coneEval_out"
    mkG1 g1OutId (← `(CExpr.compile $nmId $outT0))
      (← `(tactic| (rw [$fidOutId:ident]; native_decide))) outConeRawId outConeId
      (← `(Sparkle.IR.AST.Expr.ref $(quote portName)))
    -- readers + Signal-side bridge + capstone, as its own compilation
    -- unit (see replayBlock below); it hands the replay the LHS signal
    let rec bridgeBlock : Unit → CommandElabM (Option Term) := fun _ => do
      deepTrace fun _ => s!"#verify_elab_deep STAGE port {k}: bridgeBlock begin"
      -- ===== literal-width state readers (the shallow bridge) =====
      -- `Cdo.stateAt … ⟨i, _⟩ : BitVec (Γr.get ⟨i, _⟩)` — a width that is
      -- defeq to the literal but never syntactically it, and every
      -- Signal-side closer needs the literal: simp refuses the mixed
      -- goal ("not type-correct under instances transparency"),
      -- bv_decide / bv_omega reject the atom outright, and simp cannot
      -- normalise the width in dependent positions anyway (`Fin.val` of
      -- a literal ≥ 3 has no simp lemma at all — only
      -- `Fin.val_zero/one/two` exist, so 4+ registers were unreachable).
      -- So the bridge never sees `stateAt`: per register a reader
      -- `rd_i : params → Nat → BitVec w_i` (definitionally `stateAt`),
      -- its initial value, and its one-step unfolding as the shallow
      -- literal-width BitVec expression of the cone (`toShallow`), each
      -- proven by `rfl` — the deep semantics is structural and
      -- `CEnv.join`'s casts K-reduce on closed widths.  The output cone
      -- gets the same treatment against `Cdo.outSig`.  The trace
      -- theorem's pack, hypotheses and closers then live entirely in
      -- literal-width land.
      let sId := mkBinder "s"
      let nId := mkBinder "n"
      let rdIds : Array Ident := (List.range nR).toArray.map fun i =>
        mkDecl s!"{base}{suffix}_deep_rd{i}"
      let rdZeroIds : Array Ident := (List.range nR).toArray.map fun i =>
        mkDecl s!"{base}{suffix}_deep_rd{i}_zero"
      let rdSuccIds : Array Ident := (List.range nR).toArray.map fun i =>
        mkDecl s!"{base}{suffix}_deep_rd{i}_succ"
      -- (the memory contents readers' lemmas are appended below, once the
      -- readers exist; see `rdZeroAll` / `rdSuccAll`)
      let gIds : Array Ident := (List.range nR).toArray.map fun i =>
        mkBinder s!"g{i}"
      let addrId := mkBinder "addr"
      let mdIds : Array Ident := (List.range nM).toArray.map fun kk =>
        mkDecl s!"{base}{suffix}_deep_md{kk}"
      -- shallow terms over registers and inputs only (read addresses)
      let shallowAt0 (tv : Term) (e : Sparkle.IR.AST.Expr) :
          CommandElabM Term :=
        toShallow slotIdx nR nI
          (fun i => do let rdId : Ident := rdIds[i]!; `(($rdId $appArgs* $tv)))
          (fun j => inpValRhs[j]! tv)
          (fun c => throwError "#verify_elab_deep: read slot {c} inside a read address") e
      -- a read slot reads the contents at its address, same cycle
      let shallowAt (tv : Term) (e : Sparkle.IR.AST.Expr) :
          CommandElabM Term :=
        toShallow slotIdx nR nI
          (fun i => do let rdId : Ident := rdIds[i]!; `(($rdId $appArgs* $tv)))
          (fun j => inpValRhs[j]! tv)
          (fun c => do
            let (kk, _, _, _, _) := combos[c]!
            let mdId : Ident := mdIds[kk]!
            let a ← shallowAt0 tv comboConesIR[c]!
            `(($mdId $appArgs* $tv $a))) e
      -- all readers first: a register's step lemma mentions every
      -- register its cone reads
      for i in List.range nR do
        let w := regWs[i]!
        let rdId : Ident := rdIds[i]!
        if hasMem then
          elabSync (← `(def $rdId $paramBinders* ($sId : Nat) :
              BitVec $(quote w) :=
            (CdoM.stateAt $deepId (fun t j => (($inpS) j).val t) $sId).1
              ⟨$(quote i), by decide⟩))
        else
          elabSync (← `(def $rdId $paramBinders* ($sId : Nat) :
              BitVec $(quote w) :=
            Cdo.stateAt $deepId (fun t j => (($inpS) j).val t) $sId
              ⟨$(quote i), by decide⟩))
      -- memory contents readers: `md_k s : BitVec aw → BitVec dw`
      for kk in List.range nM do
        let (_, aw, dw, _, _, _, _, _) := mems[kk]!
        let mdId : Ident := mdIds[kk]!
        elabSync (← `(def $mdId $paramBinders* ($sId : Nat) :
            BitVec $(quote aw) → BitVec $(quote dw) :=
          (CdoM.stateAt $deepId (fun t j => (($inpS) j).val t) $sId).2
            ⟨$(quote kk), by decide⟩))
      for i in List.range nR do
        let (_, _, init) := regs[i]!
        let w := regWs[i]!
        let rdId : Ident := rdIds[i]!
        let rdZeroId : Ident := rdZeroIds[i]!
        let rdSuccId : Ident := rdSuccIds[i]!
        elabSync (← `(theorem $rdZeroId $paramBinders* :
          $rdId $appArgs* 0
            = BitVec.ofNat $(quote w) $(quote init.toNat) := rfl))
        let rhs ← if i < nReg then shallowAt (← `($sId)) conesIR[i]!
          else do
            -- latch: the contents at the previous cycle, at the read address
            let mdId : Ident := mdIds[syncIdx[i - nReg]!]!
            let addrS ← shallowAt (← `($sId)) conesIR[i]!
            `(($mdId $appArgs* $sId $addrS))
        deepTrace fun _ => s!"#verify_elab_deep STAGE bridge {rdSuccId.getId} begin (shallow rhs syntax chars={(toString rhs).length})"
        elabSync (← `(theorem $rdSuccId $paramBinders* ($sId : Nat) :
          $rdId $appArgs* ($sId + 1) = $rhs := rfl))
        deepTrace fun _ => s!"#verify_elab_deep STAGE ok: bridge {rdSuccId.getId}"
      let mdZeroIds : Array Ident := (List.range nM).toArray.map fun kk =>
        mkDecl s!"{base}{suffix}_deep_md{kk}_zero"
      let mdSuccIds : Array Ident := (List.range nM).toArray.map fun kk =>
        mkDecl s!"{base}{suffix}_deep_md{kk}_succ"
      for kk in List.range nM do
        let mdId : Ident := mdIds[kk]!
        let (waIR, wdIR, weIR) := memConesIR[kk]!
        let waS ← shallowAt (← `($sId)) waIR
        let wdS ← shallowAt (← `($sId)) wdIR
        let weS ← shallowAt (← `($sId)) weIR
        let mz : Ident := mdZeroIds[kk]!
        let ms : Ident := mdSuccIds[kk]!
        elabSync (← `(theorem $mz $paramBinders* :
          $mdId $appArgs* 0 = fun _ => 0 := rfl))
        elabSync (← `(theorem $ms $paramBinders* ($sId : Nat) :
          $mdId $appArgs* ($sId + 1)
            = fun $addrId => if $weS = 1#1 ∧ $addrId = $waS then $wdS
                else $mdId $appArgs* $sId $addrId := rfl))
      let rdZeroAll : Array Ident := rdZeroIds ++ mdZeroIds
      let rdSuccAll : Array Ident := rdSuccIds ++ mdSuccIds
      let outSId := mkDecl s!"{base}{suffix}_deep_outS"
      let outRhs ← shallowAt (← `($sId)) outIR
      if hasMem then
        elabSync (← `(theorem $outSId $paramBinders* ($sId : Nat) :
            (CdoM.outSig $deepId $inpS).val $sId = $outRhs := by
          show CExpr.denote _ _ = _
          rw [CdoM.stateSig_eq]
          rfl))
      else
        elabSync (← `(theorem $outSId $paramBinders* ($sId : Nat) :
            (Cdo.outSig $deepId $inpS).val $sId = $outRhs := by
          show CExpr.denote _ _ = _
          rw [Cdo.stateSig_eq]
          rfl))
      -- ===== packs, duplicate copies, and the nested-loop machinery =====
      let uId := mkBinder "u"
      let mId := mkBinder "m"
      let preId := mkBinder "pre"
      let hpreId := mkBinder "hpre"
      let qId := mkBinder "q"
      let hqId := mkBinder "hq"
      let hgId := mkBinder "hg"
      let LId := mkBinder "L"
      let hLId := mkBinder "hL"
      let hLtId := mkBinder "hLt"
      let iId := mkBinder "i"
      let hiId := mkBinder "hi"
      let ihId := mkBinder "ih"
      -- the pack of a node's register block starting at IR register `b`,
      -- at time `tv`: the HList of its readers (a Bool register's slot is
      -- `Bool`, the reader yields `BitVec 1` — decode it)
      let packOf (node : LoopNode) (b : Array Nat) (tv : Term) : CommandElabM Term := do
        let k := node.widths.size
        let mut acc : Term ← `(())
        for j in (List.range k).reverse do
          let rdId : Ident := rdIds[b[j]!]!
          let slot ← `($rdId $appArgs* $tv)
          let slot ← if node.isBool[j]! then `(($slot == 1#1)) else pure slot
          acc ← `(($slot, $acc))
        pure acc
      -- Duplicate copies of a nested node's block (runCircuitH evaluates
      -- its body twice): identical recurrences — cones equal modulo the
      -- block's own register names — so every copy equals the canonical
      -- (first) one, cycle by cycle, by induction on the readers' step
      -- lemmas.  The Signal-side proof picks SOME copy for each inner
      -- loop; these equalities normalise the choice.
      let projOf (baseT : Term) (j : Nat) : CommandElabM Term := do
        let mut rest : Term := baseT
        for _ in [0:j] do rest ← `(($rest).2)
        `(($rest).1)
      let mut dupIds : Array Ident := #[]
      for node in nestedNodes do
        match blocksFor node with
        | [] => pure ()
        | b0 :: others =>
          let k := node.widths.size
          for b in others do
            let subst : Std.HashMap String String :=
              (List.range k).foldl (fun m j =>
                m.insert (regs[b + j]!).1 (regs[b0 + j]!).1) {}
            let same := (List.range k).all fun j =>
              Sparkle.IR.Optimize.renameRefs subst conesIR[b + j]! == conesIR[b0 + j]!
            if !same then continue
            let dupId := mkDecl s!"{base}{suffix}_deep_dup_b{b}"
            let stmt ← do
              let mut acc : Term ← `(True)
              for j in (List.range k).reverse do
                let r1 : Ident := rdIds[b + j]!
                let r0 : Ident := rdIds[b0 + j]!
                acc ← `(($r1 $appArgs* $nId = $r0 $appArgs* $nId) ∧ $acc)
              pure acc
            let ihT : Term ← `($ihId)
            let projs : Array Term ← (List.range k).toArray.mapM fun j =>
              projOf ihT j
            let zeroIdsB : Array Ident := (List.range k).toArray.map fun j => rdZeroIds[b + j]!
            let zeroIds0 : Array Ident := (List.range k).toArray.map fun j => rdZeroIds[b0 + j]!
            let succIdsB : Array Ident := (List.range k).toArray.map fun j => rdSuccIds[b + j]!
            let succIds0 : Array Ident := (List.range k).toArray.map fun j => rdSuccIds[b0 + j]!
            let zeroTs : Array Term := (zeroIdsB ++ zeroIds0).map fun i => ⟨i.raw⟩
            let succTs : Array Term := ((succIdsB ++ succIds0).map fun i => (⟨i.raw⟩ : Term)) ++ projs
            elabSync (← `(theorem $dupId $paramBinders* : ∀ ($nId : Nat), $stmt := by
              intro $nId:ident
              induction $nId:ident with
              | zero =>
                simp only [$[$zeroTs:term],*]
                all_goals (repeat' apply And.intro)
                all_goals (first | rfl | trivial)
              | succ $nId $ihId =>
                simp only [$[$succTs:term],*]
                all_goals (repeat' apply And.intro)
                all_goals (first | rfl | trivial)))
            for j in List.range k do
              let dupRId := mkDecl s!"{base}{suffix}_deep_dup_r{b + j}"
              let r1 : Ident := rdIds[b + j]!
              let r0 : Ident := rdIds[b0 + j]!
              let pj ← projOf (← `($dupId $appArgs* $sId)) j
              elabSync (← `(theorem $dupRId $paramBinders* ($sId : Nat) :
                $r1 $appArgs* $sId = $r0 $appArgs* $sId := $pj))
              dupIds := dupIds.push dupRId
      let dupSimp : Lean.TSyntax `tactic ← if dupIds.isEmpty then `(tactic| skip)
        else `(tactic| all_goals (try simp only [$[$dupIds:ident],*]))
      -- After the step lemmas the only state terms left are the readers
      -- at the previous cycle; abstract them to plain literal-width
      -- variables (the time index is left to unification) so the
      -- closers see atoms.  Done BEFORE any split, so the split
      -- hypotheses are about the variables too.
      let genLines : Array (Lean.TSyntax `tactic) ←
        (List.range nR).toArray.mapM fun i => do
          let rdId : Ident := rdIds[i]!
          let gId : Ident := gIds[i]!
          let rdApp ← `($rdId $appArgs* _)
          `(tactic| all_goals (try gen_occ $rdApp = $gId))
      -- (the memory contents readers `md_k` are NOT generalized: bv_decide
      -- treats `md_k … n addr` as an atom already, and `generalize` on the
      -- function-valued partial application left an unassigned
      -- metavariable in the proof term — kernel "declaration has
      -- metavariables")
      -- `sigval_append`'s LHS type is `Signal dom (BitVec (m + n))`; a
      -- user ascription `(a ++ b : Signal dom (BitVec 10))` leaves the
      -- literal in the instance's type argument, which simp's
      -- discrimination tree indexes — so the lemma is never even
      -- retrieved.  `-index` matches on the head symbol and defeq.
      let appendFix : Lean.TSyntax `tactic ←
        `(tactic| all_goals (try simp -index only [sigval_append,
            sigval_append_c, sigval_c_append]))
      -- Every goal is now a literal-width BitVec/Bool identity over the
      -- reader variables and the input values; bv_decide is the closer,
      -- rfl/simp for the degenerate ones, bv_omega for Nat-cast shapes.
      let noNative := sparkle.deepNoNative.get (← getOptions)
      let closers : Lean.TSyntax `tactic ← if noNative && sparkle.deepRepre.get (← getOptions) then
        `(tactic| all_goals (first
          | ved_bv_close3
          | rfl
          | ved_bv_close
          | (simp_all [BitVec.toNat_eq, BitVec.toNat_add,
              BitVec.toNat_ofNat, bif_beq_ofBool, bif_beq_ofBool_toNat,
              $[$inpAtIds:ident],*]; done)
          | bv_omega
          | (simp; done)
          | fail "#verify_elab_deep: closers exhausted on this goal"))
      else if noNative && sparkle.deepFanOut.get (← getOptions) && nR ≥ 3 && paramIsBool.any (fun b => b) then
        -- Bool-input fan-out (≥ 3 registers and a Bool input port): `ved_bv_close4` (own budget) goes before `ved_bv_close`, whose
        -- split-everything-first is exponential in the repeated conditions; every other shape keeps the closers below unchanged
        `(tactic| all_goals (first
          | (with_reducible rfl)
          | (ved_fan_budget 1000000 ved_bv_close4)
          | ved_bv_close
          | (simp_all [BitVec.toNat_eq, BitVec.toNat_add,
              BitVec.toNat_ofNat, bif_beq_ofBool, bif_beq_ofBool_toNat,
              $[$inpAtIds:ident],*]; done)
          | bv_omega
          | (simp; done)
          | fail "#verify_elab_deep: closers exhausted on this goal"))
      else if noNative then
        `(tactic| all_goals (first
          | rfl
          -- the register-step goals of a real circuit are conjunctions of `if`/`bif` identities over Bool and
          -- literal-width atoms (`Tools.DeepNoNative`); the whole-goal `simp_all` below times out on them
          | ved_bv_close
          | (simp_all [BitVec.toNat_eq, BitVec.toNat_add,
              BitVec.toNat_ofNat, bif_beq_ofBool, bif_beq_ofBool_toNat,
              $[$inpAtIds:ident],*]; done)
          | bv_omega
          | (simp; done)
          | fail "#verify_elab_deep: closers exhausted on this goal"))
      else
        `(tactic| all_goals (first
          | rfl
          | bv_decide
          | (simp_all [BitVec.toNat_eq, BitVec.toNat_add,
              BitVec.toNat_ofNat, bif_beq_ofBool, bif_beq_ofBool_toNat,
              $[$inpAtIds:ident],*]; done)
          | bv_omega
          | (simp; done)
          | fail "#verify_elab_deep: closers exhausted on this goal"))
      -- stage 1: unfold a loop body down to `.val`-level Signal plumbing.
      -- The sigval_* family pushes each operator instance pointwise;
      -- unfolding the `H*` class projections instead would rewrite the
      -- BitVec level too and leave the goal's two sides in different head
      -- forms (`XorOp.xor` vs `^^^`), blinding both simp and bv_decide.
      let stage1 (extra : Array Term) : CommandElabM (Lean.TSyntax `tactic) := do
        let extraAll : Array Term := (inpAtIds.map fun i => (⟨i.raw⟩ : Term)) ++ extra
        `(tactic| simp [loopFOf, packRegister, Signal.register, Signal.memStep, Circuit.next,
          Circuit.pure', Circuit.bind, mkHolds, Signal.map,
          Signal.mux, bundle2, Signal.pure, Functor.map, Seq.seq,
          Signal.ap, Signal.seq, sigval_add, sigval_sub, sigval_mul, sigval_and, sigval_or, sigval_xor, sigval_shl, sigval_shr, sigval_append, sigval_add_c, sigval_sub_c, sigval_mul_c, sigval_and_c, sigval_or_c, sigval_xor_c, sigval_shl_c, sigval_shr_c, sigval_append_c, sigval_c_add, sigval_c_sub, sigval_c_mul, sigval_c_and, sigval_c_or, sigval_c_xor, sigval_c_shl, sigval_c_shr, sigval_c_append, sigval_and_b, sigval_or_b, sigval_xor_b, sigval_not, sigval_not_b, sigval_neg, sigval_mux, sigval_beq, sigval_pure,
          $[$extraAll:term],*])
      -- NESTED loops (`runCircuitH` inside the body, via helpers or
      -- inline): after stage 1 each appears as `(Signal.loop F).val n`
      -- (under a `Signal.map Prod.fst` output projection).  Its body may
      -- read the enclosing live signal, about which only the prefix
      -- `guard` is known, so `loop_trace_guarded_at` replaces it by the
      -- pack of one of its candidate register blocks; the step obligation
      -- is the same recipe.  Candidates are tried in turn — a wrong block
      -- fails its step proof and the next is tried — until no loop is left.
      -- The prefix knowledge about the ENCLOSING live signals is one
      -- predicate `G i` (a conjunction of prefix equations, one per
      -- enclosing loop) with a proof `guard : ∀ i < t, G i`; the step
      -- obligation receives it (`loop_trace_guardedP_at`) and, one level
      -- down, extends it with its own live signal's prefix and discharges
      -- ITS nested loops the same way.  Term nesting can exceed circuit
      -- nesting (an inner circuit's input carries the mid loop's term,
      -- whose body carries the inner circuit again), so the recursion goes
      -- `depth` levels below the current one.
      let rec innerBlock (gBody : Term) (guard : Term) (depth : Nat) (lvl : Nat) :
          CommandElabM (Lean.TSyntax `tactic) := do
        -- level-indexed names: a deeper level's `intro` must not shadow the
        -- enclosing level's `q`/`hg`, which the handed-down guard refers to
        let qId := mkBinder s!"q{lvl}"
        let hqId := mkBinder s!"hq{lvl}"
        let hgId := mkBinder s!"hg{lvl}"
        let uId := mkBinder s!"u{lvl}"
        let mId := mkBinder s!"m{lvl}"
        let hsId := mkBinder s!"hs{lvl}"
        let mut alts : Array (Lean.TSyntax `tactic) := #[]
        for node in nestedNodes do
          for b in blocksFor node do
            let packS ← packOf node ((Array.range node.widths.size).map (b + ·)) (← `($sId))
            let packI ← packOf node ((Array.range node.widths.size).map (b + ·)) (← `($iId))
            let st1z ← stage1 #[]
            -- `hg m _ : G m` is a conjunction; simp splits it into rewrites
            let st1s ← stage1 #[← `($hqId $mId (Nat.lt_succ_self $mId)),
              ← `($hgId $mId (Nat.lt_succ_self $mId))]
            -- one level down: this loop's own prefix, then everything known
            let deeper ← match depth with
              | 0 => `(tactic| skip)
              | d + 1 =>
                innerBlock (← `((($qId).val $iId = $packI) ∧ $gBody))
                  (← `((fun $iId $hiId => ⟨$hqId $iId (by omega), $hgId $iId (by omega)⟩))) d (lvl + 1)
            alts := alts.push (← `(tactic| (
              fix_ite_inst
              erw [loop_trace_guardedP_at _ (fun $sId => $packS) (fun $iId => $gBody) ?$hsId _ $guard]
              case $hsId:ident =>
                intro $uId:ident $qId:ident $hqId:ident $hgId:ident
                cases $uId:ident with
                | zero =>
                  $st1z:tactic
                  $appendFix:tactic
                  all_goals (try simp only [$[$rdZeroAll:ident],*])
                  $closers:tactic
                | succ $mId =>
                  $st1s:tactic
                  $appendFix:tactic
                  $deeper:tactic
                  all_goals (try simp only [$[$rdSuccAll:ident],*])
                  $dupSimp:tactic
                  ($[$genLines:tactic]*)
                  $closers:tactic)))
        -- memories (`memory_eq_loops`): the read latch is a one-slot loop
        -- with pack `rd_latch s`, the contents a loop with pack `md_k s`
        -- (function-valued: `funext` before the closers)
        let skip := ((← IO.getEnv "SPARKLE_DEEP_SKIP").getD "").splitOn ","
        for kk in (if skip.contains "memalts" then [] else List.range nM) do
          let mdId : Ident := mdIds[kk]!
          let pM ← `($mdId $appArgs* $sId)
          let pMI ← `($mdId $appArgs* $iId)
          -- a synchronous read adds the latch alternative; a combinational
          -- read has only the contents loop
          let latchAlt : List (Term × Term × Bool) ← match syncIdx.idxOf? kk with
            | some sp => do
              let rdL : Ident := rdIds[nReg + sp]!
              pure [(← `($rdL $appArgs* $sId), ← `($rdL $appArgs* $iId), false)]
            | none => pure []
          for (packS, packI, isContents) in latchAlt ++ [(pM, pMI, true)] do
            let st1z ← stage1 #[]
            let st1s ← stage1 #[← `($hqId $mId (Nat.lt_succ_self $mId)),
              ← `($hgId $mId (Nat.lt_succ_self $mId))]
            let deeper ← match depth with
              | 0 => `(tactic| skip)
              | d + 1 =>
                innerBlock (← `((($qId).val $iId = $packI) ∧ $gBody))
                  (← `((fun $iId $hiId => ⟨$hqId $iId (by omega), $hgId $iId (by omega)⟩))) d (lvl + 1)
            let fx ← if isContents && !skip.contains "funext" then
                `(tactic| all_goals (try funext $addrId:ident))
              else `(tactic| skip)
            alts := alts.push (← `(tactic| (
              fix_ite_inst
              erw [loop_trace_guardedP_at _ (fun $sId => $packS) (fun $iId => $gBody) ?$hsId _ $guard]
              case $hsId:ident =>
                intro $uId:ident $qId:ident $hqId:ident $hgId:ident
                cases $uId:ident with
                | zero =>
                  $st1z:tactic
                  $appendFix:tactic
                  all_goals (try simp only [$[$rdZeroAll:ident],*])
                  $fx:tactic
                  $closers:tactic
                | succ $mId =>
                  $st1s:tactic
                  $appendFix:tactic
                  $deeper:tactic
                  all_goals (try simp only [$[$rdSuccAll:ident],*])
                  $dupSimp:tactic
                  $fx:tactic
                  ($[$genLines:tactic]*)
                  $closers:tactic)))
        if alts.isEmpty then `(tactic| skip) else do
        -- SPARKLE_DEEP_NOFIRST=k: debugging aid — run alternative k alone,
        -- unguarded, so its failure surfaces instead of being backtracked
        if let some k := (← IO.getEnv "SPARKLE_DEEP_NOFIRST") then
          let k := k.toNat!
          let a := alts[k % alts.size]!
          let expose ← stage1 #[← `(runCircuitH_eq), ← `(outFOf)]
          return ← `(tactic| (
            all_goals (try $expose:tactic)
            $appendFix:tactic
            $a:tactic))
        let mut alt : Lean.TSyntax `tactic := alts.back!
        for a in alts.pop.reverse do
          alt ← `(tactic| first | $a:tactic | $alt:tactic)
        -- expose the nested loops: unfold their runCircuitH and push the
        -- inner body's OUTPUT expression (which surfaces here for the
        -- first time) down to `.val` level with the stage-1 set, so each
        -- loop appears as `(Signal.loop F).val n`
        let expose ← stage1 #[← `(runCircuitH_eq), ← `(outFOf)]
        `(tactic| (
          all_goals (try $expose:tactic)
          $appendFix:tactic
          all_goals (repeat $alt:tactic)))
      -- LHS signal: struct ports project their field; Bool-typed
      -- outputs enter as their 1-bit encoding (same as Bool inputs)
      let lhsSig : Term ← match proj? with
        | some projId => `(($projId ($(id) $appArgs*)))
        | none => `(($(id) $appArgs*))
      let lhsSig : Term ← if isBoolOut then
          -- annotate the projected signal as `Signal … Bool` so the
          -- encode lambda's `b` is inferred `Bool` (else Lean reads the
          -- `if` as a Prop-if and demands `Decidable b`)
          `((Sparkle.Core.Signal.Signal.map
              (fun b => bif b then (1 : BitVec 1) else 0)
              ($lhsSig : Sparkle.Core.Signal.Signal
                Sparkle.Core.Domain.defaultDomain Bool)))
        else pure lhsSig
      -- struct outputs: the projection (e.g. TwoOut.sum) must unfold
      -- alongside the function so `TwoOut.sum (f d)` β-reduces to the
      -- field value before runCircuitH_eq can fire
      let eq1Id : Ident := mkIdent (declName ++ `eq_1)
      let idUnfold : Lean.TSyntax `tactic ← match proj? with
        | some _ =>
          -- `simp only [f]` reducible-reduces runCircuitH THROUGH the
          -- field projection into `Signal.map Prod.fst (loop …)`, past
          -- which runCircuitH_proj_eq can't fire.  The def's `.eq_1`
          -- unfolds only to the `runCircuitH` application, keeping it
          -- matchable.
          `(tactic| rw [$eq1Id:ident])
        | none => `(tactic| simp only [$id:ident])
      -- a specialized wrapper's head chain: each constant's first
      -- equation exposes the next application, down to runCircuitH
      let chainUnfold : Array (Lean.TSyntax `tactic) ← headChain.mapM fun c => do
        let eqId : Ident := mkIdent (c ++ `eq_1)
        `(tactic| rw [$eqId:ident])
      let projRw : Lean.TSyntax `tactic ← match proj? with
        | some pj => `(tactic| erw [runCircuitH_proj_eq $pj])
        | none => `(tactic| erw [runCircuitH_eq])
      let outUnfoldIds : Array Ident := match proj? with
        | some pj => helperIds.push pj
        | none => helperIds
      -- memories become loops for the bridge (`Signal.memory_eq_loops`)
      let outUnfoldIds : Array Ident := if hasMem then
          outUnfoldIds.push (mkIdent ``Sparkle.Core.Signal.Signal.memory_eq_loops)
        else outUnfoldIds
      let outUnfoldIds : Array Ident := if hasCombo then
          outUnfoldIds.push (mkIdent ``Sparkle.Core.Signal.Signal.memoryComboRead_eq_loop)
        else outUnfoldIds
      -- The top loop, per candidate block: abstract the loop signal as
      -- `L`, prove its trace once (`hLt`, via loop_trace_at with the
      -- step recipe — nested loops inside the step are discharged with
      -- the `hpre` prefix as guard), then the output side against the
      -- shallow output equation, with `hLt` itself as the guard for the
      -- nested loops the output reads.
      let retTyStx : Term ← liftTermElabM do
        if retTy.hasFVar then
          throwError "#verify_elab_deep: return type mentions a local binder: {retTy}"
        Lean.PrettyPrinter.delab retTy
      let topTys := topNode.tys
      -- measurement only (`SPARKLE_DEEP_TACTIC_TICK=file`): a `deep_tick` between the tactics of the capstone proof; without
      -- the variable the arrays are empty and the generated syntax is unchanged
      let tickOn := (← IO.getEnv "SPARKLE_DEEP_TACTIC_TICK").isSome
      let tk (lbl : String) : CommandElabM (Array (Lean.TSyntax `tactic)) :=
        if tickOn then do pure #[← `(tactic| deep_tick $(Lean.quote lbl))] else pure #[]
      -- Bool-input fan-out (≥ 3 registers and a Bool input port): the output reads register signals under `===` / `<$>`; after the
      -- loop trace is substituted they are `{ val := fun t => rd_i … t }` literals that the closers would unfold (`rfl`) instead of
      -- generalising.  One more pass of the Signal-to-`val` lemmas (the list of `bigSimp`) exposes `rd_i … t` for `gen_occ`.
      let fanShape : Bool := sparkle.deepFanOut.get (← getOptions) && nR ≥ 3 && paramIsBool.any (fun b => b)
      let fanOutSimp : Lean.TSyntax `tactic ←
        if fanShape then
          `(tactic| all_goals (try simp only [Signal.map, Functor.map, sigval_add, sigval_sub, sigval_mul, sigval_and, sigval_or, sigval_xor, sigval_shl, sigval_shr, sigval_append, sigval_add_c, sigval_sub_c, sigval_mul_c, sigval_and_c, sigval_or_c, sigval_xor_c, sigval_shl_c, sigval_shr_c, sigval_append_c, sigval_c_add, sigval_c_sub, sigval_c_mul, sigval_c_and, sigval_c_or, sigval_c_xor, sigval_c_shl, sigval_c_shr, sigval_c_append, sigval_and_b, sigval_or_b, sigval_xor_b, sigval_not, sigval_not_b, sigval_neg, sigval_mux, sigval_beq, sigval_pure]))
        else `(tactic| skip)
      -- the proof of the top loop's state (exported) and the output side, separately (connect14: `sparkle.deepExportState` runs the first part before the output simp)
      let mkTopParts (b : Array Nat) : CommandElabM (Lean.TSyntax `tactic × Lean.TSyntax `tactic) := do
        let packS ← packOf topNode b (← `($sId))
        let packU ← packOf topNode b (← `($uId))
        let packI ← packOf topNode b (← `($iId))
        let hpreGuard ← `((fun $iId $hiId => $hpreId $iId (by omega)))
        let hLtGuard ← `((fun $iId _ => $hLtId $iId))
        -- nested loops: term nesting exceeds circuit nesting (an inner
        -- circuit's input carries the mid loop's term, whose body carries
        -- the inner circuit again — a two-level design needs four), so
        -- recurse as deep as the alternative count allows: the generated
        -- script has (#alternatives)^depth leaves, kept ≤ 64, depth ≤ 5
        let nAlts := nestedNodes.foldl (fun acc n => acc + (blocksFor n).length) 0
        -- term nesting needs at most two levels per nested circuit (its
        -- input carries the enclosing loop's term) and one below a memory
        -- latch (it reads the contents loop); the script has
        -- (#alternatives)^depth leaves, so also cap by size
        let nAlts := nAlts + 2 * nM
        let want := (if nestedNodes.isEmpty then 0 else 2 * nestedNodes.size + 1)
          + (if hasMem then 2 else 0) + (if hasCombo then 1 else 0)
        let depth := Id.run do
          let mut d := 0
          for k in [1:6] do
            if k ≤ want && nAlts ^ k ≤ 64 then d := k
          return max d (if hasMem then 1 else 0)
        let innerHpre ← innerBlock (← `(($preId).val $iId = $packI)) hpreGuard depth 0
        let innerHLt ← innerBlock (← `(($LId).val $iId = $packI)) hLtGuard depth 0
        let st1z ← stage1 #[]
        let st1s ← stage1 #[← `($hpreId $nId (Nat.lt_succ_self $nId))]
        let tG ← tk "top: generalize loop"
        let tR ← tk "top: loop_trace_at refine/intro/cases"
        let tZ1 ← tk "zero: stage1 simp"
        let tZ2 ← tk "zero: appendFix"
        let tZ3 ← tk "zero: rdZeroAll simp"
        let tZ4 ← tk "zero: closers"
        let tS1 ← tk "succ: stage1 simp"
        let tS2 ← tk "succ: appendFix"
        let rePre : Array (Lean.TSyntax `tactic) ← if sparkle.deepRepre.get (← getOptions) then
            let hpn : Term ← `($hpreId $nId (Nat.lt_succ_self $nId))
            pure #[← `(tactic| all_goals (try simp only [$hpn:term]))]
          else pure #[]
        let tS3 ← tk "succ: innerHpre"
        let tS4 ← tk "succ: rdSuccAll simp"
        let tS5 ← tk "succ: dupSimp"
        let tS6 ← tk "succ: genLines (gen_occ)"
        let tS7 ← tk "succ: closers"
        let tX ← tk "top: ved_have_export done (state theorem)"
        let tO1 ← tk "out: rw outSId + simp hLt"
        let tO2 ← tk "out: innerHLt"
        let tO3 ← tk "out: dupSimp"
        let tO4 ← tk "out: genLines (gen_occ)"
        let tO5 ← tk "out: closers"
        let exportTac ← `(tactic| (
          gen_loop $hLId : Signal.loop (loopFOf
            (dom := Sparkle.Core.Domain.defaultDomain)
            (αs := [$topTys,*]) (ρ := $retTyStx) _ _) = $LId
          ($[$tG:tactic]*)
          ved_have_export $hLtId : (∀ ($uId : Nat), ($LId).val $uId = $packU) := (
            intro $uId:ident
            rw [← $hLId:ident]
            refine loop_trace_at _ (fun $sId => $packS) ?_ $uId
            intro $uId:ident $preId:ident $hpreId:ident
            ($[$tR:tactic]*)
            cases $uId:ident with
            | zero =>
              $st1z:tactic
              ($[$tZ1:tactic]*)
              $appendFix:tactic
              ($[$tZ2:tactic]*)
              -- stage 2: the spec side is the readers at cycle 0
              all_goals (try simp only [$[$rdZeroAll:ident],*])
              ($[$tZ3:tactic]*)
              $closers:tactic
              ($[$tZ4:tactic]*)
            | succ $nId =>
              $st1s:tactic
              ($[$tS1:tactic]*)
              $appendFix:tactic
              ($[$tS2:tactic]*)
              ($[$rePre:tactic]*)
              $innerHpre:tactic
              ($[$tS3:tactic]*)
              -- stage 2: one step of the spec recurrence, as the shallow
              -- literal-width expressions over the readers at cycle n
              all_goals (try simp only [$[$rdSuccAll:ident],*])
              ($[$tS4:tactic]*)
              $dupSimp:tactic
              ($[$tS5:tactic]*)
              ($[$genLines:tactic]*)
              ($[$tS6:tactic]*)
              $closers:tactic
              ($[$tS7:tactic]*)) $hLId => $stateThId
          ($[$tX:tactic]*)))
        -- the output side: outSig against the packed projection, via
        -- the shallow output equation
        let tailTac ← `(tactic| (
          rw [$outSId:ident]
          all_goals (try simp only [$hLtId:ident])
          ($[$tO1:tactic]*)
          $innerHLt:tactic
          ($[$tO2:tactic]*)
          $fanOutSimp:tactic
          $dupSimp:tactic
          ($[$tO3:tactic]*)
          ($[$genLines:tactic]*)
          ($[$tO4:tactic]*)
          $closers:tactic
          ($[$tO5:tactic]*)))
        return (exportTac, tailTac)
      let mkTopProof (b : Array Nat) : CommandElabM (Lean.TSyntax `tactic) := do
        let (ex, tl) ← mkTopParts b
        `(tactic| ($ex:tactic; $tl:tactic))
      let topProof : Lean.TSyntax `tactic ← do
        let alts ← topBlocks.toArray.mapM mkTopProof
        let mut alt : Lean.TSyntax `tactic := alts.back!
        for a in alts.pop.reverse do
          alt ← `(tactic| first | $a:tactic | $alt:tactic)
        pure alt
      -- H2d: the proof of a NESTED node's state, `(Signal.loop G).val u = pack u` for a closed nested loop
      -- (the context holds `u`): the top loop's step proof with the node's own pack.  Used to export the
      -- nested state theorems (`Tools.DeepNested.exportNested`).
      let mkNestedProof (node : LoopNode) (b : Array Nat) : CommandElabM (Lean.TSyntax `tactic) := do
        let packS ← packOf node b (← `($sId))
        let packI ← packOf node b (← `($iId))
        let hpreGuard ← `((fun $iId $hiId => $hpreId $iId (by omega)))
        let nAlts := nestedNodes.foldl (fun acc n => acc + (blocksFor n).length) 0 + 2 * nM
        let want := (if nestedNodes.isEmpty then 0 else 2 * nestedNodes.size + 1)
          + (if hasMem then 2 else 0) + (if hasCombo then 1 else 0)
        let depth := Id.run do
          let mut d := 0
          for k in [1:6] do
            if k ≤ want && nAlts ^ k ≤ 64 then d := k
          return max d (if hasMem then 1 else 0)
        let innerHpre ← innerBlock (← `(($preId).val $iId = $packI)) hpreGuard depth 0
        let st1z ← stage1 #[]
        let st1s ← stage1 #[← `($hpreId $nId (Nat.lt_succ_self $nId))]
        `(tactic| (
          refine loop_trace_at _ (fun $sId => $packS) ?_ $uId
          intro $uId:ident $preId:ident $hpreId:ident
          cases $uId:ident with
          | zero =>
            $st1z:tactic
            $appendFix:tactic
            all_goals (try simp only [$[$rdZeroAll:ident],*])
            $closers:tactic
          | succ $nId =>
            $st1s:tactic
            $appendFix:tactic
            $innerHpre:tactic
            all_goals (try simp only [$[$rdSuccAll:ident],*])
            $dupSimp:tactic
            ($[$genLines:tactic]*)
            $closers:tactic))
      -- the theorem: general theorem + per-instance Signal bridge
      -- the IR seed of the capstone: CdoM's `irEnv` (registers, inputs,
      -- read slots) or Cdo's joined state/inputs
      let irEnvT : Term ← if hasMem then
          `(CdoM.irEnv $deepId (fun t j => (($inpS) j).val t) t)
        else `(natJoin (Cdo.irState $deepId $nmId (fun t j => (($inpS) j).val t) t)
          (fun j => ((($inpS) j).val t).toNat))
      let outT : Term ← if hasMem then `(CdoM.out $deepId) else `(Cdo.out $deepId)
      let elabGenRw : Lean.TSyntax `tactic ← if hasMem then
          `(tactic| rw [← CdoM.elab_general $deepId $nmId (by decide) $inpS t])
        else `(tactic| rw [← Cdo.elab_general $deepId $nmId (by decide) $inpS t])
      -- (each tick splice is parenthesized: a bare empty `$[..]*` between tactics of a quotation drops the rest of the block; `elabSync begin` is the start)
      let tkB ← tk "capstone: rw elab_general done"
      let tkC ← tk "capstone: congr 1 done"
      let tkD ← tk "capstone: idUnfold/chainUnfold/projRw done"
      let tkE ← tk "capstone: simp only [outFOf, sigval_*, outUnfold] done"
      let tkF ← tk "capstone: appendFix done"
      let tkG2 ← tk "capstone: topProof done (end of tactic block)"
      let exportOn := sparkle.deepExportState.get (← getOptions)
      let congrTac : Lean.TSyntax `tactic ←
        -- Bool-input fan-out (≥ 3 registers and a Bool input port): `congr 1` tries to close the new goal by `rfl` (the whole
        -- `Cdo.elab_general` unfolding of every cone) and exhausts the budget; `congrArg` leaves the goal as it is
        if exportOn || (sparkle.deepFanOut.get (← getOptions) && nR ≥ 3 && paramIsBool.any (fun b => b)) then
          `(tactic| first | refine congrArg BitVec.toNat ?_ | congr 1)
        else `(tactic| congr 1)
      let bigSimp : Lean.TSyntax `tactic ← `(tactic| simp only [outFOf, mkHolds, Signal.map, sigval_add, sigval_sub, sigval_mul, sigval_and, sigval_or, sigval_xor, sigval_shl, sigval_shr, sigval_append, sigval_add_c, sigval_sub_c, sigval_mul_c, sigval_and_c, sigval_or_c, sigval_xor_c, sigval_shl_c, sigval_shr_c, sigval_append_c, sigval_c_add, sigval_c_sub, sigval_c_mul, sigval_c_and, sigval_c_or, sigval_c_xor, sigval_c_shl, sigval_c_shr, sigval_c_append, sigval_and_b, sigval_or_b, sigval_xor_b, sigval_not, sigval_not_b, sigval_neg, sigval_mux, sigval_beq, sigval_pure,
          $[$outUnfoldIds:ident],*])
      -- connect14: the second route (the loop is gone after `bigSimp`): export the state first, then the output side
      let routeB : Lean.TSyntax `tactic ← do
        let alts ← topBlocks.toArray.mapM fun b => do
          let (ex, tl) ← mkTopParts b
          -- the export statement is taken from the goal BEFORE `bigSimp`: the helpers (private inline functions of the circuit
          -- body) are unfolded first, as on the first route, else the exported state theorem keeps them folded
          `(tactic| ((try simp only [$[$helperIds:ident],*]); $ex:tactic; $bigSimp:tactic; $appendFix:tactic; $tl:tactic))
        let mut alt : Lean.TSyntax `tactic := alts.back!
        for a in alts.pop.reverse do
          alt ← `(tactic| first | $a:tactic | $alt:tactic)
        pure alt
      let mainTac : Lean.TSyntax `tactic ←
        if exportOn then
          `(tactic| all_goals (
            $idUnfold:tactic
            ($[$chainUnfold:tactic]*)
            $projRw:tactic
            ($[$tkD:tactic]*)
            first
              | ($bigSimp:tactic; ved_has_loop; ($[$tkE:tactic]*); $appendFix:tactic; ($[$tkF:tactic]*); $topProof:tactic; ($[$tkG2:tactic]*))
              | $routeB:tactic))
        else
          `(tactic| all_goals (
            $idUnfold:tactic
            ($[$chainUnfold:tactic]*)
            $projRw:tactic
            ($[$tkD:tactic]*)
            $bigSimp:tactic
            ($[$tkE:tactic]*)
            $appendFix:tactic
            ($[$tkF:tactic]*)
            $topProof:tactic
            ($[$tkG2:tactic]*)))
      let traceHb : Nat := match sparkle.deepTraceHeartbeats.get (← getOptions) with
        | 0 => 1600000
        | n => n * 1000
      let thmCmd ← `(set_option maxRecDepth 65536 in
        set_option maxHeartbeats $(Syntax.mkNumLit (toString traceHb)) in
        theorem $thId $paramBinders* (t : Nat) :
          (($lhsSig).val t).toNat
          = (Sparkle.IR.Semantics.evalExpr
              (weOfC $nmId (fun j => ($ΓAllT).get j))
              (envOfC $nmId $irEnvT)
              (CExpr.compile $nmId $outT)).getD 0 := by
        $elabGenRw:tactic
        ($[$tkB:tactic]*)
        $congrTac:tactic
        ($[$tkC:tactic]*)
        -- the Signal-side bridge: f's runCircuitH loop against the deep
        -- spec recurrence, both through loop_trace.  For a struct
        -- output we unfold the function to expose runCircuitH, then push
        -- the field projection onto the output via runCircuitH_proj_eq
        -- (the loop's STATE is projection-independent), landing on the
        -- same outFOf shape a single Signal output produces.
        -- an output that is a bare input (a port that does not read the circuit's state) is closed by
        -- `congr 1` already: the rest then has nothing to do (and exports no state theorem)
        $mainTac:tactic)
      if (← IO.getEnv "SPARKLE_DEEP_DEBUG").isSome then
        logInfo m!"{thmCmd}"
      if (← IO.getEnv "SPARKLE_DEEP_NOTHM").isSome then
        logInfo m!"#verify_elab_deep {declName}.{portName}: defs only (SPARKLE_DEEP_NOTHM)"
        return none
      if tickOn then deepTrace fun _ => "#verify_elab_deep TICK capstone: elabSync begin"
      elabSync thmCmd
      if tickOn then deepTrace fun _ => "#verify_elab_deep TICK capstone: elabSync end (kernel addDecl done)"
      -- H2d: the state of the nested loops of a circuit whose top state was exported
      if !hasMem && !nestedNodes.isEmpty then
        let stFull := (← getCurrNamespace) ++ stateThId.getId
        if (← getEnv).contains stFull then
          let nodes ← nestedNodes.mapM fun node => do
            let blocks ← (blocksFor node).toArray.mapM fun b => do
              let idx := (Array.range node.widths.size).map (b + ·)
              pure ({ idx, pack := ← packOf node idx (← `($uId)),
                      tac := ← mkNestedProof node idx } : Tools.DeepNested.BlockCand)
            pure ({ widths := node.widths, isBool := node.isBool, blocks } : Tools.DeepNested.NodeCand)
          -- H2e: the limits are the options `ved.u2.nestedRecDepth` / `ved.u2.nestedHeartbeats` (floors; 0 = the caller's)
          let added ← liftTermElabM <| Tools.VedU2HierBudget.withNestedBudget
            (Tools.DeepNested.exportNested stFull nodes)
          deepTrace fun _ => s!"#verify_elab_deep STAGE port {k}: nested state theorems {added}"
      return some lhsSig
    -- defs-only mode: this port contributes no theorems (was `continue`
    -- when this body was a loop body)
    let some lhsSig ← bridgeBlock () | return deep0Id
    -- The per-port replay is a separate compilation unit (`let rec`
    -- lambda-lifts it): the LCNF compiler's cost on one giant do-block
    -- was superlinear (16 min and a heartbeat timeout for the whole
    -- generator).
    let rec replayBlock : Unit → CommandElabM Unit := fun _ => do
      deepTrace fun _ => s!"#verify_elab_deep STAGE port {k}: replayBlock begin"
      -- DEEP-BRIDGE (first landing): rewrite the capstone's RHS through
      -- the G1_out glue so the Signal value is stated as
      -- `evalExpr weM (envOfC …) outCone` — the ConeFold bridge's
      -- language (full width-table env, resolved cone constant), the
      -- same object #verify_elab's chain consumes.  The env is still the
      -- deep `envOfC (natJoin (irState t) inp)`; matching it to a
      -- stepModule seed and replaying regstep/state_trace is the next
      -- deep step.
      let outConeId := mkDecl s!"{base}{suffix}_deep_cone_out"
      let g1OutId := mkDecl s!"{base}{suffix}_deep_coneEval_out"
      let sigMId := mkDecl s!"{base}{suffix}_deep_signalM"
      let inpFam : Term ← `((fun t j => (($inpS) j).val t))
      -- the IR state recurrence of a deep circuit (Cdo / CdoM) at cycle `tt`
      let irStateAt (d : Ident) (tt : Term) : CommandElabM Term :=
        if hasMem then `(CdoM.irState $d $inpFam $tt)
        else `(Cdo.irState $d $nmId $inpFam $tt)
      -- the IR seed (as a `Fin … → Nat` valuation) of recurrence `d` at `tt`
      let irEnvAt (d : Ident) (tt : Term) : CommandElabM Term :=
        if hasMem then `(CdoM.irEnv $d $inpFam $tt)
        else `(natJoin (Cdo.irState $d $nmId $inpFam $tt) (fun j => ((($inpS) j).val $tt).toNat))
      -- the IR memory contents at cycle `tt` (memory-free: the zero MEnv)
      let memAtId := mkDecl s!"{base}_deep_memAt"
      let memAtZeroId := mkDecl s!"{base}_deep_memAt_zero"
      let memsAt (tt : Term) : CommandElabM Term :=
        if hasMem then `($memAtId $appArgs* $tt) else `((fun _ _ => (0 : Nat)))
      let irET ← irEnvAt deepId (← `(t))
      elabSync (← `(theorem $sigMId $paramBinders* (t : Nat) :
          (($lhsSig).val t).toNat
          = (Sparkle.IR.Semantics.evalExpr $weMId
              (envOfC $nmId $irET)
              $outConeId).getD 0 := by
        rw [$thId $appArgs* t, $g1OutId _]))
      -- ===== DEEP-BRIDGE REPLAY =====
      -- The #verify_elab chain (step / regstep / state_trace /
      -- signal_fold / signal_run) replayed over the general-theorem
      -- route's recurrence `Cdo.irState` / `CdoM.irState`.  The seed the
      -- deep recurrence evaluates cones in is
      -- `envOfC nm (natJoin (irState t) inp)`; pointwise readers
      -- (register / input / other) identify it with a stepModule
      -- map-state seed, boundedness comes free from the BitVec state
      -- (irState = stateAt.toNat < 2^w), and the register phase's mask is
      -- killed the same way.  Hypotheses are discharged by native_decide
      -- on the emitted body/stop/width constants.  With memories the
      -- iteration is `stepIterM` (state × MEnv): the memory contents at
      -- cycle t are `memAt t` (the `CMem.natView` of the deep contents),
      -- a latch slot's next value comes from `syncReadLatches` on `memAt t`,
      -- and `memstep` shows `memNexts` lands on `memAt (t+1)`.
      let deepEnvAtId := mkDecl s!"{base}_deep_envAt"
      let irFunextId := mkDecl s!"{base}_deep_irState_funext"
      let seedBndId := mkDecl s!"{base}_deep_seed_bounded"
      let rdOtherId := mkDecl s!"{base}_deep_envAt_other"
      let dRegstepId := mkDecl s!"{base}_deep_regstep"
      let dMemstepId := mkDecl s!"{base}_deep_memstep"
      let dEnvStId := mkDecl s!"{base}_deep_envSt"
      let dSt0Id := mkDecl s!"{base}_deep_st0"
      let dEnvStBndId := mkDecl s!"{base}_deep_envSt_bounded"
      let dStateTraceId := mkDecl s!"{base}_deep_state_trace"
      let regRstsD : List String := m.body.filterMap fun st =>
        match st with
        | .register _ _ (rstName, _) _ _ => some rstName
        | _ => none
      -- every state slot's input (register input / latch read address) is
      -- a wire reference, so `hv` is `simp [evalExpr]`
      let refWiresD? : Option (List String) := regs.foldr
        (fun (r : String × Sparkle.IR.AST.Expr × Int) acc =>
          match r.2.1, acc with
          | .ref w, some l => some (w :: l)
          | _, _ => none) (some [])
      -- likewise the write ports (address, data, enable) of every memory
      let memPortWires? : Option (List (String × String × String)) := mems.foldr
        (fun (mm : String × Nat × Nat × Sparkle.IR.AST.Expr × Sparkle.IR.AST.Expr
            × Sparkle.IR.AST.Expr × Sparkle.IR.AST.Expr × String) acc =>
          match mm.2.2.2.1, mm.2.2.2.2.1, mm.2.2.2.2.2.1, acc with
          | .ref a, .ref d, .ref e, some l => some ((a, d, e) :: l)
          | _, _, _, _ => none) (some [])
      -- the register phase lists state updates in BODY order (a memory's
      -- latch comes where its `.memory` statement is)
      let regNames := regs.map (·.1)
      let stateOrder : List Nat := (deepOrderBody m.body).filterMap
        fun st => match st with
          | .register out _ _ _ _ => regNames.idxOf? out
          | .memory _ _ _ _ _ _ _ _ rd cr _ _ => if cr then none else regNames.idxOf? rd
          | _ => none
      -- nm order: registers 0..nR-1, then inputs nR..nR+nI-1, then the
      -- read slots
      let nmNames : List String :=
        (regs.map (·.1)) ++ (ins.map (·.1)) ++ (combos.map (·.2.1))
      let nAll := nR + nI + nC
      let hneIds : Array Ident :=
        (List.range nAll).toArray.map fun idx => mkBinder s!"hne_{idx}"
      let rdIds : Array Ident := (List.range nAll).toArray.map fun idx =>
        if idx < nR then mkDecl s!"{base}_deep_envAt_r{idx}"
        else if idx < nR + nI then mkDecl s!"{base}_deep_envAt_i{idx - nR}"
        else mkDecl s!"{base}_deep_envAt_c{idx - nR - nI}"
      -- the read addresses of the combinational reads are wire references
      let comboRaWires? : Option (List String) := combos.foldr
        (fun (cc : Nat × String × Sparkle.IR.AST.Expr × Nat × Nat) acc =>
          match cc.2.2.1, acc with
          | .ref w, some l => some (w :: l)
          | _, _ => none) (some [])
      -- the induction conjunction's name must be UNHYGIENIC on both the
      -- `have` and its uses (mkHenv builds its uses in a separate
      -- quotation; a literal `ihc` in the outer quotation would get a
      -- macro scope the inner reference cannot see)
      let ihcId := mkBinder "ihc"
      -- the seed identity `deep_envSt t st = deep_envAt t` under the
      -- induction conjunction, as a reusable tactic block
      let mkHenv (ihcId : Ident) (hbndIds : Array Ident) :
          CommandElabM (Array (Lean.TSyntax `tactic)) := do
        let mut tacs : Array (Lean.TSyntax `tactic) := #[]
        tacs := tacs.push (← `(tactic| funext n))
        tacs := tacs.push (← `(tactic| simp only [$dEnvStId:ident]))
        for idx in List.range nAll do
          let nmS := nmNames[idx]!
          let hne := hneIds[idx]!
          let rd := rdIds[idx]!
          tacs := tacs.push (← `(tactic| by_cases $hne:ident : n = $(quote nmS)))
          if idx < nR then
            let bnds : Array Term ← hbndIds.mapM fun b => `(Nat.mod_eq_of_lt $b)
            let exs : Array (Lean.TSyntax `tactic) ← hbndIds.mapM fun b =>
              `(tactic| all_goals (try exact $b))
            tacs := tacs.push (← `(tactic| case pos =>
              subst $hne:ident
              simp [$rd:ident, $ihcId:ident, Sparkle.IR.Semantics.mask,
                $[$bnds:term],*]
              $[$exs:tactic]*))
          else
            tacs := tacs.push (← `(tactic| case pos =>
              subst $hne:ident
              simp [$rd:ident]))
        let hneTerms : Array Term := hneIds.map fun h => ⟨h.raw⟩
        let rdApp : Term ← `($rdOtherId $appArgs* t n $hneTerms*)
        tacs := tacs.push (← `(tactic| simp [$rdApp:term, $[$hneTerms:term],*]))
        pure tacs
      -- `irState t ⟨i⟩ < 2^w` for the recurrence `d`
      let mkHbnd (d : Ident) (hbndId : Ident) (i : Nat) : CommandElabM (Lean.TSyntax `tactic) := do
        let irTi ← irStateAt d (← `(t))
        if hasMem then
          `(tactic| have $hbndId:ident : $irTi ⟨$(quote i), by decide⟩ < 2 ^ $(quote regWs[i]!) := by
            simp only [CdoM.irState]
            exact BitVec.isLt _)
        else
          `(tactic| have $hbndId:ident : $irTi ⟨$(quote i), by decide⟩ < 2 ^ $(quote regWs[i]!) := by
            exact Eq.mpr (congrArg (· < 2 ^ _)
              (Cdo.irState_eq _ _ (by decide) _ _ _)) (BitVec.isLt _))
      let noReplay := sparkle.deepNoReplay.get (← getOptions)
      let bridgeOk := !noReplay && nR > 0 && refWiresD?.isSome && regRstsD.length == nReg
        && memPortWires?.isSome && stateOrder.length == nR && comboRaWires?.isSome
      let mut bridgeAudit : Array Ident := #[]
      -- `hrunC : evalAssigns weM (memAt t) bodyC (envAt t) = some env1` from
      -- `hrun` over the full body: synchronous memories are no-ops for the
      -- fold (`evalAssigns_stripSyncMem`); each combinational read is
      -- dropped in body order by `evalAssigns_comboSeeded` — the seed
      -- carries its read value, and the read address's value after the
      -- (memory-free) prefix is the address cone at the seed (the seam on
      -- the prefix), which is what the deep read slot holds
      let mkHrunCTac : CommandElabM (Lean.TSyntax `tactic) := do
        let memsT ← memsAt (← `(t))
        if !hasMem then return ← `(tactic| exact hrun)
        if !hasCombo then
          return ← `(tactic| (rw [← Tools.ConeFold.evalAssigns_stripSyncMem $weMId _ $bodyId
              (Tools.ConeFold.syncMemOnlyCheck_sound _ (by decide))]; exact hrun))
        let comboRaWires := comboRaWires?.getD []
        let mut tacs : Array (Lean.TSyntax `tactic) := #[]
        tacs := tacs.push (← `(tactic| have hb : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
            (Tools.ConeFold.stripSyncOnly $bodyId) ($deepEnvAtId $appArgs* t) = some env1 := by
          rw [← Tools.ConeFold.evalAssigns_stripSyncOnly $weMId _ $bodyId]
          exact hrun))
        let mut curT : Term ← `(Tools.ConeFold.stripSyncOnly $bodyId)
        for c in List.range nC do
          let (kk, rd, raIR, aw, dw) := combos[c]!
          let (name, _, _, waIR, wdIR, weIR, _, _) := mems[kk]!
          let clk := memClks[kk]!
          let raW := comboRaWires[c]!
          let bodyPId := mkDecl s!"{base}_deep_bodyP{c}"
          let bodyQId := mkDecl s!"{base}_deep_bodyQ{c}"
          let coneId := mkDecl s!"{base}_deep_cone_c{c}"
          let coneRawId := mkDecl s!"{base}_deep_coneRaw_c{c}"
          let portInId := mkDecl s!"{base}_deep_portIn_c{c}"
          let g1Id := mkDecl s!"{base}_deep_coneEval_c{c}"
          let rdC := rdIds[nR + nI + c]!
          let waQ ← quoteIR waIR
          let wdQ ← quoteIR wdIR
          let weQ ← quoteIR weIR
          let raQ ← quoteIR raIR
          let memStmt ← `(Sparkle.IR.AST.Stmt.memory $(quote name) $(quote aw) $(quote dw)
            $(quote clk) $waQ $wdQ $weQ $raQ $(quote rd) true [] [])
          let envPId := mkBinder s!"envP{c}"
          let hPId := mkBinder s!"hP{c}"
          let hsId := mkBinder s!"hs{c}"
          let hdenId := mkBinder s!"hdenC{c}"
          let hrdId := mkBinder s!"hrdC{c}"
          tacs := tacs.push (← `(tactic| rw [show $curT = $bodyPId ++ $memStmt :: $bodyQId by native_decide] at hb))
          tacs := tacs.push (← `(tactic| obtain ⟨$envPId:ident, $hPId:ident⟩ := Option.isSome_iff_exists.mp
            (Tools.ConeFold.evalAssigns_isSome $weMId $memsT $bodyPId (by native_decide)
              ($deepEnvAtId $appArgs* t))))
          tacs := tacs.push (← `(tactic| have $hsId:ident : Sparkle.IR.Semantics.evalExpr $weMId
              ($deepEnvAtId $appArgs* t) $coneId = some ($envPId $(quote raW)) := by
            have hres : $coneId
                = Tools.ConeFold.resolveSlicesT $wtMId 10000 $coneRawId := by
              native_decide
            rw [hres]
            exact Tools.ConeFold.cone_resolved_agrees_at_seed $weMId
              $memsT $stopAtMId $wtMId
              (Sparkle.IR.Reorder.woCheck_sound [] $bodyPId (by decide))
              (Tools.ConeFold.memFreeCheck_sound _ (by decide))
              (Tools.ConeFold.noSelfReadCheck_sound _ (by decide))
              $hPId
              (Tools.ConeFold.hwfCheck_sound $weMId $stopAtMId $bodyPId
                (by native_decide))
              (Tools.ConeFold.hwt_of_assoc $weMId $wtLId (by native_decide))
              ($seedBndId $appArgs* t)
              (Tools.ConeFold.stopAtFrozenCheck_sound $stopAtMId $bodyPId
                (by native_decide))
              (fuel := 10000) (e := $portInId)
              (hinl := by native_decide)
              10000 (by simp [$portInId:ident, Sparkle.IR.Semantics.evalExpr])))
          tacs := tacs.push (← `(tactic| have $hdenId:ident :
              (@CExpr.denote ($ΓrT ++ $ΓiT) (($ΓmT : List MemSig).get ⟨$(quote kk), by decide⟩).1
                (CEnv.join (CdoM.stateAt $deepId $inpFam t).1 ($inpFam t))
                $(comboCs[c]!)).toNat
                = $envPId $(quote raW) :=
            CdoM.toNat_denote0 $deepId $nmId (by decide) $nm0Id $nm0EqId $inpFam t _
              (by rw [$g1Id:ident]; exact $hsId:ident)))
          tacs := tacs.push (← `(tactic| have $hrdId:ident : $envPId $(quote rd)
              = Sparkle.IR.Semantics.mask $(quote dw) ($memsT $(quote name)
                  (Sparkle.IR.Semantics.mask $(quote aw) ($envPId $(quote raW)))) := by
            rw [Tools.ConeFold.evalAssigns_frame $weMId $memsT $bodyPId _ $envPId $hPId
              (Tools.ConeFold.memFreeCheck_sound _ (by decide)) $(quote rd)
              (by native_decide)]
            rw [$rdC $appArgs* t]
            have hm : ∀ x, $memAtId $appArgs* t $(quote name) x
                = CMem.natView (CdoM.stateAt $deepId $inpFam t).2
                    ⟨$(quote kk), by decide⟩ x := by
              intro x; simp [$memAtId:ident]
            rw [hm]
            exact (CdoM.irReads_eq $deepId $inpFam t ⟨$(quote c), by decide⟩ rfl rfl $hdenId).symm))
          tacs := tacs.push (← `(tactic| rw [Tools.ConeFold.evalAssigns_comboSeeded $weMId $memsT
            $bodyPId $bodyQId $(quote name) $(quote aw) $(quote dw) $(quote clk) $waQ $wdQ $weQ $raQ
            $(quote rd) [] _ $envPId _ $hPId (by simp [Sparkle.IR.Semantics.evalExpr]) $hrdId] at hb))
          curT ← `($bodyPId ++ $bodyQId)
        tacs := tacs.push (← `(tactic| rw [show $curT = $bodyCId by native_decide] at hb))
        tacs := tacs.push (← `(tactic| exact hb))
        `(tactic| ($[$tacs:tactic]*))
      if bridgeOk && k == 0 then
        let regWiresD := refWiresD?.getD []
        let memPortWires := memPortWires?.getD []
        let irTt ← irStateAt deepId (← `(t))
        let irTs ← irStateAt deepId (← `(t + 1))
        let irEt ← irEnvAt deepId (← `(t))
        let memsT ← memsAt (← `(t))
        elabSync (← `(def $deepEnvAtId $paramBinders* (t : Nat) :
            Sparkle.IR.Semantics.Env :=
          envOfC $nmId $irEt))
        if hasMem then
          elabSync (← `(theorem $seedBndId $paramBinders* (t : Nat) :
              ∀ n, $deepEnvAtId $appArgs* t n < 2 ^ $weMId n := by
            intro n
            unfold $deepEnvAtId
            apply envOfC_bounded
            intro i
            have hag : ∀ i : Fin ($ΓAllT).length,
                $weMId ($nmId i) = ($ΓAllT).get i := by
              native_decide
            rw [hag i]
            erw [CdoM.irEnv_eq]
            exact BitVec.isLt _))
        else
          elabSync (← `(theorem $irFunextId $paramBinders* (t : Nat) :
              $irTt = fun i => (Cdo.stateAt $deepId $inpFam t i).toNat := by
            funext i
            exact Cdo.irState_eq _ _ (by decide) _ t i))
          elabSync (← `(theorem $seedBndId $paramBinders* (t : Nat) :
              ∀ n, $deepEnvAtId $appArgs* t n < 2 ^ $weMId n := by
            intro n
            unfold $deepEnvAtId
            apply envOfC_bounded
            intro i
            have hag : ∀ i : Fin (($ΓrT ++ $ΓiT : List Nat)).length,
                $weMId ($nmId i) = (($ΓrT ++ $ΓiT : List Nat)).get i := by
              native_decide
            rw [hag i, $irFunextId $appArgs*]
            rw [natJoin_eq_join (Cdo.stateAt $deepId $inpFam t)
              (fun j => (($inpS) j).val t) i]
            exact BitVec.isLt _))
        -- pointwise readers
        for idx in List.range nAll do
          let nmS := nmNames[idx]!
          let rdId := rdIds[idx]!
          let rhs : Term ← if idx < nR then
              `($irTt ⟨$(quote idx), by decide⟩)
            else if idx < nR + nI then
              `(((($inpS) ⟨$(quote (idx - nR)), by decide⟩).val t).toNat)
            else
              `(CdoM.irReads $deepId $inpFam t ⟨$(quote (idx - nR - nI)), by decide⟩)
          elabSync (← `(theorem $rdId $paramBinders* (t : Nat) :
              $deepEnvAtId $appArgs* t $(quote nmS) = $rhs := by
            unfold $deepEnvAtId
            rw [show $(quote nmS) = $nmId ⟨$(quote idx), by decide⟩ from rfl,
              envOfC_names _ _ (by decide)]
            rfl))
        -- names outside the register/input family read 0
        let hneBinders ← (List.range nAll).toArray.mapM fun idx => do
          let h : Ident := hneIds[idx]!
          `(Lean.Parser.Term.bracketedBinderF| ($h:ident : n ≠ $(quote nmNames[idx]!)))
        let hneSymm : Array Term ← (List.range nAll).toArray.mapM
          fun idx => do
            let h : Ident := hneIds[idx]!
            `(Ne.symm $h:ident)
        elabSync (← `(theorem $rdOtherId $paramBinders* (t : Nat)
            (n : String) $hneBinders* :
            $deepEnvAtId $appArgs* t n = 0 := by
          simp [$deepEnvAtId:ident, envOfC, chainMap, List.finRange,
            $nmId:ident, $[$hneSymm:term],*]))
        -- the IR memory contents at cycle t: the natView of the deep contents
        if hasMem then
          let memAtBody ← do
            let mut acc ← `((0 : Nat))
            for kk in (List.range nM).reverse do
              let (name, _, _, _, _, _, _, _) := mems[kk]!
              acc ← `(if nm == $(quote name) then
                CMem.natView (CdoM.stateAt $deepId $inpFam t).2 ⟨$(quote kk), by decide⟩ i
                else $acc)
            pure acc
          elabSync (← `(def $memAtId $paramBinders* (t : Nat) :
              Sparkle.IR.Semantics.MEnv := fun nm i => $memAtBody))
          elabSync (← `(theorem $memAtZeroId $paramBinders* :
              $memAtId $appArgs* 0 = fun _ _ => 0 := by
            funext nm i
            simp [$memAtId:ident, CMem.natView, CdoM.stateAt, $minitsEqId:ident]))
          bridgeAudit := bridgeAudit.push memAtZeroId
        -- the stripped-body run, for the seam facts
        let hrunCTac ← mkHrunCTac
        -- one step lemma: the cone of `eIn` at the seed evaluates to what
        -- `eIn` evaluates to after the combinational fold
        let mkStep (stepId : Ident) (coneId coneRawId : Ident) (eIn : Term) :
            CommandElabM Unit := do
          elabSync (← `(theorem $stepId $paramBinders* (t : Nat)
              {env1 : Sparkle.IR.Semantics.Env} {v : Nat}
              (hrun : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
                $bodyId ($deepEnvAtId $appArgs* t) = some env1)
              (hv : Sparkle.IR.Semantics.evalExpr $weMId env1 $eIn = some v) :
              Sparkle.IR.Semantics.evalExpr $weMId ($deepEnvAtId $appArgs* t)
                $coneId = some v := by
            have hres : $coneId
                = Tools.ConeFold.resolveSlicesT $wtMId 10000 $coneRawId := by
              native_decide
            rw [hres]
            have hrunC : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
                $bodyC ($deepEnvAtId $appArgs* t) = some env1 := by
              $hrunCTac:tactic
            exact Tools.ConeFold.cone_resolved_agrees_at_seed $weMId
              $memsT $stopAtMId $wtMId
              (Sparkle.IR.Reorder.woCheck_sound [] $bodyC (by decide))
              (Tools.ConeFold.memFreeCheck_sound _ (by decide))
              (Tools.ConeFold.noSelfReadCheck_sound _ (by decide))
              hrunC
              (Tools.ConeFold.hwfCheck_sound $weMId $stopAtMId $bodyC
                (by native_decide))
              (Tools.ConeFold.hwt_of_assoc $weMId $wtLId (by native_decide))
              ($seedBndId $appArgs* t)
              (Tools.ConeFold.stopAtFrozenCheck_sound $stopAtMId $bodyC
                (by native_decide))
              (fuel := 10000) (e := $eIn)
              (hinl := by native_decide)
              10000 hv))
        -- per-slot step + the register phase
        let mut stepIds : Array Ident := #[]
        for i in List.range nR do
          let (rn, _, _) := regs[i]!
          let sanit := Sparkle.Backend.Verilog.sanitizeName rn
          let coneId := mkDecl s!"{base}_deep_cone_{sanit}"
          let coneRawId := mkDecl s!"{base}_deep_coneRaw_{sanit}"
          let regInId := mkDecl s!"{base}_deep_regIn_{sanit}"
          let stepId := mkDecl s!"{base}_deep_step_{sanit}"
          stepIds := stepIds.push stepId
          bridgeAudit := bridgeAudit.push stepId
          mkStep stepId coneId coneRawId (← `($regInId))
        -- per-write-port step (memories)
        if hasMem then
          for kk in List.range nM do
            for tag in ["wa", "wd", "we"] do
              let stepId := mkDecl s!"{base}_deep_step_m{kk}_{tag}"
              bridgeAudit := bridgeAudit.push stepId
              mkStep stepId (mkDecl s!"{base}_deep_cone_m{kk}_{tag}")
                (mkDecl s!"{base}_deep_coneRaw_m{kk}_{tag}")
                (← `($(mkDecl s!"{base}_deep_portIn_m{kk}_{tag}")))
        -- regstep
        let mut nextsItems : Array Term := #[]
        let mut pre : Array (Lean.TSyntax `tactic) := #[]
        let mut finalArgs : Array Term := #[]
        let mut closers : Array (Lean.TSyntax `tactic) := #[]
        let mut slRws : Array Term := #[]
        if hasMem then
          pre := pre.push (← `(tactic| have hrunC : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
              $bodyC ($deepEnvAtId $appArgs* t) = some env1 := by
            $hrunCTac:tactic))
        let hrunCRef : Term ← if hasMem then `(hrunC) else `(hrun)
        for i in stateOrder do
          let (rn, _, _) := regs[i]!
          nextsItems := nextsItems.push (← `(($(quote rn), $irTs ⟨$(quote i), by decide⟩)))
        for i in List.range nR do
          let (rn, _, _) := regs[i]!
          let sanit := Sparkle.Backend.Verilog.sanitizeName rn
          let coneId := mkDecl s!"{base}_deep_cone_{sanit}"
          let regInId := mkDecl s!"{base}_deep_regIn_{sanit}"
          let g1Id := mkDecl s!"{base}_deep_coneEval_r{i}"
          let w := regWiresD[i]!
          let hrstId := mkBinder s!"hrst{i}"
          let hstepId := mkBinder s!"hstep{i}"
          let hnextId := mkBinder s!"hnext{i}"
          let hbndId := mkBinder s!"hbnd{i}"
          pre := pre.push (← `(tactic| have $hstepId:ident :=
            $(stepIds[i]!) $appArgs* t hrun
              (show Sparkle.IR.Semantics.evalExpr $weMId env1 $regInId
                  = some (env1 $(quote w)) by
                simp [$regInId:ident, Sparkle.IR.Semantics.evalExpr])))
          if i < nReg then
            let rstName := regRstsD[i]!
            pre := pre.push (← `(tactic| have $hrstId:ident :
                env1 $(quote rstName) = 0 := by
              have hfr := Tools.ConeFold.evalAssigns_frame $weMId $memsT
                $bodyC _ env1 $hrunCRef
                (Tools.ConeFold.memFreeCheck_sound _ (by decide))
                $(quote rstName) (by native_decide)
              rw [hfr]
              simp [$deepEnvAtId:ident, envOfC, chainMap, List.finRange,
                $nmId:ident]))
            if hasMem then
              let fidId := fidIds[i]!
              pre := pre.push (← `(tactic| have $hnextId:ident :
                  $irTs ⟨$(quote i), by decide⟩ = env1 $(quote w) :=
                CdoM.irState_succ_cone $deepId $nmId (by decide) $inpFam t
                  ⟨$(quote i), by decide⟩ $fidId
                  (by rw [$g1Id:ident]; exact $hstepId:ident)))
              pre := pre.push (← `(tactic| have $hbndId:ident :
                  env1 $(quote w) < 2 ^ $(quote regWs[i]!) := by
                rw [← $hnextId:ident]
                simp only [CdoM.irState]
                exact BitVec.isLt _))
            else
              pre := pre.push (← `(tactic| have $hnextId:ident :
                  $irTs ⟨$(quote i), by decide⟩ = env1 $(quote w) := by
                simp only [Cdo.irState]
                rw [$g1Id:ident]
                show (Sparkle.IR.Semantics.evalExpr $weMId
                  ($deepEnvAtId $appArgs* t) $coneId).getD 0 = _
                rw [$hstepId:ident]
                rfl))
              pre := pre.push (← `(tactic| have $hbndId:ident :
                  env1 $(quote w) < 2 ^ $(quote regWs[i]!) := by
                rw [← $hnextId:ident]
                exact Eq.mpr (congrArg (· < 2 ^ _)
                  (Cdo.irState_eq _ _ (by decide) _ _ _)) (BitVec.isLt _)))
            finalArgs := finalArgs.push (← `(Nat.mod_eq_of_lt $hbndId:ident))
            finalArgs := finalArgs.push (← `($hrstId:ident))
            finalArgs := finalArgs.push (← `($hnextId:ident))
            closers := closers.push (← `(tactic| all_goals (try exact ($hnextId:ident).symm)))
            closers := closers.push (← `(tactic| all_goals (try exact $hnextId:ident)))
          else
            -- latch slot of memory kk: its next value is the contents at
            -- the read address; `syncReadLatches` on `memAt t` lands there
            let kk := i - nReg
            let (name, aw, dw, _, _, _, raIR, rd) := mems[kk]!
            let fidLId := mkDecl s!"{base}{suffix}_deep_fidelity_latch{i}"
            let hslId := mkBinder s!"hsl{i}"
            let raQ ← quoteIR raIR
            pre := pre.push (← `(tactic| have $hnextId:ident :
                $irTs ⟨$(quote i), by decide⟩
                  = ((CdoM.stateAt $deepId $inpFam t).2 ⟨$(quote kk), by decide⟩
                      (BitVec.ofNat $(quote aw) (env1 $(quote w)))).toNat :=
              CdoM.irState_succ_latch $deepId $nmId (by decide) $inpFam t
                ⟨$(quote i), by decide⟩ ⟨$(quote kk), by decide⟩ _ $fidLId
                (by rw [$g1Id:ident]; exact $hstepId:ident)))
            pre := pre.push (← `(tactic| have $hslId:ident :
                Sparkle.IR.Semantics.syncReadLatches $weMId $memsT $(quote name)
                  $(quote aw) $(quote dw) [($raQ, $(quote rd))] env1
                = some [($(quote rd), $irTs ⟨$(quote i), by decide⟩)] := by
              simp only [Sparkle.IR.Semantics.syncReadLatches,
                Sparkle.IR.Semantics.evalExpr, Option.bind_eq_bind, Option.bind_some]
              rw [$hnextId:ident]
              have hm : ∀ x, $memAtId $appArgs* t $(quote name) x
                  = CMem.natView (CdoM.stateAt $deepId $inpFam t).2
                      ⟨$(quote kk), by decide⟩ x := by
                intro x; simp [$memAtId:ident]
              rw [hm, CMem.natView_latch (CdoM.stateAt $deepId $inpFam t).2
                ⟨$(quote kk), by decide⟩ (aw := $(quote aw)) (dw := $(quote dw)) rfl rfl]
              rfl))
            slRws := slRws.push ⟨hslId.raw⟩
        elabSync (← `(theorem $dRegstepId $paramBinders* (t : Nat)
            {env1 : Sparkle.IR.Semantics.Env}
            (hrun : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
              $bodyId ($deepEnvAtId $appArgs* t) = some env1) :
            Sparkle.IR.Semantics.regNexts $weMId $memsT $bodyId env1
              = some [$nextsItems,*] := by
          $[$pre:tactic]*
          simp only [$bodyId:ident, Sparkle.IR.Semantics.regNexts,
            Sparkle.IR.Semantics.evalExpr, Option.bind_eq_bind,
            Option.bind_some, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte,
            List.cons_append, List.nil_append, $[$slRws:term],*]
          simp [Sparkle.IR.Semantics.mask, $weMId:ident, -Fin.zero_eta,
            -Fin.mk_zero, -Fin.mk_one, $[$finalArgs:term],*]
          repeat' (apply And.intro)
          $[$closers:tactic]*))
        -- memstep: the memory phase lands on the next cycle's contents
        if hasMem then
          let mut mpre : Array (Lean.TSyntax `tactic) := #[]
          let mut payRws : Array Term := #[]
          let mut viewRws : Array Term := #[]
          for kk in List.range nM do
            let (name, aw, dw, waIR, wdIR, weIR, _, _) := mems[kk]!
            let (waW, wdW, weW) := memPortWires[kk]!
            let ports : List (String × String × Sparkle.IR.AST.Expr × Term) :=
              [("wa", waW, waIR, ← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).1)),
               ("wd", wdW, wdIR, ← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.1)),
               ("we", weW, weIR, ← `((CdoM.writes $deepId ⟨$(quote kk), by decide⟩).2.2))]
            let mut hdenIds : Array Ident := #[]
            for (tag, w, portIR, proj) in ports do
              let stepId := mkDecl s!"{base}_deep_step_m{kk}_{tag}"
              let g1Id := mkDecl s!"{base}_deep_coneEval_m{kk}_{tag}"
              let portInId := mkDecl s!"{base}_deep_portIn_m{kk}_{tag}"
              let hstepId := mkBinder s!"hstep_m{kk}_{tag}"
              let hdenId := mkBinder s!"hden_m{kk}_{tag}"
              let hpayId := mkBinder s!"hpay_m{kk}_{tag}"
              let portQ ← quoteIR portIR
              hdenIds := hdenIds.push hdenId
              mpre := mpre.push (← `(tactic| have $hstepId:ident :=
                $stepId $appArgs* t hrun
                  (show Sparkle.IR.Semantics.evalExpr $weMId env1 $portInId
                      = some (env1 $(quote w)) by
                    simp [$portInId:ident, Sparkle.IR.Semantics.evalExpr])))
              mpre := mpre.push (← `(tactic| have $hdenId:ident :
                  (CExpr.denote (CdoM.fullEnv $deepId
                      (CEnv.join (CdoM.stateAt $deepId $inpFam t).1 ($inpFam t))
                      (CdoM.stateAt $deepId $inpFam t).2)
                    $proj).toNat = env1 $(quote w) :=
                CdoM.toNat_denote $deepId $nmId (by decide) $inpFam t _
                  (by rw [$g1Id:ident]; exact $hstepId:ident)))
              -- generic in the resolution state: `memNexts` threads the
              -- state updated by the EARLIER memories into a later
              -- memory's port evaluation (a payload in the total fragment
              -- never reads it)
              mpre := mpre.push (← `(tactic| have $hpayId:ident :
                  ∀ mems : Sparkle.IR.Semantics.MEnv,
                  Sparkle.IR.Semantics.evalPayload $weMId mems env1 $(quote name)
                    $(quote aw) $(quote dw) $portQ = some (env1 $(quote w)) := by
                intro mems
                rw [Tools.ConeFold.evalPayload_evalOk _ _ _ _ _ _ _ (by native_decide)]
                simp [Sparkle.IR.Semantics.evalExpr]))
              payRws := payRws.push ⟨hpayId.raw⟩
            viewRws := viewRws.push (← `(CdoM.memUpd_natView $deepId _ _
              ⟨$(quote kk), by decide⟩ $(hdenIds[0]!) $(hdenIds[1]!) $(hdenIds[2]!) i))
          elabSync (← `(theorem $dMemstepId $paramBinders* (t : Nat)
              {env1 : Sparkle.IR.Semantics.Env}
              (hrun : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
                $bodyId ($deepEnvAtId $appArgs* t) = some env1) :
              Sparkle.IR.Semantics.memNexts $weMId $bodyId $memsT env1
                = some ($memAtId $appArgs* (t + 1)) := by
            $[$mpre:tactic]*
            simp only [$bodyId:ident, Sparkle.IR.Semantics.memNexts,
              Sparkle.IR.Semantics.memWritePorts, Option.bind_eq_bind,
              $[$payRws:term],* , Option.bind_some]
            congr 1
            funext nm i
            -- the IR's update is an `ite` at the function level
            have ite_app : ∀ {c : Prop} [Decidable c]
                (f g : Sparkle.IR.Semantics.MEnv) (nm : String) (i : Nat),
                (if c then f else g) nm i = if c then f nm i else g nm i := by
              intro c _ f g nm i
              split <;> rfl
            simp only [ite_app, $memAtId:ident, CdoM.stateAt_succ_mem, $[$viewRws:term],*]
            repeat' split
            all_goals simp_all))
          bridgeAudit := bridgeAudit.push dMemstepId
        -- map-state seed, initial state, boundedness
        let envStBody ← do
          let mut acc ← `((0 : Nat))
          -- read slots: the seed carries the deep read value (comboReads
          -- recomputes and overwrites it in the fold — this only lets the
          -- seeded-read seam lemma drop the statement)
          for c in (List.range nC).reverse do
            let (_, rd, _, _, _) := combos[c]!
            acc ← `(if n == $(quote rd) then
              CdoM.irReads $deepId $inpFam t ⟨$(quote c), by decide⟩ else $acc)
          for j in (List.range nI).reverse do
            let (n, _) := ins[j]!
            acc ← `(if n == $(quote n) then
              ((($inpS) ⟨$(quote j), by decide⟩).val t).toNat else $acc)
          for i in (List.range nR).reverse do
            let (rn, _, _) := regs[i]!
            acc ← `(if n == $(quote rn) then
              Sparkle.IR.Semantics.mask $(quote regWs[i]!) (st $(quote rn))
              else $acc)
          pure acc
        elabSync (← `(def $dEnvStId $paramBinders* (t : Nat)
            (st : String → Nat) : Sparkle.IR.Semantics.Env :=
          fun n => $envStBody))
        let st0Body ← do
          let mut acc ← `((0 : Nat))
          for i in (List.range nR).reverse do
            let (rn, _, _) := regs[i]!
            let initT : Term ← if hasMem then `((CdoM.inits $deepId ⟨$(quote i), by decide⟩).toNat)
              else `((Cdo.inits $deepId ⟨$(quote i), by decide⟩).toNat)
            acc ← `(if n == $(quote rn) then $initT else $acc)
          pure acc
        elabSync (← `(def $dSt0Id : String → Nat := fun n => $st0Body))
        -- boundedness of the seed, by an EXPLICIT case cascade over the
        -- chain (registers, inputs, read slots — the seed's own order).
        -- `repeat' split` was used before; on a 7-register seed `split`'s
        -- internal simp exceeds its step limit, and `repeat'` swallows
        -- that failure and leaves the chain unsplit (the residual goal
        -- then went to `omega`, which cannot see through the `ite`).
        let chainEntries : List (String × Nat × Nat) :=
          (List.range nR).map (fun i => ((regs[i]!).1, regWs[i]!, (0 : Nat)))
          ++ (List.range nI).map (fun j => ((ins[j]!).1, inWs[j]!, (1 : Nat)))
          ++ (List.range nC).map (fun c => ((combos[c]!).2.1, comboWs[c]!, (2 : Nat)))
        -- built as a FLAT tactic array (the file's established shape for
        -- generated scripts): nesting `by_cases` with `case`/`·` blocks
        -- inside one `(tactic| ( … ))` quotation does not parse.
        -- `rotate_left` moves the remaining (negative) goal to the front,
        -- so the chain is walked without focusing syntax.
        let mut bndTacs : Array (Lean.TSyntax `tactic) := #[]
        for (e, idx) in chainEntries.toArray.zipIdx do
          let (name, w, kind) := e
          let hId := mkBinder s!"hc{idx}"
          let predT : Term ← `((n == $(quote name)) = true)
          let wRfl : Term ← `(show $weMId $(quote name) = $(quote w) from rfl)
          let closer : Lean.TSyntax `tactic ← match kind with
            | 0 => `(tactic| exact Nat.mod_lt _ (Nat.two_pow_pos _))
            | 1 => `(tactic| exact BitVec.isLt _)
            | _ => `(tactic| (simp only [CdoM.irReads]; exact BitVec.isLt _))
          bndTacs := bndTacs.push (← `(tactic| by_cases $hId:ident : $predT:term))
          bndTacs := bndTacs.push (← `(tactic| rotate_left))
          bndTacs := bndTacs.push (← `(tactic| set_option linter.deprecated false in rw [if_neg $hId:ident]))
          bndTacs := bndTacs.push (← `(tactic| rotate_left))
          bndTacs := bndTacs.push (← `(tactic| set_option linter.deprecated false in rw [if_pos $hId:ident, beq_iff_eq.mp $hId:ident, $wRfl:term]))
          bndTacs := bndTacs.push closer
        bndTacs := bndTacs.push (← `(tactic| exact Nat.two_pow_pos _))
        elabSync (← `(theorem $dEnvStBndId $paramBinders* (t : Nat)
            (st : String → Nat) :
            ∀ n, $dEnvStId $appArgs* t st n < 2 ^ $weMId n := by
          intro n
          simp only [$dEnvStId:ident]
          $[$bndTacs:tactic]*))
        -- state_trace
        let stateConj ← do
          let mut conjs : Array Term := #[]
          for i in List.range nR do
            let (rn, _, _) := regs[i]!
            conjs := conjs.push (← `(st $(quote rn) = $irTt ⟨$(quote i), by decide⟩))
          let mut acc : Term := conjs.back!
          for c in conjs.pop.reverse do
            acc ← `($c ∧ $acc)
          pure acc
        let hbndIds : Array Ident :=
          (List.range nR).toArray.map fun i => mkBinder s!"hbnd{i}"
        let mut hbndTacs : Array (Lean.TSyntax `tactic) := #[]
        for i in List.range nR do
          hbndTacs := hbndTacs.push (← mkHbnd deepId hbndIds[i]! i)
        let henvTacs ← mkHenv ihcId hbndIds
        let stateZeroSimp : Lean.TSyntax `tactic ← if hasMem then
            `(tactic| simp [$dSt0Id:ident, CdoM.irState, CdoM.stateAt])
          else `(tactic| simp [$dSt0Id:ident, Cdo.irState])
        if hasMem then
          -- the induction step, as its own quotation (one quotation for the
          -- whole theorem exceeds the elaborator's recursion depth)
          let succTac : Lean.TSyntax `tactic ← `(tactic| (
            intro st' ms' h
            simp only [Tools.ConeFold.stepIterM, Option.bind_eq_bind] at h
            cases hprev : Tools.ConeFold.stepIterM $weMId $bodyId
                ($dEnvStId $appArgs*) $dSt0Id ($memAtId $appArgs* 0) t with
            | none => rw [hprev] at h; simp at h
            | some p =>
              obtain ⟨st, ms⟩ := p
              rw [hprev] at h
              simp only [Option.bind_some] at h
              have $ihcId:ident := (ih hprev).1
              have hms := (ih hprev).2
              subst hms
              $[$hbndTacs:tactic]*
              have henv : $dEnvStId $appArgs* t st
                  = $deepEnvAtId $appArgs* t := by
                $[$henvTacs:tactic]*
              rw [henv] at h
              simp only [Sparkle.IR.Semantics.stepModule,
                Option.bind_eq_bind] at h
              cases hrun : Sparkle.IR.Semantics.evalAssigns $weMId
                  ($memAtId $appArgs* t) $bodyId ($deepEnvAtId $appArgs* t) with
              | none => rw [hrun] at h; simp at h
              | some env1 =>
                rw [hrun] at h
                simp only [Option.bind_some] at h
                rw [$dRegstepId $appArgs* t hrun, $dMemstepId $appArgs* t hrun] at h
                simp only [Option.bind_some, Option.some_inj, Prod.mk.injEq] at h
                obtain ⟨h1, h2⟩ := h
                subst h1
                subst h2
                refine ⟨?_, rfl⟩
                simp [Sparkle.IR.Semantics.applyNexts]))
          let zeroTac : Lean.TSyntax `tactic ← `(tactic| (
            intro st ms h
            simp only [Tools.ConeFold.stepIterM, Option.some_inj, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1
            subst h2
            refine ⟨?_, rfl⟩
            $stateZeroSimp:tactic))
          elabSync (← `(theorem $dStateTraceId $paramBinders* :
              ∀ (t : Nat) {st : String → Nat} {ms : Sparkle.IR.Semantics.MEnv},
              Tools.ConeFold.stepIterM $weMId $bodyId ($dEnvStId $appArgs*)
                $dSt0Id ($memAtId $appArgs* 0) t = some (st, ms)
                → ($stateConj) ∧ ms = $memAtId $appArgs* t := by
            intro t
            induction t with
            | zero => $zeroTac:tactic
            | succ t ih => $succTac:tactic))
        else
          elabSync (← `(theorem $dStateTraceId $paramBinders* :
              ∀ (t : Nat) {st : String → Nat},
              Tools.ConeFold.stepIter $weMId $bodyId ($dEnvStId $appArgs*)
                $dSt0Id t = some st → $stateConj := by
            intro t
            induction t with
            | zero =>
              intro st h
              simp only [Tools.ConeFold.stepIter, Option.some_inj] at h
              subst h
              $stateZeroSimp:tactic
            | succ t ih =>
              intro st' h
              simp only [Tools.ConeFold.stepIter, Option.bind_eq_bind] at h
              cases hprev : Tools.ConeFold.stepIter $weMId $bodyId
                  ($dEnvStId $appArgs*) $dSt0Id t with
              | none => rw [hprev] at h; simp at h
              | some st =>
                rw [hprev] at h
                simp only [Option.bind_some] at h
                have $ihcId:ident := ih hprev
                $[$hbndTacs:tactic]*
                have henv : $dEnvStId $appArgs* t st
                    = $deepEnvAtId $appArgs* t := by
                  $[$henvTacs:tactic]*
                rw [henv] at h
                simp only [Sparkle.IR.Semantics.stepModule,
                  Option.bind_eq_bind] at h
                cases hrun : Sparkle.IR.Semantics.evalAssigns $weMId
                    (fun _ _ => 0) $bodyId ($deepEnvAtId $appArgs* t) with
                | none => rw [hrun] at h; simp at h
                | some env1 =>
                  rw [hrun] at h
                  simp only [Option.bind_some] at h
                  rw [$dRegstepId $appArgs* t hrun] at h
                  rw [Tools.ConeFold.memNexts_memFree $weMId $bodyId
                    (Tools.ConeFold.memFreeCheck_sound _ (by decide))]
                    at h
                  simp only [Option.bind_some, Option.some_inj] at h
                  subst h
                  simp [Sparkle.IR.Semantics.applyNexts]))
      if bridgeOk && k == 0 then
        bridgeAudit := bridgeAudit ++ #[seedBndId, rdOtherId, dRegstepId,
          dEnvStBndId, dStateTraceId]
        if !hasMem then bridgeAudit := bridgeAudit.push irFunextId
      -- per-port: the output cone at the seed, and the Signal-level chain
      if bridgeOk then
        let dStepOutId := mkDecl s!"{base}{suffix}_deep_step_out"
        let dSigFoldId := mkDecl s!"{base}{suffix}_deep_signal_fold"
        let dSigRunId := mkDecl s!"{base}{suffix}_deep_signal_run"
        let memsT ← memsAt (← `(t))
        let hrunCTac ← mkHrunCTac
        -- this port's Signal value over the SHARED recurrence (the first
        -- port's Cdo): irState only reads next/inits (and writes/minits),
        -- which every port's Cdo of a struct circuit shares syntactically
        let sigM0Id := mkDecl s!"{base}{suffix}_deep_signalM0"
        let irE0T ← irEnvAt deep0Id (← `(t))
        if k == 0 then
          elabSync (← `(theorem $sigM0Id $paramBinders* (t : Nat) :
              (($lhsSig).val t).toNat
              = (Sparkle.IR.Semantics.evalExpr $weMId
                  (envOfC $nmId $irE0T)
                  $outConeId).getD 0 := $sigMId $appArgs* t))
        else
          let congrRw : Lean.TSyntax `tactic ← if hasMem then
              `(tactic| rw [$sigMId $appArgs* t,
                CdoM.irEnv_congr $deepId $deep0Id $inpFam rfl rfl rfl rfl rfl])
            else
              `(tactic| rw [$sigMId $appArgs* t,
                Cdo.irState_congr $deepId $deep0Id $nmId $inpFam rfl rfl])
          elabSync (← `(theorem $sigM0Id $paramBinders* (t : Nat) :
              (($lhsSig).val t).toNat
              = (Sparkle.IR.Semantics.evalExpr $weMId
                  (envOfC $nmId $irE0T)
                  $outConeId).getD 0 := by
            $congrRw:tactic))
        elabSync (← `(theorem $dStepOutId $paramBinders* (t : Nat)
            {env1 : Sparkle.IR.Semantics.Env} {v : Nat}
            (hrun : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
              $bodyId ($deepEnvAtId $appArgs* t) = some env1)
            (hv : Sparkle.IR.Semantics.evalExpr $weMId env1
              (.ref $(quote portName)) = some v) :
            Sparkle.IR.Semantics.evalExpr $weMId ($deepEnvAtId $appArgs* t)
              $outConeId = some v := by
          have hres : $outConeId
              = Tools.ConeFold.resolveSlicesT $wtMId 10000 $outConeRawId := by
            native_decide
          rw [hres]
          have hrunC : Sparkle.IR.Semantics.evalAssigns $weMId $memsT
              $bodyC ($deepEnvAtId $appArgs* t) = some env1 := by
            $hrunCTac:tactic
          exact Tools.ConeFold.cone_resolved_agrees_at_seed $weMId
            $memsT $stopAtMId $wtMId
            (Sparkle.IR.Reorder.woCheck_sound [] $bodyC (by decide))
            (Tools.ConeFold.memFreeCheck_sound _ (by decide))
            (Tools.ConeFold.noSelfReadCheck_sound _ (by decide))
            hrunC
            (Tools.ConeFold.hwfCheck_sound $weMId $stopAtMId $bodyC
              (by native_decide))
            (Tools.ConeFold.hwt_of_assoc $weMId $wtLId (by native_decide))
            ($seedBndId $appArgs* t)
            (Tools.ConeFold.stopAtFrozenCheck_sound $stopAtMId $bodyC
              (by native_decide))
            (fuel := 10000) (e := .ref $(quote portName))
            (hinl := by native_decide)
            10000 hv))
        let hbndIds : Array Ident :=
          (List.range nR).toArray.map fun i => mkBinder s!"hbnd{i}"
        let mut hbndTacs : Array (Lean.TSyntax `tactic) := #[]
        for i in List.range nR do
          hbndTacs := hbndTacs.push (← mkHbnd deep0Id hbndIds[i]! i)
        let henvTacs ← mkHenv ihcId hbndIds
        if hasMem then
          elabSync (← `(theorem $dSigFoldId $paramBinders* (t : Nat)
              {st : String → Nat} {ms : Sparkle.IR.Semantics.MEnv}
              {env1 : Sparkle.IR.Semantics.Env}
              (hstep : Tools.ConeFold.stepIterM $weMId $bodyId
                ($dEnvStId $appArgs*) $dSt0Id ($memAtId $appArgs* 0) t = some (st, ms))
              (hrun : Sparkle.IR.Semantics.evalAssigns $weMId ms
                $bodyId ($dEnvStId $appArgs* t st) = some env1) :
              (($lhsSig).val t).toNat = env1 $(quote portName) := by
            have $ihcId:ident := ($dStateTraceId $appArgs* t hstep).1
            have hms := ($dStateTraceId $appArgs* t hstep).2
            subst hms
            $[$hbndTacs:tactic]*
            have henv : $dEnvStId $appArgs* t st = $deepEnvAtId $appArgs* t := by
              $[$henvTacs:tactic]*
            rw [henv] at hrun
            have hout := $dStepOutId $appArgs* t hrun
              (show Sparkle.IR.Semantics.evalExpr $weMId env1
                  (.ref $(quote portName)) = some (env1 $(quote portName)) by
                simp [Sparkle.IR.Semantics.evalExpr])
            rw [$sigM0Id $appArgs* t]
            show (Sparkle.IR.Semantics.evalExpr $weMId ($deepEnvAtId $appArgs* t)
              $outConeId).getD 0 = _
            rw [hout]
            rfl))
          elabSync (← `(theorem $dSigRunId $paramBinders* (K : Nat) :
              ∃ envs, Sparkle.IR.Semantics.runModule $weMId $bodyId
                  (fun td s => $dEnvStId $appArgs* (K - 1 - td) s) K $dSt0Id
                  (fun _ _ => 0) = some envs
                ∧ ∀ t, t < K → ∃ env1, envs[t]? = some env1
                  ∧ (($lhsSig).val t).toNat = env1 $(quote portName) := by
            rw [← $memAtZeroId $appArgs*]
            obtain ⟨envs, henvs⟩ := Option.isSome_iff_exists.mp
              (Tools.ConeFold.runModule_isSomeM $weMId $bodyId (by decide)
                (fun td s => $dEnvStId $appArgs* (K - 1 - td) s) K $dSt0Id
                ($memAtId $appArgs* 0))
            refine ⟨envs, henvs, ?_⟩
            intro t ht
            have henvs' : Sparkle.IR.Semantics.runModule $weMId $bodyId
                (fun td s => $dEnvStId $appArgs* (0 + (K - 1 - td)) s) K $dSt0Id
                ($memAtId $appArgs* 0) = some envs := by
              rw [Tools.ConeFold.runModule_seed_congr $weMId $bodyId K
                (fun td s => $dEnvStId $appArgs* (0 + (K - 1 - td)) s)
                (fun td s => $dEnvStId $appArgs* (K - 1 - td) s)
                (fun td htd => by simp only [Nat.zero_add])]
              exact henvs
            obtain ⟨st', ms', env1, hsi, hev, hget⟩ :=
              Tools.ConeFold.runModule_stepIterM $weMId $bodyId
                ($dEnvStId $appArgs*) K 0 $dSt0Id ($memAtId $appArgs* 0) envs henvs' t ht
            refine ⟨env1, hget, ?_⟩
            have hsi' : Tools.ConeFold.stepIterM $weMId $bodyId
                ($dEnvStId $appArgs*) $dSt0Id ($memAtId $appArgs* 0) t = some (st', ms') := by
              rw [Tools.ConeFold.stepIterM_seed_congr $weMId $bodyId
                ($dEnvStId $appArgs*)
                (fun tt s => $dEnvStId $appArgs* (0 + tt) s) $dSt0Id
                ($memAtId $appArgs* 0) t
                (fun tt htt => by simp only [Nat.zero_add])]
              exact hsi
            have hev' : Sparkle.IR.Semantics.evalAssigns $weMId ms'
                $bodyId ($dEnvStId $appArgs* t st') = some env1 := by
              have h0 : (0 : Nat) + t = t := by omega
              rw [← h0]
              exact hev
            exact $dSigFoldId $appArgs* t hsi' hev'))
        else
          elabSync (← `(theorem $dSigFoldId $paramBinders* (t : Nat)
              {st : String → Nat} {env1 : Sparkle.IR.Semantics.Env}
              (hstep : Tools.ConeFold.stepIter $weMId $bodyId
                ($dEnvStId $appArgs*) $dSt0Id t = some st)
              (hrun : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0)
                $bodyId ($dEnvStId $appArgs* t st) = some env1) :
              (($lhsSig).val t).toNat = env1 $(quote portName) := by
            have $ihcId:ident := $dStateTraceId $appArgs* t hstep
            $[$hbndTacs:tactic]*
            have henv : $dEnvStId $appArgs* t st = $deepEnvAtId $appArgs* t := by
              $[$henvTacs:tactic]*
            rw [henv] at hrun
            have hout := $dStepOutId $appArgs* t hrun
              (show Sparkle.IR.Semantics.evalExpr $weMId env1
                  (.ref $(quote portName)) = some (env1 $(quote portName)) by
                simp [Sparkle.IR.Semantics.evalExpr])
            rw [$sigM0Id $appArgs* t]
            show (Sparkle.IR.Semantics.evalExpr $weMId ($deepEnvAtId $appArgs* t)
              $outConeId).getD 0 = _
            rw [hout]
            rfl))
          elabSync (← `(theorem $dSigRunId $paramBinders* (K : Nat) :
              ∃ envs, Sparkle.IR.Semantics.runModule $weMId $bodyId
                  (fun td s => $dEnvStId $appArgs* (K - 1 - td) s) K $dSt0Id
                  (fun _ _ => 0) = some envs
                ∧ ∀ t, t < K → ∃ env1, envs[t]? = some env1
                  ∧ (($lhsSig).val t).toNat = env1 $(quote portName) := by
            obtain ⟨envs, henvs⟩ := Option.isSome_iff_exists.mp
              (Tools.ConeFold.runModule_isSome $weMId $bodyId
                (Tools.ConeFold.memFreeCheck_sound _ (by decide))
                (by native_decide)
                (fun td s => $dEnvStId $appArgs* (K - 1 - td) s) K $dSt0Id)
            refine ⟨envs, henvs, ?_⟩
            intro t ht
            have henvs' : Sparkle.IR.Semantics.runModule $weMId $bodyId
                (fun td s => $dEnvStId $appArgs* (0 + (K - 1 - td)) s) K $dSt0Id
                (fun _ _ => 0) = some envs := by
              rw [Tools.ConeFold.runModule_seed_congr $weMId $bodyId K
                (fun td s => $dEnvStId $appArgs* (0 + (K - 1 - td)) s)
                (fun td s => $dEnvStId $appArgs* (K - 1 - td) s)
                (fun td htd => by simp only [Nat.zero_add])]
              exact henvs
            obtain ⟨st', env1, hsi, hev, hget⟩ :=
              Tools.ConeFold.runModule_stepIter $weMId $bodyId
                (Tools.ConeFold.memFreeCheck_sound _ (by decide))
                ($dEnvStId $appArgs*) K 0 $dSt0Id envs henvs' t ht
            refine ⟨env1, hget, ?_⟩
            have hsi' : Tools.ConeFold.stepIter $weMId $bodyId
                ($dEnvStId $appArgs*) $dSt0Id t = some st' := by
              rw [Tools.ConeFold.stepIter_seed_congr $weMId $bodyId
                ($dEnvStId $appArgs*)
                (fun tt s => $dEnvStId $appArgs* (0 + tt) s) $dSt0Id t
                (fun tt htt => by simp only [Nat.zero_add])]
              exact hsi
            have hev' : Sparkle.IR.Semantics.evalAssigns $weMId (fun _ _ => 0)
                $bodyId ($dEnvStId $appArgs* t st') = some env1 := by
              have h0 : (0 : Nat) + t = t := by omega
              rw [← h0]
              exact hev
            exact $dSigFoldId $appArgs* t hsi' hev'))
        bridgeAudit := bridgeAudit ++ #[sigM0Id, dStepOutId, dSigFoldId, dSigRunId]
      else
        logInfo m!"#verify_elab_deep {declName}: IR replay skipped ({if noReplay then "sparkle.deepNoReplay" else "a state or memory-port input is not a wire reference, or the register/reset bookkeeping is irregular"}); the certified statement is the capstone {thId.getId}"
      -- audit the capstone AND every fidelity theorem: elabCommand
      -- recovers failed tactic blocks as sorry, and a sorry'd fidelity
      -- proof would silently demote the result to the unverified twin.
      -- A kernel-rejected declaration ("has metavariables") is absent:
      -- getConstInfo throws, so it can never be reported PROVEN.  The
      -- generated names are SIMPLE and land in the current namespace —
      -- resolve them there (a bare-name lookup silently found nothing
      -- inside `namespace …`).
      for aud in #[thId] ++ fidIds ++ fidLIds ++ fidCIds ++ fidMemIds ++ #[fidOutId] ++ bridgeAudit do
        let full ← liftCoreM <| Lean.resolveGlobalConstNoOverload aud
        let ci ← liftCoreM <| Lean.getConstInfo full
        if ci.type.hasExprMVar || (ci.value?.map (·.hasExprMVar)).getD false then
          throwError "#verify_elab_deep {declName}: generated proof {aud.getId} FAILED (metavariables)"
        let axioms ← liftCoreM <| Lean.collectAxioms full
        if axioms.contains ``sorryAx then
          throwError "#verify_elab_deep {declName}: generated proof {aud.getId} FAILED (sorryAx) — see the errors above"
      let portTag := if structName?.isSome then s!".{portName}" else ""
      let replayTag := if bridgeOk then s!"; IR replay {base}{suffix}_deep_signal_run" else "; IR replay skipped"
      if hasMem then
        logInfo m!"#verify_elab_deep {declName}{portTag}: PROVEN via CdoM.elab_general — {thId.getId} ({nReg} registers, {nM} memories ({nC} combinational reads), {nI} inputs; axioms clean; fidelity: {fidIds.size} slot cones + {fidMemIds.size} write-port cones + {fidCIds.size} read addresses + out = the elaborated IR, by unfolding{replayTag})"
      else
        logInfo m!"#verify_elab_deep {declName}{portTag}: PROVEN via Cdo.elab_general — {thId.getId} ({nR} registers, {nI} inputs; axioms clean; fidelity: {fidIds.size} register cones + out = the elaborated IR, by unfolding{replayTag})"
    replayBlock ()
    pure deep0Id

  let optsNow ← getOptions
  let wantPorts : List String :=
    if structName?.isSome then ((sparkle.deepPorts.get optsNow).splitOn ",").filter (· != "") else []
  for (((portName, wOut), proj?, isBoolOut), outC, outIR) in jobs do
    if !wantPorts.isEmpty && !wantPorts.contains portName then continue
    let k := portIdx
    portIdx := portIdx + 1
    -- H2d (`sparkle.deepContinue`, set by the hierarchical checker): a port whose block throws is reported
    -- (`<decl>.<port>: FAILED`, after its errors) and the NEXT port is still attempted; the checker needs the
    -- state of one port and tolerates the failure of another (a port that does not read the circuit's own
    -- loop, such as the output of a nested circuit, cannot export it).
    if sparkle.deepContinue.get (← getOptions) then
      try deep0Id := ← portBlock k portName wOut proj? isBoolOut outC outIR deep0Id
      catch e =>
        logError e.toMessageData
        logInfo m!"#verify_elab_deep {declName}.{portName}: FAILED"
    else
      deep0Id := ← portBlock k portName wOut proj? isBoolOut outC outIR deep0Id

end Tools.DeepElab
