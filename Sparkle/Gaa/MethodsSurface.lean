/-
  GAA unit E, part 2: what the `rules module` / `rules do` surface syntax needs from the core.

  * `Ren.at`: the placement of a template at an offset of the design registers;
  * messages of the core checks as `Option String` (the elaborator evaluates them, so that a refusal is
    reported with the core's own `FlattenError` message): `RuleC.flattenMsg`, `flattenOutMsg`,
    `resolveMsg`, `checkTemplatesMsg`, `checkDisjointMsg`;
  * skeleton templates (names, signatures, calls; no registers or bodies) so that the declaration-level
    checks `resolveCall`, `Template.check`, `checkTemplates` run on exactly what the source names;
  * `RuleP.ext_fin` and `flattenAll_of_free`: how the generated theorems link the written-out flattened
    rules to `flatten`.
-/
import Sparkle.Gaa.MethodsTheorems

set_option linter.unusedVariables false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

/-! ### Placement -/

/-- The registers of a template placed at `off ..` of the design registers. -/
def Ren.at (ΓT Γ : List Nat) (off : Nat) (h : off + ΓT.length ≤ Γ.length)
    (hw : ∀ k : Fin ΓT.length, Γ.get ⟨k.val + off, by have := k.isLt; omega⟩ = ΓT.get k) :
    Ren ΓT Γ where
  f := fun k => ⟨k.val + off, by have := k.isLt; omega⟩
  hw := hw

/-! ### Messages of the core checks -/

/-- The message of the refusal of `flatten`, if any. -/
def RuleC.flattenMsg {Γ Δ : List Nat} {D : Design Γ} (rc : RuleC D Δ) : Option String :=
  (Except.err? rc.flatten).map FlattenError.msg

/-- The message of the refusal of `flattenOut`, if any. -/
def flattenOutMsg {Γ Δ : List Nat} (D : Design Γ) {w : Nat} (o : EC Γ Δ w) : Option String :=
  (Except.err? (flattenOut D o)).map FlattenError.msg

/-- The message of the refusal of a written call. -/
def resolveMsg {Γ : List Nat} (insts : List (Inst Γ)) (c : RawCall) : Option String :=
  (Except.err? (resolveCall insts c)).map FlattenError.msg

def checkTemplatesMsg (reg : List Template) : Option String :=
  (checkTemplatesE reg |> Except.err?).map FlattenError.msg

def checkDisjointMsg {Γ : List Nat} (insts : List (Inst Γ)) : Option String :=
  (checkDisjointE insts |> Except.err?).map FlattenError.msg

/-! ### Skeletons -/

/-- A template with the names, signatures and calls of the source and nothing else (no registers, the
bodies are constants).  `vms`: `(name, params, result width, called methods)`; `ams`: `(name, params,
called methods)`. -/
def Template.sk (name : String) (vms : List (String × List Nat × Nat × List String))
    (ams : List (String × List Nat × List String)) (nested : List String) : Template where
  name := name
  regs := []
  vms := vms.map fun (n, ps, w, cs) => ⟨n, ps, w, .const 1, .const 0, cs⟩
  ams := ams.map fun (n, ps, cs) => ⟨n, ps, .const 1, [], cs⟩
  nested := nested

/-- An instance of a skeleton (placed on no register). -/
def Inst.sk (name : String) (vms : List (String × List Nat × Nat × List String))
    (ams : List (String × List Nat × List String)) (nested : List String) : Inst [] :=
  ⟨name, Template.sk name vms ams nested, ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩⟩

/-! ### Linking the written-out rules to `flatten` -/

theorem RuleP.ext_fin {Γ Δ : List Nat} {r r' : RuleP Γ Δ} (hg : r.guard = r'.guard)
    (hw : ∀ i, r.writes i = r'.writes i) : r = r' := by
  cases r; cases r'
  simp only at hg
  subst hg
  congr
  funext i
  exact hw i

/-- No rule of the list is refused. -/
def refusalFree {Γ Δ : List Nat} {D : Design Γ} (l : List (RuleC D Δ)) : Bool :=
  l.all fun rc => rc.refusal.isNone

theorem flattenAll_of_free {Γ Δ : List Nat} {D : Design Γ} :
    ∀ (l : List (RuleC D Δ)), refusalFree l = true → flattenAll l = .ok (l.map flattenOk)
  | [], _ => rfl
  | rc :: rs, h => by
    simp only [refusalFree, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq] at h
    have h1 := (RuleC.flatten_ok_iff rc).2 h.1
    have h2 := flattenAll_of_free rs (by simpa [refusalFree] using h.2)
    simp only [flattenAll, h1, h2, List.map_cons, flattenOk]

end Sparkle.Gaa.Methods
