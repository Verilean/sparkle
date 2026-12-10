/-!
Compatibility lemmas for Lean theorem names that were renamed after Sparkle's
oldest supported Lean version.  They let the Tools proofs avoid deprecated
names on newer Lean versions without dropping support for older ones.
-/

namespace Tools.LintCompat

theorem ifPos {p : Prop} [Decidable p] {α : Sort u} {t e : α} (h : p) :
    (if p then t else e) = t := by
  simp [h]

theorem ifNeg {p : Prop} [Decidable p] {α : Sort u} {t e : α} (h : ¬ p) :
    (if p then t else e) = e := by
  simp [h]

theorem ifTrue {α : Sort u} {t e : α} : (if True then t else e) = t := rfl

theorem ifFalse {α : Sort u} {t e : α} : (if False then t else e) = e := rfl

theorem ditePos {p : Prop} [Decidable p] {α : Sort u} {t : p → α}
    {e : ¬ p → α} (h : p) : dite p t e = t h := by
  simp [h]

theorem diteNeg {p : Prop} [Decidable p] {α : Sort u} {t : p → α}
    {e : ¬ p → α} (h : ¬ p) : dite p t e = e h := by
  simp [h]


end Tools.LintCompat
