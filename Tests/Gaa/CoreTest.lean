/-
  GAA stage (a) tests: the controls of notes/gaa/design.md §3.3 that apply to
  the core, a counter with up/down rules, and `#gaa_assert_axioms` (allowlist, fails the build) for T1-T3.
-/
import Sparkle.Gaa.Theorems
import Sparkle.Gaa.AxiomCheck

namespace Sparkle.Gaa.Test
open Sparkle.Gaa

/-! ### Counter with up/down rules: registers [cnt:8], inputs [inc:1, dec:1] -/

abbrev CG : List Nat := [8]
abbrev CI : List Nat := [1, 1]

def cnt : E CG CI 8 := .reg ⟨0, by decide⟩
def inc : E CG CI 1 := .inp ⟨0, by decide⟩
def dec : E CG CI 1 := .inp ⟨1, by decide⟩

def up : Rule CG CI :=
  Rule.ofList inc [⟨⟨0, by decide⟩, .add cnt (.const 1)⟩]
def down : Rule CG CI :=
  Rule.ofList dec [⟨⟨0, by decide⟩, .sub cnt (.const 1)⟩]

def st5 : St CG := fun | ⟨0, _⟩ => 5#8
def inp (a b : Bool) : In CI
  | ⟨0, _⟩ => if a then 1#1 else 0#1
  | ⟨1, _⟩ => if b then 1#1 else 0#1
def cnt' (s : St CG) (a b : Bool) : BitVec 8 := cycle [up, down] s (inp a b) ⟨0, by decide⟩

-- both enabled: `up` wins (they conflict on cnt); only one fires
example : cnt' st5 true true = 6#8 := by decide +kernel
example : cnt' st5 false true = 4#8 := by decide +kernel
example : cnt' st5 true false = 6#8 := by decide +kernel
example : cnt' st5 false false = 5#8 := by decide +kernel
example : (fired [up, down] st5 (inp true true)).length = 1 := by decide +kernel
example : (fired [up, down] st5 (inp false false)).length = 0 := by decide +kernel
-- wraparound
example : cycle [up, down] (fun | ⟨0, _⟩ => 255#8) (inp true false) ⟨0, by decide⟩ = 0#8 := by decide +kernel
-- T1 on a concrete instance
example : cycle [up, down] st5 (inp true true)
    = serial (inp true true) (fired [up, down] st5 (inp true true)) st5 :=
  T1 _ _ _
#eval (cnt' st5 true true, cnt' st5 false true, cnt' st5 false false)

/-! ### Conditional hold puts x in R -/

abbrev HG : List Nat := [1, 8]   -- p, x

def hp : E HG [] 1 := .reg ⟨0, by decide⟩
def hx : E HG [] 8 := .reg ⟨1, by decide⟩

/-- `if p then x <~ 1` with guard `true`: the write is `mux p 1 x`. -/
def holdRule : Rule HG [] :=
  Rule.ofList (.const 1) [⟨⟨1, by decide⟩, .mux hp (.const 1) hx⟩]

example : holdRule.inR ⟨0, by decide⟩ = true := by decide +kernel   -- p
example : holdRule.inR ⟨1, by decide⟩ = true := by decide +kernel   -- x (the hold path)
example : holdRule.inW ⟨0, by decide⟩ = false := by decide +kernel
example : holdRule.inW ⟨1, by decide⟩ = true := by decide +kernel

/-! ### Wrong footprint (negative): without `x` in R, `body_reads` is false.
States agree on the wrong footprint {p} but the written values differ. -/

def sA : St HG
  | ⟨0, _⟩ => (0 : BitVec 1)
  | ⟨1, _⟩ => (3 : BitVec 8)
def sB : St HG
  | ⟨0, _⟩ => (0 : BitVec 1)
  | ⟨1, _⟩ => (4 : BitVec 8)
def noIn : In [] := fun j => j.elim0

example : sA ⟨0, by decide⟩ = sB ⟨0, by decide⟩ := by decide +kernel              -- agree on {p}
example : holdRule.body sA noIn ⟨1, by decide⟩ ≠ holdRule.body sB noIn ⟨1, by decide⟩ := by
  decide +kernel                                                                  -- 3 ≠ 4
-- the computed footprint rules this out: the lemma applies only with x ∈ R
example : holdRule.inR ⟨1, by decide⟩ = true := by decide +kernel

/-! ### Never-fire example (design §3.3, §5.2): a, b, c, all guards true.
a: x <~ 1;  b: x <~ 2; y <~ 1;  c: y <~ 2.  `a` and `c` fire, `b` does not. -/

abbrev XG : List Nat := [8, 8]   -- x, y
abbrev X : Fin 2 := ⟨0, by decide⟩
abbrev Y : Fin 2 := ⟨1, by decide⟩

def ra : Rule XG [] := Rule.ofList (.const 1) [⟨X, .const 1⟩]
def rb : Rule XG [] := Rule.ofList (.const 1) [⟨X, .const 2⟩, ⟨Y, .const 1⟩]
def rc : Rule XG [] := Rule.ofList (.const 1) [⟨Y, .const 2⟩]

def s0 : St XG
  | ⟨0, _⟩ => 0#8
  | ⟨1, _⟩ => 0#8

-- fired list, identified by write sets (x?, y?): a = (T,F), b = (T,T), c = (F,T)
example : (fired [ra, rb, rc] s0 noIn).map (fun r => (r.inW X, r.inW Y))
    = [(true, false), (false, true)] := by decide +kernel
example : cycle [ra, rb, rc] s0 noIn X = 1#8 := by decide +kernel
example : cycle [ra, rb, rc] s0 noIn Y = 2#8 := by decide +kernel

/-! ### T1 holds, commutativity of bodies does not (design §5.3).
a: y <~ x;  b: x <~ 1;  start x = y = 0.  `compatible a b`. -/

def ca : Rule XG [] := Rule.ofList (.const 1) [⟨Y, E.reg (Γ := XG) (Δ := []) X⟩]
def cb : Rule XG [] := Rule.ofList (.const 1) [⟨X, .const 1⟩]

example : compatible ca cb = true := by decide +kernel
example : compatible cb ca = false := by decide +kernel
-- hardware cycle = serial a;b = (x, y) = (1, 0)
example : (cycle [ca, cb] s0 noIn X, cycle [ca, cb] s0 noIn Y) = (1#8, 0#8) := by decide +kernel
example : (serial noIn [ca, cb] s0 X, serial noIn [ca, cb] s0 Y) = (1#8, 0#8) := by decide +kernel
-- the other order gives (1, 1): bodies do not commute
example : (serial noIn [cb, ca] s0 X, serial noIn [cb, ca] s0 Y) = (1#8, 1#8) := by decide +kernel

/-! ### T3: invariant `x ≤ 1` of the hold rule is preserved by every cycle -/

example (s : St HG) : (s ⟨1, by decide⟩).toNat ≤ 1 →
    ((cycle [holdRule] s noIn) ⟨1, by decide⟩).toNat ≤ 1 :=
  T3 [holdRule] [holdRule] (fun r hr => hr)
    (fun s : St HG => (s ⟨1, by decide⟩).toNat ≤ 1)
    (by
      intro r hr s x hs _
      obtain rfl := List.mem_singleton.1 hr
      show (holdRule.body s x ⟨1, by decide⟩).toNat ≤ 1
      have hw : holdRule.writes ⟨1, by decide⟩ = some (.mux hp (.const 1) hx) := rfl
      simp only [Rule.body, hw, E.denote, hp, hx]
      show (if s ⟨0, by decide⟩ = 1#1 then (1#8 : BitVec 8) else s ⟨1, by decide⟩).toNat ≤ 1
      split
      · decide
      · exact hs)
    s noIn

/-! ### Axioms -/

#gaa_assert_axioms T1
#gaa_assert_axioms T2
#gaa_assert_axioms T3

end Sparkle.Gaa.Test
