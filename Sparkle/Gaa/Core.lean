/-
  Guarded atomic actions, stage (a): the typed rule core.

  Self-contained (core Lean only).  Registers are a width list `Γ`,
  per-cycle inputs a width list `Δ`.  A `Rule` is a guard plus at most one
  write per register; footprints are computed from the syntax.  See
  `notes/gaa/design.md` §3.2, §4.

  Choice of expression type: a small own type `E`, with the constructor set
  and the denotation of `CExpr` (`Tools/DeepElab.lean`), instead of `CExpr`
  itself.  `CExpr` sits in a heavy tools module, has one flat variable
  context (registers ++ inputs, needing casts through `List.append`), and
  carries compile machinery that stage (a) does not use.  `E` keeps
  registers and inputs in separate contexts, so a register read is typed by
  `Γ.get i` directly.
-/

namespace Sparkle.Gaa

/-- Typed deep expressions over registers `Γ` and inputs `Δ` (widths). -/
inductive E (Γ Δ : List Nat) : Nat → Type where
  | const {w} (v : Nat) : E Γ Δ w
  | reg (i : Fin Γ.length) : E Γ Δ (Γ.get i)
  | inp (j : Fin Δ.length) : E Γ Δ (Δ.get j)
  | add {w} (a b : E Γ Δ w) : E Γ Δ w
  | sub {w} (a b : E Γ Δ w) : E Γ Δ w
  | mul {w} (a b : E Γ Δ w) : E Γ Δ w
  | and {w} (a b : E Γ Δ w) : E Γ Δ w
  | or {w} (a b : E Γ Δ w) : E Γ Δ w
  | xor {w} (a b : E Γ Δ w) : E Γ Δ w
  | shl {w} (a b : E Γ Δ w) : E Γ Δ w
  | shr {w} (a b : E Γ Δ w) : E Γ Δ w
  | not {w} (a : E Γ Δ w) : E Γ Δ w
  | neg {w} (a : E Γ Δ w) : E Γ Δ w
  | mux {w} (c : E Γ Δ 1) (t e : E Γ Δ w) : E Γ Δ w
  | eq {w} (a b : E Γ Δ w) : E Γ Δ 1
  | lt {w} (a b : E Γ Δ w) : E Γ Δ 1
  | le {w} (a b : E Γ Δ w) : E Γ Δ 1
  | slt {w} (a b : E Γ Δ w) : E Γ Δ 1
  | sle {w} (a b : E Γ Δ w) : E Γ Δ 1
  | cat {w₁ w₂} (a : E Γ Δ w₁) (b : E Γ Δ w₂) : E Γ Δ (w₁ + w₂)
  | slice {w} (a : E Γ Δ w) (hi lo : Nat) : E Γ Δ (hi - lo + 1)

/-- Register state: one `BitVec` per register. -/
abbrev St (Γ : List Nat) := ∀ i : Fin Γ.length, BitVec (Γ.get i)

/-- Input valuation for one cycle. -/
abbrev In (Δ : List Nat) := ∀ j : Fin Δ.length, BitVec (Δ.get j)

variable {Γ Δ : List Nat}

/-- Value of an expression at register state `s` and inputs `x`. -/
def E.denote (s : St Γ) (x : In Δ) : {w : Nat} → E Γ Δ w → BitVec w
  | _, .const v => BitVec.ofNat _ v
  | _, .reg i => s i
  | _, .inp j => x j
  | _, .add a b => a.denote s x + b.denote s x
  | _, .sub a b => a.denote s x - b.denote s x
  | _, .mul a b => a.denote s x * b.denote s x
  | _, .and a b => a.denote s x &&& b.denote s x
  | _, .or a b => a.denote s x ||| b.denote s x
  | _, .xor a b => a.denote s x ^^^ b.denote s x
  | _, .shl a b => a.denote s x <<< (b.denote s x).toNat
  | _, .shr a b => a.denote s x >>> (b.denote s x).toNat
  | _, .not a => ~~~(a.denote s x)
  | _, .neg a => -(a.denote s x)
  | _, .mux c t e => if c.denote s x = 1#1 then t.denote s x else e.denote s x
  | _, .eq a b => if a.denote s x = b.denote s x then 1#1 else 0#1
  | _, .lt a b => if a.denote s x < b.denote s x then 1#1 else 0#1
  | _, .le a b => if a.denote s x ≤ b.denote s x then 1#1 else 0#1
  | _, .slt a b => if (a.denote s x).toInt < (b.denote s x).toInt then 1#1 else 0#1
  | _, .sle a b => if (a.denote s x).toInt ≤ (b.denote s x).toInt then 1#1 else 0#1
  | _, .cat a b => a.denote s x ++ b.denote s x
  | _, .slice a hi lo => (a.denote s x).extractLsb' lo (hi - lo + 1)

/-- Does the expression syntactically read register `k`? -/
def E.usesReg (k : Fin Γ.length) : {w : Nat} → E Γ Δ w → Bool
  | _, .const _ => false
  | _, .reg i => decide (i = k)
  | _, .inp _ => false
  | _, .add a b => a.usesReg k || b.usesReg k
  | _, .sub a b => a.usesReg k || b.usesReg k
  | _, .mul a b => a.usesReg k || b.usesReg k
  | _, .and a b => a.usesReg k || b.usesReg k
  | _, .or a b => a.usesReg k || b.usesReg k
  | _, .xor a b => a.usesReg k || b.usesReg k
  | _, .shl a b => a.usesReg k || b.usesReg k
  | _, .shr a b => a.usesReg k || b.usesReg k
  | _, .not a => a.usesReg k
  | _, .neg a => a.usesReg k
  | _, .mux c t e => c.usesReg k || t.usesReg k || e.usesReg k
  | _, .eq a b => a.usesReg k || b.usesReg k
  | _, .lt a b => a.usesReg k || b.usesReg k
  | _, .le a b => a.usesReg k || b.usesReg k
  | _, .slt a b => a.usesReg k || b.usesReg k
  | _, .sle a b => a.usesReg k || b.usesReg k
  | _, .cat a b => a.usesReg k || b.usesReg k
  | _, .slice a _ _ => a.usesReg k

/-- A rule: a guard (width 1) and at most one write per register.  A write
is the right-hand side for that register; a conditional write is a `mux` with
the register itself as the else branch, so the hold path is a register read. -/
structure Rule (Γ Δ : List Nat) where
  guard : E Γ Δ 1
  writes : ∀ i : Fin Γ.length, Option (E Γ Δ (Γ.get i))

/-- Build a rule from a list of writes; for a register written twice the first
write wins.  (The `writes` field itself allows one write per register by
construction.) -/
def Rule.ofList (guard : E Γ Δ 1) (ws : List (Σ i : Fin Γ.length, E Γ Δ (Γ.get i))) :
    Rule Γ Δ where
  guard := guard
  writes := fun i => ws.findSome? fun w => if h : w.1 = i then some (h ▸ w.2) else none

/-- `i` is written by the rule. -/
def Rule.inW (r : Rule Γ Δ) (i : Fin Γ.length) : Bool := (r.writes i).isSome

/-- `i` is read by the guard or by some right-hand side. -/
def Rule.inR (r : Rule Γ Δ) (i : Fin Γ.length) : Bool :=
  r.guard.usesReg i ||
    (List.finRange Γ.length).any fun j =>
      match r.writes j with
      | some e => e.usesReg i
      | none => false

/-- The guard holds at state `s`, inputs `x`. -/
def Rule.guardV (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : Bool :=
  decide (r.guard.denote s x = 1#1)

/-- Simultaneous update: every right-hand side reads the start state `s`. -/
def Rule.body (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : St Γ := fun i =>
  match r.writes i with
  | some e => e.denote s x
  | none => s i

/-- Atomic rule step: all writes or nothing. -/
def Rule.run (r : Rule Γ Δ) (s : St Γ) (x : In Δ) : Option (St Γ) :=
  if r.guardV s x then some (r.body s x) else none

/-- Serial run of a list of rules; a rule whose guard fails is skipped. -/
def serial (x : In Δ) : List (Rule Γ Δ) → St Γ → St Γ
  | [], s => s
  | r :: rs, s => serial x rs ((r.run s x).getD s)

/-- `a` earlier than `b` may fire with `b` only if `a` writes nothing `b`
reads or writes.  Asymmetric. -/
def compatible (a b : Rule Γ Δ) : Bool :=
  (List.finRange Γ.length).all fun i => !a.inW i || (!b.inR i && !b.inW i)

/-- Greedy firing set over the schedule (first = highest priority): guards on
the cycle-start state; keep a rule if compatible with every kept earlier one. -/
def fired (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) : List (Rule Γ Δ) :=
  sched.foldl
    (fun acc r => if r.guardV s x && acc.all (fun a => compatible a r) then acc ++ [r] else acc)
    []

/-- Hardware cycle: every fired rule reads the cycle-start state.  At most
one fired rule writes any register (`compatible` forbids `W ∩ W`). -/
def cycle (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) : St Γ := fun i =>
  match (fired sched s x).find? (fun r => r.inW i) with
  | some r => r.body s x i
  | none => s i

/-- One-rule-at-a-time step of the spec. -/
def oneStep (rules : List (Rule Γ Δ)) (x : In Δ) (s s' : St Γ) : Prop :=
  ∃ r ∈ rules, r.run s x = some s'

end Sparkle.Gaa
