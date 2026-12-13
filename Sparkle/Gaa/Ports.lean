/-
  Guarded atomic actions, unit D: port-annotated registers.

  Implements `notes/gaa/ports-design.md` §2-§4 (frozen).  The stage (a)
  definitions of `Core.lean` are used unchanged; `erase` maps a ported rule to
  a stage (a) `Rule`, `lift0` maps back with every port 0.
-/
import Sparkle.Gaa.Core

namespace Sparkle.Gaa

/-- Register ports of the EHR-like discipline. -/
inductive Port | p0 | p1
  deriving DecidableEq

variable {Γ Δ : List Nat}

/-- Typed expressions with ported register reads: `E` with `reg` replaced by
`regAt`. -/
inductive EP (Γ Δ : List Nat) : Nat → Type where
  | const {w} (v : Nat) : EP Γ Δ w
  | regAt (p : Port) (i : Fin Γ.length) : EP Γ Δ (Γ.get i)
  | inp (j : Fin Δ.length) : EP Γ Δ (Δ.get j)
  | add {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | sub {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | mul {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | and {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | or {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | xor {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | shl {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | shr {w} (a b : EP Γ Δ w) : EP Γ Δ w
  | not {w} (a : EP Γ Δ w) : EP Γ Δ w
  | neg {w} (a : EP Γ Δ w) : EP Γ Δ w
  | mux {w} (c : EP Γ Δ 1) (t e : EP Γ Δ w) : EP Γ Δ w
  | eq {w} (a b : EP Γ Δ w) : EP Γ Δ 1
  | lt {w} (a b : EP Γ Δ w) : EP Γ Δ 1
  | le {w} (a b : EP Γ Δ w) : EP Γ Δ 1
  | slt {w} (a b : EP Γ Δ w) : EP Γ Δ 1
  | sle {w} (a b : EP Γ Δ w) : EP Γ Δ 1
  | cat {w₁ w₂} (a : EP Γ Δ w₁) (b : EP Γ Δ w₂) : EP Γ Δ (w₁ + w₂)
  | slice {w} (a : EP Γ Δ w) (hi lo : Nat) : EP Γ Δ (hi - lo + 1)

/-- Value of a ported expression: a read at port `p` of register `i` reads
`v p i`. -/
def EP.denote (v : Port → St Γ) (x : In Δ) : {w : Nat} → EP Γ Δ w → BitVec w
  | _, .const n => BitVec.ofNat _ n
  | _, .regAt p i => v p i
  | _, .inp j => x j
  | _, .add a b => a.denote v x + b.denote v x
  | _, .sub a b => a.denote v x - b.denote v x
  | _, .mul a b => a.denote v x * b.denote v x
  | _, .and a b => a.denote v x &&& b.denote v x
  | _, .or a b => a.denote v x ||| b.denote v x
  | _, .xor a b => a.denote v x ^^^ b.denote v x
  | _, .shl a b => a.denote v x <<< (b.denote v x).toNat
  | _, .shr a b => a.denote v x >>> (b.denote v x).toNat
  | _, .not a => ~~~(a.denote v x)
  | _, .neg a => -(a.denote v x)
  | _, .mux c t e => if c.denote v x = 1#1 then t.denote v x else e.denote v x
  | _, .eq a b => if a.denote v x = b.denote v x then 1#1 else 0#1
  | _, .lt a b => if a.denote v x < b.denote v x then 1#1 else 0#1
  | _, .le a b => if a.denote v x ≤ b.denote v x then 1#1 else 0#1
  | _, .slt a b => if (a.denote v x).toInt < (b.denote v x).toInt then 1#1 else 0#1
  | _, .sle a b => if (a.denote v x).toInt ≤ (b.denote v x).toInt then 1#1 else 0#1
  | _, .cat a b => a.denote v x ++ b.denote v x
  | _, .slice a hi lo => (a.denote v x).extractLsb' lo (hi - lo + 1)

/-- Does the expression syntactically read register `k` at port `p`? -/
def EP.uses (p : Port) (k : Fin Γ.length) : {w : Nat} → EP Γ Δ w → Bool
  | _, .const _ => false
  | _, .regAt q i => decide (q = p) && decide (i = k)
  | _, .inp _ => false
  | _, .add a b => a.uses p k || b.uses p k
  | _, .sub a b => a.uses p k || b.uses p k
  | _, .mul a b => a.uses p k || b.uses p k
  | _, .and a b => a.uses p k || b.uses p k
  | _, .or a b => a.uses p k || b.uses p k
  | _, .xor a b => a.uses p k || b.uses p k
  | _, .shl a b => a.uses p k || b.uses p k
  | _, .shr a b => a.uses p k || b.uses p k
  | _, .not a => a.uses p k
  | _, .neg a => a.uses p k
  | _, .mux c t e => c.uses p k || t.uses p k || e.uses p k
  | _, .eq a b => a.uses p k || b.uses p k
  | _, .lt a b => a.uses p k || b.uses p k
  | _, .le a b => a.uses p k || b.uses p k
  | _, .slt a b => a.uses p k || b.uses p k
  | _, .sle a b => a.uses p k || b.uses p k
  | _, .cat a b => a.uses p k || b.uses p k
  | _, .slice a _ _ => a.uses p k

/-- Drop the ports. -/
def EP.erase : {w : Nat} → EP Γ Δ w → E Γ Δ w
  | _, .const n => .const n
  | _, .regAt _ i => .reg i
  | _, .inp j => .inp j
  | _, .add a b => .add a.erase b.erase
  | _, .sub a b => .sub a.erase b.erase
  | _, .mul a b => .mul a.erase b.erase
  | _, .and a b => .and a.erase b.erase
  | _, .or a b => .or a.erase b.erase
  | _, .xor a b => .xor a.erase b.erase
  | _, .shl a b => .shl a.erase b.erase
  | _, .shr a b => .shr a.erase b.erase
  | _, .not a => .not a.erase
  | _, .neg a => .neg a.erase
  | _, .mux c t e => .mux c.erase t.erase e.erase
  | _, .eq a b => .eq a.erase b.erase
  | _, .lt a b => .lt a.erase b.erase
  | _, .le a b => .le a.erase b.erase
  | _, .slt a b => .slt a.erase b.erase
  | _, .sle a b => .sle a.erase b.erase
  | _, .cat a b => .cat a.erase b.erase
  | _, .slice a hi lo => .slice a.erase hi lo

/-- Put every read at port 0. -/
def E.lift0 : {w : Nat} → E Γ Δ w → EP Γ Δ w
  | _, .const n => .const n
  | _, .reg i => .regAt .p0 i
  | _, .inp j => .inp j
  | _, .add a b => .add a.lift0 b.lift0
  | _, .sub a b => .sub a.lift0 b.lift0
  | _, .mul a b => .mul a.lift0 b.lift0
  | _, .and a b => .and a.lift0 b.lift0
  | _, .or a b => .or a.lift0 b.lift0
  | _, .xor a b => .xor a.lift0 b.lift0
  | _, .shl a b => .shl a.lift0 b.lift0
  | _, .shr a b => .shr a.lift0 b.lift0
  | _, .not a => .not a.lift0
  | _, .neg a => .neg a.lift0
  | _, .mux c t e => .mux c.lift0 t.lift0 e.lift0
  | _, .eq a b => .eq a.lift0 b.lift0
  | _, .lt a b => .lt a.lift0 b.lift0
  | _, .le a b => .le a.lift0 b.lift0
  | _, .slt a b => .slt a.lift0 b.lift0
  | _, .sle a b => .sle a.lift0 b.lift0
  | _, .cat a b => .cat a.lift0 b.lift0
  | _, .slice a hi lo => .slice a.lift0 hi lo

/-- A ported rule: a guard and at most one write (with its port) per register. -/
structure RuleP (Γ Δ : List Nat) where
  guard : EP Γ Δ 1
  writes : ∀ i : Fin Γ.length, Option (Port × EP Γ Δ (Γ.get i))

/-- Build a ported rule from a list of writes; for a register written twice the
first write wins. -/
def RuleP.ofList (guard : EP Γ Δ 1)
    (ws : List (Σ i : Fin Γ.length, Port × EP Γ Δ (Γ.get i))) : RuleP Γ Δ where
  guard := guard
  writes := fun i => ws.findSome? fun w => if h : w.1 = i then some (h ▸ w.2) else none

/-- The stage (a) rule with all ports dropped. -/
def RuleP.erase (r : RuleP Γ Δ) : Rule Γ Δ where
  guard := r.guard.erase
  writes := fun i =>
    match r.writes i with
    | some (_, e) => some e.erase
    | none => none

/-- A stage (a) rule with every read and write at port 0. -/
def Rule.lift0 (r : Rule Γ Δ) : RuleP Γ Δ where
  guard := r.guard.lift0
  writes := fun i =>
    match r.writes i with
    | some e => some (.p0, e.lift0)
    | none => none

/-! ### Footprints (syntactic, per rule, per register) -/

/-- `i` is read at port `p` by the guard or by some right-hand side. -/
def RuleP.rd (r : RuleP Γ Δ) (p : Port) (i : Fin Γ.length) : Bool :=
  r.guard.uses p i ||
    (List.finRange Γ.length).any fun j =>
      match r.writes j with
      | some (_, e) => e.uses p i
      | none => false

/-- `i` is written at port `p`. -/
def RuleP.wr (r : RuleP Γ Δ) (p : Port) (i : Fin Γ.length) : Bool :=
  match r.writes i with
  | some (q, _) => decide (q = p)
  | none => false

/-- `r0`, `r1`, `w0`, `w1` of the design. -/
abbrev RuleP.r0 (r : RuleP Γ Δ) := r.rd .p0
abbrev RuleP.r1 (r : RuleP Γ Δ) := r.rd .p1
abbrev RuleP.w0 (r : RuleP Γ Δ) := r.wr .p0
abbrev RuleP.w1 (r : RuleP Γ Δ) := r.wr .p1

/-! ### The per-cycle log -/

/-- Per register: the flag `R1` and the values written at port 0 / port 1.
The flags `W0`, `W1` are `w0.isSome`, `w1.isSome`. -/
structure Log (Γ : List Nat) where
  R1 : Fin Γ.length → Bool
  w0 : ∀ i : Fin Γ.length, Option (BitVec (Γ.get i))
  w1 : ∀ i : Fin Γ.length, Option (BitVec (Γ.get i))

def Log.empty : Log Γ where
  R1 := fun _ => false
  w0 := fun _ => none
  w1 := fun _ => none

/-- Port-1 view: the port-0 write of an earlier rule if any, else the start. -/
def Log.view1 (L : Log Γ) (s : St Γ) : St Γ := fun i => (L.w0 i).getD (s i)

/-- View: port 0 reads the cycle start, port 1 reads `view1`. -/
def Log.view (L : Log Γ) (s : St Γ) : Port → St Γ
  | .p0 => s
  | .p1 => L.view1 s

/-- End-of-cycle commit. -/
def Log.commit (L : Log Γ) (s : St Γ) : St Γ := fun i =>
  (L.w1 i).getD ((L.w0 i).getD (s i))

/-- The port check table of §4 against the log of earlier fired rules. -/
def RuleP.check (r : RuleP Γ Δ) (L : Log Γ) : Bool :=
  (List.finRange Γ.length).all fun i =>
    (!r.r0 i || !((L.w0 i).isSome || (L.w1 i).isSome)) &&
    (!r.r1 i || !(L.w1 i).isSome) &&
    (!r.w0 i || !(L.R1 i || (L.w0 i).isSome || (L.w1 i).isSome)) &&
    (!r.w1 i || !(L.w1 i).isSome)

/-- The guard in the view. -/
def RuleP.guardV (r : RuleP Γ Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Bool :=
  decide (r.guard.denote (L.view s) x = 1#1)

/-- `r` fires: guard true in the view and the port check passes. -/
def RuleP.fires (r : RuleP Γ Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Bool :=
  r.guardV L s x && r.check L

/-- Add the reads and writes of a fired rule to the log. -/
def RuleP.upd (r : RuleP Γ Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Log Γ where
  R1 := fun i => L.R1 i || r.r1 i
  w0 := fun i =>
    match r.writes i with
    | some (.p0, e) => some (e.denote (L.view s) x)
    | _ => L.w0 i
  w1 := fun i =>
    match r.writes i with
    | some (.p1, e) => some (e.denote (L.view s) x)
    | _ => L.w1 i

/-- Visit the rules in schedule order from log `L`; an unfired rule leaves `L`
unchanged. -/
def runLog (s : St Γ) (x : In Δ) : Log Γ → List (RuleP Γ Δ) → Log Γ
  | L, [] => L
  | L, r :: rs => runLog s x (if r.fires L s x then r.upd L s x else L) rs

/-- The rules that fire, in schedule order, visiting from log `L`. -/
def firedFrom (s : St Γ) (x : In Δ) : Log Γ → List (RuleP Γ Δ) → List (RuleP Γ Δ)
  | _, [] => []
  | L, r :: rs =>
    if r.fires L s x then r :: firedFrom s x (r.upd L s x) rs else firedFrom s x L rs

/-- The rules that fired in the cycle. -/
def firedP (sched : List (RuleP Γ Δ)) (s : St Γ) (x : In Δ) : List (RuleP Γ Δ) :=
  firedFrom s x Log.empty sched

/-- The end state of the cycle. -/
def cycleP (sched : List (RuleP Γ Δ)) (s : St Γ) (x : In Δ) : St Γ :=
  (runLog s x Log.empty sched).commit s

end Sparkle.Gaa
