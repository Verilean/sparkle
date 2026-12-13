/-
  GAA unit E (core): methods, flattened.  Implements `notes/gaa/methods-design.md` (frozen).

  Templates (registers, value and action methods with parameters), instances (a renaming of the
  template registers to disjoint registers of the design), rules with calls (`RuleC`: top-level
  action calls, value calls inside expressions) and `flatten : RuleC → Except FlattenError RuleP`.

  Semantics of `RuleC` is defined here directly, by call-by-value evaluation in the rule's view
  (`EC.denote`, `EC.cg`, `ACall.ok`, `RuleC.guardV`, `RuleC.upd`), with the footprint taken on the
  substituted, renamed terms (`EC.val`, `EC.gds`, `RuleC.wl`).  `flatten` builds a `RuleP` from the
  same substituted terms.  `MethodsTheorems.lean` proves that the two agree (FL1, FL2).
-/
import Sparkle.Gaa.Ports

set_option linter.unusedVariables false

namespace Sparkle.Gaa.Methods
open Sparkle.Gaa

/-! ### Casts along width equalities -/

def bvCast {w w' : Nat} (h : w = w') (x : BitVec w) : BitVec w' := h ▸ x

def _root_.Sparkle.Gaa.EP.cast {Γ Δ : List Nat} {w w' : Nat} (h : w = w') (e : EP Γ Δ w) : EP Γ Δ w' := h ▸ e

/-! ### Renamings: how the registers of a template sit in the design -/

/-- Template registers `ΓT` placed at registers of the design `Γ` (widths preserved). -/
structure Ren (ΓT Γ : List Nat) where
  f : Fin ΓT.length → Fin Γ.length
  hw : ∀ k, Γ.get (f k) = ΓT.get k

/-- The view of the template registers inside a view of the design. -/
def Ren.view {ΓT Γ : List Nat} (ρ : Ren ΓT Γ) (v : Port → St Γ) : Port → St ΓT :=
  fun p k => bvCast (ρ.hw k) (v p (ρ.f k))

/-- Width equality of a template register and the design register it is placed at. -/
theorem Ren.wEq {ΓT Γ : List Nat} (ρ : Ren ΓT Γ) (k : Fin ΓT.length) (i : Fin Γ.length)
    (h : ρ.f k = i) : ΓT.get k = Γ.get i :=
  (ρ.hw k).symm.trans (congrArg Γ.get h)

/-! ### Substitution and renaming of ported expressions -/

def _root_.Sparkle.Gaa.EP.usesInp {Γ Δ : List Nat} (j' : Fin Δ.length) : {w : Nat} → EP Γ Δ w → Bool
  | _, .const v => false
  | _, .regAt p i => false
  | _, .inp j => decide (j = j')
  | _, .add a b => a.usesInp j' || b.usesInp j'
  | _, .sub a b => a.usesInp j' || b.usesInp j'
  | _, .mul a b => a.usesInp j' || b.usesInp j'
  | _, .and a b => a.usesInp j' || b.usesInp j'
  | _, .or a b => a.usesInp j' || b.usesInp j'
  | _, .xor a b => a.usesInp j' || b.usesInp j'
  | _, .shl a b => a.usesInp j' || b.usesInp j'
  | _, .shr a b => a.usesInp j' || b.usesInp j'
  | _, .not a => a.usesInp j'
  | _, .neg a => a.usesInp j'
  | _, .mux c t e => c.usesInp j' || t.usesInp j' || e.usesInp j'
  | _, .eq a b => a.usesInp j' || b.usesInp j'
  | _, .lt a b => a.usesInp j' || b.usesInp j'
  | _, .le a b => a.usesInp j' || b.usesInp j'
  | _, .slt a b => a.usesInp j' || b.usesInp j'
  | _, .sle a b => a.usesInp j' || b.usesInp j'
  | _, .cat a b => a.usesInp j' || b.usesInp j'
  | _, .slice a hi lo => a.usesInp j'

/-- Substitute the parameters by `σ` and rename the registers by `ρ` (call-by-substitution). -/
def _root_.Sparkle.Gaa.EP.inst {ΓT Pr Γ Δ : List Nat} (ρ : Ren ΓT Γ) (σ : ∀ j : Fin Pr.length, EP Γ Δ (Pr.get j)) :
    {w : Nat} → EP ΓT Pr w → EP Γ Δ w
  | _, .const v => .const v
  | _, .regAt p i => (ρ.hw i) ▸ EP.regAt p (ρ.f i)
  | _, .inp j => σ j
  | _, .add a b => .add (a.inst ρ σ) (b.inst ρ σ)
  | _, .sub a b => .sub (a.inst ρ σ) (b.inst ρ σ)
  | _, .mul a b => .mul (a.inst ρ σ) (b.inst ρ σ)
  | _, .and a b => .and (a.inst ρ σ) (b.inst ρ σ)
  | _, .or a b => .or (a.inst ρ σ) (b.inst ρ σ)
  | _, .xor a b => .xor (a.inst ρ σ) (b.inst ρ σ)
  | _, .shl a b => .shl (a.inst ρ σ) (b.inst ρ σ)
  | _, .shr a b => .shr (a.inst ρ σ) (b.inst ρ σ)
  | _, .not a => .not (a.inst ρ σ)
  | _, .neg a => .neg (a.inst ρ σ)
  | _, .mux c t e => .mux (c.inst ρ σ) (t.inst ρ σ) (e.inst ρ σ)
  | _, .eq a b => .eq (a.inst ρ σ) (b.inst ρ σ)
  | _, .lt a b => .lt (a.inst ρ σ) (b.inst ρ σ)
  | _, .le a b => .le (a.inst ρ σ) (b.inst ρ σ)
  | _, .slt a b => .slt (a.inst ρ σ) (b.inst ρ σ)
  | _, .sle a b => .sle (a.inst ρ σ) (b.inst ρ σ)
  | _, .cat a b => .cat (a.inst ρ σ) (b.inst ρ σ)
  | _, .slice a hi lo => .slice (a.inst ρ σ) hi lo

/-! ### Templates, instances, the design -/

/-- A value method: guard and result, over the template registers and the parameters. -/
structure VMeth (ΓT : List Nat) where
  name : String
  params : List Nat
  w : Nat
  guard : EP ΓT params 1
  body : EP ΓT params w
  /-- methods mentioned in the body (surface information; the core bodies cannot call). -/
  calls : List String := []

/-- An action method: guard and writes (register, port, right-hand side). -/
structure AMeth (ΓT : List Nat) where
  name : String
  params : List Nat
  guard : EP ΓT params 1
  writes : List (Σ k : Fin ΓT.length, Port × EP ΓT params (ΓT.get k))
  calls : List String := []

structure Template where
  name : String
  regs : List Nat
  regNames : List String := []
  vms : List (VMeth regs)
  ams : List (AMeth regs)
  /-- templates instantiated inside this one (not in E). -/
  nested : List String := []

structure Inst (Γ : List Nat) where
  name : String
  tpl : Template
  ρ : Ren tpl.regs Γ

/-- A value method of an instance, with its renaming. -/
structure VCallee (Γ : List Nat) where
  inst : Nat
  meth : Nat
  ΓT : List Nat
  ρ : Ren ΓT Γ
  m : VMeth ΓT

structure ACallee (Γ : List Nat) where
  inst : Nat
  meth : Nat
  ΓT : List Nat
  ρ : Ren ΓT Γ
  m : AMeth ΓT

/-- The callable methods of the instances and the registers owned by them. -/
structure Design (Γ : List Nat) where
  vcs : List (VCallee Γ)
  acs : List (ACallee Γ)
  owned : Fin Γ.length → Bool

variable {Γ Δ : List Nat}

abbrev Design.vc (D : Design Γ) (c : Fin D.vcs.length) : VCallee Γ := D.vcs.get c
abbrev Design.ac (D : Design Γ) (c : Fin D.acs.length) : ACallee Γ := D.acs.get c

def withIdx {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | a :: as, n => (n, a) :: withIdx as (n + 1)

def Inst.owns (I : Inst Γ) (i : Fin Γ.length) : Bool :=
  (List.finRange I.tpl.regs.length).any fun k => decide (I.ρ.f k = i)

/-- The design of a list of instances. -/
def Design.ofInsts (insts : List (Inst Γ)) : Design Γ where
  vcs := (withIdx insts 0).flatMap fun (n, I) =>
    (withIdx I.tpl.vms 0).map fun (j, m) => ⟨n, j, I.tpl.regs, I.ρ, m⟩
  acs := (withIdx insts 0).flatMap fun (n, I) =>
    (withIdx I.tpl.ams 0).map fun (j, m) => ⟨n, j, I.tpl.regs, I.ρ, m⟩
  owned := fun i => insts.any fun I => I.owns i

/-! ### Expressions with value calls -/

inductive EC (Γ Δ : List Nat) : Nat → Type where
  | const {w} (v : Nat) : EC Γ Δ w
  | regAt (p : Port) (i : Fin Γ.length) : EC Γ Δ (Γ.get i)
  | inp (j : Fin Δ.length) : EC Γ Δ (Δ.get j)
  | add {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | sub {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | mul {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | and {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | or {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | xor {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | shl {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | shr {w} (a b : EC Γ Δ w) : EC Γ Δ w
  | not {w} (a : EC Γ Δ w) : EC Γ Δ w
  | neg {w} (a : EC Γ Δ w) : EC Γ Δ w
  | mux {w} (c : EC Γ Δ 1) (t e : EC Γ Δ w) : EC Γ Δ w
  | eq {w} (a b : EC Γ Δ w) : EC Γ Δ 1
  | lt {w} (a b : EC Γ Δ w) : EC Γ Δ 1
  | le {w} (a b : EC Γ Δ w) : EC Γ Δ 1
  | slt {w} (a b : EC Γ Δ w) : EC Γ Δ 1
  | sle {w} (a b : EC Γ Δ w) : EC Γ Δ 1
  | cat {w₁ w₂} (a : EC Γ Δ w₁) (b : EC Γ Δ w₂) : EC Γ Δ (w₁ + w₂)
  | slice {w} (a : EC Γ Δ w) (hi lo : Nat) : EC Γ Δ (hi - lo + 1)
  | vcall (ce : VCallee Γ)
      (args : ∀ j : Fin ce.m.params.length, EC Γ Δ (ce.m.params.get j)) : EC Γ Δ ce.m.w
  | vvalid (ce : VCallee Γ)
      (args : ∀ j : Fin ce.m.params.length, EC Γ Δ (ce.m.params.get j)) : EC Γ Δ 1

def EC.val {Γ Δ : List Nat} : {w : Nat} → EC Γ Δ w → EP Γ Δ w
  | _, .const v => .const v
  | _, .regAt p i => .regAt p i
  | _, .inp j => .inp j
  | _, .add a b => .add (a.val) (b.val)
  | _, .sub a b => .sub (a.val) (b.val)
  | _, .mul a b => .mul (a.val) (b.val)
  | _, .and a b => .and (a.val) (b.val)
  | _, .or a b => .or (a.val) (b.val)
  | _, .xor a b => .xor (a.val) (b.val)
  | _, .shl a b => .shl (a.val) (b.val)
  | _, .shr a b => .shr (a.val) (b.val)
  | _, .not a => .not (a.val)
  | _, .neg a => .neg (a.val)
  | _, .mux c t e => .mux (c.val) (t.val) (e.val)
  | _, .eq a b => .eq (a.val) (b.val)
  | _, .lt a b => .lt (a.val) (b.val)
  | _, .le a b => .le (a.val) (b.val)
  | _, .slt a b => .slt (a.val) (b.val)
  | _, .sle a b => .sle (a.val) (b.val)
  | _, .cat a b => .cat (a.val) (b.val)
  | _, .slice a hi lo => .slice (a.val) hi lo
  | _, .vcall ce args => ce.m.body.inst ce.ρ (fun j => (args j).val)
  | _, .vvalid ce args => ce.m.guard.inst ce.ρ (fun j => (args j).val)

/-- The guards of the value calls in the term, after substitution.  A call inside an argument
that the callee does not use disappears with the argument; a call in an untaken `mux` branch stays. -/
def EC.gds {Γ Δ : List Nat} : {w : Nat} → EC Γ Δ w → List (EP Γ Δ 1)
  | _, .const v => []
  | _, .regAt p i => []
  | _, .inp j => []
  | _, .add a b => a.gds ++ b.gds
  | _, .sub a b => a.gds ++ b.gds
  | _, .mul a b => a.gds ++ b.gds
  | _, .and a b => a.gds ++ b.gds
  | _, .or a b => a.gds ++ b.gds
  | _, .xor a b => a.gds ++ b.gds
  | _, .shl a b => a.gds ++ b.gds
  | _, .shr a b => a.gds ++ b.gds
  | _, .not a => a.gds
  | _, .neg a => a.gds
  | _, .mux c t e => c.gds ++ t.gds ++ e.gds
  | _, .eq a b => a.gds ++ b.gds
  | _, .lt a b => a.gds ++ b.gds
  | _, .le a b => a.gds ++ b.gds
  | _, .slt a b => a.gds ++ b.gds
  | _, .sle a b => a.gds ++ b.gds
  | _, .cat a b => a.gds ++ b.gds
  | _, .slice a hi lo => a.gds
  | _, .vcall ce args => ce.m.guard.inst ce.ρ (fun j => (args j).val) ::
      (List.finRange ce.m.params.length).flatMap fun j =>
        if ce.m.guard.usesInp j || ce.m.body.usesInp j then (args j).gds else []
  | _, .vvalid ce args => (List.finRange ce.m.params.length).flatMap fun j =>
        if ce.m.guard.usesInp j then (args j).gds else []

/-- Call-by-value: the arguments are evaluated in the caller's view, then the body. -/
def EC.denote {Γ Δ : List Nat} (v : Port → St Γ) (x : In Δ) :
    {w : Nat} → EC Γ Δ w → BitVec w
  | _, .const v => BitVec.ofNat _ v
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
  | _, .vcall ce args => ce.m.body.denote (ce.ρ.view v) (fun j => (args j).denote v x)
  | _, .vvalid ce args => ce.m.guard.denote (ce.ρ.view v) (fun j => (args j).denote v x)

/-- The guards of the calls hold (evaluated directly, by the same rule for the used arguments). -/
def EC.cg {Γ Δ : List Nat} (v : Port → St Γ) (x : In Δ) :
    {w : Nat} → EC Γ Δ w → Bool
  | _, .const v => true
  | _, .regAt p i => true
  | _, .inp j => true
  | _, .add a b => a.cg v x && b.cg v x
  | _, .sub a b => a.cg v x && b.cg v x
  | _, .mul a b => a.cg v x && b.cg v x
  | _, .and a b => a.cg v x && b.cg v x
  | _, .or a b => a.cg v x && b.cg v x
  | _, .xor a b => a.cg v x && b.cg v x
  | _, .shl a b => a.cg v x && b.cg v x
  | _, .shr a b => a.cg v x && b.cg v x
  | _, .not a => a.cg v x
  | _, .neg a => a.cg v x
  | _, .mux c t e => c.cg v x && t.cg v x && e.cg v x
  | _, .eq a b => a.cg v x && b.cg v x
  | _, .lt a b => a.cg v x && b.cg v x
  | _, .le a b => a.cg v x && b.cg v x
  | _, .slt a b => a.cg v x && b.cg v x
  | _, .sle a b => a.cg v x && b.cg v x
  | _, .cat a b => a.cg v x && b.cg v x
  | _, .slice a hi lo => a.cg v x
  | _, .vcall ce args => decide (ce.m.guard.denote (ce.ρ.view v) (fun j => (args j).denote v x) = 1#1) &&
      (List.finRange ce.m.params.length).all fun j =>
        !(ce.m.guard.usesInp j || ce.m.body.usesInp j) || (args j).cg v x
  | _, .vvalid ce args => (List.finRange ce.m.params.length).all fun j =>
        !(ce.m.guard.usesInp j) || (args j).cg v x

/-- Source call sites `(instance, method, is-action)`, including those in unused arguments. -/
def EC.sites {Γ Δ : List Nat} : {w : Nat} → EC Γ Δ w → List (Nat × Nat × Bool)
  | _, .const v => []
  | _, .regAt p i => []
  | _, .inp j => []
  | _, .add a b => a.sites ++ b.sites
  | _, .sub a b => a.sites ++ b.sites
  | _, .mul a b => a.sites ++ b.sites
  | _, .and a b => a.sites ++ b.sites
  | _, .or a b => a.sites ++ b.sites
  | _, .xor a b => a.sites ++ b.sites
  | _, .shl a b => a.sites ++ b.sites
  | _, .shr a b => a.sites ++ b.sites
  | _, .not a => a.sites
  | _, .neg a => a.sites
  | _, .mux c t e => c.sites ++ t.sites ++ e.sites
  | _, .eq a b => a.sites ++ b.sites
  | _, .lt a b => a.sites ++ b.sites
  | _, .le a b => a.sites ++ b.sites
  | _, .slt a b => a.sites ++ b.sites
  | _, .sle a b => a.sites ++ b.sites
  | _, .cat a b => a.sites ++ b.sites
  | _, .slice a hi lo => a.sites
  | _, .vcall ce args => (ce.inst, ce.meth, false) :: (List.finRange ce.m.params.length).flatMap fun j => (args j).sites
  | _, .vvalid ce args => (ce.inst, ce.meth, false) :: (List.finRange ce.m.params.length).flatMap fun j => (args j).sites

/-- Registers of the design read by the caller's own part of the term (not by callee bodies). -/
def EC.reads {Γ Δ : List Nat} : {w : Nat} → EC Γ Δ w → List (Fin Γ.length)
  | _, .const v => []
  | _, .regAt p i => [i]
  | _, .inp j => []
  | _, .add a b => a.reads ++ b.reads
  | _, .sub a b => a.reads ++ b.reads
  | _, .mul a b => a.reads ++ b.reads
  | _, .and a b => a.reads ++ b.reads
  | _, .or a b => a.reads ++ b.reads
  | _, .xor a b => a.reads ++ b.reads
  | _, .shl a b => a.reads ++ b.reads
  | _, .shr a b => a.reads ++ b.reads
  | _, .not a => a.reads
  | _, .neg a => a.reads
  | _, .mux c t e => c.reads ++ t.reads ++ e.reads
  | _, .eq a b => a.reads ++ b.reads
  | _, .lt a b => a.reads ++ b.reads
  | _, .le a b => a.reads ++ b.reads
  | _, .slt a b => a.reads ++ b.reads
  | _, .sle a b => a.reads ++ b.reads
  | _, .cat a b => a.reads ++ b.reads
  | _, .slice a hi lo => a.reads
  | _, .vcall ce args => (List.finRange ce.m.params.length).flatMap fun j => (args j).reads
  | _, .vvalid ce args => (List.finRange ce.m.params.length).flatMap fun j => (args j).reads

/-! ### Rules with calls -/

/-- A top-level (unconditional) action call with its arguments. -/
structure ACall (Γ Δ : List Nat) where
  ce : ACallee Γ
  args : ∀ j : Fin ce.m.params.length, EC Γ Δ (ce.m.params.get j)

/-- A rule with calls: the caller's own guard and writes (with ports), and the action calls. -/
structure RuleC {Γ : List Nat} (D : Design Γ) (Δ : List Nat) where
  guard : EC Γ Δ 1
  writes : ∀ i : Fin Γ.length, Option (Port × EC Γ Δ (Γ.get i))
  calls : List (ACall Γ Δ)

/-- Parameters of an action method that its guard or a write right-hand side uses. -/
def ACallee.used (a : ACallee Γ) (j : Fin a.m.params.length) : Bool :=
  a.m.guard.usesInp j || a.m.writes.any fun e => e.2.2.usesInp j

def ACall.argv (a : ACall Γ Δ) (v : Port → St Γ) (x : In Δ) :
    In a.ce.m.params := fun j => (a.args j).denote v x

/-- The call guard, after substitution, with the guards of the used arguments. -/
def ACall.gds (a : ACall Γ Δ) : List (EP Γ Δ 1) :=
  a.ce.m.guard.inst a.ce.ρ (fun j => (a.args j).val) ::
    (List.finRange a.ce.m.params.length).flatMap fun j =>
      if a.ce.used j then (a.args j).gds else []

/-- The call guard holds in the view `v` (arguments evaluated in `v`). -/
def ACall.ok (a : ACall Γ Δ) (v : Port → St Γ) (x : In Δ) : Bool :=
  decide (a.ce.m.guard.denote (a.ce.ρ.view v) (a.argv v x) = 1#1) &&
    (List.finRange a.ce.m.params.length).all fun j =>
      !(a.ce.used j) || (a.args j).cg v x

/-- Writes of the call to design register `i`, after substitution and renaming. -/
def ACall.wl (a : ACall Γ Δ) (i : Fin Γ.length) :
    List (Port × EP Γ Δ (Γ.get i)) :=
  a.ce.m.writes.filterMap fun kpe =>
    if h : a.ce.ρ.f kpe.1 = i then
      some (kpe.2.1, EP.cast (a.ce.ρ.wEq kpe.1 i h)
        (kpe.2.2.inst a.ce.ρ (fun j => (a.args j).val)))
    else none

/-- The same writes with the right-hand sides evaluated in the view (call-by-value). -/
def ACall.wv (a : ACall Γ Δ) (v : Port → St Γ) (x : In Δ) (i : Fin Γ.length) :
    List (Port × BitVec (Γ.get i)) :=
  a.ce.m.writes.filterMap fun kpe =>
    if h : a.ce.ρ.f kpe.1 = i then
      some (kpe.2.1, bvCast (a.ce.ρ.wEq kpe.1 i h)
        (kpe.2.2.denote (a.ce.ρ.view v) (a.argv v x)))
    else none

def ACall.sites (a : ACall Γ Δ) : List (Nat × Nat × Bool) :=
  (a.ce.inst, a.ce.meth, true) ::
    (List.finRange a.ce.m.params.length).flatMap fun j => (a.args j).sites

def ACall.reads (a : ACall Γ Δ) : List (Fin Γ.length) :=
  (List.finRange a.ce.m.params.length).flatMap fun j => (a.args j).reads

namespace RuleC
variable {D : Design Γ}

/-- The guards of the rule after substitution: its own, those of the value calls in the guard and
in the right-hand sides, those of the action calls. -/
def gds (rc : RuleC D Δ) : List (EP Γ Δ 1) :=
  rc.guard.val :: (rc.guard.gds ++
    (List.finRange Γ.length).flatMap (fun i =>
      match rc.writes i with
      | some (_, e) => e.gds
      | none => []) ++
    rc.calls.flatMap ACall.gds)

/-- All writes to register `i`, after substitution and renaming: the caller's, then the calls'. -/
def wl (rc : RuleC D Δ) (i : Fin Γ.length) : List (Port × EP Γ Δ (Γ.get i)) :=
  (match rc.writes i with
    | some (p, e) => [(p, e.val)]
    | none => []) ++ rc.calls.flatMap fun a => a.wl i

/-- `i` is read at port `p` (footprint on the substituted terms). -/
def rd (rc : RuleC D Δ) (p : Port) (i : Fin Γ.length) : Bool :=
  rc.gds.any (fun g => g.uses p i) ||
    (List.finRange Γ.length).any fun j => (rc.wl j).any fun pe => pe.2.uses p i

/-- `i` is written at port `p`. -/
def wr (rc : RuleC D Δ) (p : Port) (i : Fin Γ.length) : Bool :=
  (rc.wl i).any fun pe => decide (pe.1 = p)

/-- The port check of ports-design §4 on the footprint of the rule with calls. -/
def check (rc : RuleC D Δ) (L : Log Γ) : Bool :=
  (List.finRange Γ.length).all fun i =>
    (!rc.rd .p0 i || !((L.w0 i).isSome || (L.w1 i).isSome)) &&
    (!rc.rd .p1 i || !(L.w1 i).isSome) &&
    (!rc.wr .p0 i || !(L.R1 i || (L.w0 i).isSome || (L.w1 i).isSome)) &&
    (!rc.wr .p1 i || !(L.w1 i).isSome)

/-- The guards of all calls (action calls, value calls in expressions) hold in the view `v`. -/
def callsOk (rc : RuleC D Δ) (v : Port → St Γ) (x : In Δ) : Bool :=
  rc.guard.cg v x &&
    (List.finRange Γ.length).all (fun i =>
      match rc.writes i with
      | some (_, e) => e.cg v x
      | none => true) &&
    rc.calls.all fun a => a.ok v x

/-- The rule's own guard holds in the view `v`. -/
def ownOk (rc : RuleC D Δ) (v : Port → St Γ) (x : In Δ) : Bool :=
  decide (rc.guard.denote v x = 1#1)

/-- Guard in the view: own guard and the guards of all calls. -/
def guardV (rc : RuleC D Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Bool :=
  rc.ownOk (L.view s) x && rc.callsOk (L.view s) x

def fires (rc : RuleC D Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Bool :=
  rc.guardV L s x && rc.check L

/-- All writes to `i` with values, evaluated in the view `v`. -/
def wv (rc : RuleC D Δ) (v : Port → St Γ) (x : In Δ) (i : Fin Γ.length) :
    List (Port × BitVec (Γ.get i)) :=
  (match rc.writes i with
    | some (p, e) => [(p, e.denote v x)]
    | none => []) ++ rc.calls.flatMap fun a => a.wv v x i

/-- The log after the rule fired: all writes of the caller and of the calls commit together,
every right-hand side read the same view. -/
def upd (rc : RuleC D Δ) (L : Log Γ) (s : St Γ) (x : In Δ) : Log Γ where
  R1 := fun i => L.R1 i || rc.rd .p1 i
  w0 := fun i =>
    match (rc.wv (L.view s) x i).find? (fun pb => decide (pb.1 = .p0)) with
    | some pb => some pb.2
    | none => L.w0 i
  w1 := fun i =>
    match (rc.wv (L.view s) x i).find? (fun pb => decide (pb.1 = .p1)) with
    | some pb => some pb.2
    | none => L.w1 i

/-- Build a rule from a list of caller writes; for a register written twice the first write wins
(the typed field allows one write per register). -/
def ofList (D : Design Γ) (guard : EC Γ Δ 1)
    (ws : List (Σ i : Fin Γ.length, Port × EC Γ Δ (Γ.get i))) (calls : List (ACall Γ Δ)) :
    RuleC D Δ where
  guard := guard
  writes := fun i => ws.findSome? fun w => if h : w.1 = i then some (h ▸ w.2) else none
  calls := calls

/-- Source call sites of the rule. -/
def sites (rc : RuleC D Δ) : List (Nat × Nat × Bool) :=
  rc.guard.sites ++
    (List.finRange Γ.length).flatMap (fun i =>
      match rc.writes i with
      | some (_, e) => e.sites
      | none => []) ++
    rc.calls.flatMap ACall.sites

/-- Registers of the design read by the caller's own text (guard, right-hand sides, arguments). -/
def readsSrc (rc : RuleC D Δ) : List (Fin Γ.length) :=
  rc.guard.reads ++
    (List.finRange Γ.length).flatMap (fun i =>
      match rc.writes i with
      | some (_, e) => e.reads
      | none => []) ++
    rc.calls.flatMap ACall.reads

end RuleC

/-! ### Visiting a schedule of rules with calls (the semantics before flattening) -/

def runLogC {D : Design Γ} (s : St Γ) (x : In Δ) : Log Γ → List (RuleC D Δ) → Log Γ
  | L, [] => L
  | L, r :: rs => runLogC s x (if r.fires L s x then r.upd L s x else L) rs

def firedFromC {D : Design Γ} (s : St Γ) (x : In Δ) : Log Γ → List (RuleC D Δ) → List (RuleC D Δ)
  | _, [] => []
  | L, r :: rs =>
    if r.fires L s x then r :: firedFromC s x (r.upd L s x) rs else firedFromC s x L rs

def firedC {D : Design Γ} (sched : List (RuleC D Δ)) (s : St Γ) (x : In Δ) : List (RuleC D Δ) :=
  firedFromC s x Log.empty sched

def cycleC {D : Design Γ} (sched : List (RuleC D Δ)) (s : St Γ) (x : In Δ) : St Γ :=
  (runLogC s x Log.empty sched).commit s

/-! ### Refusals and flattening -/

inductive FlattenError
  | sameMethodTwice (inst meth : Nat) (action : Bool)
  | callsWriteSameRegister (reg : Nat)
  | callerCalleeWriteSameRegister (reg : Nat)
  | directWrite (reg : Nat)
  | directRead (reg : Nat)
  | returnReadsPort1 (reg : Nat)
  | actionCallInBranch (inst meth : String)
  | actionCallInExpr (inst meth : String)
  | methodCallsMethod (tpl meth : String)
  | unknownInstance (inst : String)
  | unknownMethod (inst meth : String)
  | wrongArity (expected got : Nat)
  | wrongWidth (arg expected got : Nat)
  | recursiveTemplate (tpl : String)
  | nestedTemplate (tpl inner : String)
  | instancesOverlap (reg : Nat)
  deriving DecidableEq, Repr

/-- The message of a refusal (distinct for each kind). -/
def FlattenError.msg : FlattenError → String
  | .sameMethodTwice i m a =>
    s!"refused: the same {if a then "action" else "value"} method (instance {i}, method {m}) is called twice in one rule"
  | .callsWriteSameRegister r => s!"refused: two calls in one rule write the same register {r}"
  | .callerCalleeWriteSameRegister r => s!"refused: the rule and a call it makes both write register {r}"
  | .directWrite r => s!"refused: the rule writes register {r} of an instance directly"
  | .directRead r => s!"refused: the rule reads register {r} of an instance directly"
  | .returnReadsPort1 r => s!"refused: the returned value method reads register {r} at port 1"
  | .actionCallInBranch i m => s!"refused: action call {i}.{m} inside if/match (only top-level action calls)"
  | .actionCallInExpr i m => s!"refused: action method {i}.{m} used inside an expression"
  | .methodCallsMethod t m => s!"refused: method {t}.{m} calls another method"
  | .unknownInstance i => s!"refused: unknown instance {i}"
  | .unknownMethod i m => s!"refused: unknown method {i}.{m}"
  | .wrongArity e g => s!"refused: wrong number of arguments (expected {e}, got {g})"
  | .wrongWidth a e g => s!"refused: argument {a} has width {g}, expected {e}"
  | .recursiveTemplate t => s!"refused: template {t} instantiates itself (recursion)"
  | .nestedTemplate t i => s!"refused: template {t} instantiates template {i} inside (not in this version)"
  | .instancesOverlap r => s!"refused: two instances share register {r}"

/-- The first element that occurs twice. -/
def dupOf {α : Type} [BEq α] (l : List α) : Option α :=
  l.find? fun a => 2 ≤ (l.filter (· == a)).length

namespace RuleC
variable {D : Design Γ}

/-- The first refusal, checked after substitution and renaming.  Order: a method called twice;
two calls writing one register; the rule and a call writing one register; direct write of an
instance register; direct read of an instance register. -/
def refusal (rc : RuleC D Δ) : Option FlattenError :=
  match dupOf rc.sites with
  | some (n, m, a) => some (.sameMethodTwice n m a)
  | none =>
  match (List.finRange Γ.length).find? (fun i => 2 ≤ (rc.calls.flatMap fun a => a.wl i).length) with
  | some i => some (.callsWriteSameRegister i.val)
  | none =>
  match (List.finRange Γ.length).find? (fun i =>
      (rc.writes i).isSome && 1 ≤ (rc.calls.flatMap fun a => a.wl i).length) with
  | some i => some (.callerCalleeWriteSameRegister i.val)
  | none =>
  match (List.finRange Γ.length).find? (fun i => (rc.writes i).isSome && D.owned i) with
  | some i => some (.directWrite i.val)
  | none =>
  match rc.readsSrc.find? D.owned with
  | some i => some (.directRead i.val)
  | none => none

end RuleC

/-- Conjunction of guards (`1` for none). -/
def andAll {Γ Δ : List Nat} : List (EP Γ Δ 1) → EP Γ Δ 1
  | [] => .const 1
  | [g] => g
  | g :: gs => .and g (andAll gs)

namespace RuleC
variable {D : Design Γ}

/-- The flattened rule (assuming no refusal): guard = own guard and every call guard, writes =
the union, which has at most one writer per register when nothing was refused. -/
def toP (rc : RuleC D Δ) : RuleP Γ Δ where
  guard := andAll rc.gds
  writes := fun i =>
    match rc.wl i with
    | [] => none
    | pe :: _ => some pe

def flatten (rc : RuleC D Δ) : Except FlattenError (RuleP Γ Δ) :=
  match rc.refusal with
  | some e => .error e
  | none => .ok rc.toP

end RuleC

/-- The flattened rule; on a rule with `flatten rc = .ok r` this is `r`. -/
def flattenOk {D : Design Γ} (rc : RuleC D Δ) : RuleP Γ Δ := rc.toP

/-- Flatten a schedule; the first refusal fails the whole schedule. -/
def flattenAll {D : Design Γ} : List (RuleC D Δ) → Except FlattenError (List (RuleP Γ Δ))
  | [] => .ok []
  | rc :: rs =>
    match rc.flatten with
    | .error e => .error e
    | .ok r =>
      match flattenAll rs with
      | .error e => .error e
      | .ok rs' => .ok (r :: rs')

/-- The value `return` of a value method: the substituted term at port 0 only, as a stage (a)
expression.  The call guards are not part of it. -/
def flattenOut (D : Design Γ) {w : Nat} (o : EC Γ Δ w) : Except FlattenError (E Γ Δ w) :=
  match o.reads.find? D.owned with
  | some i => .error (.directRead i.val)
  | none =>
  match (List.finRange Γ.length).find? (fun i => o.val.uses .p1 i) with
  | some i => .error (.returnReadsPort1 i.val)
  | none => .ok o.val.erase

/-! ### Static checks on declarations and call sites (what a surface elaborator calls) -/

inductive CallCtx | stmt | branch | expr
  deriving DecidableEq, Repr

structure RawCall where
  inst : String
  meth : String
  argWidths : List Nat
  ctx : CallCtx

inductive MKind | value | action
  deriving DecidableEq, Repr

def firstWidthMismatch (exp got : List Nat) : Option (Nat × Nat × Nat) :=
  (List.zip (withIdx exp 0) got).findSome? fun ((j, e), g) => if e = g then none else some (j, e, g)

/-- Resolve a call written with names: instance, method, arity, widths, and where it may appear. -/
def resolveCall (insts : List (Inst Γ)) (c : RawCall) : Except FlattenError (Nat × MKind × Nat) :=
  match (withIdx insts 0).find? (fun (_, I) => I.name == c.inst) with
  | none => .error (.unknownInstance c.inst)
  | some (n, I) =>
    let checkSig (ps : List Nat) (k : MKind) (j : Nat) : Except FlattenError (Nat × MKind × Nat) :=
      if ps.length ≠ c.argWidths.length then .error (.wrongArity ps.length c.argWidths.length)
      else match firstWidthMismatch ps c.argWidths with
        | some (a, e, g) => .error (.wrongWidth a e g)
        | none => .ok (n, k, j)
    match (withIdx I.tpl.vms 0).find? (fun (_, m) => m.name == c.meth) with
    | some (j, m) => checkSig m.params .value j
    | none =>
      match (withIdx I.tpl.ams 0).find? (fun (_, m) => m.name == c.meth) with
      | some (j, m) =>
        match c.ctx with
        | .expr => .error (.actionCallInExpr c.inst c.meth)
        | .branch => .error (.actionCallInBranch c.inst c.meth)
        | .stmt => checkSig m.params .action j
      | none => .error (.unknownMethod c.inst c.meth)

/-- Template-level refusals: a method body that calls a method, an instance inside a template. -/
def Template.check (t : Template) : Option FlattenError :=
  match t.vms.find? (fun m => !m.calls.isEmpty) with
  | some m => some (.methodCallsMethod t.name m.name)
  | none =>
  match t.ams.find? (fun m => !m.calls.isEmpty) with
  | some m => some (.methodCallsMethod t.name m.name)
  | none => none

/-- Does `t` reach itself through `nested` (templates by name, `fuel` steps)? -/
def reaches (reg : List Template) (target : String) : Nat → List String → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, nm :: rest =>
    nm == target ||
      reaches reg target n (((reg.find? (·.name == nm)).map (·.nested)).getD [] ++ rest)

/-- Refusals on a set of templates: methods calling methods, recursion between templates (including an
instance inside its own template), other nesting (not in E). -/
def checkTemplates (reg : List Template) : Option FlattenError :=
  match reg.findSome? Template.check with
  | some e => some e
  | none =>
  match reg.find? (fun t => reaches reg t.name (reg.length + 1) t.nested) with
  | some t => some (.recursiveTemplate t.name)
  | none =>
  match reg.find? (fun t => !t.nested.isEmpty) with
  | some t => some (.nestedTemplate t.name (t.nested.headD ""))
  | none => none

/-- Two instances must not share a register. -/
def checkDisjoint (insts : List (Inst Γ)) : Option FlattenError :=
  (List.finRange Γ.length).findSome? fun i =>
    if 2 ≤ insts.foldl (fun n I =>
        n + ((List.finRange I.tpl.regs.length).filter fun (k : Fin I.tpl.regs.length) =>
          decide (I.ρ.f k = i)).length) 0
    then some (.instancesOverlap i.val) else none

/-! ### The checks as `Except`

`flatten`, `flattenOut` and `resolveCall` return `Except FlattenError _`; the declaration-level
checks above return the first refusal as an `Option`; these wrappers give them the same shape. -/

def FlattenError.toExcept (o : Option FlattenError) : Except FlattenError Unit :=
  match o with
  | some e => .error e
  | none => .ok ()

def Template.checkE (t : Template) : Except FlattenError Unit := FlattenError.toExcept t.check

def checkTemplatesE (reg : List Template) : Except FlattenError Unit :=
  FlattenError.toExcept (checkTemplates reg)

def checkDisjointE (insts : List (Inst Γ)) : Except FlattenError Unit :=
  FlattenError.toExcept (checkDisjoint insts)

/-- The refusal of an `Except`, or `none`. -/
def Except.err? {α : Type} : Except FlattenError α → Option FlattenError
  | .error e => some e
  | .ok _ => none

end Sparkle.Gaa.Methods
