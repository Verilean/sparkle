import Sparkle.Gaa.Gen
import Sparkle.Gaa.Ports

/-!
  GAA unit D (part 2): the circuit of a port-annotated rule system.

  `SysP.toSignal sys x` is built from the `RuleP` values by the recipe of
  `notes/gaa/ports-design.md` §4, as signals:

  * per rule `k` an entry `(rule, fire, val)`; `val i` is the right-hand side written to `i`,
    evaluated in the view of rule `k`;
  * view of rule `k`: port 0 reads the register, port 1 reads the bypass chain over the earlier
    entries that write `i` at port 0 (`mux fire val`, the latest fired entry wins, as in the log);
  * `fire_k = guard_k(view_k) ∧ ⋀ {¬fire_q | q earlier, conflictP q k}` where `conflictP` is the
    port check table of §4 read as a relation between two rules (the log flags are the OR of the
    footprints of the earlier fired rules);
  * next value of register `i`: `w1 ?? w0 ?? s i` as two mux chains over all entries.
-/

namespace Sparkle.Gaa.Gen

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa

/-- A port-annotated rule system: initial registers, a ported schedule, an output expression
without ports (observed at cycle start). -/
structure SysP (Γ Δ : List Nat) (w : Nat) where
  init : St Γ
  sched : List (RuleP Γ Δ)
  out : E Γ Δ w

variable {Γ Δ : List Nat}

/-- Lift a stage (a) system: every read and write at port 0. -/
def Sys.lift0 {w : Nat} (sys : Sys Γ Δ w) : SysP Γ Δ w :=
  ⟨sys.init, sys.sched.map Rule.lift0, sys.out⟩

/-- Signal of a ported expression; `v p i` is the signal of register `i` read at port `p`. -/
def _root_.Sparkle.Gaa.EP.sig (v : Port → ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : {w : Nat} → EP Γ Δ w → SigW w
  | _, .const n => Signal.pure (BitVec.ofNat _ n)
  | _, .regAt p i => v p i
  | _, .inp j => x j
  | _, .add a b => a.sig v x + b.sig v x
  | _, .sub a b => a.sig v x - b.sig v x
  | _, .mul a b => a.sig v x * b.sig v x
  | _, .and a b => a.sig v x &&& b.sig v x
  | _, .or a b => a.sig v x ||| b.sig v x
  | _, .xor a b => a.sig v x ^^^ b.sig v x
  | _, .shl a b => (· <<< ·) <$> a.sig v x <*> b.sig v x
  | _, .shr a b => (· >>> ·) <$> a.sig v x <*> b.sig v x
  | _, .not a => (fun u => ~~~u) <$> a.sig v x
  | _, .neg a => (fun u => -u) <$> a.sig v x
  | _, .mux c t e => Signal.mux (c.sig v x === (Signal.pure 1#1 : SigW 1)) (t.sig v x) (e.sig v x)
  | _, .eq a b => bv1 (a.sig v x === b.sig v x)
  | _, .lt a b => bv1 ((BitVec.ult · ·) <$> a.sig v x <*> b.sig v x)
  | _, .le a b => bv1 ((BitVec.ule · ·) <$> a.sig v x <*> b.sig v x)
  | _, .slt a b => bv1 ((BitVec.slt · ·) <$> a.sig v x <*> b.sig v x)
  | _, .sle a b => bv1 ((BitVec.sle · ·) <$> a.sig v x <*> b.sig v x)
  | _, .cat a b => a.sig v x ++ b.sig v x
  | _, .slice a hi lo => (fun (u : BitVec _) => u.extractLsb' lo (hi - lo + 1)) <$> a.sig v x

/-- Guard signal of a ported expression, mirroring `E.sigB`. -/
def _root_.Sparkle.Gaa.EP.sigB (v : Port → ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : {w : Nat} → EP Γ Δ w → Signal defaultDomain Bool
  | _, .eq a b => a.sig v x === b.sig v x
  | _, .lt a b => (BitVec.ult · ·) <$> a.sig v x <*> b.sig v x
  | _, .le a b => (BitVec.ule · ·) <$> a.sig v x <*> b.sig v x
  | _, .slt a b => (BitVec.slt · ·) <$> a.sig v x <*> b.sig v x
  | _, .sle a b => (BitVec.sle · ·) <$> a.sig v x <*> b.sig v x
  | _, .and a b => a.sigB v x &&& b.sigB v x
  | _, .or a b => a.sigB v x ||| b.sigB v x
  | _, .not a => ~~~(a.sigB v x)
  | _, g => g.sig v x === Signal.pure (BitVec.ofNat _ 1)

/-- `q` earlier than `r` conflicts: the port check of §4 for `r` fails if `q` fired.
(`r0`: no earlier W0/W1; `r1`: no earlier W1; `w0`: no earlier R1/W0/W1; `w1`: no earlier W1.) -/
def conflictP (q r : RuleP Γ Δ) : Bool :=
  (List.finRange Γ.length).any fun i =>
    (r.r0 i && (q.w0 i || q.w1 i)) || (r.r1 i && q.w1 i) ||
      (r.w0 i && (q.r1 i || q.w0 i || q.w1 i)) || (r.w1 i && q.w1 i)

/-- A visited rule: the rule, its fire signal and, per register, the value it writes (meaningful
where the rule writes). -/
structure Ent (Γ Δ : List Nat) where
  rule : RuleP Γ Δ
  fire : Signal defaultDomain Bool
  val : ∀ i : Fin Γ.length, SigW (Γ.get i)

/-- Bypass / commit chain at port `p`: the latest entry writing `i` at port `p` wins. -/
def chainP (p : Port) (P : List (Ent Γ Δ)) (i : Fin Γ.length) (base : SigW (Γ.get i)) :
    SigW (Γ.get i) :=
  P.foldl (fun rest e =>
    match e.rule.writes i with
    | some (q, _) => if q = p then Signal.mux e.fire (e.val i) rest else rest
    | none => rest) base

/-- The view of a rule after the entries `P`: port 0 the register, port 1 the bypass. -/
def viewS (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (P : List (Ent Γ Δ)) :
    Port → ∀ i : Fin Γ.length, SigW (Γ.get i)
  | .p0 => s
  | .p1 => fun i => chainP .p0 P i (s i)

/-- The entry of rule `r` after the earlier entries `acc`: the fire signal is the guard in the
view of `r` and `¬fire_q` for every earlier `q` that conflicts; `val i` is the right-hand side
written to `i`, in the same view. -/
def mkEnt (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (acc : List (Ent Γ Δ)) (r : RuleP Γ Δ) : Ent Γ Δ :=
  ⟨r,
    acc.foldl (fun w e => if conflictP e.rule r then w &&& ~~~e.fire else w)
      (r.guard.sigB (viewS s acc) x),
    fun i =>
      match r.writes i with
      | some (_, e) => e.sig (viewS s acc) x
      | none => s i⟩

/-- The entries of the schedule, in order; `acc` holds the earlier ones. -/
def entsP (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) :
    List (RuleP Γ Δ) → List (Ent Γ Δ) → List (Ent Γ Δ)
  | [], acc => acc
  | r :: rs, acc => entsP s x rs (acc ++ [mkEnt s x acc r])

/-- Next value of register `i`: `w1 ?? w0 ?? s i`. -/
def nextP (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (P : List (Ent Γ Δ)) (i : Fin Γ.length) :
    SigW (Γ.get i) :=
  chainP .p1 P i (chainP .p0 P i (s i))

/-- The loop body: next register tuple from the current one. -/
def SysP.body {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (live : Signal defaultDomain (TupT Γ)) : Signal defaultDomain (TupT Γ) :=
  buildT Γ sys.init (nextP (fun i => projT Γ i live)
    (entsP (fun i => projT Γ i live) x sys.sched []))

/-- The circuit of a port-annotated rule system. -/
def SysP.toSignal {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) :
    SigW w :=
  sys.out.sig (fun i => projT Γ i (Signal.loop (sys.body x))) x

/-- The register tuple of the circuit at cycle `t`. -/
def SysP.state {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (t : Nat) : St Γ := fun i => (projT Γ i (Signal.loop (sys.body x))).val t

/-- T4P (ports-design §5): the registers of the circuit start at `init` and step by `cycleP`;
the output is the return expression on the cycle-start state and that cycle's input. -/
def SysP.T4 {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (o : SigW w) : Prop :=
  sys.state x 0 = sys.init ∧
  (∀ t, sys.state x (t + 1) = cycleP sys.sched (sys.state x t) (inAt x t)) ∧
  (∀ t, o.val t = sys.out.denote (sys.state x t) (inAt x t))

end Sparkle.Gaa.Gen
