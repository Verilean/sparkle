import Sparkle.Gaa.Core
import Sparkle.Core.Signal

/-!
  GAA stage (c), unit A: the circuit derived from a rule system by code.

  `Sys.toSignal sys x` is an ordinary `Signal` function, built from the stage (a)
  `Rule` values by the recipe of design §5.2:

  * `WILL_FIRE_r = guard_r ∧ ⋀ {¬WILL_FIRE_q | q earlier, ¬compatible q r}`;
  * per register `i`, `i <~ mux WILL_FIRE_r1 v_r1 (mux WILL_FIRE_r2 v_r2 … i)` over the
    rules writing `i`, in schedule order;
  * the registers are one `Signal.loop` over a nested pair of `Signal.register`s.

  Spelling constraints of the elaborator / VED (stage (b) report): comparisons as
  `(BitVec.ult · ·) <$> a <*> b`, constants as `Signal.pure`, register reads through
  `Signal.map Prod.fst`.
-/

namespace Sparkle.Gaa.Gen

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa

/-- A rule system: initial register values, a schedule, the output expression. -/
structure Sys (Γ Δ : List Nat) (w : Nat) where
  init : St Γ
  sched : List (Rule Γ Δ)
  out : E Γ Δ w

abbrev SigW (w : Nat) := Signal defaultDomain (BitVec w)

/-- The register tuple: a right-nested pair ending in `Unit`. -/
def TupT : List Nat → Type
  | [] => Unit
  | w :: r => BitVec w × TupT r

instance TupT.inst : (Γ : List Nat) → Inhabited (TupT Γ)
  | [] => inferInstanceAs (Inhabited Unit)
  | w :: r => haveI := TupT.inst r; inferInstanceAs (Inhabited (BitVec w × TupT r))

variable {Γ Δ : List Nat}

/-- 1-bit value of a Bool signal. -/
def bv1 (b : Signal defaultDomain Bool) : SigW 1 :=
  Signal.mux b (Signal.pure 1#1) (Signal.pure 0#1)

/-- Type of the port of an input of width `w`: a 1-bit input is a `Bool` signal (the synthesizer
names 1-bit `BitVec` and `Bool` ports alike, but the verified-elaboration contract reads `Bool`). -/
def SigIn : Nat → Type
  | 0 => SigW 0
  | 1 => Signal defaultDomain Bool
  | w + 2 => SigW (w + 2)

/-- The `BitVec` signal of a port. -/
def SigIn.toSig : (w : Nat) → SigIn w → SigW w
  | 0, s => s
  | 1, s => bv1 s
  | _ + 2, s => s

/-- The input signals, one per input, as a nested pair ending in `Unit`. -/
def InsT : List Nat → Type
  | [] => Unit
  | w :: r => SigIn w × InsT r

/-- Signal of an expression, given signals for the registers and the inputs. -/
def _root_.Sparkle.Gaa.E.sig (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) :
    {w : Nat} → E Γ Δ w → SigW w
  | _, .const v => Signal.pure (BitVec.ofNat _ v)
  | _, .reg i => s i
  | _, .inp j => x j
  | _, .add a b => a.sig s x + b.sig s x
  | _, .sub a b => a.sig s x - b.sig s x
  | _, .mul a b => a.sig s x * b.sig s x
  | _, .and a b => a.sig s x &&& b.sig s x
  | _, .or a b => a.sig s x ||| b.sig s x
  | _, .xor a b => a.sig s x ^^^ b.sig s x
  | _, .shl a b => (· <<< ·) <$> a.sig s x <*> b.sig s x
  | _, .shr a b => (· >>> ·) <$> a.sig s x <*> b.sig s x
  | _, .not a => (fun v => ~~~v) <$> a.sig s x
  | _, .neg a => (fun v => -v) <$> a.sig s x
  | _, .mux c t e => Signal.mux (c.sig s x === (Signal.pure 1#1 : SigW 1)) (t.sig s x) (e.sig s x)
  | _, .eq a b => bv1 (a.sig s x === b.sig s x)
  | _, .lt a b => bv1 ((BitVec.ult · ·) <$> a.sig s x <*> b.sig s x)
  | _, .le a b => bv1 ((BitVec.ule · ·) <$> a.sig s x <*> b.sig s x)
  | _, .slt a b => bv1 ((BitVec.slt · ·) <$> a.sig s x <*> b.sig s x)
  | _, .sle a b => bv1 ((BitVec.sle · ·) <$> a.sig s x <*> b.sig s x)
  | _, .cat a b => a.sig s x ++ b.sig s x
  | _, .slice a hi lo => (fun (v : BitVec _) => v.extractLsb' lo (hi - lo + 1)) <$> a.sig s x

/-- Guard signal: comparisons and 1-bit `and`/`or`/`not` are kept as `Bool` signals, the rest
is the expression compared with `1`.  Meaningful for width 1 (the guards). -/
def _root_.Sparkle.Gaa.E.sigB (s : ∀ i : Fin Γ.length, SigW (Γ.get i))
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : {w : Nat} → E Γ Δ w → Signal defaultDomain Bool
  | _, .eq a b => a.sig s x === b.sig s x
  | _, .lt a b => (BitVec.ult · ·) <$> a.sig s x <*> b.sig s x
  | _, .le a b => (BitVec.ule · ·) <$> a.sig s x <*> b.sig s x
  | _, .slt a b => (BitVec.slt · ·) <$> a.sig s x <*> b.sig s x
  | _, .sle a b => (BitVec.sle · ·) <$> a.sig s x <*> b.sig s x
  | _, .and a b => a.sigB s x &&& b.sigB s x
  | _, .or a b => a.sigB s x ||| b.sigB s x
  | _, .not a => ~~~(a.sigB s x)
  | _, g => g.sig s x === Signal.pure (BitVec.ofNat _ 1)

/-- Will-fire signals, in schedule order.  `acc` holds the earlier rules with theirs. -/
def wfs (G : Rule Γ Δ → Signal defaultDomain Bool) :
    List (Rule Γ Δ) → List (Rule Γ Δ × Signal defaultDomain Bool) →
      List (Rule Γ Δ × Signal defaultDomain Bool)
  | [], acc => acc
  | r :: rs, acc =>
    wfs G rs (acc ++ [(r, acc.foldl
      (fun w qw => if compatible qw.1 r then w else w &&& ~~~qw.2) (G r))])

/-- Next value of register `i`: the mux chain over the rules writing `i`. -/
def nextReg (s : ∀ i : Fin Γ.length, SigW (Γ.get i)) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (P : List (Rule Γ Δ × Signal defaultDomain Bool)) (i : Fin Γ.length) : SigW (Γ.get i) :=
  P.foldr (fun rw rest =>
    match rw.1.writes i with
    | some e => Signal.mux rw.2 (e.sig s x) rest
    | none => rest) (s i)

/-- The register tuple signal: one `register` per register. -/
def buildT : (Γ : List Nat) → (init : ∀ i : Fin Γ.length, BitVec (Γ.get i)) →
    (nxt : ∀ i : Fin Γ.length, SigW (Γ.get i)) → Signal defaultDomain (TupT Γ)
  | [], _, _ => Signal.pure ()
  | _ :: r, init, nxt =>
    bundle2 (Signal.register (init ⟨0, Nat.succ_pos _⟩) (nxt ⟨0, Nat.succ_pos _⟩))
      (buildT r (fun i => init i.succ) (fun i => nxt i.succ))

/-- Register `i` of the tuple signal. -/
def projT : (Γ : List Nat) → (i : Fin Γ.length) → Signal defaultDomain (TupT Γ) → SigW (Γ.get i)
  | _ :: _, ⟨0, _⟩, t => Signal.map Prod.fst t
  | _ :: r, ⟨k + 1, h⟩, t => projT r ⟨k, Nat.lt_of_succ_lt_succ h⟩ (Signal.map Prod.snd t)

/-- The loop body: next register tuple from the current one. -/
def Sys.body {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (live : Signal defaultDomain (TupT Γ)) : Signal defaultDomain (TupT Γ) :=
  buildT Γ sys.init (nextReg (fun i => projT Γ i live) x
    (wfs (fun r => E.sigB (fun i => projT Γ i live) x r.guard) sys.sched []))

/-- The circuit of a rule system. -/
def Sys.toSignal {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : SigW w :=
  sys.out.sig (fun i => projT Γ i (Signal.loop (sys.body x))) x

/-- Input `j` of the nested input tuple. -/
def InsT.get : (Δ : List Nat) → InsT Δ → (j : Fin Δ.length) → SigW (Δ.get j)
  | w :: _, (s, _), ⟨0, _⟩ => SigIn.toSig w s
  | _ :: r, (_, t), ⟨k + 1, h⟩ => InsT.get r t ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- The input valuation at cycle `t`. -/
def inAt (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) : In Δ := fun j => (x j).val t

/-- The register tuple of the circuit at cycle `t`. -/
def Sys.state {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) (t : Nat) :
    St Γ := fun i => (projT Γ i (Signal.loop (sys.body x))).val t

/-- T4: the registers of the circuit follow `cycle` from the initial state (also when no rule
fires), and the output signal `o` is the return expression on the state and input of the same
cycle. -/
def Sys.T4 {w : Nat} (sys : Sys Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (o : SigW w) : Prop :=
  sys.state x 0 = sys.init ∧
  (∀ t, sys.state x (t + 1) = cycle sys.sched (sys.state x t) (inAt x t)) ∧
  (∀ t, fired sys.sched (sys.state x t) (inAt x t) = [] → sys.state x (t + 1) = sys.state x t) ∧
  (∀ t, o.val t = sys.out.denote (sys.state x t) (inAt x t))

end Sparkle.Gaa.Gen
