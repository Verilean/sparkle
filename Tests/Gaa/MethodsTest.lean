/-
  GAA unit E: controls for flattened methods (`notes/gaa/methods-design.md` §2, §4, §5, §6.5).
  Spec level: `cycleP` / `firedP` of the flattened schedules, refusals of `flatten`.
-/
import Sparkle.Gaa.MethodsPipe

set_option linter.unusedVariables false

namespace Tests.Gaa.MethodsTest
open Sparkle.Gaa Sparkle.Gaa.Methods Sparkle.Gaa.Methods.Pipe

/-- A pipeline state as a plain table (a `St` is a function; chains of them re-evaluate). -/
abbrev Tbl := List Nat

def toTbl (s : St ΓP) : Tbl := (List.finRange ΓP.length).map fun i => (s i).toNat
def ofTbl (t : Tbl) : St ΓP := fun i => BitVec.ofNat _ (t.getD i.val 0)

def mkIn (iv : Bool) (d : Nat) (rdy : Bool) : In ΔP := Fifo.mkIn iv d rdy

structure Ev where
  tbl : Tbl
  fired : List Nat   -- 0 output, 1 stage1, 2 input
  q1 : List Nat
  q2 : List Nat
  deriving Repr

def ruleId (r : RuleP ΓP ΔP) : Nat :=
  if (r.writes ⟨6, by decide⟩).isSome && (r.writes ⟨2, by decide⟩).isNone then 0   -- writes f2.head only
  else if (r.writes ⟨2, by decide⟩).isSome then 2 else 1

def firedIds (s : St ΓP) (x : In ΔP) : List Nat :=
  (firedP sched s x).map ruleId

#guard (firedIds (ofTbl (List.replicate 12 0)) (mkIn true 5 true)) = [2]

end Tests.Gaa.MethodsTest
