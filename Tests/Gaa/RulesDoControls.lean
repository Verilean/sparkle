import Sparkle.Gaa.RulesDoExamples
import Sparkle.Gaa.RulesDoConflicts
import Sparkle.Gaa.AxiomCheck

/-!
  Controls for `rules do`: conditional hold, `let` (alias, substitution), the mode (`Sys` / `SysP`),
  the never-fire lint (literal `false` only) and the conflict table.
-/

namespace Tests.Gaa.RulesDoControls
open Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

/-! ### Branches: `if c then r <~ a` without `else` holds `r` -/

rules br (go c : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => if c then r <~ r + 1
  schedule [a]
  return r

abbrev brR : E br.Γ br.Δ 8 := E.reg ⟨0, by decide⟩

theorem br_hold : br.rule.a =
    Rule.ofList (E.inp ⟨0, by decide⟩)
      [⟨⟨0, by decide⟩, E.mux (E.inp ⟨1, by decide⟩) (E.add brR (E.const 1)) brR⟩] := rfl

/- the conditional write `if c then s <~ 1` holds `s` otherwise: `s` is in the read set although
the guard and the taken arm do not mention it (the footprint of the conditional write, design §3.2). -/
rules br2 (go c : Bool) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  rule a when go => if c then s <~ 1
  rule b when go => r <~ 1
  schedule [a, b]
  return r

theorem br2_reads_hold : br2.rule.a.inR (⟨1, by decide⟩ : Fin br2.Γ.length) = true := by decide
theorem br2_writes : br2.rule.a.inW (⟨1, by decide⟩ : Fin br2.Γ.length) = true ∧
    br2.rule.a.inW (⟨0, by decide⟩ : Fin br2.Γ.length) = false := by
  decide

-- `else` and both-branch writes: a mux of the two arms; nested `let` is local to the branch
rules br3 (go c : Bool) (d : BitVec 8) do
  reg r : BitVec 8 := 0#8
  reg s : BitVec 8 := 0#8
  rule a when go =>
    if c then
      let t := d + 1
      r <~ t
      s <~ 1
    else
      r <~ d
  schedule [a]
  return r

abbrev b3r : E br3.Γ br3.Δ 8 := E.reg ⟨0, by decide⟩
abbrev b3s : E br3.Γ br3.Δ 8 := E.reg ⟨1, by decide⟩
abbrev b3d : E br3.Γ br3.Δ 8 := E.inp ⟨2, by decide⟩
abbrev b3c : E br3.Γ br3.Δ 1 := E.inp ⟨1, by decide⟩

theorem br3_rule : br3.rule.a =
    Rule.ofList (E.inp ⟨0, by decide⟩)
      [⟨⟨0, by decide⟩, E.mux b3c (E.add b3d (E.const 1)) b3d⟩,
       ⟨⟨1, by decide⟩, E.mux b3c (E.const 1) b3s⟩] := rfl

-- port-1 write without `else`: the hold reads the register at the port of the write
rules br4 (go c : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => if c then r <~@1 1
  schedule [a]
  return r

theorem br4_rule : br4.rule.a =
    RuleP.ofList (EP.inp ⟨0, by decide⟩)
      [⟨⟨0, by decide⟩, Port.p1, EP.mux (EP.inp ⟨1, by decide⟩) (EP.const 1)
        (EP.regAt Port.p1 ⟨0, by decide⟩)⟩] := rfl

/-! ### `let`: substituted, and an alias keeps the footprint -/

rules al (go : Bool) (d : BitVec 8) do
  reg x : BitVec 8 := 0#8
  reg r : BitVec 8 := 0#8
  let y := x
  let t := y + d
  rule a when go => r <~ t + t
  schedule [a]
  return r

theorem al_read : al.rule.a.inR (⟨0, by decide⟩ : Fin al.Γ.length) = true := by decide

abbrev alX : E al.Γ al.Δ 8 := E.reg ⟨0, by decide⟩
abbrev alD : E al.Γ al.Δ 8 := E.inp ⟨1, by decide⟩

/-- the `let`s are substituted: the core term has `x + d` at both uses. -/
theorem al_subst : al.rule.a =
    Rule.ofList (E.inp ⟨0, by decide⟩)
      [⟨⟨1, by decide⟩, E.add (E.add alX alD) (E.add alX alD)⟩] := rfl

/-! ### The operator set, `Bool` registers, stateful inputs -/

rules gr (x y : BitVec 4) (p : Bool) do
  reg r : BitVec 4 := 5#4
  reg busy : Bool := false
  rule a when (x <ₛ y) &&& (x ≤ₛ y) &&& (x > y) &&& (x ≥ y) &&& (x < y) &&& (x ≤ y) &&& ~~~busy =>
    r <~ (x * y) - (-x) ^^^ ((x <<< 1) ||| (y >>> 1))
    busy <~ true
  rule b when p => r <~ mux (x == y) ((x ++ y)[5 : 2]) (if p then ~~~x else x &&& y)
  schedule [a, b]
  return r

abbrev grX : E gr.Γ gr.Δ 4 := E.inp ⟨0, by decide⟩
abbrev grY : E gr.Γ gr.Δ 4 := E.inp ⟨1, by decide⟩
abbrev grBusy : E gr.Γ gr.Δ 1 := E.reg ⟨1, by decide⟩

theorem gr_a : gr.rule.a =
    Rule.ofList
      (E.and (E.and (E.and (E.and (E.and (E.and (E.slt grX grY) (E.sle grX grY)) (E.lt grY grX))
        (E.le grY grX)) (E.lt grX grY)) (E.le grX grY)) (E.not grBusy))
      [⟨⟨0, by decide⟩, E.xor (E.sub (E.mul grX grY) (E.neg grX))
          (E.or (E.shl grX (E.const 1)) (E.shr grY (E.const 1)))⟩,
       ⟨⟨1, by decide⟩, E.const 1⟩] := rfl

/- an input can be any signal: a stateful one is a plain input, sampled each cycle (and the
spec quantifies over all input streams). -/
rules st (x : BitVec 8) do
  reg r : BitVec 8 := 0#8
  rule a => r <~ r + x
  schedule [a]
  return r

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core in
example (a : Signal defaultDomain (BitVec 8)) :
    st.sys.T4 (InsT.get st.Δ (Signal.register 0#8 a, ())) (st (Signal.register 0#8 a)) :=
  st.T4 _

/-! ### Mode: no port-1 use is a `Sys`, a port-1 use is a `SysP` -/

open Sparkle.Gaa.RulesDoExamples in
def modeSys : Sys counter.Γ counter.Δ 8 := counter.sys

open Sparkle.Gaa.RulesDoExamples in
def modeSysP : SysP fwd.Γ fwd.Δ 8 := fwd.sys

-- the port-1 use is in a write only: still the ported system
def modeSysP2 : SysP br4.Γ br4.Δ 8 := br4.sys

/-! ### Lint: a literal `false` guard only -/

/-- warning: rules do: rule `b` never fires: its guard is the literal `false` -/
#guard_msgs in
rules lint1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  rule b when false => r <~ 2
  schedule [a, b]
  return r

-- the literal after aliasing is still the literal
/-- warning: rules do: rule `b` never fires: its guard is the literal `false` -/
#guard_msgs in
rules lint2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  let f := false
  rule a when go => r <~ 1
  rule b when f => r <~ 2
  schedule [a, b]
  return r

-- not a literal: no report (silence means nothing)
#guard_msgs in
rules lint3 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  rule b when go &&& false => r <~ 2
  rule c when go &&& ~~~go => r <~ 3
  schedule [a, b, c]
  return r

/- The counterexample of design §5.2: `a, b, c` with guards all `true`; `b` is suppressed by `a`
(both write `x`) so `c` still fires.  A lint on "a later rule conflicts with an earlier
always-true rule" would wrongly call `c` never-firing.  No report here, and in the simulation `a`
and `c` fire every cycle and `b` never: after one cycle `x = 1`, `y = 2`. -/
#guard_msgs in
rules cex do
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule a => x <~ 1
  rule b => x <~ 2; y <~ 1
  rule c => y <~ 2
  schedule [a, b, c]
  return x ++ y

def noIn : In cex.Δ := fun j => absurd j.2 (by simp [cex.Δ])

theorem cex_fired : (fired cex.sys.sched cex.sys.init noIn).length = 2 := by decide
theorem cex_x : cycle cex.sys.sched cex.sys.init noIn (⟨0, by decide⟩ : Fin cex.Γ.length) = 1#8 := by decide
theorem cex_y : cycle cex.sys.sched cex.sys.init noIn (⟨1, by decide⟩ : Fin cex.Γ.length) = 2#8 := by decide

#gaa_assert_axioms cex.eq_toSignal cex.T4 cex_x cex_y cex_fired

/-! ### Conflict table -/

open Sparkle.Gaa.RulesDoExamples in
/--
info: conflict table of `counter` (Sys, compatible; 2 rule(s); schedule order: up, down)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
up, down: conflict
down, up: conflict
-/
#guard_msgs in
#gaa_conflicts counter

open Sparkle.Gaa.RulesDoExamples in
/--
info: conflict table of `mf` (Sys, compatible; 2 rule(s); schedule order: incA, incB)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
incA, incB: conflict-free
incB, incA: conflict-free
-/
#guard_msgs in
#gaa_conflicts mf

open Sparkle.Gaa.RulesDoExamples in
/--
info: conflict table of `fifo` (SysP, port check; 2 rule(s); schedule order: deq, enq)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
deq, enq: deq < enq
enq, deq: conflict
-/
#guard_msgs in
#gaa_conflicts fifo

-- the `a < b` line of a `Sys`: `p` writes `y` which `q` neither reads nor writes, `q` writes `x`
-- which `p` reads
rules ord (go : Bool) do
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule p when go => y <~ x
  rule q when go => x <~ 1
  schedule [p, q]
  return x ++ y

/--
info: conflict table of `ord` (Sys, compatible; 2 rule(s); schedule order: p, q)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
p, q: p < q
q, p: conflict
-/
#guard_msgs in
#gaa_conflicts ord

/-! ### `schedule` omitted: the order of the `rule` items -/

-- omitted: the declaration order (here `p` before `q`); explicit: the same list written out
rules om1 (go : Bool) do
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule p when go => y <~ x
  rule q when go => x <~ 1
  return x ++ y

rules om2 (go : Bool) do
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule p when go => y <~ x
  rule q when go => x <~ 1
  schedule [p, q]
  return x ++ y

-- explicit, a different order: `q` before `p`
rules om3 (go : Bool) do
  reg x : BitVec 8 := 0#8
  reg y : BitVec 8 := 0#8
  rule p when go => y <~ x
  rule q when go => x <~ 1
  schedule [q, p]
  return x ++ y

/-- omitted = explicit in declaration order: the same system, the same circuit -/
theorem om_same_sys : om1.sys = om2.sys := rfl
theorem om_same_circuit : om1 = om2 := rfl
theorem om_names : om1.ruleNames = ["p", "q"] := rfl
theorem om_explicit_names : om3.ruleNames = ["q", "p"] := rfl
/-- the explicit schedule is used, not the declaration order (`q, p` differs from `p, q`) -/
theorem om_explicit_differs : om3.ruleNames ≠ om1.ruleNames := by decide
theorem om_sched_len : om1.sys.sched.length = 2 := rfl

/-- info: conflict table of `om1` (Sys, compatible; 2 rule(s); schedule order: p, q)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
p, q: p < q
q, p: conflict -/
#guard_msgs in
#gaa_conflicts om1

/-- info: conflict table of `om3` (Sys, compatible; 2 rule(s); schedule order: q, p)
line `a, b`: the serial order a then b
  conflict-free: both orders allowed
  a < b: a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a
  conflict: a and b may not fire in the same cycle with a earlier
schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted
q, p: conflict
p, q: p < q -/
#guard_msgs in
#gaa_conflicts om3

-- the omitted schedule changes behaviour when it changes the order: counter, `up` before `down`
-- (declaration order) against the explicit `[down, up]`
rules omUp (inc dec : Bool) do
  reg cnt : BitVec 8 := 0#8
  rule up when inc => cnt <~ cnt + 1
  rule down when dec => cnt <~ cnt - 1
  return cnt

rules omDown (inc dec : Bool) do
  reg cnt : BitVec 8 := 0#8
  rule up when inc => cnt <~ cnt + 1
  rule down when dec => cnt <~ cnt - 1
  schedule [down, up]
  return cnt

theorem omUp_first : omUp.ruleNames.head? = some "up" := rfl
theorem omDown_first : omDown.ruleNames.head? = some "down" := rfl
-- with both inputs high one cycle: `up` wins in the first, `down` in the second
theorem omUp_cycle : cycle omUp.sys.sched omUp.sys.init (fun _ => BitVec.ofNat _ 1) (⟨0, by decide⟩ : Fin omUp.Γ.length) = 1#8 := by decide
theorem omDown_cycle : cycle omDown.sys.sched omDown.sys.init (fun _ => BitVec.ofNat _ 1) (⟨0, by decide⟩ : Fin omDown.Γ.length) = 255#8 := by decide

#gaa_assert_axioms om1.eq_toSignal om1.T4 om_same_sys om_same_circuit omUp.eq_toSignal omDown.eq_toSignal
  omUp_cycle omDown_cycle

end Tests.Gaa.RulesDoControls
