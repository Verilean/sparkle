# Chapter 15 — Rules with Guards (GAA, experimental)

> **Status: experimental.**  The `rules do` command and the theorems in
> this chapter live in `Sparkle/Gaa/` and are imported with
> `import Sparkle.Gaa.RulesDo`, `Sparkle.Gaa.RulesDoConflicts` and
> `Sparkle.Gaa.Invariants`.  They
> are not part of the `Sparkle` umbrella import.  Names, syntax and the
> shape of the generated theorems may still change.

Chapters 3 and 4 describe a circuit register by register: for each
register you write the one expression that gives its next value.  This
chapter shows a second way to write the same kind of circuit, *guarded
atomic actions* (GAA): you write a list of **rules**, each "when this
holds, do these updates together", and the compiler builds the next-value
expressions.  The point is not shorter syntax.  The point is that a proof
can follow the rules: you prove one small fact per rule, and two general
theorems carry it to every clock cycle and then to the generated `Signal`
circuit (§15.4).

## 15.1 The example: moving tokens between two counters

Two 4-bit counters `a` and `b` hold 8 tokens between them.  Rule `ab`
moves one token from `a` to `b`, rule `ba` moves one back.

```lean
import Sparkle.Gaa.RulesDo
import Sparkle.Gaa.RulesDoConflicts
import Sparkle.Gaa.Invariants

open Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.Gaa Sparkle.Gaa.Gen Sparkle.Gaa.RulesDo

namespace Ch15

rules transfer (reqAB reqBA : Bool) do
  reg a : BitVec 4 := 8#4
  reg b : BitVec 4 := 0#4
  rule ab when reqAB &&& (a != 0) => a <~ a - 1; b <~ b + 1
  rule ba when reqBA &&& (b != 0) => b <~ b - 1; a <~ a + 1
  schedule [ab, ba]
  return a ++ b
```

The parts of a rule:

- **guard** (`when ...`): the rule may fire in a cycle only if its guard is
  true at the start of that cycle.  `ab` needs the request `ab` and a token
  in `a`.
- **atomic update** (`a <~ ...; b <~ ...`): when the rule fires, *all* its
  writes happen in that cycle; when it does not fire, none of them does.
  In this example every right-hand side reads the values from the start of
  the cycle (port 0; reading a value written earlier in the same cycle uses
  port 1, `x@1`, see the FIFO in §15.7).  There
  is no state in which `a` has lost the token and `b` has not yet got it.
- **schedule** (`schedule [ab, ba]`): the order in which rules are
  considered in a cycle.  It is also the priority order.  Without a
  `schedule` item, the order of the `rule` items is used.

## 15.2 Conflicts and the schedule

Both rules read and write `a` and `b`, so they cannot both fire in one
cycle: the result would not be the result of running one rule after the
other.  The compiler computes this from what each rule reads and writes
(its *footprint*).  `#gaa_conflicts` prints the table:

```lean
#gaa_conflicts transfer
```

It prints `ab, ba: conflict` and `ba, ab: conflict`: in neither order may
the two rules fire in the same cycle.

The cycle rule is: go through the schedule; a rule fires when its guard is
true and it does not conflict with a rule that already fired in this cycle.
So when both requests are high and `a` holds a token, `ab` fires and `ba`
waits; when `a` is 0, the guard of `ab` is false and `ba` fires.

## 15.3 A run, and the same circuit in RTL style

```lean
/-- A request signal that is high exactly at the listed cycles. -/
def on (ts : List Nat) : Signal defaultDomain Bool := ⟨fun t => ts.contains t⟩

def reqAB := on [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def reqBA := on [5, 6, 7, 11, 12]

/-- The inputs of `transfer` as the rule system sees them. -/
abbrev ins := InsT.get transfer.Δ (reqAB, reqBA, ())

/-- `(cycle, reqAB, reqBA, a, b, rule that fired)` for cycles `0 .. n-1`,
computed by the rule semantics `cycle`. -/
def table (n : Nat) : List (Nat × Bool × Bool × Nat × Nat × String) := Id.run do
  let mut s := transfer.sys.init
  let mut rows := []
  for t in [0:n] do
    let s' := cycle transfer.sys.sched s (inAt ins t)
    let a := (s ⟨0, by decide⟩).toNat
    let a' := (s' ⟨0, by decide⟩).toNat
    let fires := if a' < a then "ab" else if a < a' then "ba" else "-"
    rows := rows ++ [(t, reqAB.val t, reqBA.val t, a, (s ⟨1, by decide⟩).toNat, fires)]
    s := s'
  return rows

#eval table 14
```

`table 14` runs the rule semantics `cycle` for 14 cycles; §15.4 shows that
the registers of the generated circuit `transfer` follow exactly this
semantics.  Each row gives the requests in that cycle, the register values
at the start of the cycle, and the rule that fires in it:

| cycle | req `ab` | req `ba` | `a` | `b` | fires |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 8 | 0 | - |
| 1 | 1 | 0 | 8 | 0 | ab |
| 2 | 1 | 0 | 7 | 1 | ab |
| 3 | 1 | 0 | 6 | 2 | ab |
| 4 | 1 | 0 | 5 | 3 | ab |
| 5 | 1 | 1 | 4 | 4 | ab |
| 6 | 1 | 1 | 3 | 5 | ab |
| 7 | 1 | 1 | 2 | 6 | ab |
| 8 | 1 | 0 | 1 | 7 | ab |
| 9 | 1 | 0 | 0 | 8 | - |
| 10 | 1 | 0 | 0 | 8 | - |
| 11 | 0 | 1 | 0 | 8 | ba |
| 12 | 0 | 1 | 1 | 7 | ba |
| 13 | 0 | 0 | 2 | 6 | - |

In cycles 5–7 both requests are high and only `ab` fires: `ba` waits,
because `ab` comes first in the schedule.  In cycles 9 and 10 `ab` is
requested but `a` is 0, so its guard is false and nothing fires.  In
cycles 11 and 12 `ba` fires.  In every row `a + b = 8`.

In a hand-written RTL description the same circuit is one block that you
write for all registers at once, with the priority encoded by hand:

```text
always_ff @(posedge clk)
  if (rst) begin a <= 8; b <= 0; end
  else if (req_ab && a != 0) begin a <= a - 1; b <= b + 1; end   // rule ab
  else if (req_ba && b != 0) begin b <= b - 1; a <= a + 1; end   // rule ba
```

For two rules the RTL is just as short.  The difference grows with the
number of rules and registers: in RTL, each register's update is one
expression that merges every rule touching it, and every such expression
must use the same priority.  In `rules do` you write each rule once, and
the merged expressions, the conflict checks and the priority are generated
from the rules and the schedule.

## 15.4 Proving a property one rule at a time

The property: `a + b = 8` in every cycle.  The proof has three steps.

**Step 1: one obligation per rule.**  Each rule, when its guard holds,
keeps the invariant.  This is ordinary arithmetic about one rule; the other
rule and the schedule do not appear.

```lean
/-- The invariant: the two counters hold 8 tokens together. -/
def Total8 (s : St transfer.Γ) : Prop :=
  (s ⟨0, by decide⟩).toNat + (s ⟨1, by decide⟩).toNat = 8

/-- A 4-bit register that is not `0` has a nonzero value. -/
theorem toNat_ne_zero (v : BitVec 4) (h : ¬ v = 0#4) : v.toNat ≠ 0 := by
  intro h0; exact h (BitVec.eq_of_toNat_eq (by simp [h0]))

/-- Rule `ab` keeps the invariant. -/
theorem ab_keeps (s : St transfer.Γ) (x : In transfer.Δ) (h : Total8 s)
    (hg : transfer.rule.ab.guardV s x = true) : Total8 (transfer.rule.ab.body s x) := by
  simp [Total8, Rule.guardV, Rule.body, transfer.rule.ab, Rule.ofList, E.denote] at h hg ⊢
  by_cases h0 : s 0 = 0#4
  · simp only [h0] at hg
    exact absurd hg (by generalize x 0 = v; revert v; decide)
  · have := toNat_ne_zero _ h0
    have := (s 0).isLt
    have := (s 1).isLt
    omega

/-- Rule `ba` keeps the invariant. -/
theorem ba_keeps (s : St transfer.Γ) (x : In transfer.Δ) (h : Total8 s)
    (hg : transfer.rule.ba.guardV s x = true) : Total8 (transfer.rule.ba.body s x) := by
  simp [Total8, Rule.guardV, Rule.body, transfer.rule.ba, Rule.ofList, E.denote] at h hg ⊢
  by_cases h0 : s 1 = 0#4
  · simp only [h0] at hg
    exact absurd hg (by generalize x 1 = v; revert v; decide)
  · have := toNat_ne_zero _ h0
    have := (s 0).isLt
    have := (s 1).isLt
    omega
```

**Step 2: T3 makes it a fact about every cycle.**  `T3`
(`Sparkle/Gaa/Theorems.lean`) says: if every rule keeps an invariant, then
one cycle keeps it, whatever subset of rules fires and in whatever order
the schedule chose.  `trace_inv` (`Sparkle/Gaa/Invariants.lean`) repeats
that from the initial state over any input stream.

**Step 3: T4 makes it a fact about the generated circuit.**  `rules do`
also generates `transfer.T4`: the registers of the `Signal` circuit
`transfer` start at the initial values and step by exactly the cycle of
Step 2.  So the invariant holds for the registers of the circuit you
simulate and synthesise, for every input stream.

```lean
/-- Every rule of the schedule keeps the invariant. -/
theorem rules_keep : ∀ r ∈ transfer.sys.sched, ∀ (s : St transfer.Γ) (x : In transfer.Δ),
    Total8 s → r.guardV s x = true → Total8 (r.body s x) := by
  intro r hr
  simp only [transfer.sys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ab_keeps
  · exact ba_keeps

/-- T3: one clock cycle keeps the invariant, whichever rules fire. -/
theorem cycle_keeps (s : St transfer.Γ) (x : In transfer.Δ) (h : Total8 s) :
    Total8 (cycle transfer.sys.sched s x) :=
  T3 transfer.sys.sched transfer.sys.sched (fun _ h => h) Total8 rules_keep s x h

/-- T4: the registers of the generated circuit `transfer reqAB reqBA` hold 8 tokens
in every cycle, for every pair of request signals. -/
theorem circuit_total (reqAB reqBA : Signal defaultDomain Bool) (t : Nat) :
    Total8 (transfer.sys.state (InsT.get transfer.Δ (reqAB, reqBA, ())) t) := by
  have hT4 := transfer.T4 reqAB reqBA
  refine trace_inv transfer.sys.sched transfer.sys.sched (fun _ h => h) Total8 rules_keep
    _ _ hT4.2.1 ?_ t
  rw [hT4.1]
  rfl

#print axioms circuit_total

end Ch15
```

Nothing in Steps 2 and 3 depends on this example: they are applications
of general theorems.  Only Step 1 is about `transfer`, and it never looks
at the merged next-state expression.

An RTL design can be proved too, for example with the `Signal`
invariants of Chapter 6 or with a model checker.  What changes here is
the shape of the proof: per rule instead of per merged register
expression.

## 15.5 Trade-offs against writing RTL directly

What you gain:

- Each rule is atomic, so multi-register updates cannot be half done.
- Priority and conflicts come from one list (`schedule`) and are checked
  by the compiler; `#gaa_conflicts` shows the result.
- Proofs split per rule (§15.4).

What you give up or must watch:

- **Footprints are conservative.**  A footprint is the union over all
  branches of a rule.  A rule whose conflicting access sits on an `if`
  branch that is not taken still conflicts.  Fewer rules fire in one cycle
  than an exact analysis would allow.
- **Priority can starve a rule.**  In §15.3 `ba` fires only in cycles
  where `ab` cannot.  If `ab` were always enabled, `ba` would never fire.
  The theorems here are about safety (what holds in every cycle); there is
  no fairness or liveness theorem.
- **Concurrency, area and delay depend on the schedule.**  Two rules fire
  in one cycle only if the schedule order allows it.  For the depth-4 FIFO
  of `Sparkle/Gaa/Fifo.lean`, offered one enqueue and one dequeue every
  cycle and measured over 992 cycles after an 8-cycle warm-up, the version
  with forwarding ports moves 992 items and the version without ports 496.
  The ports version is 274 cells after generic yosys synthesis with a
  longest path of 11 logic levels, against 268 and 12 for a hand-written
  `circuit do` FIFO (notes/gaa/fifo-hw-report.md); these are not
  FPGA-vendor timing numbers.
- **Less direct control than RTL.**  You do not write the multiplexers
  yourself.  Two writes to one register in one cycle are limited to the
  port-0-then-port-1 case (`x <~@1 ...`); two writes inside one rule are
  rejected.
- **The API is experimental** (see the status note above).
- **No automatic pipelining.**  `rules do` does not split a computation
  into a chosen number of pipeline stages.  A pipeline is written as rules
  and registers by you.

## 15.6 What is proved, and what is not

- **Rules to `Signal`, in general.**  For every rule system and input
  streams, the generated `Signal` circuit steps by the cycle rule
  (`Sys.T4_toSignal`, `SysP.T4_toSignal`); each generated circuit gets its
  own `T4`, checked by the kernel.  T1–T3 relate a cycle to running the
  fired rules one after another, and give the invariant step used in §15.4.
- **Returned IR, for selected circuits.**  For the counter, GCD, two
  independent counters (`mf` in `Sparkle/Gaa/RulesDoExamples.lean`), FIFO,
  pair and two-stage pipeline examples, `#ved_u1_deep` (Chapter 7c)
  certifies that the IR module returned by the compiler behaves like the
  circuit.  The pipeline check is not run on Lean v4.32.1, where it does
  not finish within the heartbeat budget; it runs on the pinned toolchain
  and v4.35.0.
- **Not covered:** the emitted Verilog text, and what synthesis tools do
  with it.

## 15.7 Where to go next

- A FIFO with enqueue and dequeue in the same cycle, using port 1
  forwarding: `rules fifo` in `Sparkle/Gaa/RulesDoExamples.lean`, its
  queue theorems in `Sparkle/Gaa/FifoTheorems.lean`.
- Two FIFOs connected by a rule, written with methods
  (`inst f1 : Fifo`, `f1.enq ...`): `Sparkle/Gaa/MethodsRulesPipe.lean`.
- The GCD invariants carried to the generated circuit:
  `Sparkle/Gaa/Invariants.lean` and `Sparkle/Gaa/GcdSignal.lean`.
