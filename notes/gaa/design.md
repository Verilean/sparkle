# Guarded atomic actions for Sparkle — design note

Status: proposal, not implemented. Read-only research on main `33e72442`
plus open PRs #138 (`circuit seq do`) and #142 (TLM/AXI agents).
Nothing was built for this note.

---

## 1. What GAA is

1. A design is a set of state elements (registers, later memories) and a set of **rules**.
2. A rule is `guard => action`. The guard is a Boolean over the current state. The action is a set of register writes.
3. A rule is **atomic**: it either runs completely or not at all. If its guard is false, nothing happens.
4. The meaning of a design is **one rule at a time**: pick any rule whose guard is true, run it, repeat. This is the spec. It is easy to reason about.
5. Hardware wants many rules per clock cycle. A **scheduler** picks, each cycle, a set of enabled rules to fire together.
6. The scheduler may fire a set only if the combined effect equals running those rules **one after another in some order**. Then every cycle is still explained by the one-rule-at-a-time spec.
7. A **method** is a rule fragment exported by a module. It has an implicit guard (the `RDY` signal) and, for action methods, an enable (`EN`) and arguments.
8. A rule that calls a method gets the method's guard ANDed into its own guard. The caller cannot fire when the callee is not ready.
9. This is why GAA composes: a module's interface carries its own readiness, so a caller cannot misuse it (no lost writes, no reads of invalid data), and the composed design is still a set of atomic rules.
10. Bluespec is the industrial form of this idea. Kôika is a small formal version with a proof-checked compiler (in Coq).

---

## 2. How Sparkle describes hardware today, and where GAA would sit

### 2.1 Current layers

| Layer | What it is | Where |
|---|---|---|
| Stream semantics | `Signal dom α` wraps `Nat → α` | `Sparkle/Core/Signal.lean:83` (`Stream`), `:92` (`Signal`) |
| Combinational | `map`, `ap`, `pure`, `mux` are pointwise | `Signal.lean:108-124`, `:377` (`mux`) |
| Register | `register init input`: value `init` at 0, `input` at `t-1` after | `Signal.lean:136` |
| Register with enable | holds when `en` is false | `Signal.lean:150` |
| Feedback | `Signal.loop f`, total via `loopGo`, memoised at runtime by `loopImpl` | `Signal.lean:919` (`loopGo`), `:932` (`loop`); fixpoint theorem `loop_unfold` in `Sparkle/Verification/LoopProps.lean:133` (needs `StrictlyCausal f`) |
| Memory | `Signal.memory`, `memoryComboRead`, proved equal to register+loop forms | `Signal.lean:523`, `:658`, `:990` |
| `circuit do` surface | `let r ← Signal.reg init`, `r <~ rhs`, `let`, `if`, `match`, `return` | syntax `Sparkle/Core/CircuitDo.lean:41-79`, macro `:227-347` |
| Circuit monad | state-passing over a pending-writes tuple; `Circuit.next` records one register's next value | `Sparkle/Core/CircuitMonad.lean:259` (`Circuit`), `:285` (`next`) |
| Runner | `runCircuitH` ties all registers into one `Signal.loop` over an `HList` | `CircuitMonad.lean:502` |
| Elaborator | Lean `Expr` → IR; `handleCircuitMonad` lowers `bind`/`pure` of `Circuit` | `Sparkle/Compiler/Elab.lean:3325` |
| IR | `Expr` (const/ref/op/concat/slice/index), `Stmt` (`assign`, `register`, `memory`, `inst`), `Module`, `Design` | `Sparkle/IR/AST.lean:95`, `:152`, `:232`, `:346` |
| Hierarchy | `@[hardware_module]` turns a function into its own Verilog module | `docs/tutorial/md/Ch04_Modules.md:293` |
| Deep verification (VED) | `#verify_elab_deep f` reifies a circuit into `Cdo` and certifies it with the general theorem `Cdo.elab_general` | `Tools/DeepElab.lean:328` (`Cdo`), `:587` (theorem), `:1989` (command) |

Key fact: **`circuit do` describes exactly one clock cycle.** Every register gets at most one `<~` per cycle (`CircuitDo.lean:249-259` rejects a second top-level write). `if`/`match` arms are merged into one `Signal.mux` chain per register. Registers not written hold their value.

PR #138 (`circuit seq do`) set a useful precedent. It is a pure macro that expands to an ordinary `circuit do`. The elaborator is not changed, and simulation, synthesis and the Verilog corpus are those of `circuit do`.

### 2.2 Lowering target: recommend `circuit do`

A GAA design compiles to plain combinational logic plus registers:

- `CAN_FIRE_r = guard_r` (including called methods' `RDY`);
- `WILL_FIRE_r = CAN_FIRE_r ∧ ¬WILL_FIRE_q` for every higher-priority rule `q` that conflicts with `r`;
- per register `x`: `x <~ mux(WILL_FIRE_r1, v_r1, mux(WILL_FIRE_r2, v_r2, … x))` over the rules that write `x`.

This is exactly what `circuit do` expresses: `let` for the fire signals, one `<~` per register.

| Option | For | Against |
|---|---|---|
| **A. Macro → `circuit do`** (recommended) | Elaborator unchanged (same as PR #138). Synthesis, CSim, JIT, Verilator, `#synthesizeVerilog` work at once. VED (`#verify_elab_deep`) can certify Signal → IR for the lowered circuit, so only GAA → Signal is new proof work. Users can read the expansion. | Mux chains are built from syntax. Large designs rely on the elaborator's sharing (compile time, see §8). Cross-module methods need care (§6, §8). |
| B. Emit IR (`Stmt.register` etc.) directly | Full control of the netlist. No Lean `Expr` elaboration cost. | Bypasses `Signal` semantics, so no simulation in Lean and no use of the existing Signal ↔ IR proofs. A second front end to maintain. |

Recommendation: **A**. Keep a value-level GAA semantics in Lean as the spec, lower to `circuit do`, and prove (per design first, generally later) that the lowered circuit computes the spec's cycle function. Option B can come later as an optimisation behind the same spec.

---

## 3. Surface syntax (sketch)

A new term macro `rules do`. It reuses the `circuit do` register declaration and expression language (Signal-valued expressions, `<~`, `let`, `if`).

```lean
-- grammar sketch (not compiled)
declare_syntax_cat gaaItem
syntax "let " ident " ← " "Signal.reg " term : gaaItem             -- register
syntax "rule " ident " when " term " => " withPosition((colGe cdoStmt)+) : gaaItem
syntax "rule " ident " => " withPosition((colGe cdoStmt)+) : gaaItem  -- guard = true
syntax "schedule " "[" ident,* "]" : gaaItem                       -- priority, high first
syntax "return " term : gaaItem
syntax "rules" "do" withPosition((colGe gaaItem)*) : term
```

Rules:

- Inside a rule body only `<~`, `let`, `if`, `match` (the `cdoStmt` forms) are allowed. No register declarations, no `return`.
- A register may be written at most once per rule (same check as `circuit do`).
- `schedule` is optional. Default: source order is priority order.
- The macro computes each rule's read set and write set from the names it mentions (syntactic, over-approximate).
- The macro reports conflicts at compile time (like a Bluespec "rules conflict, r1 has priority" warning). A rule that can never fire is an error.

### 3.1 Counter with two rules

```lean
def updown (inc dec : Signal dom Bool) : Signal dom (BitVec 8) :=
  rules do
    let cnt ← Signal.reg 0#8
    rule up   when inc => cnt <~ cnt + 1#8
    rule down when dec => cnt <~ cnt - 1#8
    schedule [up, down]
    return cnt
```

Both rules write `cnt`, so they conflict. With `inc ∧ dec`, only `up` fires. The expansion is:

```lean
circuit do
  let cnt ← Signal.reg 0#8
  let wf_up   := inc
  let wf_down := dec &&& !wf_up
  cnt <~ Signal.mux wf_up (cnt + 1#8) (Signal.mux wf_down (cnt - 1#8) cnt)
  return cnt
```

### 3.2 FIFO with guarded methods

Methods are declared in a module form, `rules module`. A method has a guard; the macro turns each into ports.

```lean
rules module Fifo2 (τ := BitVec 8) where
  let d0 ← Signal.reg 0#8
  let d1 ← Signal.reg 0#8
  let n  ← Signal.reg 0#2          -- number of entries, 0..2

  method enq (x : τ) when n <ᵤ 2 =>
    if n === 0 then d0 <~ x else d1 <~ x
    n <~ n + 1#2

  method deq when n !== 0 =>
    d0 <~ d1
    n <~ n - 1#2

  method first : τ when n !== 0 := d0     -- value method: guard + value, no writes
```

Lowered interface of `Fifo2` (a `@[hardware_module]` function):

| Port | Dir | Meaning |
|---|---|---|
| `enq_RDY` | out | `n < 2`; depends on state only |
| `enq_EN`, `enq_x` | in | caller fires `enq` |
| `deq_RDY` | out | `n ≠ 0` |
| `deq_EN` | in | caller fires `deq` |
| `first_RDY`, `first` | out | `n ≠ 0`, `d0` |

A user of the FIFO:

```lean
rules do
  let f ← Fifo2.inst
  let acc ← Signal.reg 0#8
  rule produce when go => f.enq x               -- guard becomes go ∧ f.enq_RDY
  rule consume => acc <~ acc + f.first; f.deq    -- guard becomes first_RDY ∧ deq_RDY
  return acc
```

In this first version `enq` and `deq` both write `n`, so they conflict and cannot fire in the same cycle. Throughput is one item every two cycles under steady flow. See §7 for EHR-like ports that fix this.

### 3.3 GCD

```lean
def gcd (start : Signal dom Bool) (a b : Signal dom (BitVec 16)) :
    Signal dom (Bool × BitVec 16) :=
  rules do
    let x    ← Signal.reg 0#16
    let y    ← Signal.reg 0#16
    let busy ← Signal.reg false
    rule load when start &&& !busy =>
      x <~ a; y <~ b; busy <~ true
    rule swap when busy &&& (x <ᵤ y) =>
      x <~ y; y <~ x
    rule sub  when busy &&& (y ≤ᵤ x) &&& (y !== 0) =>
      x <~ x - y
    rule done when busy &&& (y === 0) =>
      busy <~ false
    return bundle2 (!busy) x
```

The guards of `swap`, `sub`, `done` are mutually exclusive. The macro can see that only for simple cases; v1 treats them as conflicting and relies on priority. The result is the same because at most one is enabled.

---

## 4. Semantics in Lean (sketch, not compiled)

Two formulations. Recommend the first for v1 and keep the second as the model for EHR-like ports.

### 4.1 State and actions as functions

```lean
/-- n registers; register i has width w i. -/
abbrev St (w : Fin n → Nat) := (i : Fin n) → BitVec (w i)

def agreeOn (R : Finset (Fin n)) (s s' : St w) : Prop := ∀ i ∈ R, s i = s' i

structure Rule (w : Fin n → Nat) (I : Type) where
  reads  : Finset (Fin n)
  writes : Finset (Fin n)
  guard  : St w → I → Bool
  body   : St w → I → St w
  -- footprint facts; the macro produces them by construction (see below)
  guard_reads : ∀ s s' x, agreeOn reads s s' → guard s x = guard s' x
  body_reads  : ∀ s s' x, agreeOn reads s s' → agreeOn writes (body s x) (body s' x)
  body_frame  : ∀ s x, ∀ i ∉ writes, body s x i = s i

/-- guard failure = none -/
def Rule.run (r : Rule w I) (s : St w) (x : I) : Option (St w) :=
  if r.guard s x then some (r.body s x) else none
```

"By construction" means the macro builds `body` as `writeBack writes (f (proj reads s) x) s`, where `f` only sees the projected registers. Then all three footprint facts are general lemmas about `proj`/`writeBack`, not per-rule proofs.

### 4.2 One-rule-at-a-time (the spec)

```lean
/-- s can reach s' by one enabled rule -/
def oneStep (rs : List (Rule w I)) (x : I) (s s' : St w) : Prop :=
  ∃ r ∈ rs, r.run s x = some s'

/-- serial run of a list of rules; a rule whose guard fails is skipped -/
def serial (x : I) : List (Rule w I) → St w → St w
  | [], s => s
  | r :: rs, s => serial x rs ((r.run s x).getD s)
```

Inputs `x` are held constant for the whole cycle. That matches hardware: inputs are sampled once per cycle.

### 4.3 Cycle step under a schedule

```lean
/-- static conflict: a before b in the schedule is allowed together only if
    a does not write anything b reads or writes. -/
def compatible (a b : Rule w I) : Bool :=
  (a.writes ∩ (b.reads ∪ b.writes)).isEmpty

/-- greedy will-fire over a priority list, all guards on the cycle-start state -/
def fired (sched : List (Rule w I)) (s : St w) (x : I) : List (Rule w I) :=
  sched.foldl (fun acc r =>
    if r.guard s x && acc.all (fun a => compatible a r) then acc ++ [r] else acc) []

/-- hardware cycle: all fired rules read the cycle-start state; writes merged -/
def cycle (sched : List (Rule w I)) (s : St w) (x : I) : St w :=
  fun i => match (fired sched s x).reverse.find? (fun r => i ∈ r.writes) with
           | some r => r.body s x i
           | none   => s i
```

`cycle` is what the lowered `circuit do` computes, register by register. Note `compatible` is asymmetric. Priority order and serial order are the same list in v1. That is a restriction (Bluespec separates "urgency" and "serial order"); it keeps the proof simple.

### 4.4 Log-based alternative (Kôika style)

Kôika runs the rules of the schedule one after another. Each rule builds a log of reads and writes per register and port. Before a rule commits, its log is checked against the log of rules committed earlier in the cycle. On a failed check the rule is dropped. Port 0 reads see the cycle-start value. Port 1 reads see port 0 writes of earlier rules. The cycle semantics is then serial by definition. The work moves into proving the circuit (with dynamic checks compiled to logic) equals that serial semantics.

For registers with port 0 only, the dynamic check and the static `compatible` above agree when footprints are exact. With syntactic over-approximate footprints, static is stricter (drops more). v1 should define the spec with the same static footprints the compiler uses, so spec and circuit agree exactly.

---

## 5. Scheduler

### 5.1 Conflict analysis

For rules `a`, `b` with read sets `R` and write sets `W`:

| Relation | Condition (registers only, reads see cycle start) | Meaning |
|---|---|---|
| conflict-free (CF) | `W a ∩ (R b ∪ W b) = ∅` and `W b ∩ (R a ∪ W a) = ∅` | any order; parallel = both serial orders |
| sequentially composable `a < b` | `W a ∩ (R b ∪ W b) = ∅` only | parallel = `a` then `b` |
| conflict (C) | neither order works | never in the same cycle |

Why `a < b` needs `W a ∩ R b = ∅`: in hardware `b` reads the old value; in the serial order `a; b` it would read `a`'s new value. They agree only if `b` does not read what `a` writes. Write-write is forbidden in v1 (Bluespec allows it with the later write winning; that needs a dead-write argument).

### 5.2 First version

- Footprints: syntactic. Every register name in the guard or body is in `R`; every `<~` target is in `W`. Method calls add the callee's footprint.
- Order: one list, the `schedule` (default source order). It is both priority and serial order.
- `WILL_FIRE_r = guard_r ∧ ⋀ { ¬WILL_FIRE_q | q earlier, ¬compatible q r }`.
- No pairwise "CF" special case beyond what `compatible` gives. No guard-disjointness analysis (no SMT). Disjoint guards just cost a few gates.
- Emit a compile-time table of conflicts, as text, for the user.

### 5.3 Theorems

**T1 (cycle = serial).** For every state and input, `cycle sched s x = serial x (fired sched s x) s`.

Proof sketch: induction over the fired list. The key lemma: if `a` precedes `b` and `compatible a b`, then `b` sees the same values on `R b` in `s` and after `a`, so by `guard_reads` its guard is unchanged and by `body_reads` its writes are the same; by `body_frame` and `W a ∩ W b = ∅` the merges commute.

**T2 (refinement into the one-rule-at-a-time spec).** `serial x F s` is reachable from `s` by `|F|` `oneStep`s, each with an enabled rule. Follows from T1 and the definition; needs that every fired rule's guard is still true at its turn (the same lemma as T1).

**T3 (invariant lifting).** If `∀ r ∈ rules, ∀ s x, Inv s → r.guard s x → Inv (r.body s x)`, then `∀ s x, Inv s → Inv (cycle sched s x)`. Immediate from T1 by induction over the fired list. With `register` initial values satisfying `Inv`, `Inv` holds at every cycle of the Signal run (after T4).

**T4 (circuit = spec).** The lowered `circuit do` satisfies: for all `t`, the register tuple at `t+1` equals `cycle sched (state t) (inputs t)`. Then the Signal output is `out (iterate cycle)`.

| Theorem | Difficulty | Why |
|---|---|---|
| Footprint facts | easy, general | by construction from `proj`/`writeBack` |
| T1 | medium, general, proved once | list induction plus finset reasoning; no per-design work |
| T2 | easy after T1 | |
| T3 | easy after T1 | this is the payoff for users |
| T4 per design | medium | unfold the `runCircuitH` loop (`CircuitMonad.lean:502`) to a state recurrence; existing `loop_unfold` helps; must match mux chains to `cycle` |
| T4 general (every `rules do`) | hard | needs a deep embedding of rule bodies (or a reflection step like VED's `Cdo`) so one theorem covers all macro outputs; Signal-level expressions written by the user are shallow Lean terms |
| Pointwise bridge | medium | rule expressions are Signal-level (`cnt + 1#8`); the spec needs value-level functions. Need "this Signal expression is pointwise with value function `f`" per rule; generated per rule or derived from `map`/`ap`/`pure` lemmas |

The hard part is T4 in general, not the scheduler. The scheduler theorems are small and design-independent.

---

## 6. Relation to existing work in this repo

### 6.1 PR #138, `circuit seq do`

`circuit seq do` is an FSM: a hidden program counter and one `match` on it. It can be expressed as rules: one rule per state, guard `pc == k ∧ cond`, body = the `step` statements plus `pc <~ k'`. All these rules write `pc`, so they conflict pairwise, but their guards are disjoint, so exactly one fires. The result is the same circuit.

What GAA adds: several `seq` programs running at once as separate rule groups, sharing registers or FIFOs, with the scheduler deciding who goes when they collide. What `seq` adds that rules do not: sequencing syntax. The natural layering is `seq` as a way to write one rule group (Bluespec has the same: `StmtFSM` compiles to rules). Recommendation: do not merge the two now. After v1, a small change lets a `circuit seq do` body appear as one rule group inside `rules do`.

### 6.2 PR #142, ready/valid and blocking put/get

`Sparkle/Verification/Tlm.lean` (in PR #142) models a stream as `SourcePort` (testbench sets `valid` and payload, reads the DUT's `ready`) and `SinkPort` (testbench sets `ready`, reads `valid` and payload). A transfer happens in a cycle where both are high. The driver keeps offering the same item until `ready`. The monitor checks that `valid` and the payload stay stable until the handshake.

This maps directly onto methods:

| ready/valid | GAA method |
|---|---|
| sink side `ready` | `enq_RDY` |
| source side `valid ∧ ready` | `enq_EN` (= caller's `WILL_FIRE`) |
| payload | `enq_x` |
| blocking `put` | calling `enq`; the caller's rule waits while `RDY` is false |
| blocking `get` | calling `first` + `deq` |

Two differences matter:

1. AXI requires `valid` not to depend combinationally on `ready`, and requires a raised `valid` to stay up. A GAA caller's `EN` does depend on `RDY` (that is the point of implicit guards). So a GAA method port is **not** AXI-compliant by itself. An AXI adapter needs a small FIFO or skid buffer between rule logic and the bus. This should be a library module, proved once.
2. The TLM agents in #142 are testbench code (in `IO`). GAA methods are hardware. The agents could drive a GAA module's methods directly once the method ports follow a naming convention (`<m>_RDY`, `<m>_EN`, `<m>_<arg>`), like `AxiStreamBus.fromPrefix`.

### 6.3 Verification (VED and proofs)

- VED (`#verify_elab_deep`, `Tools/DeepElab.lean:1989`) proves the elaborated IR equals the Signal circuit. Because GAA lowers to `circuit do`, VED can cover the bottom half (Signal → IR) without change, within its current scope (BitVec inputs, v0).
- The top half (GAA spec → Signal) is new: T1–T4 above.
- Rule-local invariants (T3) are the main benefit. Today a property like "the FIFO count never exceeds 2" must be proved about the whole merged next-state function (see the hand-written FSM models in `Sparkle/Verification/ArbiterProps.lean`). With T3 the user proves it per rule, each with its own guard as a hypothesis, and the theorem lifts it to every cycle. Adding a rule adds one obligation; it does not reopen the others.
- Method contracts: a module can export "if `deq_RDY` then `first` is the oldest element" and callers use it without looking inside. This is the start of modular proofs across `@[hardware_module]` boundaries.

---

## 7. Differences from Kôika and Bluespec

| Feature | Bluespec | Kôika | Sparkle v1 proposal | Later |
|---|---|---|---|---|
| Spec | one rule at a time | log semantics, serial by schedule | one rule at a time + `serial` | — |
| Schedule | compiler-chosen, urgency + serial order, user attributes | user-given list | user list = priority = serial order | separate urgency and order |
| Conflict analysis | static, guard-aware, some SMT-like disjointness | dynamic logs compiled to logic | static syntactic footprints | guard disjointness, dynamic checks |
| Same-register writes in one cycle | allowed, last wins | via ports | forbidden | allowed with dead-write proof |
| EHRs / wires / bypass | yes (`RWire`, `EHR`, `BypassFIFO`) | ports 0/1 per register | none | Kôika-style port 1 (read sees earlier rule's write) |
| Methods | value, action, actionvalue; module interfaces | modules are flattened, external functions | value + action methods | actionvalue |
| Hierarchy | separate modules with RDY/EN | flat | flattened first (§8) | `@[hardware_module]` with RDY/EN ports |
| Multiple clocks | yes | no | no | no plan |
| Proof | none in the tool | verified compiler (Coq) | T1–T3 general, T4 per design | T4 general |

What to copy:

- From Kôika: a small core, a schedule that is a plain list, and proofs about the compiler. The port 0/port 1 model as the way to add EHR-like registers later.
- From Bluespec: implicit guards on methods, the RDY/EN interface convention, compile-time conflict reports, and FSM sugar on top of rules.

What to leave out at first: multi-clock domains, wires/EHRs, write-write merging, automatic order inference, guard-disjointness analysis, actionvalue methods, separate compilation of rule modules.

EHR-like ports later: a register gets `read0/write0/read1/write1`. `read1` sees `write0` of earlier rules in the same cycle. This fixes the FIFO example: `deq` writes `n` at port 0, `enq` reads `n` at port 1, so `deq < enq` and both fire in one cycle (a pipeline FIFO). The cost is a longer combinational path: the bypass mux sits on the critical path.

---

## 8. Risks

| Risk | Detail | Mitigation |
|---|---|---|
| Mux and arbitration cost | One mux level per writing rule per register, plus a priority chain of `WILL_FIRE` terms. Many rules writing one register give a long mux chain. | Report per-register writer counts. Use one-hot `WILL_FIRE` → AND-OR instead of a chain when writers are mutually exclusive. Measure with the existing cost tools (`Sparkle/Verification/Cost.lean`). |
| Combinational paths through guards | Caller `EN` = f(callee `RDY`). Across modules this is a combinational path from callee state to callee inputs. If a method guard ever depends on its own `EN` or on a caller output, there is a combinational loop. | Rule: method guards depend only on the module's own state (checked syntactically). |
| Combinational cycles in Lean | In Sparkle a module is a function `inputs → outputs`. A caller computing `en` from the child's `rdy` output and passing `en` back into the same call is a cyclic Lean term. `Signal.loop` only works through a register (`StrictlyCausal`). | v1/v2: flatten methods into the caller's `rules do` (inline the callee's registers and rules), so no cross-call cycle exists. Hierarchy later needs a two-part module interface: `guards : state → RDYs` and `step : state → ENs → args → state`, or elaborator support for combinational feedback between instances. This is the largest design question (see §10). |
| Interaction with synthesis | The lowering produces ordinary `circuit do` text. The elaborator, optimiser and Verilog backend see nothing new. | None needed. Keep a Verilog golden test per example; deliberate golden updates only. |
| CSim / JIT / Verilator | Same: they run the lowered circuit. | Cross-check: Lean `cycle` vs CSim trace for random inputs in tests. |
| VED scope | VED covers a subset (BitVec inputs, v0). `rules do` designs with Bool inputs or structures may fall outside. | Write the examples inside the VED scope first; track coverage like the other VED rows. |
| Compile time | Mux chains and `let` fire signals expand into large `Expr`s. Inlining/unfolding in the elaborator is known to be sensitive to term size. | Emit fire signals as shared `let`s, not repeated expressions. Measure elaboration time on a 20-rule example in the first PR. |
| Spec/circuit drift | If the macro computes footprints one way and the spec another, T4 fails or, worse, is stated about the wrong thing. | Single source: the macro emits the footprints into the `Rule` values; the circuit's `WILL_FIRE` logic is built from the same `compatible` table. |
| User surprise | Priority silently suppresses a conflicting rule; a rule can starve. | Compile-time conflict report; a lint for rules that can never fire; an optional `fair` later. |

---

## 9. Plan

Sizes are rough line counts of new Lean code, excluding tests.

### PR 1 — semantics, macro, registers only (~900 lines + tests)

- `Sparkle/Gaa/Semantics.lean`: `St`, `Rule`, `run`, `serial`, `compatible`, `fired`, `cycle`; `proj`/`writeBack` and the footprint lemmas. (~250)
- `Sparkle/Gaa/Serial.lean`: T1, T2, T3. (~300)
- `Sparkle/Gaa/RulesDo.lean`: `rules do` macro: registers, rules, `schedule`, `return`; footprint extraction; conflict report; expansion to `circuit do`; also emits the `Rule` list. New file; the elaborator and `CircuitDo.lean` stay unchanged. (~350)
- Tests: the two-rule counter and GCD: Lean traces checked by hand; `cycle` vs `circuit do` simulation for 100 random input cycles; `#synthesizeVerilog` golden; `#guard_msgs` for a rule that never fires and for a register declared inside a rule.
- Proves: T1–T3 in general. T4 for the counter, by hand.
- Not included: methods, modules, memories, EHRs.

### PR 2 — methods and modules (flattened) (~700 lines + tests)

- `rules module` with value and action methods; method calls in rule bodies; implicit guards; callee footprints added to the caller's.
- Flattening: the callee's registers and rules are inlined into the parent (unique names per instance).
- The FIFO and a producer/consumer example; a GAA-module FIFO driven by the PR #142 TLM agents in simulation if #142 has landed.
- Proves: method guard lifting (calling a method in a rule = conjoining its guard and sequencing its body); T3 for the FIFO count invariant; T4 for the FIFO by hand or by a generated lemma.
- Decides (with the user): flattened only, or `@[hardware_module]` with RDY/EN ports.

### PR 3 — memories (~500 lines + tests)

- Memories as state with read/write footprints at memory granularity (any write conflicts with any read of the same memory in v1).
- Lowering to `Signal.memory` / `Stmt.memory`, one write port per memory per cycle; conflicting writers are arbitrated by `WILL_FIRE`.
- Proves: T1 extended to memories (the footprint lemmas at memory granularity); T4 for a small register file example.

### Later

- Port 1 (EHR-like) registers and the pipeline FIFO; T1 for the two-port model.
- General T4 through a deep embedding or through VED-style reflection.
- `circuit seq do` bodies as rule groups.
- AXI-compliant adapters (skid buffer) proved once.

---

## 10. Open questions for the user

1. **Value-level vs Signal-level rule bodies.** Write rule expressions as Signal expressions (same as `circuit do`, needs a pointwise bridge in proofs), or as value functions (`BitVec → BitVec`, lifted by the macro, easier proofs but `Signal.map` lambdas go through a less-tested elaborator path)?
2. **Hierarchy.** Flatten method calls into one `circuit do` (simple, no cross-module combinational loops, loses Verilog hierarchy), or keep `@[hardware_module]` boundaries with RDY/EN ports (needs a two-part module interface or elaborator support for combinational feedback between instances)?
3. **Schedule control.** Is one list (priority = serial order) acceptable for v1, or are separate urgency and serial order needed from the start?
4. **Where T4 lives.** Per-design generated lemmas first (like the existing endpoint generators), or wait for a general theorem before calling the feature "verified"?
5. **Relation to `circuit seq do`.** Merge PR #138 first and plan `seq` bodies as rule groups later, or design the two together now?
6. **EHR timing.** The FIFO in v1 cannot enqueue and dequeue in the same cycle. Is half throughput acceptable for v1, or should port-1 registers be in PR 2?
7. **Naming and placement.** `Sparkle/Gaa/…` as a new directory, and the keyword `rules do` (non-reserved, as PR #138 does for `seq`)?
8. **Write-write conflicts.** Keep them forbidden (simpler proofs) or allow "later rule wins" as Bluespec does?
