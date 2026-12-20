# Guarded atomic actions for Sparkle — design note

Status: design record. Written as a proposal before implementation; implemented in #225 (main
`5818b146`, `Sparkle/Gaa/`). Where the code differs from this note, the code and its tests are
authoritative. Original basis: read-only research on main `33e72442`
plus open PRs #138 (`circuit seq do`) and #142 (TLM/AXI agents). When it was written nothing was
built and no theorem was proved; "holds" below means a design-level argument. The proved statements
are the ones in `Sparkle/Gaa/` and its tests.

Revision 2 addresses the review of `285032db`: a typed core instead of
name scanning (P1), method atomicity under flattening (P2-1), the T1
proof and the scope of T2/T3 (P2-2), the verification chain as a
candidate route (P2-3), the Kôika comparison, and a staged plan.

---

## 1. What GAA is

1. A design is a set of state elements (registers, later memories) and a set of **rules**.
2. A rule is `guard => action`. The guard is a Boolean over the current state and inputs. The action is a set of register writes.
3. A rule is **atomic**: it either runs completely or not at all. If its guard is false, nothing happens.
4. The meaning of a design is **one rule at a time**: pick any rule whose guard is true, run it, repeat. This is the spec.
5. Hardware wants many rules per clock cycle. A **scheduler** picks, each cycle, a set of enabled rules to fire together.
6. The scheduler may fire a set only if the combined effect equals running those rules **one after another in some order**. Then every cycle is explained by the one-rule-at-a-time spec.
7. A **method** is a rule fragment exported by a module. It has an implicit guard (`RDY`) and, for action methods, an enable (`EN`) and arguments.
8. A rule that calls a method gets the method's guard ANDed into its own guard, and the method's action becomes part of the rule's action.
9. Composition is safe only when the **whole calling rule** is arbitrated as one action: the rule fires with all its method calls or not at all. `RDY` alone is not enough (§3.2, §6.4). In v1 this is achieved by flattening calls into the caller; separately compiled modules need method conflict/order contracts first.
10. Bluespec is the industrial form of this idea. Kôika is a small formal version (in Coq) with a scheduling semantics, a one-rule-at-a-time result and a compiler-correctness result.

---

## 2. How Sparkle describes hardware today, and where GAA would sit

### 2.1 Current layers

| Layer | What it is | Where |
|---|---|---|
| Stream semantics | `Signal dom α` wraps `Nat → α` | `Sparkle/Core/Signal.lean:83` (`Stream`), `:92` (`Signal`) |
| Combinational | `map`, `ap`, `pure`, `mux` are pointwise | `Signal.lean:108-124`, `:377` (`mux`) |
| Register | `register init input`: `init` at 0, `input` at `t-1` after | `Signal.lean:136` |
| Register with enable | holds when `en` is false | `Signal.lean:150` |
| Feedback | `Signal.loop f`, total via `loopGo`, memoised at runtime by `loopImpl` | `Signal.lean:919`, `:932`; fixpoint theorem `loop_unfold` in `Sparkle/Verification/LoopProps.lean:133` (needs `StrictlyCausal f`) |
| Memory | `Signal.memory`, `memoryComboRead`, proved equal to register+loop forms | `Signal.lean:523`, `:658`, `:990` |
| `circuit do` surface | `let r ← Signal.reg init`, `r <~ rhs`, `let`, `if`, `match`, `return` | syntax `Sparkle/Core/CircuitDo.lean:41-79`, macro `:227-347` |
| Circuit monad | state-passing over a pending-writes tuple; `Circuit.next` records one register's next value | `Sparkle/Core/CircuitMonad.lean:259`, `:285` |
| Runner | `runCircuitH` ties all registers into one `Signal.loop` over an `HList` | `CircuitMonad.lean:502` |
| Elaborator | Lean `Expr` → IR; `handleCircuitMonad` lowers `bind`/`pure` of `Circuit` | `Sparkle/Compiler/Elab.lean:3325` |
| IR | `Expr`, `Stmt` (`assign`, `register`, `memory`, `inst`), `Module`, `Design` | `Sparkle/IR/AST.lean:95`, `:152`, `:232`, `:346` |
| Hierarchy | `@[hardware_module]` turns a function into its own Verilog module | `docs/tutorial/md/Ch04_Modules.md:293` |
| Deep expressions | `CExpr Γ w`: typed BitVec expressions over a width context (const, var, add, sub, mul, mux, eq, and/or/xor/not, neg, shl/shr, lt/le, slt/sle, cat, slice) | `Tools/DeepElab.lean:51` |
| Deep circuits | `Cdo` (one cone per register) `:328`, `CdoM` (memories, combinational reads) `:720`, `CdoW` (shared wire slots) `:1056`; general theorems `Cdo.elab_general` `:587`, `CdoM.elab_general` `:838`, `CdoW.elab_general` `:1237` | `Tools/DeepElab.lean` |
| VED command | `#verify_elab_deep f`: reifies `f`'s elaborated circuit into a deep value, generates per-design theorems, replays the IR (shared route), and audits each generated theorem with `collectAxioms` for `sorryAx` | `Tools/DeepElab.lean:1989`, audit `:3053-3057` |

Key fact: **`circuit do` describes exactly one clock cycle.** Every register gets at most one `<~` per cycle (`CircuitDo.lean:249-259` rejects a second top-level write). `if`/`match` arms are merged into one `Signal.mux` chain per register. Registers not written hold their value.

Note on VED: the `*.elab_general` theorems are statements about the **deep representation** (a `Cdo*` value and its compiled cones). They are not by themselves a check of the module the elaborator actually returned. That link is made per design by the command's generated theorems and replay. Any GAA claim that uses VED must say which of the two it relies on (§5.4).

### 2.2 Lowering target: candidate route through a typed core and `circuit do`

A GAA design compiles to combinational logic plus registers:

- `CAN_FIRE_r = guard_r` (including inlined method guards);
- `WILL_FIRE_r = CAN_FIRE_r ∧ ¬WILL_FIRE_q` for every earlier rule `q` with `¬compatible q r`;
- per register `x`: `x <~ mux(WILL_FIRE_r1, v_r1, mux(WILL_FIRE_r2, v_r2, … x))` over the rules that write `x`.

Recommended structure (candidate, to be confirmed by PR (b), §9):

```
rules do syntax ──translate (fixed grammar)──▶ RuleSys (typed core, deep)
                                                 │
                    spec: cycle (value level) ◀──┤
                                                 ├──emit──▶ circuit do text ──elaborator──▶ IR Module
                                                 └──compile──▶ CdoW value (same cones)
```

- The **typed core** (§4.1) is the single source. Footprints, the spec and the circuit are all computed from it.
- The emitted `circuit do` uses only Signal operations that correspond one-to-one to core constructors. It is not built by unfolding general Lean terms.
- Whether existing tools (simulation, CSim, JIT, Verilator, VED) then work is **expected but must be checked** per tool: they see an ordinary `circuit do`, but nothing here proves they accept every emitted shape, and VED has its own grammar limits.

| Option | For | Against |
|---|---|---|
| **A. Typed core → `circuit do`** (recommended candidate) | Elaborator unchanged (same approach as PR #138). Users can read the expansion. Signal-level simulation in Lean. A route to reuse VED for Signal → IR. | Mux chains rely on the elaborator's sharing (compile time). Needs a per-design or general bridge "emitted Signal = core semantics". |
| B. Typed core → IR `Stmt` directly | Full netlist control; no `Expr` elaboration cost. | Loses Signal-level simulation and the existing Signal ↔ IR proofs. A second back end. |

Decide between A and B by whether PR (a) and (b) go through **from the same definitions** (§9).

---

## 3. Surface syntax (sketch)

A new term macro `rules do`. The surface looks like `circuit do`, but every expression is translated into the typed core. **Anything outside the core grammar is refused** with an error naming the construct.

```lean
-- grammar sketch (not compiled)
declare_syntax_cat gaaItem
syntax "input " ident " : " term : gaaItem                        -- a Signal argument, sampled each cycle
syntax "let " ident " ← " "Signal.reg " term : gaaItem             -- register
syntax "rule " ident " when " term " => " withPosition((colGe gaaStmt)+) : gaaItem
syntax "rule " ident " => " withPosition((colGe gaaStmt)+) : gaaItem  -- guard = true
syntax "schedule " "[" ident,* "]" : gaaItem                       -- order, first = highest priority
syntax "return " term : gaaItem
syntax "rules" "do" withPosition((colGe gaaItem)*) : term
-- gaaStmt: `x <~ e`, `let y := e`, `if e then … else …`, method calls (PR (later))
```

### 3.1 The core expression grammar (v1)

Allowed in guards, right-hand sides, `let` and `return`:

| Form | Meaning |
|---|---|
| register name | value at cycle start |
| declared `input` name | value sampled this cycle |
| rule-local `let` name | the bound core expression (alias, resolved by the translator) |
| literal `n#w`, `true`, `false` | constant of known width (Bool = width 1) |
| `+ - *`, `&&& ||| ^^^ ~~~`, unary `-` | `CExpr.add/sub/mul/and/or/xor/not/neg` |
| `===`, `<ᵤ ≤ᵤ`, signed `<ₛ ≤ₛ` | `eq`, `lt/le`, `slt/sle` (width 1 result) |
| `<<< >>>` | `shl`, `shr` |
| `x ++ y`, `x[hi:lo]` | `cat`, `slice` |
| `if c then a else b` (expression) | `mux` |

This is exactly the constructor set of `CExpr` (`Tools/DeepElab.lean:51`), so v1 can reuse `CExpr`, its `denote`, and its `compile`/`compile_correct`. `CExpr` lives under `Tools/`; PR (a) must decide whether to move it (or a copy) into the library. Gaps to evaluate: `CExpr` has no Bool type (use width 1), no division, and no shared sub-terms except through `CdoW` wire slots.

Refused in v1:

- any other identifier: helper functions (pure or not), global Signals, `Signal.register`, `Signal.loop`, `Signal.memory`, time-dependent Signals, `<$>`/`<*>` with arbitrary lambdas;
- a rule-local `let` that shadows a register or input name;
- user macros, unless the translator lists them explicitly (`#` literals, `===` and the operators above are listed);
- two writes of the same register in one rule (after `if` merging, as in `circuit do`).

Why refuse helpers: name scanning of a general Signal expression gives no pointwise guarantee. A helper can hide a register, a loop, or a dependence on `t`. Inputs are different: an input is any `Signal`, sampled per cycle, and the spec quantifies over all input streams, so a stateful Signal passed in as an input is still sound — it is just an input. Registers of the rule system are scoped inside `rules do`, so outside code cannot build a hidden path from them.

Later escape hatch (not v1): `extern f` with a value function `f : BitVec a → BitVec b` and a proof that the Signal use is `Signal.map f`; footprint = its arguments.

### 3.2 Footprints are computed on the core

- `R(rule)` = variables of the guard ∪ variables of every write's right-hand side **after** `if` merging.
- `W(rule)` = every register with a `<~` in any branch.
- A conditional write `if p then x <~ 1` becomes `x <~ mux(p, 1, x)`. The hold path reads `x`, so `x ∈ R`. This is needed for the footprint lemma `body_reads` (§4.1) to be true. (With write-write conflicts forbidden it does not change `compatible`, because `x ∈ W` already; it matters for the lemma and for any later relaxation.)
- The guard is a core expression, so `guard_reads` holds by the same general lemma.

### 3.3 Controls (tests for the translator)

| Control | Program | Expected |
|---|---|---|
| alias (positive) | `let y := x; r <~ y + 1#8` | accepted; `x ∈ R` |
| shadowing (negative) | `let x := 0#8` where `x` is a register | refused |
| hidden state (negative) | `r <~ myDelay x` (helper using `Signal.register`) | refused: not in grammar |
| pure helper (negative, v1) | `r <~ myAdd x 1#8` | refused (until `extern`) |
| conditional hold (positive) | `if p then x <~ 1#8` | `R ⊇ {p's vars, x}`, `W = {x}` |
| wrong footprint (negative, proof) | hand-made `Rule` with `x ∉ R` for the hold case | `body_reads` false; a counterexample state pair is the test |
| double write (negative) | `x <~ 1#8` and `x <~ 2#8` in one rule | refused |
| stateful input (positive) | `input d : …` bound to `Signal.register 0 a` outside | accepted; treated as a per-cycle input |
| never-fire lint (negative) | schedule `a, b, c`, all guards `true`; `a: x <~ 1`, `b: x <~ 2; y <~ 1`, `c: y <~ 2` | no never-fire report for `c`; in simulation `a` and `c` fire every cycle, `b` never (x = 1, y = 2) |

### 3.4 Counter with two rules

```lean
def updown (inc dec : Signal dom Bool) : Signal dom (BitVec 8) :=
  rules do
    input inc : Bool
    input dec : Bool
    let cnt ← Signal.reg 0#8
    rule up   when inc => cnt <~ cnt + 1#8
    rule down when dec => cnt <~ cnt - 1#8
    schedule [up, down]
    return cnt
```

Both rules write `cnt`, so they conflict. With `inc ∧ dec`, only `up` fires. Emitted `circuit do`:

```lean
circuit do
  let cnt ← Signal.reg 0#8
  let wf_up   := inc
  let wf_down := dec &&& !wf_up
  cnt <~ Signal.mux wf_up (cnt + 1#8) (Signal.mux wf_down (cnt - 1#8) cnt)
  return cnt
```

### 3.5 FIFO with guarded methods (flattened in v1)

```lean
rules module Fifo2 where            -- a template, inlined into callers in v1
  let d0 ← Signal.reg 0#8
  let d1 ← Signal.reg 0#8
  let n  ← Signal.reg 0#2           -- entries, 0..2
  method enq (x : BitVec 8) when n <ᵤ 2#2 =>
    if n === 0#2 then d0 <~ x else d1 <~ x
    n <~ n + 1#2
  method deq when ~~~(n === 0#2) =>
    d0 <~ d1
    n <~ n - 1#2
  method first : BitVec 8 when ~~~(n === 0#2) := d0
```

A user:

```lean
rules do
  input go : Bool
  input x  : BitVec 8
  let f ← Fifo2.inst                  -- registers f.d0, f.d1, f.n (unique per instance)
  let acc ← Signal.reg 0#8
  rule produce when go => f.enq x
  rule consume => acc <~ acc + f.first; f.deq
  return acc
```

After flattening, `consume` is one action: guard `n ≠ 0 ∧ n ≠ 0`, writes `{acc, f.d0, f.n}`, reads `{acc, f.d0, f.d1, f.n}`. It fires with both calls or not at all. `produce` and `consume` both write `f.n`, so they conflict: no enqueue and dequeue in the same cycle. Under a sustained producer and consumer, throughput is one item per two cycles. This is acceptable for v1, whose aim is checkable semantics, not throughput (§7).

Why `RDY` alone is not enough: suppose `Fifo2` were a separate module with `enq_RDY = n < 2` and `deq_RDY = n ≠ 0`. With `n = 1` both are true. Two parent rules, one calling `enq` and one calling `deq`, would both see their guards true and both fire. Both methods write `n`; if the child then accepts only one of them, the parent rule whose call was dropped still commits its own writes (`acc`), and atomicity is broken. Flattening avoids this: the scheduler sees the conflict on `f.n` and never fires both rules.

### 3.6 GCD

```lean
def gcd (start : Signal dom Bool) (a b : Signal dom (BitVec 16)) :
    Signal dom (BitVec 17) :=
  rules do
    input start : Bool
    input a : BitVec 16
    input b : BitVec 16
    let x    ← Signal.reg 0#16
    let y    ← Signal.reg 0#16
    let busy ← Signal.reg false
    rule load when start &&& ~~~busy => x <~ a; y <~ b; busy <~ true
    rule swap when busy &&& (x <ᵤ y)  => x <~ y; y <~ x
    rule sub  when busy &&& (y ≤ᵤ x) &&& ~~~(y === 0#16) => x <~ x - y
    rule done when busy &&& (y === 0#16) => busy <~ false
    return (~~~busy) ++ x
```

The guards of `swap`, `sub`, `done` are mutually exclusive, but v1 does not analyse that; they conflict statically and priority decides. The result is the same because at most one is enabled.

---

## 4. Semantics in Lean (sketch, not compiled)

### 4.1 Core: state, rules, footprints

```lean
/-- Γr register widths, Γi input widths; a valuation of the joined context. -/
abbrev Env (Γ : List Nat) := CEnv Γ              -- reuse from DeepElab (BitVec per slot)

structure Write (Γr Γi : List Nat) where
  reg : Fin Γr.length
  rhs : CExpr (Γr ++ Γi) (Γr.get reg)            -- after `if` merging (holds read reg)

structure Rule (Γr Γi : List Nat) where
  guard  : CExpr (Γr ++ Γi) 1
  writes : List (Write Γr Γi)
  nodup  : (writes.map (·.reg)).Nodup            -- one write per register per rule

def Rule.R (r : Rule Γr Γi) : Finset (Fin Γr.length) :=   -- register part of the vars
  regVars r.guard ∪ (r.writes.map (fun w => regVars w.rhs)).foldr (· ∪ ·) ∅
def Rule.W (r : Rule Γr Γi) : Finset (Fin Γr.length) := (r.writes.map (·.reg)).toFinset

def Rule.guardV (r : Rule Γr Γi) (s : CEnv Γr) (x : CEnv Γi) : Bool :=
  (r.guard.denote (CEnv.join s x)) == 1#1
/-- all right-hand sides read the rule's start state -/
def Rule.body (r : Rule Γr Γi) (s : CEnv Γr) (x : CEnv Γi) : CEnv Γr :=
  fun i => match r.writes.find? (·.reg = i) with
    | some w => cast … (w.rhs.denote (CEnv.join s x))
    | none   => s i
def Rule.run (r : Rule Γr Γi) (s : CEnv Γr) (x : CEnv Γi) : Option (CEnv Γr) :=
  if r.guardV s x then some (r.body s x) else none
```

General lemmas, proved once (no per-rule proof):

- `guard_reads`: `agreeOn r.R s s' → r.guardV s x = r.guardV s' x` (from `CExpr.denote` depending only on its variables);
- `body_reads`: `agreeOn r.R s s' → agreeOn r.W (r.body s x) (r.body s' x)`;
- `body_frame`: `i ∉ r.W → r.body s x i = s i`.

Within one rule, every right-hand side reads the rule's start state; writes are simultaneous. This is the action semantics of a single rule, and it is why a rule may read `f.d0` (via `first`) and write `f.d0` (via `deq`).

### 4.2 One-rule-at-a-time (the spec)

```lean
def oneStep (rules : List (Rule Γr Γi)) (x : CEnv Γi) (s s' : CEnv Γr) : Prop :=
  ∃ r ∈ rules, r.run s x = some s'

/-- serial run of a list; a rule whose guard fails is skipped -/
def serial (x : CEnv Γi) : List (Rule Γr Γi) → CEnv Γr → CEnv Γr
  | [], s => s
  | r :: rs, s => serial x rs ((r.run s x).getD s)
```

Inputs `x` are held constant within a cycle.

### 4.3 Cycle step under a schedule

```lean
/-- a earlier than b in the schedule may fire with b only if a writes nothing b reads or writes -/
def compatible (a b : Rule Γr Γi) : Bool := (a.W ∩ (b.R ∪ b.W)).isEmpty

/-- greedy: guards on the cycle-start state; keep r if compatible with every kept earlier rule -/
def fired (sched : List (Rule Γr Γi)) (s : CEnv Γr) (x : CEnv Γi) : List (Rule Γr Γi) :=
  sched.foldl (fun acc r =>
    if r.guardV s x && acc.all (fun a => compatible a r) then acc ++ [r] else acc) []

/-- hardware cycle: every fired rule reads the cycle-start state; writes merged
    (at most one fired rule writes any register, since compatible forbids W ∩ W) -/
def cycle (sched : List (Rule Γr Γi)) (s : CEnv Γr) (x : CEnv Γi) : CEnv Γr :=
  fun i => match (fired sched s x).find? (fun r => i ∈ r.W) with
    | some r => r.body s x i
    | none   => s i
```

`compatible` is asymmetric. Priority order and serial order are the same list in v1.

The surface `schedule` must be a **duplicate-free permutation of all rules** (default: source order). Allowing a partial schedule would be a different spec (unlisted rules never fire) and is not proposed.

### 4.4 The log-based formulation in Kôika

As described in the Kôika project README, Kôika gives a schedule semantics based on per-rule logs: rules run in schedule order, each rule's reads and writes are logged per register and port, and a rule whose log conflicts with the earlier rules' log is dropped. The README presents this semantics, a proof that it refines a one-rule-at-a-time semantics, and the correctness of the circuit compiler as **separate** results. So the log semantics does not make serialisability free; it still needs its own theorem, which Kôika proves.

Relation to v1 here (a design argument, not a cited result): with only port 0 (reads see the cycle-start value), the dynamic log check and the static `compatible` decide the same way **provided** (1) the footprint used by the static check equals the footprint of the path actually executed, and (2) no rule writes a register twice. Our static `R`/`W` are the union over all `if` branches, so they over-approximate the executed path; the static check is then stricter (drops more rules). v1 defines the spec with the same static footprints the compiler uses, so spec and circuit agree exactly; the price is lost concurrency on rules whose conflicts are only on untaken branches.

---

## 5. Scheduler and theorems

### 5.1 Conflict relations (registers only, reads see cycle start)

| Relation | Condition | Meaning |
|---|---|---|
| conflict-free | `compatible a b ∧ compatible b a` | both may fire; either serial order explains the cycle |
| `a < b` | `compatible a b` only | both may fire; serial order `a; b` explains it |
| conflict | neither | never together |

Why `a < b` needs `W a ∩ R b = ∅`: in hardware `b` reads the old value; in the serial order `a; b` it would read `a`'s new value.

### 5.2 First version

- Footprints from the core (§3.2). Method calls (flattened) add the callee's reads and writes.
- One list: priority = serial order.
- `WILL_FIRE_r = guard_r ∧ ⋀ { ¬WILL_FIRE_q | q earlier, ¬compatible q r }`.
- No guard-disjointness analysis. Disjoint guards just cost a few gates.
- A compile-time conflict table, as text.
- Never-fire lint, **limited scope**: in v1 it reports only a rule whose guard is the literal `false`. It does not decide emptiness of arbitrary guards; silence from the lint means nothing.
  - It does **not** report "conflicts with an earlier rule whose guard is `true`": that earlier rule may itself be suppressed by a rule before it, so it is not guaranteed to fire. Counterexample: schedule `a, b, c`, all guards `true`, `a: x <~ 1`, `b: x <~ 2; y <~ 1`, `c: y <~ 2`. `a` fires, `b` is suppressed by `a` (both write `x`), so `c` fires too; a lint based on "`b` is always true and conflicts with `c`" would wrongly call `c` never-firing.
  - A later version may report a rule `r` that conflicts with an earlier `q` only when `q`'s `WILL_FIRE` is guaranteed: `q`'s guard is the literal `true` and no rule before `q` conflicts with `q`.

### 5.3 Theorems

Assume `sched` lists rules of `rules` (`∀ r ∈ sched, r ∈ rules`; with the permutation rule above this is automatic).

**T1 (cycle = serial over the fired list).** For every `s`, `x`: `cycle sched s x = serial x (fired sched s x) s`.

Proof sketch. Let `F = fired sched s x = [a₁, …, aₖ]`. By construction of `fired`, for `i < j`, `compatible aᵢ aⱼ`, i.e. `W aᵢ ∩ (R aⱼ ∪ W aⱼ) = ∅`. Let `sⱼ` be the serial state after `a₁ … aⱼ`. Invariant, by induction on `j`:

- (i) `sⱼ` agrees with `s` on every register outside `W a₁ ∪ … ∪ W aⱼ`;
- (ii) on `W aᵢ` (`i ≤ j`), `sⱼ` equals `aᵢ.body s x` (computed from the **start** state).

Step `j+1`: by compatibility, the prefix writes are disjoint from `R aⱼ₊₁`, so by (i) `sⱼ` agrees with `s` on `R aⱼ₊₁`. By `guard_reads`, the guard of `aⱼ₊₁` is still true at `sⱼ`, so it runs. By `body_reads`, its writes equal those of `aⱼ₊₁.body s x`. By `body_frame` and `W aᵢ ∩ W aⱼ₊₁ = ∅`, earlier writes are untouched, so (ii) extends. At `j = k`, (i)+(ii) is the definition of `cycle`.

The proof does **not** use commutativity of rule bodies, and none holds in general. Example: `a: y <~ x`, `b: x <~ 1`, start `x = y = 0`. `compatible a b` holds (a writes `y`, b reads/writes only `x`). Hardware and `a; b` give `(x, y) = (1, 0)`; `b; a` gives `(1, 1)`. What does commute are the **start-state-computed** updates with disjoint write sets, which is what (ii) uses.

**T2 (refinement into one-rule-at-a-time).** For every `s`, `x`, with `F = fired sched s x`, the state `cycle sched s x` is reached from `s` by exactly `|F|` `oneStep`s of `rules` with input `x`, each step an enabled rule of `F` in order. From T1 and the invariant (each `aⱼ₊₁` is enabled at `sⱼ`).

Scope of the refinement:

- a cycle with nothing fired is a stutter (0 steps);
- inputs are fixed within a cycle; a rule step sees the cycle's input;
- observation is at cycle boundaries only;
- not included: fairness, liveness, starvation freedom, or matching the number of steps of some other schedule.

**T3 (invariant lifting).** If for all `r ∈ rules`, `s`, `x`: `Inv s → r.guardV s x → Inv (r.body s x)`, then `Inv s → Inv (cycle sched s x)`. From T2 by induction over the steps. With `Inv inits`, `Inv` holds at every cycle of the spec's state sequence; to transfer this to the Signal or the IR, T4 is needed.

**T4 (circuit = spec), per design or general.** For all input streams and all `t`:

- initial state: the register tuple at `t = 0` is `inits`;
- step: the tuple at `t+1` is `cycle sched (state t) (input t)`, including **hold** of every register when nothing writes it (in particular when no rule fires);
- output timing: `out t = outExpr.denote (join (state t) (input t))` — the output is the return expression on the state at `t` and the input at `t` (combinational from inputs if the return expression reads inputs).

### 5.4 The verification chain (candidate route)

Goal: **GAA spec → the Signal function actually generated → the IR module actually returned**, for the same design.

| Link | How | Status |
|---|---|---|
| spec → `CdoW` value | a Lean function `RuleSys.toCdoW` (one wire slot per `WILL_FIRE`, per guard, per shared rhs) and a **general** theorem `toCdoW_state : (toCdoW rs).stateAt … t = iterate cycle …` with init, hold and output timing | new; PR (a)/(b) |
| `CdoW` value → compiled IR cones | `CdoW.elab_general` (`Tools/DeepElab.lean:1237`) | exists; a theorem about the deep value |
| generated Signal = `CdoW.outSig` | per design, like VED's Signal-side bridge | new per design; general only if the emitter is proved |
| compiled cones = the returned `Module` | per design, by VED's generated theorems / IR replay | exists for designs inside VED's grammar; must be run on the GAA output and recorded |

Requirements before claiming anything: name the VED entry used (`#verify_elab_deep` route: plain, shared, memory), quote the full type of every generated theorem and its hypotheses, and run `#print axioms` (or `collectAxioms`) on the final theorem and report the full axiom list, not only the absence of `sorryAx`.

A hand proof of T4 for the counter guarantees the counter only. It is not a verified compiler for `rules do`. The general claim needs the `toCdoW` theorem plus a general (or per-design, generated and audited) bridge for the emitted Signal.

| Item | Difficulty |
|---|---|
| footprint lemmas on `CExpr` | easy, general |
| T1 | medium, general (list induction, finset reasoning) |
| T2, T3 | easy after T1 |
| `toCdoW_state` (spec → deep circuit) | medium, general; same shape as existing `CdoW` lemmas |
| emitted Signal bridge, per design | medium; VED's recipe exists but has compile-time limits |
| emitted Signal bridge, general | hard; needs a proved emitter or a deep Signal denotation without recursive unfolding at elaboration |

---

## 6. Relation to existing work in this repo

### 6.1 PR #138, `circuit seq do`

`circuit seq do` writes an FSM: a hidden program counter and one `match` on it, expanded to `circuit do`. It is useful on its own and **does not need to wait for GAA**.

It could be expressed as rules (one rule per state, guard `pc == k ∧ cond`, all writing `pc`, disjoint guards), but the two do not cost the same:

| Goal | Choose | Cost |
|---|---|---|
| cheaper FSM writing | PR #138 first | small; already implemented, elaborator unchanged |
| rule-local invariants and checkable concurrency | GAA (a) and (b) of §9 | new core, theorems, and a verification chain |

Later, a `seq` body could become one rule group inside `rules do`; this is not part of v1.

### 6.2 PR #142, ready/valid and blocking put/get

`Sparkle/Verification/Tlm.lean` (in PR #142) models a stream as `SourcePort` (testbench sets `valid` and payload, reads the DUT's `ready`) and `SinkPort` (testbench sets `ready`, reads `valid` and payload). A transfer happens in a cycle where both are high. The driver keeps offering an item until `ready`; the monitor checks that `valid` and the payload stay stable until the handshake.

Analogy (future; standalone modules are not in v1):

| ready/valid | GAA method port |
|---|---|
| sink `ready` | `enq_RDY` |
| `valid ∧ ready` | `enq_EN` (= caller's `WILL_FIRE`) |
| payload | `enq_x` |
| blocking `put` / `get` | calling `enq` / `first` + `deq` |

Differences: AXI forbids `valid` depending combinationally on `ready` and requires a raised `valid` to stay up; a GAA `EN` depends on `RDY` by design. So a GAA method port is not AXI-compliant; an adapter (skid buffer) is needed. And #142's agents are testbench code in `IO`, while methods are hardware; the agents could drive flattened designs through ordinary input/output ports.

### 6.3 Verification (VED and proofs)

- See §5.4 for the chain. VED is a candidate for the "compiled cones = returned Module" link, inside its grammar (current routes include `Cdo`, `CdoW` shared wires, `CdoM` memories and multiple outputs; some output types, e.g. Bool outputs on the shared route, are refused at `Tools/DeepElab.lean:2767`).
- Rule-local invariants (T3) are the main benefit. Today a property like "the FIFO count never exceeds 2" must be proved about the whole merged next-state function (compare the hand-written models in `Sparkle/Verification/ArbiterProps.lean`). With T3 it is proved per rule, with that rule's guard as hypothesis. Adding a rule adds one obligation.
- This is a new entry point for future designs. It does not fix existing VED gaps.

### 6.4 Method calls under flattening (v1 rules)

| Case | v1 rule |
|---|---|
| state identity | every child register gets a unique path name (`f.n`); footprints use these names |
| one rule calls several methods | all calls and the caller's own writes form **one** action; arbitrated as a whole |
| call inside `if` | conservative: the rule's guard is the AND of the guards of **all** calls in the rule, on every path (path-sensitive guards are later) |
| same method called twice in one rule | refused |
| two calls in one rule write the same register (e.g. `f.enq` and `f.deq`, both write `f.n`) | refused (no method-composition contract yet) |
| caller and callee write the same register | refused (same as a double write) |
| one instance used by several rules | allowed; the shared registers create conflicts the scheduler resolves |
| value method reading what an action method in the same rule writes | allowed; all reads see the rule's start state |

"Cannot misuse a method" is claimed only under these rules. Separately compiled modules with `RDY`/`EN` ports guarantee nothing until methods carry conflict/order contracts (which pairs may fire in one cycle and in which serial order) and the scheduler uses them.

---

## 7. Differences from Kôika and Bluespec

| Feature | Bluespec | Kôika | Sparkle v1 | Later |
|---|---|---|---|---|
| Spec | one rule at a time | log-based schedule semantics, with a separate one-rule-at-a-time result | one rule at a time + `serial` | — |
| Schedule | compiler-chosen; urgency and serial order separate | user list | user permutation = priority = serial order | separate urgency (not planned now) |
| Conflicts | static, guard-aware | dynamic logs compiled to logic | static, from the core's footprints | path-sensitive footprints |
| Same-register writes in one cycle | allowed, later wins | via ports | forbidden | not planned now |
| EHR / bypass | yes | ports 0/1 | none | port-1 registers |
| Methods | value, action, actionvalue; separate modules | flat design | value + action, flattened | contracts for separate modules |
| Expressions | full language | small typed language | `CExpr` subset | `extern` with pointwise proof |
| Multiple clocks | yes | no | no | no plan |
| Proof | none in the tool | proofs in Coq | T1–T3 general; T4 per design first | general T4 |

Copy from Kôika: a small typed core, a plain schedule list, proofs about the compiler, and port 1 as the later way to add bypass. Copy from Bluespec: implicit method guards, the `RDY`/`EN` convention (later), conflict reports, FSM sugar on top of rules.

Leave out at first: EHRs, double writes, separate urgency, guard-disjointness analysis, actionvalue methods, separate compilation, multi-clock.

Half-throughput FIFO: acceptable for v1. Conditions: it matters only when a producer and a consumer both want the FIFO in the same cycle for a sustained period; then each gets every other cycle. Port-1 registers (a `read1` sees an earlier rule's `write0`) would let `deq < enq` fire together; the cost is a bypass mux on the critical path.

---

## 8. Risks

| Risk | Detail | Mitigation |
|---|---|---|
| Expressiveness | The `CExpr` grammar refuses helpers; users may find it narrow. | `extern` with a pointwise proof later; measure which helpers real designs need. |
| Mux and arbitration cost | One mux level per writing rule per register, plus a priority chain of `WILL_FIRE`. | Report writer counts; AND-OR form when writers are exclusive; measure with `Sparkle/Verification/Cost.lean`. |
| Combinational paths through guards | Flattened method guards and `WILL_FIRE` chains lengthen paths. | Method guards read only their module's state (checked on the core). |
| Separate modules | A caller computing `EN` from a child's `RDY` and passing it back into the same call is a cyclic Lean term; `Signal.loop` only works through a register. Also atomicity (§3.5). | v1 flattens. Separate modules need a two-part interface (guards from state; step from state, enables, args) and method contracts. |
| Tool acceptance | The emitted `circuit do` is ordinary, but acceptance by CSim, JIT, Verilator and VED is expected, not proved. | Tests per tool on every example; record which VED route each example uses. |
| Spec/circuit drift | Two footprint computations could disagree. | One core; `WILL_FIRE` and the spec both use `Rule.R`/`Rule.W`. |
| Compile time | Mux chains and fire signals make large `Expr`s; elaborator unfolding is size-sensitive. | Emit shared `let`s; measure a 20-rule example in PR (c). |
| User surprise | Priority silently suppresses a conflicting rule; starvation is possible. | Conflict table; limited never-fire lint; T2 explicitly excludes fairness. |

---

## 9. Plan

No size estimates are given as schedule evidence; earlier line counts were rough guesses and are dropped. The method is adopted only if (a) and (b) go through **from the same definitions**.

### PR (a) — small core, footprints, T1–T3

- Core types: `Write`, `Rule`, `R`, `W`, `guardV`, `body`, `run`, `serial`, `compatible`, `fired`, `cycle`, over `CExpr` (moved or copied from `Tools/DeepElab.lean`).
- General footprint lemmas; T1, T2, T3 with the scope of §5.3.
- Tests: the counterexample `a: y <~ x`, `b: x <~ 1` (T1 holds, commutativity does not); the wrong-footprint control (§3.3); `#print axioms` on T1–T3.
- No macro; rules are written as core values.

### PR (b) — circuits from the same core

- `toCdoW` and its general theorem (init, step with hold, output timing).
- An emitter from the core to `circuit do` for the counter and the GCD.
- Per-design T4 for both, through the chain of §5.4, including the check on the **actually returned** IR (VED route named, theorem types quoted, axioms listed).
- Decision point: if T4 cannot be stated from the same `Rule` values used in (a), stop and revisit option B.

### PR (c) — surface syntax and diagnostics

- `rules do` translator with the fixed grammar, refusal messages, the controls of §3.3, conflict table, limited never-fire lint.
- A 20-rule example: check `let` sharing in the emitted text and measure elaboration time and memory.

### Later

- Methods, flattened (§6.4 rules), FIFO example, T3 for the FIFO count.
- Memories. Not just a bigger footprint set: needs a contract for synchronous-read latency (the read data appears the next cycle and is itself state), the meaning of a read and a write to the same memory in one cycle (read-old, as `Stmt.memory` documents), and one write port per memory per cycle.
- Port-1 registers (pipeline FIFO), path-sensitive footprints, `extern`, separate modules with contracts, `seq` bodies as rule groups.

---

## 10. Open questions for the user

1. **Goal.** Is the aim rule-local invariants and checkable concurrency (then GAA (a)+(b)), or cheaper FSM writing (then PR #138 alone is enough for now)?
2. **Expression grammar.** Is the `CExpr` subset with refusal of helpers acceptable for v1, or is an `extern` escape hatch with a pointwise proof needed early?
3. **Where `CExpr` lives.** Move it from `Tools/DeepElab.lean` into the library, or keep a separate copy for GAA?
4. **Verification claim.** Is "per-design T4 with an audited check on the returned IR" enough to call the counter and GCD verified, with the general T4 left open?
5. **Hierarchy.** Flatten only (v1), and treat separate modules with `RDY`/`EN` and method contracts as a later project?
6. **Calls under `if`.** Conservative AND of all call guards in v1, or path-sensitive guards from the start?
7. **Naming.** `rules do` as a non-reserved keyword (as PR #138 does for `seq`), and the library location of the core.
