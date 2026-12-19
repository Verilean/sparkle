# GAA unit E: methods, flattened — semantics to freeze before implementation

Status: proposal for statement check. Builds on:
- the port core (`RuleP`, `cycleP`, T1P-T3P, notes/gaa/ports-design.md);
- the generators `gaa_circuit` / `gaa_circuitP`;
- `rules do` (unit B, in progress).

No code yet.

## 1. What a method is here

A **module template** declares registers (with ports on their uses) and methods:
- value method: `method first : BitVec 32 when g := e`, a guarded expression;
- action method: `method enq (v : BitVec 32) when g => r <~@p e; …`, a guarded set of writes with
  arguments.

An action-value method (writes plus a result) is not in E.

An **instance** `let f ← Fifo.inst` copies the template's registers into the design under the prefix `f.`.
Two instances have disjoint registers.

A **caller rule** may call methods of instances: `f.enq e`, `f.deq`, and `f.first` used inside
expressions.

## 2. Meaning of a rule with calls (the spec, before flattening)

**Where calls may appear (fixed for E):**
- **Action calls** (`f.enq e`, `f.deq`) only at the top level of a rule body, as unconditional statements.
  An action call inside `if`/`match` is **refused** (control). Conditional action effects are not in E.
- **Value calls** (`f.first`) anywhere inside rule expressions, including an untaken mux branch. The
  guard of every value call is ANDed into the rule guard, whether or not its branch is taken.
  This is conservative (control: `mux c f.first 0` with `c` false still needs `f.first`'s guard).
- Methods call no other methods (refused in templates).
- No recursion.
- Callers cannot read or write an instance's registers except through its methods (refused). Instance
  invariants cannot be bypassed.

**Call-by-substitution.** A call is the method body with the argument expressions substituted at the
parameter's uses, renamed to the instance. An argument is read only where the body uses the parameter.
An unused argument contributes no reads. `RuleC`'s footprint is **defined** on the substituted, renamed
terms. Control: a value method returning constant 1 is passed `x@0` after an earlier rule wrote `x@0`;
the rule still fires, because the argument is unused.

A value call inside an **unused** argument disappears with the argument. Its guard and footprint
disappear too. This is different from a value call in an untaken mux branch: that call remains in the
expression, so its guard is still required (both cases have a control).

`RuleC` semantics is defined **directly** below: its own guard, call guards, footprint and writes,
computed from the template bodies. It is not defined by calling `flatten`, so FL1 is not circular.

`RuleC` is a rule plus a list of top-level action calls. Its expressions may contain value calls. In
state `s`, with input `x` and the rule's view (ports-design §4):
- all arguments and value-call results are evaluated in the caller's view at the start of the rule;
- the rule **fires** only if:
  - its own guard holds;
  - the guard of every call (action and value) holds;
  - the port check passes for the footprint of the substituted rule;
- when it fires, it commits the caller's writes and every called action's writes together.
  All right-hand sides read the same view. Writes are simultaneous;
- otherwise nothing is written.

A value call inside the same rule as an action call reads the start view. Control: in `stage1`,
`f1.first` is the head before `f1.deq` advances it, and that value is the one forwarded.

**Top-level outputs.** `return` may use a value method only through two explicit forms:
- `f.first`: the method expression, **total**, evaluated on the cycle-start state;
- `f.first.valid`: its guard on the cycle-start state.

The guard of a value method used in `return` is **not** ANDed into any rule. A FIFO that is empty can
still be enqueued. The guaranteed meaning is: if `valid` holds, the data equals the abstract head. When
`valid` is false, the data is unspecified (whatever the expression gives). Every register read in the
expanded output, including through arguments, must be at port 0; this is checked after substitution.

## 3. Flattening and its theorem

`flatten : RuleC → Except FlattenError RuleP`. It fails exactly on the refusals of §4, all checked after
substitution and renaming. On success:
- the guard is the caller guard AND every call guard;
- the writes are the union, which is disjoint because double writes are refused.

**FL1 (flattening is exact).** If `flatten rc = .ok r`, then for every log `L`, `s` and `x`:
- (i) the port footprints are equal: `r.rd p i ↔ rc.rd p i` and `r.wr p i ↔ rc.wr p i`, for both ports;
- (ii) the check is equal: `r.check L = rc.check L`;
- (iii) firing is equal: `r` fires in `L` iff `rc` fires in `L`;
- (iv) the log after the step is equal (`upd`), so the written values are equal.

By induction over the schedule visit, `cycleP` of the flattened schedule equals the `RuleC` visit's end
state. The fired lists are related through the type correspondence:
`firedP (flattenAll sched) = (firedC sched).map flattenOk`, where `flattenOk` uses the success proof.
They are not compared as the same type.
So T1P/T2P/T3P/T4P apply. The base lemma is substitution: `(e.subst σ).denote v = e.denote (v ⊕ σ.denote v)`.

**FL2 (atomicity).** If some call's guard is false in the view, the flattened rule does not fire, and none
of the caller's or callees' writes happen. If it fires, all of them happen. This is a corollary of FL1,
stated separately because users rely on it.

## 4. Refusals (static, with a source-located error and a control each)

| Case | Rule |
|---|---|
| same method called twice in one rule | refused |
| two calls in one rule writing the same register (e.g. `f.enq` and `f.deq`) | refused |
| caller and callee writing the same register | refused (double write) |
| a value method used in `return` whose expansion reads at port 1 (also through an argument) | refused |
| an action call inside `if`/`match` | refused |
| a method body calling another method | refused |
| a caller reading/writing an instance's register directly | refused |
| unknown instance or method, wrong number or width of arguments | refused |
| call of an action method inside an expression | refused |
| recursion between templates / an instance inside its own template | refused |

## 5. Allowed sharing

- One instance used by several rules: allowed. The shared registers produce conflicts or port orders
  through the footprints. Control: `produce` (calls `f.enq`) and `consume` (calls `f.deq`) on the
  pipeline FIFO, scheduled `[consume, produce]`, fire in the same cycle when full.
- Two instances of one template: independent. Control: two FIFOs, both fire their enq in one cycle.
- A value method reading what an action method of the same rule writes: allowed. It reads the view at
  the start of the rule. Control.

## 6. Examples and what is proved

1. The FIFO of `Sparkle/Gaa/Fifo.lean` as a template with `enq`, `deq` and `first`. Its flattening on one
   instance must equal the existing `fifoSched` rules up to register renaming (`decide`/`rfl`), so the
   FIFO theorems carry over.
2. **Two-stage pipeline**:
   - inputs `inValid`, `inData`, `outReady`;
   - instances `f1` and `f2`;
   - `g : BitVec 32 → BitVec 32`, a fixed, total, pure function written in the core expression grammar.
     It does not depend on inputs or state;
   - rules:
     - `output: when outReady => f2.deq`;
     - `stage1: f2.enq (g f1.first); f1.deq`;
     - `input: when inValid => f1.enq inData`;
   - **schedule `[output, stage1, input]`**. For f2, `output.deq@0` comes before `stage1.enq@1`. For f1,
     `stage1.deq@0` comes before `input.enq@1`. Check every FIFO register footprint in this order. The
     control: with both FIFOs full, all three rules fire in one cycle;
   - outputs (§2 top-level forms):
     - `out_valid = f2.first.valid`;
     - `out_data = f2.first`;
     - `out_ok = outReady ∧ out_valid`;
     - `in_ok`.

   Stalls come only from the method guards. There is no hand-written ready/valid logic.
3. **Per-method local lemmas, in any calling context:**
   - `enq` appends its argument to the instance's abstract queue;
   - `deq` removes the head;
   - `first` = the head when valid;
   - the guards are "not full" and "not empty", on the start view.

   Each lemma has explicit hypotheses:
   - the instance invariant (count ≤ 4 and the representation);
   - the prefix log `L` before the calling rule (which earlier writes touched the instance);
   - that the calling rule passes `check L` and its guard.

   Under these, the lemma gives the effect on the abstract queue, read through the rule's view. The single-instance flattening equals the
   existing `fifoSched` up to renaming; that only connects the first example and does not replace these
   lemmas.
4. **Theorems for the pipeline** (on the generated circuit, via FL1 and T4P; trace from the initial
   empty state; lists over cycles `< t`; queues at state `t`):
   - events are firings: `in_ok` / `out_ok` hold iff `input` / `output` fired;
   - `stage1` fires iff its readiness holds: `f1` non-empty and `f2` not full after `output`. This is a
     corollary proved for the fixed schedule `[output, stage1, input]`, including that the port check of
     `stage1` (and of `input`) succeeds whenever its guard holds; it is not assumed;
   - **conservation**: `(acceptedInputs t).map g = emittedOutputs t ++ queue f2 (st t) ++ (queue f1 (st t)).map g`,
     where `emittedOutputs` is `out_data` at the `out_ok` cycles;
   - each queue has length ≤ 4.

   This is a safety statement. Eventual delivery is not claimed.
5. **Controls**:
   - sustained input and output give one item per cycle after warm-up;
   - the same pipeline with all-port-0 FIFOs does not;
   - back-pressure from `outReady` low propagates to `in_ok` low once both FIFOs are full;
   - a call to the same method of the same instance twice in one rule is refused; the same method name on
     two instances is allowed;
   - a false callee guard holds every register of the caller and the callee;
   - an action call in an `if` is refused; the guard of a value call in an untaken branch is still
     required;
   - an unused argument contributes no footprint;
   - `return` on an empty FIFO gives `valid` = false;
   - alpha-renaming: two instances whose internal names coincide do not collide.
6. Returned-IR U1 for the pipeline, with an endpoint theorem, as for the other examples. If it does not
   close, find the cause in the shape (not a budget-only fix) and report it as a blocker.

## 7. Not in E

Separately compiled modules with RDY/EN ports and method contracts, action-value methods,
path-sensitive call guards, and methods with internal schedules.
