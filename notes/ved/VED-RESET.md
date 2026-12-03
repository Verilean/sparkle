# VED with reset: draft statement (Issue sparkle-ved-reset)

Status: revision 2 statement, implemented in `Tools/VedReset.lean` (revision 3 of this note: the doc fixes
below; the statement is unchanged).  Controls: `Tests/Ved/VedResetCheck.lean`.

## Why

Today `f.ved_u1` (`Tools/VedU1Contract.lean`, `U1Stmt`) holds for runs that:
- start from the recorded initial register state `st0`;
- keep the reset input at 0 for every cycle (`InputsOk`: `ins t rst = 0`).

Real hardware does not start in `st0`.  It powers up in an unknown state, the reset is held
for some cycles, and the circuit runs after the reset is released.  The current statement left
this out to keep the first proofs simple.  This unit adds it.

## What the two sides already say

- **Source.** `Signal.register init x` is `init` at cycle 0 and `x (t-1)` after
  (`Sparkle/Core/Signal.lean:136`).  Source cycle 0 is the cycle in which every register shows
  its init, i.e. the first cycle after a reset edge.  In the run with a reset held for the
  cycles `0..r`, the register update at the end of cycle `r` loads the init, so the cycle `r + 1`
  of the hardware run is the source's cycle 0.  This is why the statement compares
  `envs[t]` (`r < t`) with the source on the stream shifted by `r + 1`, at time `t - r - 1`.
- **IR.** `regNexts` (`Sparkle/IR/Semantics.lean:247`): if the reset wire is non-zero in a
  cycle, every register's next value is its encoded init.  The reset kind is ignored there.
  This is a synchronous reset, applied at the clock edge that ends the cycle.

## Draft statement (synchronous reset, unit 1)

Scope of unit 1: modules with **no memories and no instances** (both are later units).  The
contract binds the reset: `c.clkRst = some (clk, rst)` when the module has registers.

**A module without registers.**  `ShapeCore` requires `c.clkRst = some _` for every register, so a
module without registers may have `c.clkRst = none` (the entry computes `clkRstOf m = none`).  Then
`ResetPrefix` is vacuous (no `kr`), the state is irrelevant (`regsOf` is empty: lemma 2 has
nothing to say and lemma 3 compares no registers), and the statement says that from any state
and for any `r` the outputs after cycle `r` equal the source on the shifted stream.  The proof
treats this case like every other: there is no separate branch.

The statement mirrors `OutputsOn` / `OutputsStmt` (`Tools/VedU1Contract.lean:409`, `:470`):
the same seeding (`seedFwd`), the same quantification over every well-ordered arrangement of
the body, every output, every cycle.  Only the start state, the reset pattern and the time
shift differ.

```
/-- data inputs fit their widths (the first clause of InputsOk); the reset is free -/
def DataOk (c : Contract) (m : Module) (ins : Nat → String → Nat) : Prop :=
  ∀ t, ∀ p ∈ c.dataInputs, ins t p.name < 2 ^ declWidth m p.name

/-- reset held for cycles 0..r, released after -/
def ResetPrefix (c : Contract) (r : Nat) (ins : Nat → String → Nat) : Prop :=
  ∀ kr, c.clkRst = some kr → (∀ t ≤ r, ins t kr.2 ≠ 0) ∧ (∀ t, r < t → ins t kr.2 = 0)

/-- any power-up state: each register within its width; every other name arbitrary -/
def StateOk (m : Module) (s0 : String → Nat) : Prop :=
  ∀ q ∈ regsOf m.body, s0 q.1 < 2 ^ declWidth m q.1

def ResetOn (c : Contract) (m : Module) (b : List Stmt) (f : c.table.Ty) : Prop :=
  ∀ s0, StateOk m s0 → ∀ r ins, DataOk c m ins → ResetPrefix c r ins → ∀ K, ∃ envs,
    runModule (declWidth m) b (seedFwd m K ins) K s0 (fun _ _ => 0) = some envs ∧
    ∀ t, r < t → t < K → ∀ o ∈ c.outputs, ∃ env, envs[t]? = some env ∧
      env o.name = srcOf c f (fun u => ins (u + r + 1)) o.name (t - r - 1)

def ResetStmt (c : Contract) (m : Module) (f : c.table.Ty) : Prop :=
  ∀ b, b.Perm m.body → Sparkle.IR.Reorder.WO [] b → ResetOn c m b f
```

The trace is **oldest-first**: with `seedFwd`, `envs[t]` is cycle `t` (`seedFwd_time`,
`runModule_first`).  The shifted stream `fun u => ins (u + r + 1)` keeps the reset at 0 and
the data inputs in range, so it satisfies `InputsOk`.  Outputs during the reset cycles
(`t ≤ r`) are not specified: they depend on the unknown state.

**Plan for the proof: one general theorem, not a per-circuit one.**

```
theorem resetStmt_of_u1 : U1Stmt c m f → ResetStmt c m f
```

`NoMemories` / `NoInstances` are not extra hypotheses: `U1Stmt` contains `ShapeStmt`, whose second
clause is `memInstFree m.body = true`.

Lemmas, each proved once:

1. **Reset prefix runs.**  `runModule` over cycles `0..r` returns `some`.  Evaluation success
   does not depend on values: `regNexts` evaluates every register input *before* it looks at
   the reset, so the prefix needs the same evaluation success as an ordinary run.  The lemma
   transfers success from the run that `OutputsOn` gives, under width-bounded environments.
2. **Reset step.**  In a cycle whose reset wire is non-zero, `regNexts` returns `encodeInit`
   for every register.  After cycle `r`, the state agrees with `st0` **on the registers
   only**; every other name keeps what `s0` and the prefix left.
3. **Non-register values are not observed.**  For a well-ordered body, the outputs and the
   register updates of a run depend on the state only through the registers.  Inputs are
   overlaid by `seedIn`, and every wire is assigned before it is read (`WO`).  So a run from
   the post-reset state equals a run from `st0`, cycle by cycle.
4. **Run split.**  A `K`-cycle run is the first `r+1` cycles followed by a `(K-r-1)`-cycle run
   from the state they leave, with the stream shifted by `r+1` (an append lemma for
   `runModule` with `seedFwd`, oldest-first).
5. **Shift.**  The second part, from `st0` (by lemma 3) with the shifted stream, is what
   `OutputsOn c m b f` covers (from `U1Stmt` for the same arrangement `b`).

Every accepted `#ved_u1` entry then gets the reset statement without a new per-circuit proof.

## Scope and open choices (for the reviewer)

1. **Memories.**  A reset does not clear memory contents or the sync-read latches
   (`regNexts` adds the latches with no reset arm; `memNexts` ignores the reset).
   Options:
   - (a) unit 1 covers modules without memories only;
   - (b) also cover memories, where the source's memory starts from the state the memory has
     at release.  That changes what `f` means and is a larger change.

   Proposal: (a), with (b) recorded as later work.
2. **Several resets.**  Only "reset at the start, then run" is stated.  A reset in the middle
   of a run follows from the same theorem applied after the last reset.  The proposal is to
   state only the start case and add the corollary if wanted.
3. **Hierarchies (U2 entries).**  Children get the parent's reset through the port map.  This
   is a separate unit, after unit 1.
4. **Asynchronous reset (unit 2, its own review).**  In hardware, an async register
   outputs `init` as soon as the reset asserts, not at the next edge.  The IR semantics cannot
   express this today.  Proposal:
   - a separate semantics for async registers: a register read in a cycle whose reset is
     non-zero gives `init`;
   - a bridge theorem to the synchronous result.

   The guarantee is limited to schedules where the reset is **observed at clock edges**: it
   is held for whole cycles in this cycle-level model.  It is not a real-time guarantee.  A
   reset pulse between two edges, recovery/removal timing and metastability are outside it.
   The new semantics and the bridge get their own review.
5. **SystemVerilog round trip (unit 3).**  The parser keeps only the first `posedge` of a
   sensitivity list, so async and sync registers parse to the same tree
   (`Tools/SVParser/EmitAst.lean:410`).  Proposal: read the whole sensitivity list.  This is a
   parser change and gets its own review.

## Controls to add with unit 1

- **Positive:** a delay and a counter.  Starting from a non-`st0` state, with reset for 1 and
  for 3 cycles, the outputs after the release match `f`.
- **Boundary:** reset for exactly one cycle (`r = 0`), and a start state that differs from `st0`
  in a non-register name (to exercise lemma 3).
- **Negative:** a module with an **observable** register (its value reaches an output) whose
  reset is not the contract's reset input (for example a wire tied to 0).  The entry takes the
  contract's reset from the first register, so the module has another register reset by `rst`
  first.  The statement must not hold for it: after the reset is released the observed register
  still holds the data it captured, while the source is at its init.  `ShapeStmt` already ties each
  register to the contract's clock and reset, so this checks that the general theorem uses that
  clause.  (A register that no output reads would not give a counterexample, since the statement
  is about outputs only.)  A negative control must fail for that reason, not for an unrelated one (a parse error,
  a missing name); the test checks the refusal message.
- **Witness:** at least one output during the reset cycles that differs from `f`.  This shows
  those cycles really are unconstrained.
