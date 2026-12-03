# VED with reset: draft statement (Issue sparkle-ved-reset)

Status: draft for review.  Nothing here is implemented yet.

## Why

Today `f.ved_u1` (`Tools/VedU1Contract.lean`, `U1Stmt`) holds for runs that:
- start from the recorded initial register state `st0`;
- keep the reset input at 0 for every cycle (`InputsOk`: `ins t rst = 0`).

Real hardware does not start in `st0`.  It powers up in an unknown state, the reset is held
for some cycles, and the circuit runs after the reset is released.  The current statement left
this out to keep the first proofs simple.  This unit adds it.

## What the two sides already say

- **Source.** `Signal.register init x` is `init` at cycle 0 and `x (t-1)` after
  (`Sparkle/Core/Signal.lean:136`).  Cycle 0 of the source is the cycle right after a reset.
- **IR.** `regNexts` (`Sparkle/IR/Semantics.lean:247`): if the reset wire is non-zero in a
  cycle, every register's next value is its encoded init.  The reset kind is ignored there.
  This is a synchronous reset, applied at the clock edge that ends the cycle.

## Draft statement (synchronous reset, unit 1)

For a module with registers and no memories (memories: see Scope), with contract `c` and
declaration `f`:

```
ResetStmt c m f :=
  ∀ (s0 : String → Nat), StateOk m s0 →          -- any power-up state, each register in its width
  ∀ (r : Nat) (ins : Nat → String → Nat),
    DataOk c m ins →                             -- data inputs fit their widths (as in InputsOk)
    (∀ t ≤ r, ins t rst ≠ 0) →                   -- reset held for cycles 0..r
    (∀ t > r, ins t rst = 0) →                   -- then released
  ∀ K, ∃ envs, runModule … (seed from ins) K s0 … = some envs ∧
    ∀ t, r < t → t < K → each output at cycle t
         = the projection of f (fun u => ins (u + r + 1)) at cycle t - r - 1
```

Outputs during the reset cycles (`t ≤ r`) are not specified: they depend on the unknown state.

**Plan for the proof: one general theorem, not a per-circuit one.**

```
theorem resetStmt_of_u1 : U1Stmt c m f → NoMemories m → ResetStmt c m f
```

1. *Reset step.*  In a cycle with the reset non-zero, `regNexts` returns `init` for every
   register, whatever the state.  So after cycle `r` the state is `st0`.
2. *Run split.*  A run of `K` cycles is the run of the first `r+1` cycles, followed by a run
   of `K-r-1` cycles from the state the first part leaves.  This needs a `runModule` append
   lemma (the trace is built newest-first, see `seedFwd_time`).
3. *Shift.*  The second part starts in `st0` with reset 0 and the shifted input stream.  That
   is exactly what `OutputsStmt` covers, so the existing `f.ved_u1` gives the outputs.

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
4. **Asynchronous reset (unit 2).**  In hardware, an async register outputs `init` as soon as
   the reset asserts, not at the next edge.  The IR semantics cannot express this today.
   Proposal:
   - add, for async registers only, "a register read in a cycle with the reset non-zero gives
     `init`";
   - prove that this agrees with the synchronous semantics at every cycle after the release.

   The statement above then holds unchanged for async modules, and the reset cycles get a
   defined value.
5. **SystemVerilog round trip (unit 3).**  The parser keeps only the first `posedge` of a
   sensitivity list, so async and sync registers parse to the same tree
   (`Tools/SVParser/EmitAst.lean:410`).  Proposal: read the whole sensitivity list.  This is a
   parser change and gets its own review.

## Controls to add with unit 1

- **Positive:** a delay and a counter.  Starting from a non-`st0` state, with reset for 1 and
  for 3 cycles, the outputs after the release match `f`.
- **Negative:** a module whose register reset is not the contract's reset input (for example
  a wire tied to 0).  The statement must not be derivable for it; `ShapeStmt` already ties each
  register to the contract's clock and reset, so this checks that the general theorem uses that
  clause.
- **Witness:** at least one output during the reset cycles that differs from `f`.  This shows
  those cycles really are unconstrained.
