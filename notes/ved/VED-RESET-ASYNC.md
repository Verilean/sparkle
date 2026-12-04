# VED with reset, unit 2: asynchronous reset (draft for review)

Issue sparkle-ved-reset-async; follows unit 1 (`resetStmt_of_u1`, PR #208).  Nothing is
implemented yet.

## The gap

The IR semantics treats every register the same way: in a cycle whose reset wire is non-zero,
`regNexts` returns the register's init as its **next** value.  The reset kind is ignored.  That
is a synchronous reset.

An asynchronous register (`(rst, .asynchronous)`) behaves differently in hardware.  While the
reset is asserted, its **output** is already the init, in the same cycle.  So in the reset cycles
the two kinds can give different outputs.  After the release, in the cycle-level model, they
behave the same.

## Scope (as asked in the review of unit 1)

The model is cycle-level: the reset is **observed at clock edges** and held for whole cycles.
This is not a real-time guarantee.  Outside it:
- a reset pulse between two edges;
- recovery and removal timing;
- metastability on release.

## Draft semantics

The existing semantics is not changed.  A second seeding reads the async registers as their init
in a reset cycle:

```
/-- cycle t's starting environment under async reset: inputs from the stream; an
asynchronous register reads its encoded init when the reset is asserted in that cycle;
everything else from the state -/
def seedAsync (c : Contract) (m : Module) (K : Nat) (ins : Nat → String → Nat) :
    Nat → (String → Nat) → Env :=
  fun j st n =>
    let t := K - 1 - j
    if (m.inputs.map (·.name)).contains n then ins t n
    else if isAsyncReg m n ∧ (∀ kr, c.clkRst = some kr → ins t kr.2 ≠ 0)
      then encodeInit (initOf m n) (declWidth m n)
    else st n
```

`runModule … (seedAsync c m K ins) …` is the async run.  For a module without async registers,
`seedAsync = seedFwd`.  The register update (`regNexts`) is unchanged: in a reset cycle the next
value is init for both kinds.

## Draft statements

1. **Bridge, after the release.**  Under the hypotheses of `ResetOn`, the async run and the sync
   run agree at every cycle `t > r`: they have the same outputs and the same register state.
   Hence `ResetStmt` also holds for the async run:

   ```
   theorem resetStmtAsync_of_u1 : U1Stmt c m f → ResetStmtAsync c m f
   ```

   `ResetStmtAsync` is `ResetStmt` with `seedAsync` in place of `seedFwd`.
2. **During the reset (new; only for async).**  Suppose every register of the module is
   asynchronous and reset by the contract's reset.  Then in every reset cycle `t ≤ r`, every
   output equals the source's output at cycle 0 on the inputs shifted by `t`:

   ```
   env o.name = srcOf c f (fun u => ins (u + t)) o.name 0
   ```

   The register values do not matter: they all read their init, which is the source's state at
   cycle 0.  This is what the synchronous statement cannot say.  For modules that mix sync and
   async registers, the reset cycles stay unspecified.

## Plan for the proofs

- **Statement 1.** In cycles with the reset at 0, `seedAsync` and `seedFwd` agree.  In reset
  cycles they differ only on async register names, and the register updates do not depend on them
  (the reset arm wins).  The outputs of the reset cycles are not claimed by `ResetStmt`.  So unit 1's
  lemmas carry over: prefix success, the reset step, then the observational agreement from the
  release on.
- **Statement 2.** In a reset cycle, the starting environment of the async run equals the cycle-0
  starting environment of a run from `st0` on the shifted stream.  They agree on the inputs and on
  the registers; other names are not observed (unit 1, lemma 3).  So the cycle-0 instance of
  `OutputsOn` gives the outputs.

## Controls

- An async delay and an async counter:
  - Statement 2: the outputs during the reset equal the source at cycle 0.
  - Statement 1: the same outputs as the sync run after the release.
- **Witness:** a sync module whose output during reset differs from the async one with the same
  body.  This shows statement 2 needs async registers.
- **Negative:** a mixed module (one sync and one async register on an observed path).  Statement 2
  must not hold for it: give a concrete run.

## Not in this unit

- Asynchronous reset in hierarchies.
- The parser's reset kind (unit 3).
