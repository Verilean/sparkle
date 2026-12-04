# VED with reset, unit 2: asynchronous reset

Issue sparkle-ved-reset-async; follows unit 1 (`resetStmt_of_u1`, PR #208).  Revision 2 (statement
2 corrected after review of c54ab12d).  **Implemented** in `Tools/VedResetAsync.lean`
(`resetStmtAsync_of_u1`, `resetDuringAsync_of_u1`) with the controls in
`Tests/Ved/VedResetAsyncCheck.lean`.  The model is whole-cycle and edge-observed (see Scope).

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
   run agree at every cycle `t > r`.  The public statement `ResetStmtAsync` concludes only the
   **outputs**.  That the two runs also have the same register state is a fact used inside the
   proof, not part of the statement.
   Hence `ResetStmt` also holds for the async run:

   ```
   theorem resetStmtAsync_of_u1 : U1Stmt c m f → ResetStmtAsync c m f
   ```

   `ResetStmtAsync` is `ResetStmt` with `seedAsync` in place of `seedFwd`.
2. **During the reset (new; only for async, revision 2).**  "Every register is asynchronous" is
   **not enough**.  A counterexample from the review:
   - `q` is an async register (init 0, D 0) and `out = mux rst 1 q`;
   - the source is the constant 0.

   `U1Stmt` can hold, because it only covers reset = 0.  But during the reset `out = 1` while the
   source is 0.  The shifted stream also has the reset at 1, so it does not satisfy `InputsOk`, and
   `OutputsOn` does not apply to it.

   Extra condition: **no combinational logic reads the reset**.
   - `ResetUnread m rst`: no `assign` right-hand side mentions the reset wire.  It is decidable,
     checked on the module.  Register inputs may read the reset: in a reset cycle the register's
     next value is its init whatever its input, and the outputs read only the assignments.
   - A soundness lemma: under `ResetUnread`, the evaluation of the assignments, and so every
     output, does not depend on the value of the reset wire.

   With every register asynchronous and reset by the contract's reset, and with `ResetUnread`, in
   every reset cycle `t ≤ r` every output equals the source at cycle 0 on a **comparison stream
   with the reset set to 0**:

   ```
   let insT : Nat → String → Nat := fun u n => if n = rst then 0 else ins (u + t) n
   env o.name = srcOf c f insT o.name 0
   ```

   `insT` satisfies `InputsOk` (data in range, reset 0), so `U1Stmt` (`OutputsOn`, cycle 0) gives
   the right-hand side.  The register values do not matter: they all read their init, which is the
   source's state at cycle 0.  For modules that mix sync and async registers, or that read the
   reset in combinational logic, the reset cycles stay unspecified.

## Plan for the proofs

- **Statement 1.** In cycles with the reset at 0, `seedAsync` and `seedFwd` agree.  In reset
  cycles they differ only on async register names, and the register updates do not depend on them
  (the reset arm wins).  The outputs of the reset cycles are not claimed by `ResetStmt`.  So unit 1's
  lemmas carry over: prefix success, the reset step, then the observational agreement from the
  release on.
- **Statement 2.** In a reset cycle, the starting environment of the async run and the cycle-0
  starting environment of a run from `st0` on `insT` agree on the data inputs and on the registers.
  They differ in the reset wire (non-zero against 0), which nothing reads under `ResetUnread`
  (soundness lemma).  Other names are not observed (unit 1, lemma 3).  So the cycle-0 instance of
  `OutputsOn` for `insT` gives the outputs.

## Controls

- An async delay and an async counter:
  - Statement 2: the outputs during the reset equal the source at cycle 0.
  - Statement 1: the same outputs as the sync run after the release.
- **Witness:** a sync module whose output during reset differs from the async one with the same
  body.  This shows statement 2 needs async registers.
- **Negatives** for statement 2, each with a concrete run:
  - a mixed module: one sync and one async register on an observed path;
  - the review's counterexample: an async `q`, `out = mux rst 1 q`, source constant 0.  `U1Stmt`
    holds and `ResetUnread` is false; the run shows `out = 1` while the source is 0 during reset.

## Not in this unit

- Asynchronous reset in hierarchies.
- The parser's reset kind (unit 3).
