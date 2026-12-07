# Sparkle: changes after 0.2.2 (not yet released)

**Status.** This page collects the changes merged to `main` after the commit that `v0.2.2` is tagged
from (planned: `6b71f38ac6ee513ee92500f4b72b870d06c2e0b0`). It is not a release: no release tag is
available for these changes yet. When the next version
is chosen, this page becomes `docs/releases/<version>.md` and gains the usual sections of
[0.2.2.md](0.2.2.md).

## What changed

* **Lint in CI** (#214): a new workflow, `Lean lint`, builds the `Sparkle` library with Lean's linters
  on and warnings as errors (`lake --wfail lint Sparkle`, pinned toolchain only). The missing-docs and
  duplicate-namespace linters stay off. `Tools/` is not covered yet.
* Unused bindings, unused `simp` arguments and deprecated `String` functions were removed from
  `Sparkle/` (#214). The compiler, optimizer and C++ simulator edits only delete dead code; no change
  to generated output is intended.

* **Synthesis attributes**: hints such as Vivado's `use_dsp`, `ram_style`, `async_reg` or
  `keep_hierarchy` can be put on a definition (`@[synth_attr ...]`) or a signal
  (`Signal.synthAttr`), and are written by `#writeVerilogDesignFor <tool>` for Vivado, Quartus,
  Yosys, Synplify or Gowin. The default output is unchanged. See
  [SynthesisAttributes.md](../reference/SynthesisAttributes.md).
* `Sparkle.IR.AST.Module` has two new fields with defaults, `attributes` and `signalAttributes`.

## Compatibility

* **`Circuit` takes one argument fewer** (#214). `Sparkle.Core.Circuit dom W α` is now
  `Sparkle.Core.Circuit W α`. The old `dom` argument was never used in the definition
  (`W → α × W`); the clock domain of a `circuit do` body is still fixed by its registers (`Reg dom …`),
  its accumulator (`Circuit.SigList dom αs`) and the `Signal dom …` values given to `next`. The types of
  `Circuit.pure'`, `Circuit.bind`, `Circuit.next`, `Circuit.nextAny`, the `Monad (Circuit W)`
  instance and the `body` argument of `runCircuitH` change accordingly. `circuit do` code and code
  that calls `runCircuitH` without writing the type is not affected.
* **Internal functions with one argument fewer** (#214), for code that calls them directly:
  - `Sparkle.Backend.CSim.scheduleEvalBody` no longer takes the `Module`;
  - `Sparkle.IR.Optimize.propagateConstants` no longer takes a `DefMap` and returns only the new
    statement list;
  - the elaborator handler `handleMemory` no longer takes the expression.

## Migrating from v0.2.2

* Where a type is written by hand, delete the domain argument of `Circuit`:

  ```diff
  -def step (r : Reg dom S W τ) : Circuit dom W Unit := ...
  +def step (r : Reg dom S W τ) : Circuit W Unit := ...
  ```

* Calls to the internal functions above: drop the removed argument
  (`propagateConstants body` instead of `(propagateConstants body dm).1`).
