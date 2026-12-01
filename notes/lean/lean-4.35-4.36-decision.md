# Lean 4.35 / 4.36 support: what breaks and what to decide

Status: decided 2026-12-01 by the user: option A now (keep 4.32.1, merge the
compatible fixes), and fix the rest toward 0.2.5 without changing the API much
(Issue sparkle-lean436).  Measured on branch
`feat/lean-4.36`; code at 9b21bb4c, the same code built with the pin set
to each toolchain.

## Background

Sparkle pins `leanprover/lean4:v4.32.1`.  The goal is to also support
4.36 (and 4.35), and to run `lake check` / `lake check --paranoid`, which
exist only from 4.35.

A green `lean-compat` row did not mean "builds": the build step is
continue-on-error, so the v4.35.0 and stable (v4.36.0) rows were green
while their builds failed.  `feat/lean-4.36` now fails such a row.

## What was measured

| Build | 4.32.1 | 4.35.0 | 4.36.0 |
|---|---|---|---|
| `Sparkle` library, `sparkle`/`test` executables, IP libraries, `Tools.SVParser`, `Tools.VedU1Entry`, TutorialExtended | builds | builds | builds |
| VED checks (`Tests/Ved/*`, about 10 files) | build | fail | fail |
| `Tests/Ved/StrictAuditCheck` (the strict axiom audit) | builds | fails | fails |
| `IP/BitNet/Proof/*Correctness` (5 files) | build | fail | fail |
| `Tools/VedU1HierComp` | builds | fails | fails |
| `Tools/SVParser/EmitSem` | builds | builds | fails |
| `Examples/FPU`, `Notebooks.Gen.*` | fail (already on main; not in CI) | fail | fail |

Jobs: 4.32.1 all libraries kjob-run-sparkle-lean436-on43-f79f (plus
on43-7cda for the stage checks after the fix); 4.35.0 on43-b5bd (core)
and on43-f94f (the failing groups); 4.36.0 cbbf (all libraries, killed
for memory at 2010/2146), 27e8.

Already fixed on the branch (build on all three versions):
- String functions removed in 4.35 (`trim`, `trimLeft`, `dropRight`,
  `takeRight`, ...): 15 files use `trimAscii`/`trimAsciiStart`/`dropEnd`/`takeEnd`.
- Three proofs in `Tools/VedU1Lemmas`, `VedU1Packed`, `VedU1TableGen`.
- `WGSLInterp`: 4.36 limits a compiled inductive to 244 constructors; eight
  constant-stub texture constructors removed (251 → 243).
- `Core.Context` gained `optionFlags` in 4.36: options set with
  `withOptions`, with the caller's limits read first.

## What is left

1. **VED proof generator (the main cost).**  The generated proof scripts
   no longer close on 4.35/4.36, so `#ved_u1` refuses circuits it accepts
   on 4.32.1.  Errors: "Expected type must not contain free variables",
   `omega` failures, and an open side condition in
   `ved_loop_unfold_share`.  This is the core of the per-circuit
   guarantee; each tactic step has to be re-derived against the new
   `simp`/`omega`/`decide` behaviour, and the coverage ledger (243/327
   strict rows) re-measured.
2. **Strict audit.**  `Lean.ofReduceBool` no longer exists; `native_decide`
   now adds a per-declaration auxiliary axiom.  `#ved_strict_audit` must
   recognise the new form so it still rejects `native_decide`.  This
   changes what the audit inspects, so it needs review.
3. **Single proofs:** BitNet correctness (`failed to synthesize`, 5 files),
   `Tools/VedU1HierComp:253` (`simp` made no progress),
   `Tools/SVParser/EmitSem:1228` (4.36 only).
4. **`lake check` / `--paranoid`:** cannot sandbox inside kjob pods
   (`/run/user` read-only); run on the host instead.  Result: (pending,
   see the Issue note).

## Options

| Option | What users see | Cost | Risk |
|---|---|---|---|
| A. Keep 4.32.1 pinned; merge the compatible fixes now; track 4.35/4.36 as a separate effort | nothing changes; Sparkle still needs 4.32.1 | small (a PR of the fixes above plus the `lean-compat` change) | none for the release; 4.36 users still blocked |
| B. Move the pin to 4.36 after fixing everything (VED generator, strict audit, single proofs) | Sparkle on 4.36 with the same guarantee | large: the generator work is several units, then ved-full CI and a new coverage measurement | the guarantee's coverage may drop until each refused row is fixed; must not ship with fewer strict rows silently |
| C. Support 4.36 for the library only (VED marked unsupported on 4.36) | `import Sparkle` works on 4.36; `#ved_u1` only on 4.32.1 | medium: CI matrix for two toolchains | two supported versions with different guarantees; confusing |

No data is lost under any option; all are reversible (the pin is one file).

## Recommendation

A now, then B as its own milestone.  The compatible fixes are cheap and
make every later step smaller.  The VED generator and the strict audit are
the guarantee itself, so they deserve their own reviewed units with the
coverage re-measured, not a side effect of a toolchain bump.  If no
decision is made, the branch stays as is and the release keeps 4.32.1.
