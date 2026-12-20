# Several field reads of one stateful plain call duplicated its state

## Reproduction
`Tests/Compiler/StructFieldDupTest.lean`. A plain `def frameFn` (a `circuit do` with two
registers and one `Signal.memory`) returns a 4-field structure. Callers are `circuit do`
bodies with one register of their own that read some of those fields, directly or through
`let d := fr.outData`. Counts are (registers, memories, instances) summed over all modules
of the design after `optimizeModule`. They were measured on `f8bf4c62`, which includes
`Elab.lean` as it was before the fix:

| caller reads | before | after |
|---|---|---|
| busy, outData (cV1) | 5, 2, 1 | 3, 1, 0 |
| outValid, outData (cV2) | 4, 2, 1 | 2, 1, 0 |
| outValid only (cV3) | 3, 1, 1 | 1, 0, 0 |
| busy, outData via `let d` (cV4) | 5, 2, 1 | 3, 1, 0 |
| phase, outData (cV5) | 5, 2, 1 | 3, 1, 0 |
| busy only (cB) | 4, 1, 1 | 2, 0, 0 |
| outData only (cD) | 4, 2, 1 | 2, 1, 0 |

One call should give the caller's own register, plus whatever state the fields that are
read need, and no instance. Before the fix, the design held a whole second copy of
`frameFn` as an instance, next to the inlined copy. Reading only `outValid`, which needs no
state, still produced the instance. The full-field caller `caller` and cV4 used to fail
with "Cannot instantiate Frame.outData".

## Cause (Sparkle/Compiler/Elab.lean)
There were two paths that each translated the call, so the callee's state appeared twice.
1. Fields 2 and up. A field read becomes the projection `Frame.f (frameFn …)`. The
   projection arm unfolds the call to `Frame.mk …` and translates the field expression
   inline. That is one inlined copy, and the loop and register caches dedupe it.
2. Fields 0 and 1. A field read can also arrive as a raw `.proj`. For idx 0/1 the `.proj`
   arm skipped constructor reduction (`idx >= 2`, added for a heartbeat budget). It
   translated the whole call `eStruct` as a wire, which cannot be done inline, so
   `handleDefinitionUnfold` fell back to `synthesizeCombinational frameFn`, a sub-module
   instance. It then read the field off that instance's port (`instancePortOfCall`).
   That is the second copy: one module with the registers and the memory, plus an
   inlined copy for fields 2 and up.
3. A `let fr := frameFn …` with a record type passed `inferHWTypeFromSignal`, so the
   `.letE` arm translated it eagerly with `isNamed := true`, which bypasses `exprCache`.
   That made the instance path run even when no field 0/1 was read (cV3, cB). A
   `@[hardware_module]` call needs this eager path; a plain call does not.

## Fix
- `.letE`: a record-typed let whose value is a call of a plain function is a logic let
  (zeta). The fields are then its only consumers.
- `.proj`: if the call reduces to a constructor with three or more fields, any idx is
  taken from the constructor, as idx ≥ 2 already was. Two-field `Prod` and packed
  products keep the old path.
- `Tests/Compiler/ProjRegisterInputTest.lean` pinned the old behaviour (a plain 3-field
  record is read through an instance port). Its three plain cases now assert that there
  is no instance and that the register is driven by the field's own op (`eq` / `add`).
  The check against reading another field's slice is kept.

## Checked
- `lake exe struct-field-dup-test` (the checks run at build time; see the `#checkDup`
  lines). They fail on `f8bf4c62` Elab.lean with the counts above and pass after the fix.
- Verilog from `synthesizeHierarchical`, before vs after, was byte-identical for 12
  designs: `divTop`, `tvkTop`, `biqTop`, `mesh2x2`, `engineOnce`, `twinCalls`,
  `arbiterSignal`, `rv32iCore`, `uartSignal`, `dividerSignal`, `axi4LiteMaster`,
  `headController`. None of them reads fields of a plain stateful record call, so this
  shows nothing about the changed paths except that they are not hit elsewhere.
- Built OK: Tests.Compiler.{RtlStructureTest, MultiInstanceTest,
  MultiOutputSubModuleHangRepro, ProjRegisterInputTest, Issue107LetBoundInstanceDup,
  SynthAttrTest}, Tests.IP.Crypto.{Fp2MulHWTest, Secp256k1PointOpHWTest},
  Tests.{CircuitDoTest, RunCircuitHTest}, Tests.Synthesis.TopLevelSimJITTest.

## Remains
- Behaviour is checked only on the small designs of `struct-field-dup-test`
  (`Tests/Compiler/StructFieldDupTest.lean` `main`, in the IP Tests core-dsl group): one call
  with three field reads and two independent calls, JIT against the Lean semantics, 48 cycles,
  plus memory write-then-read. No larger design that reads fields of a plain stateful record
  call was simulated or co-simulated (the PQC board top was only synthesized).
- Found while writing that test, outside this change: the JIT returns the NEW value for a
  synchronous read of an address written in the same cycle (the Lean semantics, the IR semantics
  and the emitted Verilog return the old one), and `JIT.reset` does not clear memories. The test
  avoids same-address collisions and loads a fresh engine per run; the bug is Issue
  sparkle-jit-mem-rdw.
- A DRC check for identical state subtrees (a warning instead of a fix) was not added.
- Multi-field reads of a call through another wrapper head (for example
  `id (call)`) were not exercised.
