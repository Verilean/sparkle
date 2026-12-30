# `#ved_u1` by operation (GitHub #269 and the similar cases)

Issues sparkle-ved-sext (GitHub #269, PR #270), sparkle-ved-sext-chain, sparkle-ved-sle,
sparkle-ved-sext1, sparkle-ved-synth-ops; branch `fix/ved-u1-similar` on PR #270's head `9e1669f8b`.

## How the similar cases were found

GitHub #269 reported one declaration: `Signal.register 0#32 (Signal.map (BitVec.signExtend 32 ·) x)`,
refused at `[proof]`.  The register-free form of the same sign extension was accepted, so the
cause was the one-register script (fixed in PR #270), not the operation.  To find what else fails
for the same or a neighbouring reason, every operation the compiler lowers was written as one small
declaration, in the forms that take different paths through the compiler and the proof script:

* register-free (`c_*`) and behind one register (`r_*`);
* the widths that take different paths: 1 bit, the same width, an extension, wide (two 16-bit inputs);
* an operation feeding an extension (`(a + b).map (signExtend 32 ·)`), and the reverse;
* the operation inside a child module instance between two parent registers, with an inline twin
  (`Tests/Ved/U2HierRegOpCheck.lean`, below).

The first probe was an uncommitted file run by hand.  It is now committed and rerunnable:

| File | What it is |
|---|---|
| `Tests/Ved/U1OpSurveyCases.lean` | the 89 cases, the runner `outcome` (state rolled back after each case) |
| `Tests/Ved/U1OpSurveyT0.lean` … `T3.lean` | the pinned table, four parts built in parallel |
| `Tests/Ved/U1OpSurvey.lean` | the coverage check against the compiler's operators |
| `Tests/Ved/U1OpFixCheck.lean` | positives and wrong-circuit refusals for each fix |
| `Tests/Ved/U2HierRegOpCheck.lean` | register → child instance → register, with inline twins |
| `scripts/ved-u1-survey.sh [COMMIT]` | the table at another commit (the comparison below) |

`outcome` reports `OK` or the refusal stage, the proof stage split by its cause, so a synthesis gap,
a contract-shape mismatch and a proof-script gap are told apart:

* `synthesis`: the compiler refused the declaration;
* `proof:shape`: `ShapeStmt` (the module's ports, wires and registers against the contract) is false;
* `proof:omega`: the script left an arithmetic goal `omega` could not close;
* `proof`: any other proof failure.

Reproduce (a kjob Pod: `LAKE='kjob lake'`):

```sh
scripts/ved-u1-survey.sh 24f99f78a > main.txt     # main
scripts/ved-u1-survey.sh 9e1669f8b > pr270.txt    # PR #270
scripts/ved-u1-survey.sh > fix.txt                # this branch
diff main.txt fix.txt
lake build Tests.Ved.U1OpSurvey                   # the pinned table and the coverage check
```

## Correspondence with the compiler, and what is not surveyed

Each case names the compiler names it reaches.  `Tests/Ved/U1OpSurvey.lean` reads
`Sparkle/Compiler/Elab.lean` and requires every entry of `primitiveRegistry` and every name the
compiler compares a head constant with (`== ``X`) to be in a case or in `notSurveyed` with its
reason; a new operator or special case fails the build until it gets one.

Not surveyed (listed in `notSurveyed` or not reachable by the scan):

* `ite` / `dite` / `bne` / `HPow.hPow` written inside a lambda (value-level constructs, lowered to a mux
  or folded as constants);
* signed division / remainder (`sdiv`, `smod`, `srem`): no IR operator, like `udiv` / `umod`;
* the `Signal` primitives matched by name (`isSignalPrim`): `loop`, `memory`, `memoryComboRead`,
  `registerWithEnable`, `memoize` (only `mux` and `register` have cases);
* several registers, `Signal.loop` bodies, multi-output results, widths above 32 bits, structure results.

## Results: main, PR #270, this branch

Measured with the same cases file (`c1bd66ccb`) at main `24f99f78a`, PR #270 `9e1669f8b`, and this
branch (kjob runs `run-977e`, `run-5463`, `run2-9da3`).

| | OK | proof | proof:omega | proof:shape | synthesis |
|---|---|---|---|---|---|
| main | 33 | 34 | 4 | 8 | 10 |
| PR #270 | 62 | 2 | 7 | 8 | 10 |
| this branch | 81 | 0 | 6 | 0 | 2 |

No case is worse on this branch than on main or on PR #270.

| Case | main | PR #270 | this branch |
|---|---|---|---|
| `c_sext1_8` | proof:shape | proof:shape | OK |
| `r_sext1_8` | proof:shape | proof:shape | OK |
| `c_sext4_8` | OK | OK | OK |
| `c_sext8_8` | OK | OK | OK |
| `r_sext8_8` | proof | OK | OK |
| `c_sext8_32` | OK | OK | OK |
| `r_sext8_32` | proof | OK | OK |
| `c_sext16_32` | OK | OK | OK |
| `r_sext16_32` | proof | OK | OK |
| `c_zext1_8` | proof:shape | proof:shape | OK |
| `c_zext16_32` | OK | OK | OK |
| `r_zext16_32` | proof | OK | OK |
| `c_setw32_16` | OK | OK | OK |
| `r_setw32_16` | proof | OK | OK |
| `c_extract` | OK | OK | OK |
| `r_extract` | proof | OK | OK |
| `c_extract1` | proof:shape | proof:shape | OK |
| `c_append` | OK | OK | OK |
| `r_append` | proof | OK | OK |
| `c_add_sext` | proof:omega | proof:omega | proof:omega |
| `r_add_sext` | proof | proof:omega | proof:omega |
| `r_add_sext8` | proof | OK | OK |
| `c_sub_sext` | proof:omega | proof:omega | proof:omega |
| `r_sub_sext` | proof | proof:omega | proof:omega |
| `c_add_zext` | OK | OK | OK |
| `r_add_zext` | proof | OK | OK |
| `c_sext_add` | proof:omega | proof:omega | proof:omega |
| `r_sext_add` | proof | proof:omega | proof:omega |
| `c_add` | OK | OK | OK |
| `r_add` | proof | OK | OK |
| `c_add1` | proof:shape | proof:shape | OK |
| `r_add1` | proof:shape | proof:shape | OK |
| `c_sub` | OK | OK | OK |
| `r_sub` | proof | OK | OK |
| `c_mul` | OK | OK | OK |
| `r_mul` | proof | OK | OK |
| `c_mul16` | OK | OK | OK |
| `c_neg` | OK | OK | OK |
| `r_neg` | proof | OK | OK |
| `c_div` | synthesis | synthesis | synthesis |
| `c_mod` | synthesis | synthesis | synthesis |
| `c_not` | OK | OK | OK |
| `r_not` | proof | OK | OK |
| `c_and` | OK | OK | OK |
| `r_and` | proof | OK | OK |
| `c_or` | OK | OK | OK |
| `r_or` | proof | OK | OK |
| `c_xor` | OK | OK | OK |
| `r_xor` | proof | OK | OK |
| `c_xor1` | proof:shape | proof:shape | OK |
| `c_shl` | synthesis | synthesis | OK |
| `r_shl` | synthesis | synthesis | OK |
| `c_shr` | synthesis | synthesis | OK |
| `r_shr` | synthesis | synthesis | OK |
| `c_sshr` | OK | OK | OK |
| `r_sshr` | proof | OK | OK |
| `c_shlv` | OK | OK | OK |
| `r_shlv` | proof | OK | OK |
| `c_shrv` | OK | OK | OK |
| `r_shrv` | proof | OK | OK |
| `c_ashr` | OK | OK | OK |
| `r_ashr` | proof | OK | OK |
| `c_eq` | OK | OK | OK |
| `r_eq` | proof | OK | OK |
| `c_beq` | OK | OK | OK |
| `c_ult` | OK | OK | OK |
| `r_ult` | proof | OK | OK |
| `c_ule` | OK | OK | OK |
| `r_ule` | proof | OK | OK |
| `c_slt` | OK | OK | OK |
| `r_slt` | proof | OK | OK |
| `c_sle` | proof:omega | proof:omega | OK |
| `r_sle` | proof | proof | OK |
| `c_sle8` | proof | proof | OK |
| `c_lt` | synthesis | synthesis | OK |
| `r_lt` | synthesis | synthesis | OK |
| `c_le` | synthesis | synthesis | OK |
| `r_le` | synthesis | synthesis | OK |
| `c_band` | OK | OK | OK |
| `r_band` | proof | OK | OK |
| `c_bor` | OK | OK | OK |
| `c_bxor` | OK | OK | OK |
| `c_bnot` | OK | OK | OK |
| `r_bnot` | proof | OK | OK |
| `c_mux` | OK | OK | OK |
| `r_mux` | proof | OK | OK |
| `r_delay` | OK | OK | OK |
| `r_delay1` | proof:shape | proof:shape | OK |
| `r_delayb` | proof | OK | OK |

## Causes and fixes

Where a fix could be made once for a class of cases, it was:

| Cause | Cases fixed | Fix | Kind |
|---|---|---|---|
| the one-register script proved only a delay of an input | 29 (main → PR #270) | PR #270: the register-free path's lemmas and closing tactics as a fallback | common |
| a one-bit `BitVec` port: the compiler emits a `bit` port (`hwTypeFromWidth`), the contract expected `bitVector 1`; `ShapeStmt` false for every 1-bit port, not only sign extension | 8 | `PTy.hw` follows the synthesizer's rule; the port's value type stays `BitVec 1` (`Tools/VedU1Contract.lean`) | common |
| `Signal.sle`: `sle` had no lemma pair like `slt` | 3 | `sle_eq`, `evalOp_le_s_lit` in every U1 lemma list | common (lemma lists) |
| `Signal.lt` / `Signal.le`: the lambda `decide (x < y)` was not lowered | 4 | `decide (x < y)` / `decide (x ≤ y)` on `BitVec` lowered to `lt_u` / `le_u` (standard instance required); `decide_lt_eq` / `decide_le_eq` | individual (compiler) |
| a constant shift through `Signal.map` was not lowered | 4 | `shl` / `shr` with a constant wire (`lowerMapUnaryOnWire`, shared with `signExtend` / `sshiftRight`) | common lowering |
| division / modulo: no IR operator | 0 | refusal message names the reason (`Division / modulo … is not supported`) | message |

## Child instances (hierarchical form)

`Tests/Ved/U2HierRegOpCheck.lean`, `#ved_u2_hier` with `ved.compose.step` / `ved.compose.connect`
(a single instance through registers), each row with its inline twin through `#ved_u1`.

| Child operation | register → child → register | inline twin (`circuit do`) |
|---|---|---|
| sign extension 4 → 8 | OK | refused `[synthesis]` |
| add, then sign extension | OK | refused `[synthesis]` |
| add | OK | OK |
| `Signal.sle` (a `Bool` output) | refused `[proof]` | OK |
| constant shift left | OK | refused `[synthesis]` |
| one-bit not | OK | OK |

* A combinational child is proved by `checkCombChild` (the add-chain or table script, else the U1
  script), so the U1 fixes reach the child.  Through the child, add-then-sign-extension is accepted:
  the child has one 4-bit input and is decided over its domain.
* A child with its own register reading a parent register is refused at `[conns]` (kept, documented in
  `Tools/VedU2HierRegEntry.lean`).

## Open, and why

| Item | Cases | Why it is not fixed here | Options |
|---|---|---|---|
| an operation feeding a `signExtend`, inputs wider than 16 bits in total | `c_/r_add_sext`, `c_/r_sub_sext`, `c_/r_sext_add` | the domain (2^32) is too large to decide; on the `omega` path the specification's `signExtend` and the circuit's replicated MSB (a `|||` chain) are both opaque to `omega`.  A sign-bit case split with the MSB fixed by the case was tried and exceeded 8 000 000 heartbeats on all three, so it was removed | (a) generalize the shared operand (`(a + b) % 2^16`) and decide over 16 bits; (b) lower `signExtend` as `mux msb ones 0` (a hardware change); (c) keep refused |
| a `Bool` child output into a parent register | `pSle` | the connection script's one-bit port line rewrites with `bit_obs` (a `bif`); the goal has `if v = true then 1#1 else 0#1` | an `ite` form of `bit_obs` in `Tools/VedComposeConnectGen.lean` (to be checked against the existing compose rows) |
| `signExtend` / a constant shift in `Signal.map` inside `circuit do` | `iSext`, `iAddSext`, `iShl` | the map is inlined through `runCircuitH` and reaches neither lowering of `Elab.lean`; an eta-expansion of the map's function did not change it | the `circuit do` translation of `Signal.map` (compiler) |
| division, modulo | `c_div`, `c_mod` | no IR operator; a divider is a design choice (combinational or sequential, width, latency) | keep refused (decision) |

## Wrong acceptance

None of the fixes widens what the statement allows:

* the theorem's type is unchanged (`U1Stmt c m decl`); every positive is checked for exactly that type
  and the standard three axioms, and the kernel checks every proof;
* `PTy.hw` changes only the port type the shape compares, to the synthesizer's own rule; `ShapeCore`
  still requires equality; the value is still read as `BitVec 1`;
* the new lemmas are equalities proved in Lean (`rfl` or core lemmas);
* the `decide` lowering requires the standard `<` / `≤` instance on `BitVec` (`nonStandardOpMsg?`),
  otherwise it refuses; a constant shift amount that does not fit the operand's width is refused;
* each fix has a control (`Tests/Ved/U1OpFixCheck.lean`): another declaration's module of the same port
  widths against the statement is refused at `[proof]` and leaves nothing (`sext1` vs `zext1`,
  `sle` vs `slt` in both forms, `lt` vs `le`, `shl` vs `shr`).

## CI: regressions and new operators

The CI part `u1-op-survey` (`.github/workflows/ved-run.yml`, PR and full sets) builds
`Tests.Ved.U1OpSurvey` (table and coverage), `Tests.Ved.U1OpFixCheck` and `Tests.Ved.U2HierRegOpCheck`.

* A case that changes stage fails the pinned table: a regression, or an improvement that must be
  written into the table and this page.
* A new operator in `primitiveRegistry`, or a new `== ``X` comparison in `Elab.lean`, fails the coverage
  check until a case or a reason is added.  Names matched another way (`isSignalPrim` strings,
  `isConstOf`) are not seen.
* Cost (kjob, 12 CPUs): the four table parts 203 s, 194 s, 49 s and 15 s in parallel; `U1OpFixCheck`
  and `U2HierRegOpCheck` add their entries (see the CI run on the review SHA).  One extra runner per
  toolchain in the VED workflow.
