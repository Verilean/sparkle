# Crypto circuits the entries do not prove: what stops, and what is not known

A refusal is not a counterexample. When `#ved_u1` (or the hierarchy entry) refuses a row, it
builds no theorem and says nothing about the circuit. This page takes four groups of refused
crypto rows and says, for each: the message, the line of the circuit that triggers it, what is
missing, and what is **not** known. Each statement is labelled:

- **checked**: shown by a run or by reading the code named next to it;
- **hypothesis**: a guess that fits the evidence and was not tested.

Two kinds of data are used.

- **Recorded**: the release measurement,
  [`data/coverage-327.tsv`](data/coverage-327.tsv) (row numbers `R…` as in
  [appendix F](appendix/F-AllCommandRows.md)). It records the stage that stopped each route, the
  wall time and the peak memory. It does **not** record the message text.
- **This run**: one run per row made for this page, on the code of `fcb33734` (#188 on `main`; pull
  request #190, which adds this page, changes no code, and #189 in between changes nothing under
  `Sparkle/` or `Tools/`: only `IP/Bus/I2CHW.lean`, `IP/Net/MemcachedHW.lean`, tests and their
  `lakefile.lean` targets), Lean 4.32.1, on a shared 4-core machine
  with other jobs running at times. Each run is `lake env lean F` where `F` is a copy of the row's
  test file with its `#synthesizeVerilog` command replaced by `#ved_u1` on the same declaration and
  every other line, including the file's own `set_option`s, unchanged (the sign demo and sponge
  files set `maxHeartbeats 8000000` and `maxRecDepth 8000`; the point-operation file sets none).
  Each wall time and memory figure is a single observation on that busy machine, not a bound.
  They give the message text. The new examples' CI (the `docs-examples` job) runs on a different
  commit, the head of #190, and does not re-run these rows.
- **U2 not run for this table on the release candidate.** The `#ved_u1` messages and the
  `#ved_u2_hier` messages below are from the run on `fcb33734` only; the rows were not re-run on
  the `v0.2.1` candidate, which also contains the crypto design fixes of pull request #196.

Small circuits that show the same blockers in seconds are in
[`examples/tutorial/Ex9_CryptoRefusals.lean`](examples/tutorial/Ex9_CryptoRefusals.lean):

```bash
lake build Tools.VedU2HierRegEntry
lake env lean docs/research/examples/tutorial/Ex9_CryptoRefusals.lean ; echo "exit $?"
```

`Ex9_CryptoRefusals.lean` is not in the tag `v0.2.0`. Check out `a97a0def` (the squash of pull
request #190 on `main`, the first commit that has it) or a later commit (`v0.2.1` once it is
tagged); `Sparkle/` and `Tools/` are identical between `fcb33734` and `a97a0def`.

## 1. The contrast: what is strict and what is not

Same entry, same family of circuits, different outcomes (recorded):

| Row | Circuit | Outcome | Wall, peak memory |
|---|---|---|---|
| R171–R173 | P-256 ECDSA (`ecdsaR`, `ecdsaS`, `ecdsaDone`) | strict | 153–157 s, 5.7–6.4 GB |
| R196–R198 | secp256k1 ECDSA (`ecdsaR`, `ecdsaS`, `ecdsaDone`) | strict | 138–142 s, 5.8–6.4 GB |
| R181–R183, R206–R208 | P-256 and secp256k1 scalar multiplier | strict | 102–113 s, 5.4–5.9 GB |
| R174–R177, R199–R202 | field and order multipliers (P-256, secp256k1) | strict | 30–31 s, 2.5–3.0 GB |
| R158–R161 | HMAC-SHA512 | strict | 56–68 s, 3.6–4.2 GB |
| R192 | `sha256KMux` | strict, by the hierarchy routes | 22 s, 2.0 GB |
| R162 | `keccakRc` | strict, by the hierarchy routes | 76 s, 5.2 GB |
| R130, R131 | Ed25519 point operation | strict | 210 s, 7.4–7.5 GB |
| R178–R180 | P-256 point operation | refused, `proof` | 245–311 s, 9.8–15.8 GB |
| R203–R205 | secp256k1 point operation | refused, `proof` | 242–295 s, 9.8–16.3 GB |
| R139, R140, R146 | `fp12MulC00a`, `fp12MulDone`, `fp6MulC0a` | refused, `proof` | 211–624 s, 12.8–20.6 GB |
| R126, R127 | `signCore`, `demoTx` (ECDSA signing demo) | refused, `order` | 21–25 s, 1.7 GB |
| R163, R164 | Keccak-256 sponge (`spongeD0`, `spongeDone`) | refused, `order` | 39–40 s, 1.7 GB |

Family counts are in [Coverage327.md](Coverage327.md). The refusals are about this entry's
proof script and shape rules. Why the Ed25519 point operation passes and the secp256k1 one does
not is **not known**: the circuits differ, and no experiment here separates the causes.

## 2. Point operations: the proof script runs out of steps

**Rows.** R203–R205 (secp256k1: `synth_secp256k1PointOpX`, `…Done`, `…MulStart`) and
R178–R180 (P-256, same shape).

**Circuit.** `pointOpHW` (`IP/Crypto/Secp256k1PointOpHW.lean:131`), one point doubling or
addition in Jacobian coordinates. The row is the wrapper at
`Tests/IP/Crypto/Secp256k1PointOpHWTest.lean:185` (`synth_secp256k1PointOpMulStart`).

**Message (this run, R205).** `#ved_u1` on that wrapper, in a copy of the test file in which
`#synthesizeVerilog` is replaced by `#ved_u1`:

```text
error: VED U1 REFUSED _private._stdin.0.synth_secp256k1PointOpMulStart [proof]: errors were
logged while elaborating the proof; first: `simp` failed: maximum number of steps exceeded
```

followed by a note and the failing term (a type mismatch report that names
`synth_secp256k1PointOpMulStart.ved_contract.table.Ty`; the report is a consequence of the
failed `simp`, not a second problem).

**Cost (this run).** 478 s wall, peak memory 10.2 GB (largest process) with an 18 GB watchdog
that did not trigger; other probes ran on the same machine. Recorded for the same row:
262.9 s, 9.8 GB.

**What is missing (checked).**

- No lemma is reported missing, and the run did not end on a `sorry` or an unsolved goal. The
  generated proof script runs a `simp` call that reaches its step limit, and the entry turns that
  into the refusal.
- Which `simp` call ran out, and which limit it had, was **not identified**. The generated
  scripts set different limits in different files (10 000 in `Tools/VedU1Heavy.lean`, 2 000 000
  in `Tools/VedU1StructSeq.lean`, 4 000 000 in `Tools/VedU1StructSeqTac.lean`).

**What is not known.**

- Whether a larger step limit would make the proof go through, and in what time and memory.
  Memory already reaches 10 GB.
- Whether the goal is too large because shared sub-results are unfolded into a tree
  (**hypothesis**). [OpenProblems.md §1](OpenProblems.md#1-large-arithmetic-circuits-without-losing-sharing)
  states this as the cause for the point-operation circuits; it was not tested for this circuit.
- Whether the circuit equals its source: this entry gives no answer, in either direction.

**A small circuit with a related blocker** (`Ex9_CryptoRefusals.lean`, section 3). The chain
`x_{k+1} = x_k * x_k + x_k` uses its previous value three times, so written out as one
expression it has `T(k) = 3 T(k-1) + 2` nodes (checked by the file: `T(10) = 118 097`,
`T(11) = 354 293`, `T(16) = 86 093 441`). Results of `#ved_u1` on it:

| Depth | Default budgets | Whole process, this run |
|---|---|---|
| 10 | accepted | 31 s, 1.9 GB |
| 11 | refused, `proof` (see below) | 31 s, 2.2 GB |
| 11, `synthInstance.maxHeartbeats` raised to 2 000 000 | accepted | 45 s, 2.4 GB |
| 12, the same option raised to 20 000 000 | accepted | 101 s, 3.9 GB |
| 13, the same | accepted | 234 s, 8.6 GB |

(Measured on Lean 4.32.1. On Lean 4.36 depth 11 is accepted at the default budgets; depth 12 is refused there with the same message start and accepted once `synthInstance.maxHeartbeats` is raised, so `Ex9_CryptoRefusals.lean` uses depth 12, the depth that is refused on both versions.)

(The process start costs about 20 s of every figure. Depth 16 with the default
`ved.u1.proofHeartbeats` was stopped by the 8 000 000-thousand-heartbeat limit after 214 s
in an earlier run; that figure was measured while another job ran.)

The depth-11 message (depth 12 on Lean 4.36) starts `VED U1 REFUSED sq11 [proof]: errors were logged while elaborating
the proof; first: failed to synthesize Decidable (∀ …`, and then prints the unfolded expression.
That is the instance-search heartbeat limit (default 20 000): raising it alone makes the same
circuit pass (**checked**). It is **not** the `simp` step limit of the real row, so this is not a
reproduction of that message. It shows what the family has in common with the real row, and what
differs: the refusal is a resource limit at the same stage, and time and memory grow by a factor
of 2 to 3 per level once the limit is raised.

## 3. ECDSA signing demo: an instance output is read

**Rows.** R126 `synth_signCore`, R127 `synth_demoTx`
(`Tests/IP/Crypto/EcdsaSignDemoTest.lean:105`, `:117`).

**Circuit.** `signCore` (`IP/Crypto/EcdsaSignDemo.lean:157`) instantiates eight
`@[hardware_module]` wrappers (the diagnostic below counts them; among them `wSign` and
`wScalarMul`; the wrappers are declared at lines 84–111). `ecdsaSignDemo` (line 334) calls `wRx`
(line 361), `wSignCore` (line 386) and `wTx`.

**Message (this run).**

```text
error: VED U1 REFUSED synth_signCore [order]: no arrangement of the body assigns every wire
before it is read (combinational cycle, self-read, undriven net or duplicate update)
```

(The declarations are `private`, so the run printed `_private._stdin.0.synth_signCore`; the
prefix is dropped here and below. Line breaks are added.) The same text for `synth_demoTx`. Cost, this run: 29 s, 1.6 GB (recorded: 24.7 s, 1.7 GB).

**What is missing (checked).** The message lists four possible causes. A diagnostic that
evaluates each conjunct of the check on the module the synthesizer returned shows that the
arrangement exists, there is no self-read, no duplicate register update, and every output is
driven. The failing conjunct is "undriven net": the body reads wires that no statement writes.

| Row | Instances in the body | Wires read but not written | All of them are connections of an instance |
|---|---|---|---|
| `signCore` | 8 | 30 | yes (30 of 30) |
| `demoTx` | 3 (`wRx`, `wSignCore`, `wTx`) | 6 | yes (6 of 6) |

The code explains it: the writes of an instance statement are the empty list
(`stmtWrites`, `Sparkle/IR/ReorderInvariance.lean:76–80`: with the open-module semantics
instances are no-ops), so a parent that reads a child's output reads an "undriven" wire. The
statement `U1Stmt` is for modules without instances (`memInstFree` in `ShapeStmt`,
`Tools/VedU1Contract.lean`), so `#ved_u1` is not the entry for these rows. The message lists
the causes in general; for these rows it does not say which one applies.

**Hierarchy entry (this run).** `#ved_u2_hier` on the same wrappers refuses at `hier-shape`:

```text
VED U1 REFUSED synth_signCore [hier-shape]: instance _tmp_inst_…wSign_42: child
…wSign has 15 outputs (multi-output children: H3)
VED U1 REFUSED synth_demoTx [hier-shape]: instance _tmp_inst_…wRx_3: child …wRx has 2 outputs
(multi-output children: H3)
```

**Scope of this result.** These messages are from the hierarchy entry's DEFAULT route, with the
option `ved.compose.multiOut` off (its default, `Tools/VedU2HierMultiOut.lean:1043`). That option
already exists: when it is on, the entry accepts children with several outputs (shape
`HierShapeK`, statement `U2HRStmtK`; `Tools/VedU2HierRegEntry.lean:1082`, `:1101`). It was **not
measured** for these two rows here.

**Not known.** Whether these two rows go through with `ved.compose.multiOut` on: the parents
have eight and three instances, and other shape limits may follow.

**Small circuit.** `Ex9_CryptoRefusals.lean`, section 1: `twice a = incMod (incMod a)` is
refused with the same `[order]` message, and a second command lists the undriven read
(`_gen_out`, the output of the second `incMod`).

## 4. Keccak-256 sponge: an instance output is read, and a child that is not a leaf

**Rows.** R163 `synth_spongeD0`, R164 `synth_spongeDone`
(`Tests/IP/Crypto/Keccak256SpongeTest.lean:151`, `:165`). **Circuit.**
`keccak256SpongeHW`; it calls `wKeccakF` (declared at `IP/Crypto/Keccak256Sponge.lean:82`, called
at line 197).

**Message (this run).** `#ved_u1`: the same `[order]` text as in section 3, for both rows, in
27 s and 1.6 GB (recorded: 38.7 s and 40.2 s, 1.7 GB).

**What is missing (checked).** As in section 3: the failing conjunct is "undriven net". The
body has one instance (`wKeccakF`), and the 26 wires read but not written are all connections
of that instance (26 of 26).

**Hierarchy entry (this run).** `#ved_u2_hier`:

```text
VED U1 REFUSED synth_spongeD0 [hier-shape]: instance _tmp_inst_…wKeccakF_152: child
…wKeccakF is not a leaf (memory or instance in its body: depth 1 only)
```

So the child `wKeccakF` itself contains an instance or a memory, and the hierarchy entry
supports one level only (`docs/VED.md`, hierarchy limits).

**Not known.** Whether the permutation inside `wKeccakF` could be proved by an entry that
supports two levels; the open problem is [OpenProblems.md §3](OpenProblems.md#3-deeper-hierarchies-and-the-composition-theorem).
Note that `keccakRc` (R162), a different circuit of the same IP, is strict by the hierarchy
routes.

**Small circuit.** `Ex9_CryptoRefusals.lean`, section 4: `parentLeaf` (a child that is a leaf)
is accepted by `#ved_u2_hier`; `parentMid`, whose child instantiates another module, is refused
with the same `[hier-shape] … is not a leaf (… depth 1 only)` message.

## 5. Field towers: the proof stage, recorded only

**Rows.** R146 `synth_fp6MulC0a` (210.9 s, 12.8 GB), R139 `synth_fp12MulC00a` (444.3 s, 20.6 GB),
R140 `synth_fp12MulDone` (624.4 s, 20.5 GB). The rows next to them are strict: the Fp2
multiplier (R141–R143), the Fp6 `done` row (R147: 243.9 s, 9.5 GB) and the Fp381 Montgomery
multiplier (R144, R145).

**Message.** Not recorded in the release data, and not re-run for this page (the three rows
need up to 20.6 GB and 10 minutes). The stage `proof` is recorded.

**Hypothesis.** The same class as section 2: a resource limit in the proof script of a large
arithmetic cone. Nothing here checks it. Whether the limit is steps, heartbeats, recursion depth
or memory is **not known** for these rows.

## 6. What this page does not say

- It does not say any of these circuits is wrong, or right. A refused row has no theorem and no
  counterexample.
- It does not say the entries could never prove them. Section 2 is a resource limit of one proof
  script (the observed message: a `simp` step limit). Section 5 is only a hypothesis of the same
  kind: no message was recorded or re-run. Sections 3 and 4 are the scope of the entries on their
  default routes (no instances in U1; one level of hierarchy and, with `ved.compose.multiOut`
  off, one output per child).
- The messages in sections 2–4 are from one run each, on the code of `fcb33734` (see "This run"
  above). The recorded data in
  `coverage-327.tsv` came from the release measurement and may differ in time and memory.

## Where next

- The statement a refusal leaves open: [ReadingTheTheorem.md](ReadingTheTheorem.md).
- The open problems these rows belong to: [OpenProblems.md](OpenProblems.md) (§1 sharing, §3
  hierarchies).
- The numbers by family: [Coverage327.md](Coverage327.md).
