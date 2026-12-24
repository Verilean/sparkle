# Sponge on the narrow Keccak candidate (variant A)

Status: candidate, not approved (the core `Keccak256Narrow` is unapproved, notes/pqc/keccak-narrow.md).
`IP/PQC/SpongeHW.lean` and `keccakF1600HW` are unchanged. Variant A = the existing sponge logic with only the
core swapped: `scripts/pqc/gen_sponge_hw.py --core narrow > IP/PQC/SpongeHWNarrow.lean` (the same script, so the
diff to `SpongeHW.lean` is the header, the import, the namespace, a `wKeccakNarrow` wrapper and the one call).
The verifier is parameterised the same way: `gen_verifier_hw.py --core narrow` -> `IP/PQC/VerifierHWNarrow.lean`.
Without the option both generators reproduce the committed baseline files byte for byte.

## 1. Interface check of the narrow core against the sponge

The narrow contract: `start` is ignored while busy; lanes `l0..l24` are valid only from `done` until the next
accepted start.

- **No start while busy.** The core's start is `goPermR`, a register loaded with `toPerm`. `toPerm` is true only
  in state absorb (`takeIn && full`, or `inject`) or squeeze (`sqTake && full && !lastOut`). Every `toPerm` moves
  the state to permute (`stR <= 2`) on the same edge, so `goPermR` is high in the first permute cycle and one
  cycle only. The state leaves permute only on `isPerm && capture` (capture = `kfDonePrev`, the cycle after the
  core's `done`). `toPerm` cannot fire in permute, so no second pulse occurs before the core is done. After
  capture the position counters are reset (`resetPos`), and the next `toPerm` needs `full` (lane 16, byte 7),
  i.e. 136 more bytes absorbed or squeezed, so the next pulse is at least 137 cycles after `done`. The core is
  idle by then (it is idle from `done`).
- **Lane reads.** The sponge reads `kf.l*` only in the `capture` mux of `s0..s24`, i.e. exactly one cycle after
  `done`, which is inside the window done .. next start. All other uses (absorb XOR, squeeze output, `startI`
  clear) use the sponge's own `s0..s24` copy, never the core's lanes. `kfDonePrev <= isPerm && kf.done` ignores
  a `done` outside permute (there is none: the core only completes a run it was started for).
- **Input capture.** The core samples its 25 inputs on the start cycle only; the sponge holds `s*` constant
  during permute, so this is the same value as in the baseline.
- No reset is used inside a run.

JIT evidence is below; the argument above is by reading the generated logic. There is no assertion in the RTL.

## 2. Functional checks (JIT)

`kjob lake exe pqc-sponge-hw-narrow-jit-test` = `Tests/PQC/SpongeHWNarrowJIT.lean`, the same cases as
`SpongeHWJIT` (Keccak-256 at every block boundary and the leanSPHINCS sizes, SHAKE256 to 52 / 800 / 20,480 B,
stalls, back to back without reset, wrong-domain-byte control) against `IP.PQC.Shake256.sponge`: ALL PASS.

`kjob lake exe pqc-verifier-hw-narrow-foundry-jit-test` = the verifier built on variant A on the ten Foundry
vectors plus the flipped-bit control: ALL PASS (accept as the reference says; 11 runs).

Cycle change (same harness, baseline run in the same session):

| case | baseline | variant A |
|---|---|---|
| Keccak-256, 1 permutation (1..135 B) | 62 + (n-1) | 138 + (n-1): +76 |
| Keccak-256 136 B (2 perms) | 224 | 376: +152 |
| Keccak-256 842 B (7 perms) | 1,065 | 1,597: +532 |
| SHAKE256 74 B -> 52 B | 155 | 231: +76 |
| SHAKE256 74 B -> 20,480 B | 24,633 | 36,109: +11,476 (151 perms) |
| verifier, one Foundry vector | 142,648 | 212,567 (+49 %) |

Every permutation costs 76 cycles more (101 against 25). The sponge handshakes are unchanged.
