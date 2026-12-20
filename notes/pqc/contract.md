# leanSPHINCS in Sparkle: pinned profile and IP contract

Status: contract for review (Issue sparkle-pqc-spec). Base: Sparkle main 5818b146.

**Scope.**
- Functional correctness and interoperability with the official scheme only.
- No security-strength analysis, no cryptanalysis, no changes to the scheme or its parameters, no
  new compiler or framework, no new FPGA.
- The signer and keygen are the main goal. The verifier is the first, smaller result.

## 1. Pinned source

- **Repository:** `ethereum/lean-sphincs` at
  `8cc0d76056d9a102bb08fd245d96bb08e77b3e0a` (commit 2026-12-18), read through the GitHub API.
- **Normative text:** `formal/Scheme/Spec.lean` (README.md:33,38-39).
- **References (informative):** `evm/sphincs.py`, `evm/asm/main.eas`.
- **Status:** the scheme is under audit and may change (README.md:5-6). The version string is part of
  the digest (`"leanSPHINCS:160-v1"`), so a different version does not verify against these vectors.
  Nothing from an earlier EIP draft is used.
- **License:** MIT or Apache-2.0, dual (LICENSE-MIT, LICENSE-APACHE). Vectors copied into Sparkle
  (Apache-2.0) keep the source path, the SHA and the dual-license notice in the file header.
- **Fixtures:**
  - `formal/Tests/Spec.lean`: two valid (pk, m, sig) triples, intermediate values, and negatives
    (message reversed, one bit flipped, digit sum 376, one byte short or long, root bit flipped).
    They are checked by `#guard` in the official build.
  - `formal/Tests/Vectors.lean`: Keccak-256 and SHAKE256 known answers around the 136-byte block
    boundary.
  - `evm/test/LeanSphincs.t.sol`: 10 valid vectors, plus digit-sum and root-bit negatives.
  - All are committed hex; the signer is deterministic.

## 2. The fixed profile

- **Profile:** `Standard`, used as-is.
  - **Top tree:** the signer keeps the first 2^b = 2^10 leaves of the top tree, `b = 10`
    (Spec.lean:49-57).
  - **Usage limit:** `limit = 130_687` signing requests per key, "including repeats and requests that
    return no signature" (Spec.lean:59-62).
  - **Why Standard and not `Automated`:** `Automated` (b = 20, 33,981,680 requests) needs a 2^20-leaf
    top tree, which is a different cost class. It is not a target here.
- **Parameters** (Spec.lean:30-43): n = 20, layers [5, 5, 20], FORS k = 17, a = 10, WOTS+C with V =
  40 chains, w = 16, digit sum T = 375.
- **Sizes:** pk 40 B = `P ‖ root`; message 40 B; signature 6772 B; seed S 32 B.
- **Byte order:** integers big-endian, ADRS 22 B as in Spec.lean:104-105. Keccak lanes are
  little-endian inside the sponge.

## 3. Hashing that the hardware needs

| use | function | input bytes | output | per op |
|---|---|---|---|---|
| tweakable hash `th` (chains, tree nodes, FORS leaves/nodes) | Keccak-256, pad `0x01` | 62 or 82 | first 20 B | most calls |
| WOTS encoding | Keccak-256 | 66 | 32 B | per counter try |
| message digest | Keccak-256 | 120 | 32 B | verify 1, sign 1 per randomizer try |
| randomizer seed `o` (sign) | Keccak-256 | 112 | 20 B | sign 1 |
| FORS roots | Keccak-256 | 382 (3 blocks) | 20 B | 1 |
| WOTS public key | Keccak-256 | 842 (7 blocks) | 20 B | verify 3, keygen 1024, sign ~64+ |
| key derivation (keygen) | SHAKE256, pad `0x1F` | 74 | 52 B | 1 |
| secrets (WOTS 40, surrogates 10, FORS 1024 per tree) | SHAKE256 | 74 | 800 B / 200 B / 20,480 B | many |

- **What exists:** `keccakF1600HW` (Keccak256HW.lean) is the permutation, round-serial with 24 rounds.
  The pure `keccakF` and `keccak256OfBytes` (Proof/Keccak256.lean:161-235) are the Ethereum-padding
  references.
- **What does not fit:**
  - `keccak256SpongeHW` absorbs at most 2 blocks: `maxBlocks = 2`, with the block-1 selection
    hard-wired (Keccak256Sponge.lean:162,198-201).
  - 896 of the 900 verify calls fit; the 382 B and 842 B inputs do not.
  - Sparkle has **no SHAKE256**, neither a reference nor hardware.
- **Planned:**
  - one **general sponge engine** on the shared `keccakF1600HW`: absorb any length from a byte/word
    source; padding mode Keccak-256 (`0x01`) or SHAKE256 (`0x1F`); squeeze any length as a stream;
  - a pure SHAKE256 reference next to `keccak256OfBytes`.
  - Both are tested against `formal/Tests/Vectors.lean`.

## 4. Costs, counted from the spec (permutations; not measured)

| operation | permutations | of which | cycles at 24/perm | at 13.5 MHz | at 100 MHz |
|---|---|---|---|---|---|
| verify | 920 (README.md:18) | — | 22.1k | 1.6 ms | 0.22 ms |
| sign, Standard | about 85k (84,883 from the reviewer's count; this file's estimate 78–85k) | FORS 17 × (151 SHAKE squeezes + 2047 nodes); 2 lower trees of 32 WOTS keys (about 613 perms each); about 1,024 digest tries for the randomizer | about 2.04M | about 151 ms | about 20 ms |
| keygen, Standard | about 629k | 1,024 WOTS keys × about 613 + 1,023 nodes + SHAKE | about 15.1M | about 1.12 s | about 0.15 s |

- These count the permutation only. Absorbing (byte- or word-serial loading), control and the
  transfer of 6772 B are extra and are measured separately (§6).
- **Targets:** signing in 100 ms and keygen in 1 s are **targets, not measured**. With one permutation
  core at 24 cycles each, signing needs a clock of at least about 20.4 MHz before any overhead. At the
  13.5 MHz the board uses today, it is about 151 ms. Keygen at 13.5 MHz is about 1.12 s.
- **Allowed adjustments** if the targets are missed:
  - a higher clock (only if the fit's timing gate passes);
  - more than one permutation core (independent FORS trees and WOTS keys);
  - a faster permutation step.
  The algorithm, the profile and the parameters never change.
- **Prior work:** published FPGA results for SPHINCS+-family signing exist (for example SLotH and
  SPHINCSLET). Nothing here claims "first" or a speed-up factor. Comparisons use the same profile and
  workload, with measurement and model kept apart.
- The 21 s / 11 s figures quoted elsewhere for this scheme are estimates from measured Keccak speed,
  not end-to-end measurements. They are not used as a baseline.

## 5. The IP contract

**Commands.** A byte-stream interface (valid/ready in each direction) carries the request; the
response streams out on the same interface.

| command | request (bytes, in order) | response |
|---|---|---|
| `VERIFY` | pk 40 ‖ m 40 ‖ sig 6772 | 1 byte: accept / reject |
| `KEYGEN` | seed S 32 ‖ used-count 4 (BE, see "limit" below) | pk 40 |
| `SIGN` | m 40 | sig 6772, or an error code |

**Control.**
- `start` is taken only when idle. `busy` is high from `start` until the response has been sent.
- `done` pulses with `error` (none, length, no-key, limit, attempts) for one cycle.
- A request with the wrong length is refused (`length`) without computing.
  - Verify follows the spec on malformed input: wrong lengths return false, as Spec.lean:281
    does. Unlike the EVM contract, it does not revert.

**Limits.**
- Each search is capped as in the spec: `ATTEMPTS = 2^32` tries for the randomizer and for each WOTS
  counter. If a cap is reached, the response is `attempts` and there is no signature.
- No other loop is unbounded. The worst case is bounded by these caps.

**Key state.**
- `KEYGEN` builds the key and the Standard cache: the kept top tree has 2047 nodes × 20 B = 40,940 B,
  plus 10 surrogates (200 B), S, P, prf and root. That is about 41.3 KB in block RAM; the Tang Nano
  20K has 46 × 18 kbit ≈ 103 KB.
- There is no persistent storage. After reset the key and cache are cleared, and `SIGN` returns
  `no-key` until the next `KEYGEN`.
- **Cold vs. warm:** cold = `KEYGEN` from the seed (about 629k permutations). Warm = `SIGN` with the
  cache present. Restoring a cache from outside the IP is not offered, because it would need an
  integrity check that is out of scope.

**Usage limit** (responsibility boundary).
- The IP counts every `SIGN` request after `KEYGEN`: repeats, refusals and `attempts` failures all
  count, as the profile says. It refuses with `limit` when the count reaches 130,687.
- The count lives in a register, so a reset loses it. `KEYGEN` therefore takes the **used count** as
  input. Persisting that count across resets, and never re-keying a seed with a smaller count, is the
  **system's** responsibility. The IP cannot enforce the limit across power cycles. This is stated
  as-is, with no claim beyond it.

**Secrets.**
- No path outputs S, prf, WOTS/FORS secrets or intermediate chain values except as they appear in the
  signature itself.
- Reset clears S, prf, the cache and all sponge state before a new request is taken, using the same
  "clear gate" rule as notes/signer/product-plan.md §5.
- **Seed:** the IP does not generate seeds. Producing S securely (a TRNG or an external secure source)
  is outside the IP; tests use fixed test seeds only.

**Host.** The CPU or host only moves bytes in and out and checks results against the reference. No
part of signing or keygen is offloaded to it.

## 6. Checks

- **Reference:** a pure Lean transcription of Spec.lean `verify`, `keygen`, `sign` (with its helpers)
  over Sparkle's `keccakF` + new SHAKE256. It cites the Spec.lean line for each definition.
  - It must reproduce every official vector: the valid and negative cases of `formal/Tests/Spec.lean`,
    the hash known answers of `Vectors.lean`, and the 10 Foundry vectors.
  - For keygen/sign with the official test seed, it must reproduce the official pk and signature
    bytes. The signer is deterministic.
- **Hardware against the reference (JIT and generated RTL):**
  - verify on all valid and negative vectors;
  - sign: full 6772 bytes compared;
  - keygen: pk and the cache root compared;
  - error controls: length, no-key, limit (with a small used-count), and reset in each phase (no
    output, then the clear).
- **Timing report** (sparkle-pqc-fit): cycles per sign over several fixture messages — mean, median,
  upper quantile, maximum observed, and failure count. A mean is not called a worst-case bound. Cold
  keygen, warm sign and UART transfer are reported separately: at 115200 baud, 6772 B take about
  0.59 s.
- **Comparison with embedded and secure-element CPUs** (sparkle-pqc-fit acceptance table). Rows: Keccak
  permutation alone, warm sign, cold keygen, and each with transfer.
  - Their side is published primary measurements only, and each row says whether it is a measured
    end-to-end number or a signing time estimated from a measured Keccak speed.
  - Our side is FPGA measurements at the clock the fit's timing gate passes. An ideal 100 MHz figure
    is a separate, modelled column.
  - "100×" is a goal that has not been reached; it is not written as a result.
  - The published CSV and figures carry, per row: the cache size and build cost, sample distribution,
    failures, memory, clock, profile and SHA.
  - An FPGA speed advantage is not presented as key protection equal to a secure element, nor as an
    ASIC result.

## 7. First week (target, not a promise) and fallback

- **Target:** a synthesizable verifier that matches every official verify vector in JIT, plus the
  general sponge with Keccak-256/SHAKE256 known answers.
- **Fallback:** publish the finished parts, each with its own check:
  - the reference transcription with its vectors;
  - the sponge;
  - verifier sub-steps checked against the intermediate values of `formal/Tests/Spec.lean`;
  - a list of what remains.
- Signer and keygen follow on the same sponge.

## 8. Units

| unit | content |
|---|---|
| sparkle-pqc-spec (this) | contract, pinned fixtures, reference transcription, sponge |
| sparkle-pqc-verifier | verifier IP, first result |
| sparkle-pqc-signer | signing core on the sponge, Standard cache in BRAM |
| sparkle-pqc-keygen | keygen: Standard cache construction |
| sparkle-pqc-fit | Tang Nano 20K fit, timing gate, cycle and transfer measurements |
| sparkle-pqc-release | public write-up with measured vs. modelled numbers kept apart |
