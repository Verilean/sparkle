# leanSPHINCS in Sparkle: pinned profile and IP contract

Status: contract for review, revision 3 (Issue sparkle-pqc-spec). Revisions 1 and 2 were 045fb6f5
and 8047b240. Base:
Sparkle main 5818b146.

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
  - At the time of this inventory Sparkle had **no SHAKE256** (neither a reference nor hardware); the
    pure reference is now `IP/PQC/Shake256.lean` (Issue sparkle-pqc-ref).
- **Planned:**
  - one **general sponge engine** on the shared `keccakF1600HW`: absorb any length from a byte/word
    source; padding mode Keccak-256 (`0x01`) or SHAKE256 (`0x1F`); squeeze any length as a stream;
  - a pure SHAKE256 reference next to `keccak256OfBytes`.
  - Both are tested against `formal/Tests/Vectors.lean`.

## 4. Costs, counted from the spec (permutations; not measured)

| operation | permutations | of which | cycles at 24/perm | at 13.5 MHz | at 100 MHz |
|---|---|---|---|---|---|
| verify | 920 (README.md:18) | — | 22.1k | 1.6 ms | 0.22 ms |
| sign, Standard | about 85k (84,883 is a published estimate for this profile, quoted, not ours; this file's rough count is 78–85k; a trace count in the reference settles it) | FORS 17 × (151 SHAKE squeezes + 2047 nodes); 2 lower trees of 32 WOTS keys (about 613 perms each); about 1,024 digest tries for the randomizer | about 2.04M | about 151 ms | about 20 ms |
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
- The 21 s / 11 s figures quoted elsewhere for this scheme, and the 84,883 count, come from the same
  published estimate based on a measured Keccak speed. They are not end-to-end measurements. They are
  used in comparisons only as "estimate" rows (§6), never as a measured baseline.
- **Memory:** the Standard cache is about 41.3 KB of payload (2047 × 20 B + 200 B + keys). Whether it
  fits together with RAM packing (20-byte words in 18-kbit blocks), port use, the scratch state and
  any signature buffer has not been checked. That is sparkle-pqc-fit's first measurement.

## 5. The IP contract

### 5.1 Stream framing

Requests and responses are framed so that lengths and ends are explicit:

```
request:  cmd (1 B) ‖ len (2 B, big-endian) ‖ payload (len B)
response: status (1 B) ‖ len (2 B, big-endian) ‖ payload (len B)
```

**Handshakes.**
- In each direction, `valid`/`ready` on bytes. A byte moves only on a cycle where both are high.
  Every counter (byte index, length) changes only on such a cycle.
- On the output side, `data` and `valid` stay stable while `ready` is low (host stall). The IP never
  drops or reorders a byte.

**Commands and fixed lengths:**

| cmd | name | request len | response (status 0) |
|---|---|---|---|
| 0x01 | `VERIFY` | 6852 = pk 40 ‖ m 40 ‖ sig 6772 | len 1: `0x01` accept / `0x00` reject |
| 0x02 | `KEYGEN` | 36 = seed 32 ‖ used-count 4 (BE) | len 40: pk |
| 0x03 | `SIGN` | 40 = m | len 6772: the signature |

**Status codes:** `0x00` ok, `0x01` length, `0x02` unknown cmd, `0x03` no key, `0x04` limit,
`0x05` attempts, `0x06` bad used-count. For every status other than `0x00`, `len = 0`. A response
is either a full successful payload or a status with no payload; never a mix.

**One transaction at a time.** The IP is in exactly one phase:

| phase | input `ready` | output `valid` | `busy` | ends when |
|---|---|---|---|---|
| Idle | 1 (takes `cmd`) | 0 | 0 | a `cmd` byte is taken → Receive |
| Receive | 1 (takes `len`, then exactly `len` payload bytes) | 0 | 1 | the last payload byte is taken (or right after `len` when `len = 0`) → Compute |
| Compute | 0 | 0 | 1 | the result (or error status) is ready → Respond |
| Respond | 0 | 1 while bytes remain | 1 | the last response byte is taken → Clear |
| Clear | 0 | 0 | 1 | the temporary state of §5.4 is zero → Idle |

> **Exception, VERIFY-only hardware (`IP/PQC/VerifierFrame.lean`).** Its Clear resets the frame
> control and waits for the core to be idle; it does not zero the core state or memory, and reset
> leaves the memory as it was. That memory holds only public data (pk, message, signature and
> values derived from them). The exception does not carry over to SIGN or KEYGEN, which must
> implement this Clear and the §5.4 reset clear. Details: `notes/pqc/verifier-report.md`.

- `busy` rises on the `cmd` handshake and falls when Clear ends. `done` pulses on the last response
  byte's handshake.
- No byte of a second request is taken until the IP is back in Idle, after Clear. So a host never
  sees a second `cmd` accepted inside a transaction. There is no queue, and nothing is dropped
  silently: `ready` is simply low.
- `len` is compared with the command's fixed length as soon as it is received. If `len` is wrong or
  `cmd` is unknown, Receive still takes exactly `len` payload bytes (bounded by the 2-byte length).
  Compute is then skipped, and Respond sends `length` / `unknown cmd`.
  - `VERIFY` with a wrong length is answered with status `length`. That is the spec's "false" for a
    malformed input (Spec.lean:281), reported as a distinct status so the host can tell.
  - A `VERIFY` with correct lengths that does not verify answers status 0 with payload `0x00`.
- `KEYGEN` runs entirely inside its own Compute phase. So no `SIGN` can arrive while a key is being
  built: a `SIGN` sent then waits with `ready` low until that `KEYGEN` transaction has ended.
- **Input stops mid-request (in Receive):** there is no timeout inside the IP. The transaction stays
  open until reset. The host's timeout and reset are the way out. This is stated because the IP never
  terminates on its own here.
- **Reset in any phase:** reset goes to the reset clear of §5.4 and then Idle. Nothing more of an
  interrupted response is sent.

**Time bounds.** The computation has a finite bound: the attempt caps in §5.2. The wall-clock time also
includes host stalls on the output, which the IP does not bound.

### 5.2 Signing: commit and failure

- **Commit before output.** `SIGN` computes the whole signature into an internal 6772-byte buffer
  first. Only after the spec's `sign` has succeeded (randomizer found, all three WOTS counters found)
  does the response start with status 0. On any failure, the response is the status alone. No part of
  a signature is ever sent before the whole one exists.
  - The buffer costs 6772 B of RAM, counted in the fit.
- **Attempt caps.** The randomizer search and each WOTS counter search stop after `ATTEMPTS = 2^32`
  tries, exactly as the spec. The counters are 33 bits wide, so the cap is reached and never wraps.
  The response is then `attempts`.
- **Test-only control:** a build parameter `attemptCap`, default `2^32`, which product builds keep at
  the default and test benches set to a small value. It makes the cap exit path run in simulation, and
  a check confirms that the product build has the default.

### 5.3 Usage limit and accounting

- **Profile limit** L = 130,687 signing requests per key, counting repeats and requests that return
  no signature (Spec.lean:59-62).
- **Counter:** `KEYGEN` takes `used` (32 bits).
  - `used > L` → status `bad used-count`; no key.
  - `used ≤ L` → the key's counter is `c := used`.
- **Every `SIGN` with a valid frame, while a key is present:**
  - if `c ≥ L` → `limit`, nothing computed, `c` unchanged;
  - else **reserve first**: `c := c + 1`, then compute. The reservation stands whatever the outcome:
    success, `attempts`, or a reset before the response.
- **Not counted:** frames refused for `length` or `unknown cmd`, and `SIGN` with no key (`no key`).
  These never reach a key. Requests made while busy are not taken at all (§5.1).
- **Boundary cases, each a test:** `used` = 0, L − 1, L, L + 1, `0xFFFFFFFF`. With `used = L − 1`, one
  `SIGN` is allowed and the next is `limit`.
- **System's responsibility:**
  - persist the count across resets and power cycles;
  - update its own persistent count **before** sending a `SIGN`, and never roll it back on a lost
    response or a reset;
  - pass the persisted count at every `KEYGEN` of the same seed.
- Re-running `KEYGEN` with the same seed and a smaller `used` would reset the IP's counter. The IP
  cannot detect that. Feeding in an external count is **not** a rollback-proof guarantee of this IP;
  it is stated as the system's job.

### 5.4 Key state, re-keying, reset

**Transitions:**

| event | effect |
|---|---|
| `KEYGEN` frame taken (valid length) | the old key, cache and counter are invalidated at once; state = building |
| while building (inside the `KEYGEN` transaction) | no other request is taken (§5.1); there is no key until it completes |
| `KEYGEN` completes | state = ready with the new key; pk sent |
| `KEYGEN` fails (`bad used-count`) | state = no key; nothing of the old key remains |
| reset (any time) | state = no key; the clear gate below runs before any request is taken |

There is no path where an old seed's cache and a new seed's key are used together.

**What is kept and what is cleared:**

| kept while ready (long-term) | cleared after every request, and by reset |
|---|---|
| S, P, prf, root, the kept top-tree nodes and the surrogates, counter `c` | the sponge state, WOTS/FORS secrets, chain values, lower-tree nodes, FORS nodes, digits and counters, the signature buffer (after it has been sent, or on failure) |

- Reset clears both columns: all key material and all temporary state. Until that clear has finished,
  no byte is taken and no byte is sent.
- **Already-sent bytes cannot be recalled.** A reset during a response leaves the host with an
  incomplete frame, which it detects by `len` and by its timeout. The guarantee is that no further
  bytes of that response are sent and the transaction is dropped, not that nothing was sent.
- **Seed:** the IP does not generate seeds. Producing S securely (a TRNG or an external secure
  source) is outside the IP; tests use fixed test seeds only.

### 5.5 Host

The CPU or host only moves bytes in and out and checks results against the reference. No part of
signing or keygen is offloaded to it.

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
  - transaction controls:
    - Receive takes header and payload bytes back to back as the current request: a byte whose value
      equals a command code is still consumed as `len` or payload, never as a new `cmd`;
    - a next `cmd` sent during Compute, Respond or Clear is not taken (`ready` low) until Idle, and is
      then handled normally;
    - `busy` and `ready` follow the §5.1 table cycle by cycle, including `len = 0`;
  - error controls:
    - length and unknown cmd (with payload consumed);
    - no key: `SIGN` after reset, and after a failed `KEYGEN`;
    - the used-count boundary cases of §5.3;
    - `attempts` through the test-only cap, with no signature byte sent;
    - reset in each phase: nothing more is sent, the transaction is dropped, the clear has run, and
      the next `SIGN` answers `no key`; a reset in the middle of Respond leaves the host an incomplete
      frame (detected by `len` and its timeout);
    - output stall with data stable;
    - re-`KEYGEN` invalidating the old key.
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
| sparkle-pqc-spec (this) | this contract: pinned source, profile, interface |
| sparkle-pqc-ref (new) | reference transcription, SHAKE256 and the general sponge, imported fixtures |
| sparkle-pqc-verifier | verifier IP, first result |
| sparkle-pqc-signer | signing core on the sponge, Standard cache in BRAM |
| sparkle-pqc-keygen | keygen: Standard cache construction |
| sparkle-pqc-fit | Tang Nano 20K fit, timing gate, cycle and transfer measurements |
| sparkle-pqc-release | public write-up with measured vs. modelled numbers kept apart |
