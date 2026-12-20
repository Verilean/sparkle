# Tang Nano 20K signer: defence design and board acceptance plan

Status: plan for review, revision 3 (Issue sparkle-signer-product-plan). Revision 1 was 2e0559eb and
revision 2 was 4f2d6884; this revision follows their reviews. Nothing here is implemented yet. Base: main 5818b146.

**Scope.** The defences we build and the functional correctness we check. Cryptanalysis, key recovery
and the evaluation of side channels are **out of scope**. A working demo or a fixed cycle count is never
called tamper resistance or side-channel resistance.

## 1. The use case and the two guarantee levels

**Use case.** Sign Ethereum EIP-1559 transactions for one account. The device holds the key. The host is
an `eth_sign_tx.py`-style tool, and acceptance runs against a local chain (anvil).

The board has no display, so a button press proves only that **someone is present at the board when one
request is signed**. It is not consent to the transaction's content: the person cannot see what is
signed on the device, and a screen on a compromised host can show anything. So there are two levels,
with different guarantees:

| level | what the device guarantees against a compromised host | what it does not |
|---|---|---|
| **L1 presence-gated signing** (always) | no key or nonce output; no state readback; every signature needs one fresh button press bound to one accepted request; refusals on anomalies; rate limit | **which** transaction is signed: the host chooses the hash, so a compromised host can get an attacker's transaction signed when the user presses for what they believe is theirs |
| **L2 policy signing** (only if S3 shows it fits) | everything in L1, plus: the device builds the transaction from fields and hashes it itself, and refuses unless chain id, `to` (allowlist) and value (cap) pass; a compromised host can only get transactions inside the policy signed | content consent (no display); transactions that are inside the policy but unwanted |

If L2 does not fit the 20K, the product is **L1 only, a reduced guarantee**. That is a user decision,
D2. The plan does not fall back to L1 silently while keeping the L2 wording.

Threats:

| threat | in scope | how / limit |
|---|---|---|
| compromised host software on the UART | yes, at L1 or L2 as above | §4, §5 |
| replay of an earlier request | yes, as far as the device can tell | a press releases one signature for one accepted request (§4); account-nonce replay is the chain's job |
| noise or resets on the line or board | yes, functionally | short low pulses on RX are rejected (a pulse under half a bit, tested in #233; not a general glitch or CDC guarantee); framing/timeout rules; reset and clear rules (§5) |
| physical access (flash chip, JTAG, probing) | **no** | §3: the key is not protected against it |
| timing, power, EM side channels | **no guarantee** | #199 makes the cycle count equal for its tested inputs; recorded as a measurement only |
| bugs in our RTL or generator | partly | reference + standard vectors + anomaly controls (§6); no general proof |

## 2. What exists today (inventory at 5818b146 + open PRs)

- **Core that fits the 20K:** `signZSmallDemo` / `signCoreSmall` (EcdsaSignMsgSmall.lean,
  EcdsaSignSmallDemo.lean), with a word-serial multiplier and a 64×256 BRAM register file. The nonce
  comes from `rfc6979HW` (RFC 6979, HMAC-SHA256). Wrapper: `sign_z_uart_top.v`, which signed real
  anvil transactions earlier.
- **Key:**
  - d = 12345 is a compile-time constant (GenSignDemoSynth.lean, `demoKey`, `DEMO_KEY`). It is folded
    into `rfc6979HW` and loaded into BRAM r40 on every signature.
  - The bitstream goes to SPI flash unencrypted.
  - There is no zeroisation, and reset does not clear the BRAM.
  - `probeAddr` can address all 64 registers; only the wrapper's fixed choice limits it.
- **Host-supplied key or nonce paths:** `signSmallDemo` (k from the host), the policy signer M1/M2 and
  FIDO2 (d and k from the host), and `sign_tx.py`'s default `DEMO_NONCE`, which reuses k. None of these
  is part of the product.
- **Policy:**
  - `TxPolicy` has an allowlist and a 1 ETH cap, on the 50K-class `signCore`; there is no evidence
    that it fits the 20K.
  - M2 does not bind `to`/`value` to the hashed preimage.
  - On-chip Keccak (`signMsgDemo`) is documented as needing a larger part.
- **FIDO2:** a 50K P-256 demo with d and k from the host. The host hard-codes UP+UV; there is no
  presence logic.
- **PR #199 (constant-time signing):**
  - It makes every signature take 150,856,127 cycles on its tested inputs, about 11.2 s at 13.5 MHz.
  - Main still has a skip-if-zero ladder and an early-exit multiplier.
  - The decision is open, and pushing to the contributor's branch is not approved.
- **UART:**
  - `uartRxHW` accepted a short low pulse as a start bit; fixed in #233.
  - The hand-written RX in `sign_z_uart_top.v` has no stop-bit check and no inter-byte timeout.
- **Docs over-claim:**
  - Ch11 calls the board an "HSM in miniature" and says the "key never leaves the die".
  - PolicySignDemo.md says "a compromised host cannot make the chip sign…".
  - Ch11 gives about 0.1 s per signature, against 18.8M–112.6M cycles measured on main and 150.9M with
    #199.

## 3. Key lifecycle (decision D1)

**Board capability: what we know, and from where.**
- Nothing in the repository's flow protects the key against physical access.
  - Our build uses the open toolchain (`gowin_pack` with no security options; sign_z_demo_build.sh).
    We have not found or tested a bitstream encryption, readback lock or JTAG disable in that flow.
  - The SPI flash is an external chip.
  - JTAG is used for programming in Ch11.
- Whether the vendor tool or the GW2AR-18 offers such options is **not verified**. This plan does not
  rely on them.
- So the statement is "not implemented and not verified in the current flow", not "impossible".

**Options:**

| | A. per-device build (recommended) | B. flash provisioning | C. on-chip generation |
|---|---|---|---|
| key generated | on the build machine, with an existing library: Python `secrets` + range check 1 ≤ d < n using the curve order from the repo's reference; no own RNG | on the provisioning host, same method | needs a TRNG; none exists |
| key at rest | inside the bitstream in SPI flash | a user sector of SPI flash, read at boot | as B |
| exposed to | the build machine and its files (below), the flash chip | the provisioning host, the flash chip, the UART during provisioning | the flash chip |
| cost | small: key file input to the generator, demo-key guard, private build directory | medium: SPI flash reader, provisioning mode behind a jumper, boot load and its failure handling | large, and outside this scope (TRNG design and evaluation) |
| changeable later | yes: B can be added later; keys change by a new build | yes | — |
| if not decided | S1 and S7 stop; S0, S2, S3, S4, S6 continue with the test key | | |

**Key-derived artifacts (A and B).** With a real key, everything derived from the key is secret:
- the key file;
- the generated Lean/Verilog, which contains the key as a constant;
- yosys JSON and netlists, P&R output and the bitstream (`.fs`);
- Lake `.lake` build output for the key module;
- kjob/CI caches;
- build logs.

Rules:
1. Real-key builds run only on a private machine, in a directory outside the repository and outside
   any shared or uploaded cache. They are never run through public CI, shared kjob caches or published
   artifacts.
2. The build script refuses a real key file when it runs inside the repository tree or under CI
   (`CI` set). It prints only the public key and address, never d.
3. Public CI and all tests use the **test key** (d = 12345, named `testKey`). The product build refuses
   the test key unless `--test-key` is given, and then the bitstream reports `test-key` in `INFO`.
4. Deletion when retiring a key:
   - delete the private build directory, the key file and logs;
   - reflash the board with a test-key or blank bitstream.
   Erasing the flash chip is not guaranteed against forensic recovery.

## 4. Requests and the button (L1); policy (L2)

**Request binding.** The device holds at most one pending request:
- A SIGN frame that passes the checks of §5 is **accepted**: its hash (L1) or fields (L2) are stored in
  the request buffer, and the LEDs show "waiting".
- The press must be new: a **release** of the button is required after acceptance, then a **debounced
  press** (stable for 20 ms). A button held down while the request arrives does not count. Bounces
  shorter than 20 ms do not count.
- That one press releases signing of **that stored request only**. Any later frame cannot change the
  buffer while it is pending.
- **Cancel:** no press within 30 s, or any new SIGN frame while pending. The response is a refusal
  ("timeout" / "busy"). The buffer is invalidated and cleared, and the next request needs a new
  release-then-press.
- **Reset while pending:** the buffer is invalid after reset (§5 clear). No signature is produced.
- After a signature, the next request needs a new release-then-press. A rate limit refuses SIGN for
  1 s after a response, in addition to the signing time.

**L2 policy (only if S3 fits).** The device builds the EIP-1559 RLP from the fields (chain id, account
nonce, max fees, gas limit, to, value, empty data). It hashes the RLP with on-chip Keccak-256 and checks
the policy **on those same fields**. This closes M2's binding hole.

**Entry points per build.** Each product build is built for one level, and `INFO` reports it
(`level=L1` or `level=L2`):
- An **L1 build** accepts `SIGN_HASH` (a 32-byte hash).
- An **L2 build** accepts only `SIGN_TX` (fields → policy → on-chip hash). It refuses `SIGN_HASH` as an
  unknown command, and there is no command or input that switches it to L1 at run time.
- Hash-level signing inside an L2 build exists only in test-only core benches (JIT), never on the wire.

The public guarantee and the board acceptance (§7) are for the build that reports that level.

**Host MAC: not proposed.** Its key would live on the host we treat as compromised. It is listed so
that the choice is explicit.

## 5. Anomalies, reset and clear, debug, boot

**Refusal vs. reset/clear.** Errors and resets are handled differently. The frame contract itself
(fixed length per command, inter-byte timeout, Drain before an error response, which phases accept bytes)
is fixed in S4 as a separate protocol contract, like notes/tang20k/bitlinear-plan.md §4 for the matvec
unit.
- **Frame error** (bad checksum, length or cmd; truncated frame; inter-byte timeout): refusal after
  Drain. **No state change.** A pending request stays pending.
- **Reset** (power-up, button S1, PLL loss of lock): everything is cleared, see the next rule.

**Clear gate after every reset.**
- After reset is released, the design runs a **clear sequence** before it accepts any byte or drives
  TX. It writes zero to all secret working state (table below) and invalidates the request and
  result buffers.
- Until the clear has finished, RX bytes are dropped, TX stays idle (high), and the LEDs show "clearing".
- A reset **during** the clear restarts it from the beginning.
- This applies after every reset, not only after power-up.
- Reset is held until rPLL `LOCK` is set and a power-on counter has expired. The S1 button is
  synchronised (2 flip-flops) before it is used.

**Signature completion.**
1. The ladder finishes, and r/s are checked: zero → failure; s is normalised to low-s on the device.
2. r and s are copied into the **result buffer**, which holds public values only.
3. The **clear sequence** runs over all secret working state.
4. Only then is the response sent from the result buffer.
5. After the response, the result buffer is cleared.

**Other cases.**
- **Reset during signing, clear or waiting:** no response.
- **Reset while sending:** bytes already sent cannot be taken back. Either the response was complete
  before the reset, and it is a valid signature of the accepted request, or the host sees an
  incomplete frame. The host detects an incomplete frame by its length field and an inter-byte timeout;
  the checksum is an additional check, not the only one. In both cases the result buffer is invalid
  after the reset clear.
- **Signing failure** (r = 0 or s = 0, which happen only with negligible probability; the RFC 6979
  retry handles k): the clear sequence runs, then an error response is sent.

**Secret working state to clear** (to be completed against the RTL in S2; each entry is checked in
simulation):

| state | where |
|---|---|
| key copy r40, nonce k r42, kInv r36, z, all ladder and temporary registers | BRAM register file (all 64 entries cleared) |
| HMAC K and V, the SHA-256 message schedule and state, the retry counter | `rfc6979HW` / `hmacSha256` registers |
| multiplier partial products and carry registers, the operand latches | `wMulModWS` and the `opCtrl` scalars |
| pending request hash/fields, the RLP/Keccak state (L2) | request buffer, Keccak sponge |
| the UART RX frame buffer | protocol layer |

The key constant itself (option A) is logic, not state; it is not "cleared". The plan states that.

**Fault check (D3).** Option: verify (r, s) against the public key on the device before step 2. If it
fails, run the clear sequence and send an error.
- Cost is **not measured**. Verification needs one fixed-base scalar multiplication on G plus one on Q
  (or a combined two-scalar ladder). On this datapath that is about as long as signing again, so the
  rough estimate is 1.5–2× the signing time. S8 measures it.
- Without D3, the host verifies against the public key; the host tool already does this.

**Debug.** `probeAddr` is tied to the result buffer in the core, and there are no other debug outputs.
JTAG stays open; see §3.

**Boot and update.**
- Updates mean reflashing, which needs physical access.
- There is no secure boot and no attestation.
- `INFO` reports a build hash and `test-key`/`product-key`. These identify a build; they do not prove
  it.

**Constant time.** If #199 is in, its cycle figure is re-measured on the product build and recorded as
a measurement. Otherwise the docs say the signing time depends on the nonce.

## 6. Functional correctness and checks (before the board)

- **References:** `Secp256k1ECDSA.sign` / `signDeterministic` (Lean) and
  `scripts/crypto/secp256k1_sign_ref.py` (independent, from #199's test PR).
- **Standard vectors:** secp256k1 with SHA-256 deterministic-nonce vectors from a published set. The
  set is chosen in S6, and its source (document or project and version) and the file are pinned in the
  repo. Each vector checks k, r and s.
- **Retry path:** RFC 6979 retries only when the candidate k ≥ n or k = 0. Ordinary vectors are not
  expected to reach it, so they do not cover the retry states. S6 checks those states **functionally**:
  - with a test-only parameter that makes the range check reject the first candidate(s), compared
    against the Lean reference run with the same forced rejection;
  - plus a check that the product build has the test parameter off.
- **End to end (JIT), with the test key:**
  - INFO → SIGN → release/press → response for fixed vectors;
  - repeated requests;
  - low-s;
  - the cycle count recorded.
- **Anomaly controls, each checking the expected response and the state after it:**
  - frame errors: no state change, a pending request survives;
  - confirmation: no press (timeout), button held at acceptance, bounces, a press before the request,
    a second SIGN while pending, two requests for one press;
  - reset during clear, waiting, signing and sending: no response, then the full clear;
  - signing failure: forced in simulation, then clear followed by error;
  - requests inside the rate-limit window;
  - L2: each policy rule violated alone, and a field change that alters the hash.
- **Clear check:** after each signature, after each reset and after each failure, the simulation reads
  every entry of the clear table and checks that it is zero.
- **Proofs:** small and only where they fit, for example the policy predicate equal to its reference.
  There is no general signer correctness claim.

## 7. Board acceptance (needs the board host from the user)

1. A private build with option A (or B), pinned tools; record the bitstream sha256 privately. Fit
   report with the 13.5 MHz constraint and the timing gate. A test-key build of the same commit is the
   public record.
2. Flash to SRAM first; to SPI only after the run passes.
3. `INFO` shows the public key and address, `product-key` and the build's level.
4. Signing through the level's public entry point:
   - **L1 build:** sign 5 fixed hashes with `SIGN_HASH`; the host checks each against the public key
     and the low-s form.
   - **L2 build:** sign 5 transactions with `SIGN_TX` from fields; the host recomputes the hash from the
     same fields and checks the signature. Also send `SIGN_HASH` (expect "unknown command") and one
     transaction per policy rule that violates only that rule (expect a refusal).
   - **Both:** sign 5 anvil transactions; check that they are mined and that `ecrecover` gives the
     device address.
5. Anomalies on the real line:
   - a bad frame;
   - no press (timeout);
   - the button held at acceptance;
   - a reset during signing;
   - a request inside the rate-limit window.
   Each gives the expected result, and the device works afterwards.
6. Timing: cycles and wall time per signature, compared with simulation.
7. Record: board host, port, tool versions, test-key bitstream hash, logs, all against the commit SHA.
   The product-key bitstream hash and logs stay private.

## 8. Units (small end-to-end Issues, design review before code)

| unit | content | depends on |
|---|---|---|
| S0 docs | correct the over-claims (Ch11, PolicySignDemo.md, signing time); add the §1 level/threat tables | — (can start now) |
| S0b test-key inventory | rename `demoKey`/`DEMO_KEY` to test key; list every place the key and host-supplied d/k appear; remove `DEMO_NONCE` defaults | — (can start now) |
| S1 key | option A per D1: key generation script, key file input, refusals (in-repo/CI/test key), private build directory, `INFO` | D1 |
| S2 core hygiene | `probeAddr` tied to the result buffer; clear sequence + gate after every reset; result buffer order; clear table completed against the RTL; r/s zero refusal, low-s; PLL lock + reset sync | — |
| S3 fit probe | Keccak-256 sponge + small signer on the 20K: fit and timing only | — |
| S4 protocol | framed protocol on `uartRxHW` (#233), request buffer, release/press binding, cancel/timeout, rate limit; JIT tests with all §6 controls | S2 |
| S5 policy | L2 only: RLP build, on-chip hash, policy on the same fields | S3, D2 |
| S6 vectors | pinned published vectors, forced-retry functional check, the e2e reference | — |
| S7 board | §7 acceptance | board host, S1, S2, S4, S6; +S5 for an L2 build; +S8 if D3 = yes |
| S8 verify-on-device | only if D3 = yes: on-device verification, its failure path, and measured cost | S2, D3 |

## 9. Decisions for the user (after this revision is reviewed)

| | options | recommendation and why | guarantee/cost difference | changeable later | if undecided |
|---|---|---|---|---|---|
| D1 key | A per-device build / B flash provisioning / C on-chip generation | **A**: smallest change, no new RTL, honest about physical exposure | A and B have the same physical exposure; B adds provisioning-time UART exposure and an SPI reader; C is outside scope | yes (A → B later). If B is chosen, S1 is first re-planned for B (provisioning mode, flash layout, boot load failure) and reviewed before implementation | S1, S7 wait |
| D2 policy | try L2 (S3 decides fit) / L1 only | **try L2 first, decide after S3** | L1 does not bind the signed content; L2 binds it to the policy | yes | S5 waits; S3 runs anyway |
| D3 verify on device | yes / no (host verifies) | **no for the first product version**: the host already verifies every signature, and the cost is not measured. Revisiting it later is a new decision, based on a separate measurement unit (time of one verification on the device), not on S8 | yes adds a fault check at an estimated 1.5–2× signing time (not measured), and S7 then also waits for S8 | yes | with no decision, S7 proceeds as for D3 = no |
| #199 | (existing decision) | unchanged | only the constant-time wording in §5 depends on it | — | §5 wording stays "depends on the nonce" |
