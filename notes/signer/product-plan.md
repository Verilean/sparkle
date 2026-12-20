# Tang Nano 20K signer: defence design and board acceptance plan

Status: plan for review (Issue sparkle-signer-product-plan). Nothing here is implemented yet. Base: main
5818b146. Scope: the defences we build and the functional correctness we check. Cryptanalysis, key
recovery and side-channel evaluation are **out of scope**. A working demo or a fixed cycle count is
never called tamper resistance or side-channel resistance.

## 1. The one use case

**Sign Ethereum EIP-1559 transactions for one account. The device holds the key, and nothing is signed
without a button press on the board.** Host: `eth_sign_tx.py`-style tool, with a local chain (anvil)
for acceptance.

Threat model. Against each threat, the device:

| threat | in scope | how |
|---|---|---|
| host software is compromised and talks to the UART | **yes** | the device never outputs the key or the nonce; there is no command that reads internal state; every signature needs a fresh button press; requests are length/checksum checked and refused on any anomaly; policy (if P2 fits) |
| replay of an earlier request | **yes**, as far as the device can tell | one button press = one signature; the press is consumed by the next request, so a replayed request needs another press. Account-nonce replay is the chain's job (nonce in the signed transaction) |
| electrical noise / resets on the line or the board | **yes** (functional) | glitch-safe UART RX (#233), framing/timeout rules, reset mid-sign gives no output, working registers cleared at power-up and after each signature |
| someone with physical access (flash chip, JTAG, probing) | **no** | the board has no protected key storage; see §3. Stated as not guaranteed |
| timing, power, EM side channels | **no guarantee** | PR #199 makes the cycle count input-independent for the tested inputs; this is recorded as a measurement, not as resistance |
| a bug in our RTL or generator | partly | reference model + standard vectors + anomaly controls (§6); no general proof of the signer |

## 2. What exists today (inventory at 5818b146 + open PRs)

- **Signer core that fits the 20K:** `signZSmallDemo` / `signCoreSmall` (EcdsaSignMsgSmall.lean,
  EcdsaSignSmallDemo.lean). It uses the word-serial multiplier and a 64×256 BRAM register file, and the
  nonce comes from `rfc6979HW` (deterministic RFC 6979 over HMAC-SHA256). Wrapper: `sign_z_uart_top.v`,
  which signed real transactions on anvil earlier.
- **Key:** d = 12345, a compile-time constant in the repo (GenSignDemoSynth.lean, `demoKey`,
  `DEMO_KEY`). It is folded into the `rfc6979HW` logic and loaded into BRAM r40 on every signature. The
  bitstream goes to SPI flash unencrypted. JTAG is open. There is no zeroisation, and reset does not
  clear the BRAM. `probeAddr` can address all 64 registers; only the wrapper's fixed selection keeps it
  from reading others.
- **Host-supplied key or nonce paths:** `signSmallDemo` (k from the host); the policy signer M1/M2 and
  FIDO2 (d and k from the host); the `sign_tx.py` default `DEMO_NONCE` (reuses k). None of these can be
  part of the product.
- **Policy:**
  - `TxPolicy` has an allowlist of 4 addresses and a 1 ETH cap. Its core is the fast 50K-class
    `signCore`, with no evidence that it fits the 20K.
  - M2 does not bind `to` and `value` to the hashed preimage, so the policy can be bypassed.
  - On-chip Keccak (`signMsgDemo`) is documented as needing a larger part.
- **FIDO2:** a 50K P-256 demo with d and k from the host. There is no user-presence logic; the host
  hard-codes UP+UV. Only its frame and CBOR pieces are reusable here.
- **PR #199 (constant-time signing):**
  - What it does: the ladder always doubles and always adds (with a dummy add), and the multiplier
    always restores. The result is 150,856,127 cycles for every tested input, about 11.2 s at 13.5 MHz.
  - What main does instead: main still has a skip-if-zero ladder and an early-exit multiplier, which
    is input-dependent timing.
  - Not done: the push decision is still open, and pushing to the contributor's branch is not
    approved.
- **UART:** `uartRxHW` accepted a short glitch as a start bit (fixed in #233). The hand-written RX in
  `sign_z_uart_top.v` does not check the stop bit and has no timeout between bytes.
- **Docs over-claim.** Ch11 says "a hardware security module in miniature" and "private key never
  leaves the die". PolicySignDemo.md says "a compromised host cannot make the chip sign an
  attacker-chosen transaction". Ch11 also gives about 0.1 s per signature, while main measures 18.8M to
  112.6M cycles and #199 measures 150.9M.

## 3. Key lifecycle on this board (decision D1)

The GW2AR-18 board has no secure non-volatile storage that we can use. The SPI flash is an external chip
anyone can read. The open toolchain (apycula) has no bitstream encryption or readback lock, and we have
not verified the vendor tool's options. JTAG cannot be disabled on this board. So **against physical
access the key is not protected**, whichever option we choose below. The options differ in what
the host and the repository can see:

| option | key generated | key at rest | exposure | cost |
|---|---|---|---|---|
| **A. per-device build (recommended)** | offline, by a script from the OS CSPRNG, on the build machine; never committed | inside the bitstream in SPI flash (as today, but not in the repo) | the build machine and the flash chip; never on the UART | small: the generator reads the key from a gitignored file; the build refuses the demo key unless `--demo` is given |
| B. provisioning mode | on the host, sent once over UART with a jumper set | a user sector of SPI flash, read at boot | the provisioning host, the flash chip; needs a flash reader in RTL | medium: SPI flash controller, jumper gate, a one-time "provisioned" flag that is only a convention (flash can be rewritten) |
| C. on-chip generation | TRNG on the FPGA | as B | no host ever sees it | large: no TRNG exists; a ring-oscillator TRNG needs health tests and evaluation that are outside this scope |

Under every option:
- **Erase:** reflash with a bitstream that has no key (A) or erase the flash sector (B). Erasure of the
  flash chip is not guaranteed against forensic recovery.
- **Public key:** reported by an `INFO` command, so the host can check the key (address) it expects. It
  is computed once at power-up, or embedded at build time (A).
- **Repository:** the demo key d = 12345 stays for tests and simulations only, and its name says so.

## 4. Requests: authentication, authorisation, user confirmation (decision D2)

With no display, the device cannot show what is being signed. What the device can enforce:

1. **Button confirmation (all variants).** A signing request is accepted and then waits for a press of
   the user button (the second button; S1 stays reset). The LEDs show "waiting for confirmation". The
   wait has a timeout (30 s), and on timeout the request is refused. One press releases one signature.
   A press that arrives before the request does not count.
2. **Rate limit.** After a signature, the device refuses new requests for a fixed time (about 1 s), on
   top of the about 11 s signing time.
3. **Policy on the device (P2, only if it fits).** The device builds the EIP-1559 RLP from fields
   (chain id, account nonce, max fees, gas limit, to, value, empty data) and hashes it with an on-chip
   Keccak. It checks chain id, the `to` allowlist and the value cap on those same fields. This closes
   the M2 binding hole, but it needs Keccak-256 alongside the small signer on the 20K. **Fit is the first
   measurement (unit S3).** If Keccak does not fit, the product signs a host-supplied hash with button
   confirmation only. The docs then say: "the device cannot check what it signs; the user must check
   the transaction on the host".
4. **Host authentication (MAC).** Not proposed. A MAC key would live on the same host we treat as
   compromised, so it adds nothing against that threat. It is listed only so that the choice is
   explicit.

## 5. Anomalies, reset, debug, boot

- **Frames.** Same framing as the matvec protocol: `A5 cmd len payload sum`, a fixed length per
  command, an inter-byte timeout, and Drain before any error response. Every error is a refusal with no
  state change. Unknown commands are refused. There is no command that reads any register except
  `INFO` (version, build hash, public key) and the signature result.
- **Reset and power.**
  - The design is held in reset until the rPLL `LOCK` is set and a power-on counter has expired.
  - The reset button is synchronised (2 flip-flops).
  - At power-up, before the first command, a clear loop writes zero to all 64 BRAM registers and to
    the RFC 6979 state.
  - A reset in the middle of a signature produces no output, and the next power-up clears everything
    again.
- **After a signature.**
  - The working registers are cleared: k, kInv, z, the HMAC K and V, and the ladder registers.
  - The key register is reloaded only from the constant (option A) or the flash copy (option B).
  - The response is sent only after the clear has finished.
- **Signature checks on the device.**
  - Refuse r = 0 or s = 0. Normalise to low-s on the device, so the host does not have to.
  - Optional fault check: verify the signature on the device before sending it. This costs about one
    more scalar multiplication, which is decision D3. Otherwise the host verifies the signature against
    the public key, which the host tool already does.
- **Debug.** `probeAddr` is tied to the r/s registers in the core, not just in the wrapper. There are
  no other debug outputs. JTAG stays physically open (stated in §1).
- **Boot and update.** Updates mean reflashing over JTAG/USB with physical access. There is no secure
  boot and no attestation. `INFO` reports the build hash compiled into the bitstream. This identifies
  a build; it does not prove it, because a modified bitstream can lie.
- **Constant time.** It depends on the #199 decision. If #199 is in, the 150.9M-cycle figure is
  re-measured on the product build and recorded as a measurement. If it is not, the docs say the
  signing time depends on the nonce. Neither case is called side-channel resistance.

## 6. Functional correctness and checks (per unit, before the board)

- **Reference:** `Secp256k1ECDSA.sign` / `signDeterministic` (Lean) and
  `scripts/crypto/secp256k1_sign_ref.py` (an independent Python implementation from #199's test PR).
- **Standard vectors:**
  - RFC 6979 nonce vectors for secp256k1 with SHA-256, taken from a published vector set and pinned
    in the repo with their source named.
  - Vectors that reach the RFC 6979 retry path (k ≥ n or k = 0), so the hardware retry states run at
    least once in simulation.
- **End to end in simulation (JIT):**
  - INFO → SIGN → button → response for fixed vectors.
  - Repeated requests.
  - Low-s output.
  - The cycle count recorded.
- **Anomaly controls, each with an expected refusal and no state change:**
  - Frame errors: bad checksum, length, cmd and truncated frame.
  - Bytes sent while signing.
  - Confirmation: no button press (timeout), a press before the request, two requests after one press.
  - Reset mid-sign gives no output.
  - Requests inside the rate-limit window.
  - Policy (if P2): each rule violated alone, and a field change that alters the hash.
- **Clear check:** after a signature and after the power-up clear, the simulation reads every BRAM
  register and the RFC 6979 state and checks that they are zero.
- **Proofs:** small and only where they fit, for example the policy predicate equal to its reference.
  There is no claim of a general signer correctness theorem.

## 7. Board acceptance (needs the board host from the user)

1. Build with option A (or B), pinned tools, and record the bitstream sha256. Fit report with a 13.5
   MHz constraint and the timing gate.
2. Flash to SRAM first (not SPI) for acceptance; to SPI only after the run passes.
3. `INFO`: the public key and address match the key file.
4. Sign 5 fixed hashes and check each against the reference (r, s, low-s). Then 5 anvil transactions,
   mined, with `ecrecover` giving the device address.
5. Anomalies on the real line: a bad frame, no button (timeout), a reset during signing, a request
   inside the rate-limit window. Each gives the expected refusal, and the device works afterwards.
6. Timing: cycles per signature on the board compared with simulation, and wall time per signature.
7. Record: board host, port, tool versions, bitstream hash, logs, all against the commit SHA.

## 8. Units (each a small end-to-end Issue, design review before code)

| unit | content | needs |
|---|---|---|
| S0 docs | correct the over-claims in Ch11, PolicySignDemo.md and the signing time; add the §1 threat table | — |
| S1 key | option A (D1): key file, generator reads it, demo-key guard; `INFO` with the public key | D1 |
| S2 core hygiene | `probeAddr` tied in the core, power-up clear, clear after a signature, r/s zero refusal, low-s on chip, PLL lock + reset sync in the wrapper | — |
| S3 fit probe | Keccak-256 sponge + small signer on the 20K: fit and timing only | — |
| S4 protocol | framed protocol on `uartRxHW` (#233) + button confirmation + rate limit; JIT tests with all anomaly controls | S2 |
| S5 policy | only if S3 fits: RLP build + on-chip hash + policy on the same fields | S3, D2 |
| S6 vectors | pinned RFC 6979 vectors, a retry-path vector, the e2e reference | — |
| S7 board | §7 acceptance | board host, S1, S2, S4 (+S5) |

## 9. Decisions for the user

- **D1 key lifecycle:** A (per-device build, recommended: smallest change, honest about physical
  exposure), B (flash provisioning), or C (on-chip generation, out of scope today).
- **D2 policy:** try on-chip policy (S3 decides fit), or confirm-only signing of host hashes.
- **D3 verify-after-sign on the device:** about 2× signing time for a fault check, or verification on
  the host only.
- **#199:** the push decision stays open. This plan does not depend on it except for the
  constant-time wording in §5.
