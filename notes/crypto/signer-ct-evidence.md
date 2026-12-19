# Small signer, constant-time change (PR #199): what is checked where

Status: work note for the review of PR #199 (Issue sparkle-pr199-review).

## Checked in the repository, reproducible

| check | command | where it runs | what it establishes |
|---|---|---|---|
| multiplier | `lake exe mul-mod-ws-timing-hw-jit-test` | IP Tests, crypto-hw group (every PR) | 28 products mod p and mod n are correct and take the same number of cycles; bounded wait, plus a control without `start` |
| whole signature | `lake exe sign-core-small-e2e-jit [count]` | `.github/workflows/signer-e2e.yml`, manual and weekly; log uploaded as `signer-e2e-<sha>` | `signCoreSmall` returns the expected (r, s) on four fixed public vectors, and the four runs take the same number of cycles; bounded wait |
| expected signatures | `python3 -I scripts/crypto/secp256k1_sign_ref.py` | the same workflow (printed into the artifact) | the constants in the test come from an independent pure-Python reference; the test also checks them against the Lean `Secp256k1ECDSA.sign` |
| ALU units | `lake exe ecdsa-sign-small-sim`, `ecdsa-sign-small-jit` | IP Tests | the bignum ALU only; they do not run a signature |

The cycle-count checks cover the listed inputs only. They are not a proof that every input takes the
same time, and they say nothing about power or electromagnetic leakage.

## Reported in the PR description, not re-run here

- Board runs on a Tang Nano 20K (24 signatures varying d, k, z at 150,856,127 cycles; 12 with the
  on-chip RFC 6979 nonce at 150,857,616), and a Verilator run of `signDemoTop`.
- The bitstream, the host-side script that read the cycle counter, and the logs of those runs are not
  in the repository. To make them reproducible: commit the measurement script (or name the existing one
  and its options), the source SHA the bitstream was built from, the tool versions, and the log, e.g.
  under this directory.
