# Signer product: decisions D1–D3 for the user

Plan: notes/signer/product-plan.md, approved by the reviewer as a plan at 2a141193. This file collects
the three decisions that plan leaves to the user. Nothing below is implemented. No real key exists yet.
Approval of the plan is not approval of the implementation, of the board acceptance, or of any tamper
resistance.

## Background in three lines

- The goal is to turn the Tang Nano 20K ECDSA demo into a signer for one Ethereum account. It defends
  against a **compromised host on the serial line**; it does not defend against **someone holding the
  board**.
- Today the key is the constant d = 12345, written in the repository and in the bitstream. Several
  demo paths take the key or the nonce from the host.
- Signing needs a button press on the board. The board has no display, so a press proves that someone
  is present, not that they agree with the content.

## D1: where the key comes from

| | A. per-device build (**recommended**) | B. load into flash once | C. generate on the chip |
|---|---|---|---|
| how | a script on a private machine makes d (Python `secrets`, range-checked); the build bakes it into that board's bitstream | the host sends d once in a provisioning mode (jumper); it is stored in SPI flash | the FPGA makes d itself |
| who can see d | that machine's private build directory (key file, generated Verilog, netlist, bitstream, logs) and the flash chip | the provisioning host, the UART during provisioning, the flash chip | the flash chip |
| what the user sees | a new bitstream per board/key; changing the key = new build | one bitstream for all boards; a provisioning step per board | — |
| new work | small: S1 (key input, refusals, private build) | medium: S1 re-planned for B (flash reader, provisioning mode, boot load errors) | large: needs a random-number generator that does not exist; outside the current scope |
| physical attacker | not protected (any option) | not protected | not protected |
| reversible | yes, B can come later | yes | — |

- **Why A:** it adds the least new hardware, and it is honest that the key sits in flash. Public CI and
  all tests keep using a separate test key.
- **If undecided:** S1 (key) and S7 (board acceptance) wait. Docs fixes, core hygiene (clearing
  secrets, reset handling), the fit probe, the protocol and the test vectors continue with the test key.

## D2: does the device check *what* it signs?

| | try L2 first (**recommended**) | L1 only |
|---|---|---|
| guarantee against a compromised host | L2: the device builds the transaction from fields and hashes it itself. It signs only transactions within the policy: chain id, allowed `to` addresses, value cap | L1: the host chooses the hash. A press can sign an attacker's transaction if the host shows the user something else |
| depends on | Keccak-256 fitting next to the signer on the 20K; unit S3 measures this first | — |
| new work | S3 (fit probe), then S5 (transaction build + policy) | none beyond the common units |
| if Keccak does not fit | **comes back to you**: accept L1 (a reduced guarantee), or a larger board | — |
| reversible | yes | yes (L2 can be added later) |

- **Why "try L2 first":** L1 alone cannot stop a compromised host from getting a chosen transaction
  signed. S3 is cheap and settles whether L2 is possible.
- **If undecided:** S3 still runs (measurement only); S5 waits.

## D3: should the device verify each signature before sending it?

| | no (**recommended for the first version**) | yes |
|---|---|---|
| what it adds | — (the host tool already verifies every signature against the public key) | an on-device check that catches a computation fault before the signature leaves the device |
| cost | none | not measured; estimated 1.5–2× signing time. Signing is already about 11 s with #199, so it would be about 17–22 s per signature |
| new work | none | S8 (on-device verify, its failure path, cost measurement); board acceptance then also waits for S8 |
| reversible | yes: a later, separate decision based on its own measurement | yes |

- **If undecided:** work proceeds as for "no". That is a proposed default, not your approval; it is
  recorded as undecided until you choose.

## Not decided here

- **PR #199:** pushing to the external branch stays unapproved. It changes only the constant-time
  wording of the plan.
- The real-key build, the board run and every implementation unit (S1, S2, S4–S8) get their own
  reviews.
