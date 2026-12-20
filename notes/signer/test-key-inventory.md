# Signer keys and nonces at the current head: inventory (S0b)

Status: inventory at the head of PR #235 (after the S0b changes). notes/signer/product-plan.md §2
is the earlier survey of main 5818b146 (old names `demoKey`, `DEMO_KEY`, `DEMO_NONCE`) and stays as
history. Kinds:
- **public test constant**: a fixed value in the repository; never secret.
- **host input**: the host sends it over the wire, per request; demo-only.
- **test fixture**: a value in a test or driver.

| file / symbol | kind | use |
|---|---|---|
| `IP/Crypto/EcdsaSignMsgSmall.lean` `testKey` (d = 12345) | public test constant | baked into `rfc6979HW` and the signing core of `signZSmallDemo` / `signZDemo` (Ch11 board) |
| `fpga/tangNano20k/build/GenSignDemoSynth.lean` literal `12345` | public test constant (separate copy) | key argument of `signSmallDemo` for the k-from-host board bitstream |
| `host/sign_z/sign_z.py` `TEST_KEY` | public test constant | host checks each signature against `TEST_KEY·G`; its offline self-check also uses fixed k/z |
| `host/sign_z/eth_sign_tx.py` `TEST_KEY` | public test constant | host derives the device's address and checks `ecrecover` |
| `Tests/Drivers/SignZSmallJIT.lean`, `SignZDemoJIT.lean`, `SignMsgSmallJIT.lean`, `SignMsgDemoJIT.lean` `dKey` (12345) | test fixture | expected signature = `signDeterministic dKey z` for the baked-key cores |
| `Tests/Drivers/SignDemoJIT.lean` `dKey` (12345) | test fixture | expected signature of the host-k demo `signSmallDemo` |
| `host/policy_signer/sign_tx.py` `ANVIL_KEY1` | public test constant (anvil's published account #1) | default `--key` of the policy signer's `--send` path; sent over the wire |
| `IP/Crypto/EcdsaSignSmallDemo.lean` `signSmallDemo` | host input k (d baked from its argument) | the host sends k ‖ z |
| `IP/Crypto/PolicySignDemo.lean` (M1), `PolicySignDemoM2.lean` (M2) | host input d and k | the host sends d, k and the fields every request |
| `IP/USB/Fido2Demo.lean` | host input d and k | the host sends d and k in the 133-byte frame |
| `IP/Crypto/EcdsaSignDemo.lean` (50K) | host input d, k, z | the host sends d ‖ k ‖ z |
| `host/policy_signer/sign_tx.py --nonce` | host input k, **required** since S0b | no default; a reused k reveals d |

Not in the table: numbers 12345 elsewhere in the repository (field-arithmetic tests, ports, LCG
seeds). They are unrelated to signing keys and are not renamed.
