# Chapter 11 — Running the web3 Signing Device on Real Hardware

The previous chapters took a *toy* design (a blinky) all the way to
silicon. This chapter does the same for a **real security product**: a
secp256k1 Ethereum signer whose private key never leaves the die. You'll
generate its Verilog from Sparkle Lean source, clock it with an on-chip
**PLL**, flash it to a **Tang Nano 20K**, sign an Ethereum transaction
hash from your PC over UART, and finally **broadcast a real transfer to a
local Ethereum node** (§11.8) — watching the balance move on-chain and
`ecrecover` land on the chip's own address.

This is the **on-chip-key** signer (`IP/Crypto/EcdsaSignMsgDemo.lean`,
`signZDemo`): the key `d` is baked into the bitstream, the ECDSA nonce `k`
is derived **on-chip** via RFC-6979, and the only thing that crosses the
wire is the 32-byte transaction hash `z`. A compromised host learns
neither `d` nor `k`; and because `k` never leaves the die, it cannot back
`d` out of a signature (`d = (s·k − z)·r⁻¹`). Its policy-enforcing sibling
— PolicySignDemo, which adds an on-chip allowlist + cap — is in
[`docs/ip-catalog/PolicySignDemo.md`](../../ip-catalog/PolicySignDemo.md)
(§11.10).

Everything below was run on real hardware: a Tang Nano 20K (Gowin
GW2A-18) signing two live transfers on a local `anvil` node.

For the **leanSPHINCS** post-quantum signer, jump to §11.10. You can
check its reference vectors without a board or an Ethereum node.

## 11.1 What the device does

`signZDemo` is a hardware security module in miniature:

- Bakes a secp256k1 private key `d` into the bitstream (the demo uses
  `d = 12345`, address `0xeb4665750b1382df4aebf49e04b429aaac4d9929`).
- Receives a 32-byte hash `z` over UART.
- Derives the nonce **on-chip**: `k = RFC-6979(d, z)`, an HMAC-SHA-256 K/V
  state machine (`IP/Crypto/Rfc6979HW.lean`) driving one on-chip SHA-256.
- Computes `(r, s)` with the on-chip secp256k1 signer — a bit-serial
  modular ALU with a **16-bit word-serial multiplier** (shifts + a 17-bit
  adder, *no DSP*) sequenced by microcode over a BRAM register file
  (`IP/Crypto/EcdsaSignSmall.lean`).
- Returns `r‖s` over UART.

The private key never travels the wire, and the nonce never leaves the
chip — the two properties a "blind" software signer can't give you.

```mermaid
flowchart LR
  host["host (PC)<br/>ttyUSB1"]
  subgraph fpga["Tang Nano 20K · GW2A-18 · rPLL 27→13.5 MHz (global clock)"]
    rx["UART RX"]
    key[("d = 12345<br/>baked, never on the wire")]
    rfc["RFC-6979 (on-chip)<br/>HMAC-SHA-256 K/V"]
    sign["secp256k1 signer<br/>· 16-bit word-serial multiplier (no DSP)<br/>· bit-serial modular add/sub ALU<br/>· BRAM register file + microcode FSM"]
    tx["UART TX"]
  end
  host -- "z (32 B)" --> rx
  rx -- "z" --> rfc
  key --> rfc
  rfc -- "k (never leaves the die)" --> sign
  sign -- "r‖s" --> tx
  tx -- "A5 5A 01 | r | s" --> host
```

```lean
import Sparkle
import Sparkle.Compiler.Elab
import IP.Crypto.EcdsaSignMsgDemo

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.IP.Crypto.EcdsaSignMsgDemo

namespace Notebooks.Ch11

```
## 11.2 Generate the Verilog

The Sparkle top is `signZDemo (uartRx) (bitDiv) : DemoOut`, exposing
`uartTx` and `signDone`. As in the blinky chapter, project the output you
route to a pin and hand it to `#synthesizeVerilog`:

```lean
-- The signer is a deep FSM stack (RFC-6979/SHA-256 + secp256k1 signer);
-- give the elaborator room.
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

def signZTx
    (uartRx : Signal defaultDomain Bool)
    (bitDiv : Signal defaultDomain (BitVec 16)) :
    Signal defaultDomain Bool :=
  (signZDemo uartRx bitDiv).uartTx

#synthesizeVerilog signZTx

```
`lake build` on this chapter runs that elaboration and prints
`-- Verilog successfully generated!`. For the FPGA flow we use the
**hierarchical** emitter (smaller; keeps the sub-modules as separate
Verilog modules), driven by a small script:

```bash
lake env lean fpga/tangNano20k/build/GenSignZDemoSynth.lean
# → writes fpga/tangNano20k/build/sign_z_demo.v (UART RX/TX, SHA-256, HMAC,
#   RFC-6979, the regfile + 16-bit word-serial multiplier, the ladder /
#   opctrl / signctrl engines, and the signing core signZSmallDemo).
```

The core we instantiate on the board is
`Sparkle_IP_Crypto_EcdsaSignMsgSmall_signZSmallDemo`, whose parallel
interface is `(_gen_start, _gen_z[255:0], clk, rst) → (rOut[255:0],
sOut[255:0], done)` — the board wrapper feeds it `z` from its own UART RX
and streams `r‖s` back from its own UART TX (§11.4).

## 11.3 Clock it with an rPLL — not fabric logic

On the small Gowin parts you **must** generate the core clock with the
PLL primitive. Two natural-looking alternatives both fail on the GW2A-18:

- Clocking the core straight off the 27 MHz crystal pin explodes the
  wide-mux mapping (~69 % LUT4, unroutable on this dense design).
- A ÷2 clock made from a fabric flip-flop and buffered through a `BUFG`
  is **dead** — an LED probe on that clock never toggles, so the core
  never runs and the UART only spits noise.

A Gowin **`rPLL`** (27 → 13.5 MHz) fixes both: its output is a genuine
global clock, *and* the netlist packs ~49 % LUT4 (0 hold violations,
Fmax ≫ 13.5 MHz). The board wrapper
(`fpga/tangNano20k/sign_z_uart_top.v`) instantiates it:

```verilog
wire clk_div, pll_lock;
rPLL #(.FCLKIN("27.0"), .IDIV_SEL(1), .FBDIV_SEL(0), .ODIV_SEL(64),  // 27*1/2 = 13.5 MHz
       .CLKFB_SEL("internal"), /* … */)
  pll (.CLKOUT(clk_div), .LOCK(pll_lock), .CLKIN(clk), .CLKFB(1'b0), /* … */);
// bit_div = 13.5 MHz / 115200 − 1 = 116
```

(The larger GW5A parts close timing straight off the crystal, so the
50K/PolicySignDemo wrapper skips the PLL — but on the 20K, use it.)

## 11.4 The framed UART protocol

Give the device a **framed request → response with a status byte** from
the start — don't stream raw bytes and make the host guess boundaries
(§11.9 explains why). The board wrapper's UART front-end speaks:

```
request :  z            (32 bytes, big-endian)
response:  A5 5A         (2-byte sync marker)
           01            (status: 01 = signature ready; reserve EE = error)
           r  (32 bytes) s (32 bytes)
```

The device signs on receiving 32 bytes and then repeats the 67-byte
response frame; the host syncs on `A5 5A`, checks the status, and reads
`r‖s`. `fpga/tangNano20k/sign_z_uart_top.v` emits the frame;
`host/sign_z/sign_z.py` parses it.

One UART byte, at the bit level (115200 8N1; 1 bit-time = 13.5 MHz /
115200 = 117 `clk_div` cycles):

```
              │◀── 117 clk_div cyc ──▶│
       ‾‾‾‾‾‾‾╲                       ╱‾‾‾‾ … 8 data, LSB-first … ‾‾╲       ╱‾‾‾‾‾   idle
  line        ╲_______________________╱                             ╲_____╱   (mark=1)
              start bit (0)            D0  D1  D2 … D7               stop(1)
```

And one whole transaction — request, on-chip sign, framed response — on a
cycle time-line (`clk_div` = 13.5 MHz):

```
              32 z-bytes in           on-chip sign                 framed frames out
  uart_rx  ─┤▤▤▤ 32 bytes ▤▤▤├───────────────────────────────────────────────── idle
  bytecnt   0 1 2 … 31 →0                                                          0
  start_p   ▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁█▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁  (1 cyc @ byte 32)
                           │◀─ ~1.3M clk_div cyc  (RFC-6979 + ECDSA ≈ 0.1 s) ─▶│
  have      ▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁▁███████████████
  uart_tx   idle ──────────────────────────────────────────── ┤A5 5A 01 r s├┤A5…├
```

## 11.5 Pin constraints

`fpga/tangNano20k/sign_z_uart.cst` maps the 27 MHz `clk` (pin 4), the
`rst` button (pin 88), `uart_rx_line`/`uart_tx` (pins 70/69, wired to the
on-board BL616 bridge), and six user LEDs (pins 15–20; the wrapper blinks
a heartbeat on three and lights the other three when a signature is
ready — a handy "is the clock alive / did it sign" probe).

## 11.6 Synthesize, place-and-route, flash

Same open-source Gowin flow as the other Tang Nano demos. The signer core
is dense, so use the flat ABC9 packing (as `sign_z_uart` does):

```bash
cd fpga/tangNano20k
yosys -p "read_verilog -sv sign_z_uart_top.v; read_verilog -sv build/sign_z_demo.v; \
          synth_gowin -top sign_z_uart_top -run :map_luts; \
          read_verilog -icells -lib -specify +/abc9_model.v; abc9 -maxlut 8; \
          synth_gowin -top sign_z_uart_top -run map_cells:; \
          write_json build/sign_z_uart.json"
nextpnr-himbaechel --device GW2AR-LV18QN88C8/I7 --vopt family=GW2A-18C \
    --vopt cst=sign_z_uart.cst --json build/sign_z_uart.json --write build/sign_z_uart_pnr.json
gowin_pack -d GW2A-18C -o build/sign_z_uart.fs build/sign_z_uart_pnr.json

# Flash to SPI flash (-f) so the design is PERSISTENT — see §11.9.
openFPGALoader -f -b tangnano20k build/sign_z_uart.fs
```

(Routing is slow on this arithmetic-dense design — the himbaechel router
grinds down the last congestion over many minutes — but it closes at
~49 % LUT4 with 0 hold violations.)

## 11.7 Sign a hash from the host

`host/sign_z/sign_z.py` is dependency-free (pure-Python secp256k1 + raw
`termios`), so `--selftest` checks the crypto with no board:

```bash
python3 host/sign_z/sign_z.py --selftest         # pubkey + a sample signature
python3 host/sign_z/sign_z.py --port /dev/ttyUSB1 --z 123456789
# → sends z, reads the framed r‖s, prints "signature verifies against Q = 12345·G : YES ✓"
```

The FPGA UART is the **interface-1** node — `/dev/ttyUSB1`, *not*
`ttyUSB0` (that's JTAG; opening it as a serial port wedges JTAG). The
driver handles the two on-board-bridge quirks for you (§11.9): it pulses
DTR/RTS to enable host→FPGA, and reads on a fresh fd after the write.

## 11.8 Broadcast a real transfer to a local node (anvil)

`host/sign_z/eth_sign_tx.py` builds a canonical EIP-1559 transfer **from
the signer's address**, gets `(r,s)` from the FPGA over UART, normalizes
to low-`s` (EIP-2), recovers the y-parity, assembles the signed raw
transaction, and broadcasts it over JSON-RPC — **zero dependencies**
beyond stdlib (`urllib`; no `web3`).

```
  host (eth_sign_tx.py)          FPGA signer               anvil (local node)
  ─────────────────────          ───────────               ──────────────────
  build EIP-1559 tx
  z = keccak256(0x02‖rlp([…]))
        │  z (32 bytes)  ──────▶  RX assembles z
        │                         RFC-6979 k + ECDSA sign   (~0.1 s on-chip)
        │  ◀── [A5 5A|01|r|s] ──  TX streams the framed r‖s
  low-s normalize (EIP-2)
  recover y-parity
  assemble signed raw tx
        │  eth_sendRawTransaction ──────────────────────▶   mine block
        │  ◀───────────────── receipt {status: 0x1} ────────
  assert ecrecover(z,r,s) == 0xeb46…4d9929   (the baked key's address) ✓
```

```bash
# start a local chain (chainId 31337)
anvil                 # (nix: `nix-shell -p foundry --run anvil`)

# fund the FPGA signer's address from a pre-funded anvil account
cast send --private-key 0xac09…bacb478… 0xeb4665750b1382df4aebf49e04b429aaac4d9929 --value 100ether

# the FPGA signs a real EIP-1559 tx hash and broadcasts the transfer
python3 host/sign_z/eth_sign_tx.py --port /dev/ttyUSB1 \
    --to 0x70997970C51812dc3A010C7d01b50e0d17dc79C8 --value 1000000000000000000
```

Output — a real transaction, signed on the chip, mined, funds moved:

```
from      0xeb4665750b1382df4aebf49e04b429aaac4d9929   ← the FPGA (d=12345)
z         0x9b6d55a5…256c8731        keccak256(0x02‖rlp([…]))
signature: from the FPGA (over UART)
r         0x8bce3d8d…4a5ac30f
s         0x67d73d9f…527ab1f9
y_parity  1   (ecrecover → 0xeb46…4d9929 ✓)
broadcast tx 0xc7d826d8…802c5edf
receipt status 0x1
recipient 10001.0000 → 10002.0000 ETH  (+1.0)
```

`ecrecover` returning the baked key's address is the whole point: the
signature that moved on-chain funds was produced by the physical chip,
from a key that never left it. To run the pipeline **without a board**,
swap `--port …` for `--ref` — it signs with the same RFC-6979 in pure
Python, byte-for-byte identical to the chip (verified against the chip's
signature for `z = 123456789`).

## 11.9 Field notes: bringing the 20K up on real silicon

Simulation never shows these; each cost real time on the bench.

- **Generate the core clock with the rPLL** (§11.3). A fabric-÷2 → BUFG
  clock is dead on the GW2A-18; crystal-direct won't route.
- **Talk to the right node, and pulse DTR/RTS.** The Sipeed BL616 exposes
  interface 0 = JTAG and interface 1 = the FPGA UART (`ttyUSB0`/`ttyUSB1`
  on the 20K). Use the UART node only. The bridge forwards **host→FPGA**
  only after DTR/RTS are *pulsed* through a few transitions — a static
  level doesn't enable it.
- **You can't read while a write is in flight.** The FTDI channel
  withholds read bytes until the write drains — write the request on one
  fd, **close it**, then read on a fresh fd.
- **Flash to SPI, expect to re-plug.** SRAM config is volatile and every
  `openFPGALoader` run churns USB; use `-f` (SPI) so the design survives,
  and after heavy JTAG use a physical re-plug is the only reliable
  recovery. (`host/sign_z/sign_z.py` bakes the DTR/RTS pulse, the
  two-fd write/read, and retries in — full-entropy `z` may need a couple
  of tries.)

## 11.10 How do we check a leanSPHINCS signer?

Suppose you have room for one hash engine on a small FPGA. Can seven
clients take turns using it and still produce exactly the expected
signature, even when they have to wait?

Sparkle's **leanSPHINCS** experiment tests that question with a
post-quantum signature scheme. In a cold run, the generated RTL built
the expected public key from a seed, emitted **6,772 matching bytes**,
and passed verification. This was an Icarus Verilog simulation. The
board demonstration in §§11.1–11.9 uses a separate ECDSA circuit.

### Follow one test vector

The starting point is Ethereum's
[Lean specification](https://github.com/ethereum/lean-sphincs/blob/8cc0d76056d9a102bb08fd245d96bb08e77b3e0a/formal/Scheme/Spec.lean)
and its [official tests](https://github.com/ethereum/lean-sphincs/blob/8cc0d76056d9a102bb08fd245d96bb08e77b3e0a/formal/Tests/Spec.lean).
Use the Standard test vector with 32 seed bytes `80 … 9f` and 40 message
bytes `a0 … c7` (hex, inclusive). These are public test inputs. The
profile fixes `b = bDig = 10`, `h = 5` and `nT = 17`.

| Check | What must agree? | What would a failure tell us? |
|---|---|---|
| Upstream vector → Sparkle reference | The [pure Lean implementation](../../../IP/PQC/LeanSphincs.lean) regenerates the 40-byte public key and every signature byte in the [committed vector](../../../Tests/PQC/LeanSphincsRef.lean). | Check the reference port and profile before debugging hardware. |
| Reference → generated RTL | The [testbench](../../../scripts/pqc/rtl_sim/tb_signer.sv) supplies the seed and message. It compares the public key and the accepted output stream against the expected bytes. | A missing, duplicated or reordered byte breaks the comparison. |
| Captured RTL output → verifier | [SignerRef](../../../Tests/PQC/SignerRef.lean) calls `verify pk m got` with the reference public key, original message and bytes captured from RTL. | The reference verifier must accept what the circuit actually emitted. |

Why check both equality and verification? Verification asks whether the
signature is valid for this message and key. Equality also checks the
exact choice of bytes for this reproducible example. As a negative
control, the [Foundry vector test](../../../Tests/PQC/FoundryVectors.lean)
requires the Lean verifier to accept ten upstream signatures and reject
each one after its last bit is flipped.

### Read the stream like a test engineer

Count a byte only when `outValid` and `outReady` are both high. A stalled
cycle must not consume a second copy of the byte. Use the first mismatch
offset in the table to find which part of the signer to inspect.

| Zero-based offsets | Bytes | Source |
|---|---:|---|
| 0–19 | 20 | Randomizer R |
| 20–3759 | 3,740 | FORS signature |
| 3760–4663 | 904 | Hypertree layer 0 |
| 4664–5567 | 904 | Hypertree layer 1 |
| 5568–6771 | 1,204 | Hypertree layer 2 |

For example, a first mismatch at byte 3760 points to the handoff from
FORS to layer 0. Check the layer's input and the copy address before
assuming the hash computation is wrong.

### Reproduce the checks

From the repository root, run the two reference tests used in CI.
The optional third command also recomputes the full key pair and
signature in Lean and takes longer.

```bash
lake exe pqc-leansphincs-ref-test
lake exe pqc-foundry-vectors-test
lake exe pqc-leansphincs-ref-test full
```

For the full hardware run, install Icarus Verilog (`iverilog` and
`vvp`). The following commands select the shared design explicitly.
Allow several hours. The recorded run took about 11 hours of simulator
time on the host.

```bash
lake build IP.PQC.SignerTopHWSharedAllKept3Tm Sparkle.Compiler.Elab
lake env lean Tests/PQC/SignerTopHWSharedAllKept3TmVerilog.lean
out=$(mktemp -d)
scripts/pqc/rtl_sim/run_signer.sh "$out" --lake lake --profile \
  --sv /tmp/pqc_signer_sharedallk3tm_profile.sv
cat "$out/verify.log"
cmp "$out/ref/exp.hex" "$out/got.hex"
```

The [runner](../../../scripts/pqc/rtl_sim/run_signer.sh) generates
`ref/exp.hex` and captures `got.hex`. Look for a matching public key,
`RESULT PASS` with zero mismatches in `sim.log`, and **both** equality
and verification reported as `true` in `verify.log`. The recorded cold
run used 124,941,045 key-generation cycles and 18,500,164 signing
cycles through the last byte. The [recorded bench revision](https://github.com/Verilean/sparkle/commit/9ee549632fc6328c27fca50fb08320c3db961c81)
used `KLIM=600000000 LIM=300000000`, now the profile defaults.
For that run, `sha256sum` of each **hex text file** (one byte per line)
gave the same digest, `853aa473e5b377784d5fb4df71a675d415468564c352096635f1389728d6f8a1`.
An exact match makes `cmp` exit successfully without printing anything.

### How fast could the FPGA sign this message?

Divide the RTL cycle count by the clock frequency. At the design
target of 13.5 MHz, the estimate for signing is
`18,500,164 / 13,500,000 = 1.370 seconds`. This covers the sign command
through acceptance of byte 6,772 with no output stalls. It excludes
key generation, host transfers and the subsequent memory sweep.
Other messages may require a different number of signing attempts.

| Clock assumption | Key generation | Signing |
| --- | ---: | ---: |
| 13.50 MHz design target | 9.255 s | 1,370.4 ms |
| 68.64 MHz estimated maximum, seed 4 | 1.820 s | 269.5 ms |
| 76.41 MHz estimated maximum, seed 1 | 1.635 s | 242.1 ms |
| 80.17 MHz estimated maximum, seed 3 | 1.558 s | 230.8 ms |

These are projections for one vector. The three higher frequencies
come from [post-route timing estimates, §12.3](../../../notes/pqc/shared-sponge.md).
Running at those clocks requires a new clock configuration, timing
checks and board measurements. Even at 80.17 MHz, a **100 ms signing
target** allows 8,017,000 cycles. This run takes 2.31 times that budget.

For context, [Project Eleven](https://research.projecteleven.com/articles/leansphincs-overview)
projects about 21 seconds for a pruned leanSPHINCS signature on a Ledger
Nano S+ from measured Keccak permutation times. A speedup claim would
require end-to-end measurements with matching parameters and inputs.

### What would the next hardware milestone establish?

The [shared signer](../../../IP/PQC/SignerTopHWSharedAllKept3Tm.lean)
does key generation and signing in hardware. The host supplies inputs
and checks results. Sharing one narrow Keccak engine lets us target a
Tang Nano 20K. In [five placement and routing runs](../../../notes/pqc/shared-sponge.md)
with different tool seeds, three routed successfully. These tool seeds
control placement and are unrelated to the signer's key seed.

The [Lean proof](../../../IP/PQC/Proof/SigOutAll.lean) asks a different
question from the single-vector test. Under a common hash-service
contract, compatible input histories and matching output readiness,
it relates the shared top to a model with dedicated engines. For
corresponding completed runs with the stated layer conditions and
`nTIn = 17`, `hIn = 5`, it shows that the accepted bytes equal the
dedicated model's buffer. It assumes completion and leaves the hash
function abstract. The [proof inventory](../../../notes/pqc/proof-inventory.md)
tracks the remaining links to the upstream specification and Verilog.

The next step for a funded prototype is to replay this same vector
on the board, publish the captured bytes and measure key-generation
and signing latency at the actual clock rate. That would let anyone
compare a physical device with the same public reference used here.

## 11.11 Where to go next

- [`docs/ip-catalog/EcdsaSignDemo.md`](../../ip-catalog/EcdsaSignDemo.md)
  — the on-chip-key signer's protocol and the RFC-6979 / signer internals.
- [`docs/ip-catalog/PolicySignDemo.md`](../../ip-catalog/PolicySignDemo.md)
  — the **policy-enforcing** sibling: an on-chip allowlist + cap sliced
  from the very bytes it hashes, so a compromised host can't make the chip
  sign an attacker-chosen transfer ("clear signing"). Runs on the larger
  Tang Nano 50K (GW5A-60), which closes timing straight off the crystal.
- [`docs/ip-catalog/Fido2Demo.md`](../../ip-catalog/Fido2Demo.md) — the
  same device-top pattern applied to a **FIDO2 security key** (P-256,
  CTAPHID) for Google / GitHub login.
- Chapter 6/7 — prove properties of the field arithmetic the signer
  computes over (`IP/Crypto/Proof/P256FieldTheorems.lean`).

```lean
end Notebooks.Ch11
```
