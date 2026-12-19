# Tang Nano 20K ternary matrix–vector unit: inventory and design contract

Status: design for review (Issue sparkle-tang20k-bitlinear-plan, milestone sparkle-tang20k-bitlinear).
Base: main 5818b146. Paths below are on main.

Goal: a PC sends a 64×64 ternary weight matrix and a 64-element signed 8-bit vector over UART; the
Tang Nano 20K computes `y = W·x`; the PC reads `y`, compares with an independent reference, repeats with
new inputs and new weights, and records transfer time, compute cycles, resources and timing after place
and route. Out of scope at first: CUDA compatibility, a full LLM, SDRAM.

## 1. Inventory

### 1.1 Reusable, implemented and tested

| piece | where | what it is | tests |
|---|---|---|---|
| ternary code | `IP/BitNet/Types.lean` `decodeTernary` (L38) | 2-bit code `00=-1, 01=0, 10=+1, 11=0` | via BitLinear tests |
| time-multiplexed BitLinear | `IP/BitNet/BitLinear/TimeMux.lean` `bitLinearTimeMux` (L26) | one MAC per cycle; weights in a RAM written by a port; IDLE/ACCUM/DONE; `done` = phase 2 | `timemux-sim-test` (3 cases, dim 4), `golden-compare-test` (vs combinational) in IP Tests |
| combinational BitLinear | `IP/BitNet/SignalHelpers.lean`, `BitLinear/Dynamic.lean` | reference circuits | Tests/BitNet/TestBitLinear.lean |
| UART | `IP/Net/UART.lean` `uartTxHW` (L108), `uartRxHW` (L221) | 8-N-1, LSB first, `bitDiv` = cycles per bit − 1, RX samples mid-bit, framing-error recovery | `uart-test`, `uart-hw-jit-test`, `uart-rx-framing-error-hw-jit-test`, `uart-hw-jit-harness-test` |
| sync-read memory | `Signal.memory` (Sparkle/Core/Signal.lean L523), board-proven as `regFile` in `IP/Crypto/EcdsaSignSmall.lean` L318 (64×256, `@[hardware_module]`) | 1-cycle read latency, maps to BSRAM | signer tests, board |
| 20K board flow | `fpga/tangNano20k/sign_z_*`, Ch11 L191–205 | rPLL 27→13.5 MHz, yosys `synth_gowin` + `abc9 -maxlut 8`, `nextpnr-himbaechel --device GW2AR-LV18QN88C8/I7`, `gowin_pack -d GW2A-18C`, `openFPGALoader -b tangnano20k [-f]`; pins clk 4, rst 88, UART RX 70 / TX 69 (BL616 bridge) | ran on the board (signer, PR #101) |
| host serial recipe | `host/sign_z/sign_z.py` | raw termios 115200 8N1; DTR/RTS pulsed `(1,1),(0,0),(1,0),(0,1),(1,1)` before host→FPGA works; FPGA UART is `/dev/ttyUSB1`, `ttyUSB0` is JTAG | board |

### 1.2 Exists but does not fit as is

- `bitLinearTimeMux`: the weight RAM is `memoryComboRead` (asynchronous read, likely LUT RAM, not BSRAM);
  the accumulator is 32-bit and wraps; activations are a 32-bit port, not a stored vector; one output
  per run (one row). Reuse its FSM shape and decode, not the module.
- The signer's UART on the board is hand-written Verilog, not `uartRxHW`/`uartTxHW`. The Sparkle UART
  blocks are tested in simulation only; they have not run on the 20K.
- Host→FPGA multi-byte transfer through the BL616 bridge was **flaky** in the signer work (single bytes
  reliable, 32-byte sends sometimes lost). Weight upload is 1 KiB, so this is the main risk (§4.3).
- No weight-loading protocol over UART exists; no BitNet design for the Tang Nano exists.

### 1.3 Estimates only (not inherited)

U280 figures (docs/ip-catalog/BitNet_FPGA_Status.md L92–110, Parallel.lean L16) are estimates for
another part and clock. Nothing from them is used. Tang Nano numbers in this milestone come from
yosys/nextpnr reports and board runs at the recorded SHA.

## 2. Arithmetic contract

- `W[i][j] ∈ {−1, 0, +1}`, i, j ∈ 0..63, code as `decodeTernary`; code `11` is rejected by the host
  tool and, if it reaches the device, decodes to 0 (same as the existing decoder and the reference).
- `x[j]`: signed 8-bit two's complement, −128..127.
- `y[i] = Σ_j W[i][j] · x[j]` over the integers. Each term lies in [−128, 128] (−1 · −128 = +128,
  +1 · −128 = −128), so y[i] ∈ [−8192, 8192]. +8192 does not fit in signed 14-bit (max 8191) and needs
  15 bits; **y is a signed 16-bit value** and the accumulator is 16-bit. Sign extension 8→16 before add/subtract. No overflow is possible (to be proved, §5).
- Output order: y[0..63], little-endian 16-bit two's complement.

## 3. Hardware contract

- Clock: rPLL 13.5 MHz as in the signer (known to route); a higher clock only after measurement.
- Storage: weights 4096 × 2 bit = 8 Kib in one `Signal.memory` (sync read, expected BSRAM); x 64 × 8;
  y 64 × 16 (registers or a small memory; decided by fit).
- Compute: one MAC per cycle, row-major: for each i, acc := 0; for j: acc ± sx[j]; store y[i].
  Cycle count of one run = 4096 MACs + per-row overhead + start/finish, fixed and reported by the
  device (a cycle counter latched at done). Parallel lanes only after the 1-MAC version is on the board.
- State: `weightsValid` (cleared by reset, set by a complete weight load), `busy` while computing.
- Reset: power-on reset counter + the reset button (pin 88) clear `weightsValid` and the state machine.

## 4. Host protocol (UART 115200 8-N-1)

### 4.1 Frames

Host → device: `0xA5 cmd len_lo len_hi payload[len] sum` with `sum` = 8-bit sum of cmd, len bytes and
payload. Device → host: `0x5A status cmd len_lo len_hi payload[len] sum`.

| cmd | payload | device action | response payload |
|---|---|---|---|
| `0x01` ID | – | – | magic, version, rows, cols |
| `0x02` LOAD_W chunk | offset (2 B, in bytes) + up to 64 B of codes (4 codes per byte, LSB first, row-major) | write the chunk; after the last byte of the matrix set `weightsValid` | bytes received so far |
| `0x03` RUN | 64 B x | store x, compute, return y | 128 B y, then 4 B cycle count |
| `0x04` READ_Y | – | – | 128 B y of the last run |

Status: `0x00` ok, `0x01` bad checksum, `0x02` bad length/offset, `0x03` unknown cmd, `0x04` no weights
(RUN before a complete LOAD_W), `0x05` busy. A frame with an error changes no state. Bytes received while
`busy` are answered with `busy` after the run (no queueing). A new LOAD_W at any idle time replaces the
weights; later RUNs use the new ones. `weightsValid` is cleared at the first chunk of a new load and set
again when the last chunk arrives, so a half-loaded matrix is never used.

### 4.2 Timing to report

- transfer: host wall time for LOAD_W (1 KiB + framing) and for each RUN (64 B out, 133 B back);
  at 115200 8-N-1 that is about 90 ms and 17 ms of line time — dominant over compute;
- compute: the device cycle count (expected about 4096 + overhead cycles, ≈ 0.3 ms at 13.5 MHz).

### 4.3 Link risk and the first board step

Chunked writes with a per-chunk acknowledgement keep each write short and let the host read only after
its write finished (the FTDI/BL616 recipe in §1.1). The first board issue is a link test alone (echo
frames of 1–64 bytes, error rate over a few thousand frames). If it is not reliable, the decision is
between a lower baud rate, smaller chunks, or an external USB-UART on two free pins; that choice is
brought to the user with the measurements.

## 5. Reference, tests and proof boundary

- **Lean spec** `matvecSpec : (Fin 64 → Fin 64 → Tern) → (Fin 64 → Int) → Fin 64 → Int` and an
  executable reference on `Int`.
- **Host reference**: an independent Python integer implementation (no numpy) used by the board script.
- **Tests (simulation, CI)**: the core against the spec for fixed vectors (all zero; all +1 with x=127;
  all −1 with x=−128 → +8192; alternating signs; code 11; identity-like patterns; random seeds),
  repeated runs, weight change between runs, RUN without weights; the protocol layer driven by a
  simulated UART bit stream from the same host encoder logic (Lean side), with bad checksum, bad
  length, unknown command and busy.
- **Proofs planned (small, per unit)**: the accumulator bound (no overflow in 16 bits for any W, x);
  the core's result after a run equals `matvecSpec` (a `Signal`-level theorem for the core, if it fits
  the unit; otherwise stated as not proved).
- **Not covered by proof**: the UART bit timing, the generated Verilog text, yosys/nextpnr, the rPLL,
  the BL616 bridge and the board. These are covered by simulation and board runs only, recorded with SHA,
  bitstream hash, tool versions and logs.

## 6. Board access and tools (status at writing)

- mkvs-macpro has no `/dev/ttyUSB*` and no yosys/nextpnr/gowin_pack/openFPGALoader on PATH. The signer
  work ran with the board on USB and the tools from nix. **Which host the board is attached to is a
  question for the user**; no flashing until the connection and the target are confirmed.
- Tools are to be pinned in the repository (a nix shell or flake for yosys, nextpnr-himbaechel with the
  Gowin database, gowin_pack/apicula, openFPGALoader) so the reproduction steps name exact versions.

## 7. Split into issues (each ends in something checkable)

1. **core**: Lean spec + reference; 64×64 core with `Signal.memory` weights, 16-bit accumulator, cycle
   counter; simulation tests vs spec; the bound theorem. (No board.)
2. **protocol**: frame parser/encoder on `uartRxHW`/`uartTxHW`, `weightsValid`/`busy`/status; simulated
   bit-stream tests including errors; Python host tool + independent Python reference (unit-tested
   against the Lean reference on shared vectors).
3. **fit**: top wrapper (rPLL, pins, reset), pinned tools, synthesis + place and route on a build host:
   LUT/FF/BSRAM, Fmax, 0 hold violations; Verilator run of the top with the host encoder.
4. **board link** (needs the board): link test of §4.3; decision if unreliable.
5. **board end to end** (needs the board): weights + repeated runs + weight change, compare every y with
   the Python reference, record transfer and compute times, SHA, bitstream hash, tool versions, logs.
6. **docs**: reproduction guide for a third party and the guarantee boundary (§5).

Order: 1 and 2 in parallel; 3 after 1–2; 4 can start as soon as the board host is known (a minimal echo
bitstream does not need 1–3); 5 after 3 and 4; 6 last.
