# Tang Nano 20K ternary matrix–vector unit: inventory and design contract

Status: design frozen at 71c8e3f6 (reviewer), with two wording fixes; revision 3 after reviews of 2e85247d and cb19d6b5 (Issue
sparkle-tang20k-bitlinear-plan, milestone sparkle-tang20k-bitlinear). §2 was accepted; §3 and §4 are
revised.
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
  reliable, 32-byte sends sometimes lost). Weight upload is 1 KiB, so this is the main risk (§4.5).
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
- **Spec over codes.** The spec takes the 2-bit codes, not ternary values:
  `decode : Fin 4 → Int`, `0 ↦ −1, 1 ↦ 0, 2 ↦ +1, 3 ↦ 0`, and `x : Fin 64 → Int` with the premise
  `−128 ≤ x[j] ≤ 127` (the device receives bytes, so every x it sees satisfies it). For codes in
  {0, 1, 2} this is the ternary product; code 3 is the extension "decodes to 0", stated once in the
  spec, the Python reference and the device. The host tool refuses to send code 3; a test sends it
  anyway to check the extension.

## 3. Hardware contract

- Clock: rPLL 13.5 MHz as in the signer (known to route); a higher clock only after measurement.
- Storage:
  - weights: 1024 × 8 bit, one byte = 4 codes (code of column `4q + r` in bits `2r+1..2r`), row-major
    (row i, bytes 16i .. 16i+15), one `Signal.memory` with synchronous read. Whether it lands in BSRAM
    is a result of the fit step, not assumed here;
  - x: 64 × 8 bit, written by RUN, read combinationally (registers or LUT RAM, decided by fit);
  - y: 64 × 16 bit; a 66-byte receive buffer for one frame payload (§4.2).
- Compute, one MAC per cycle, row-major, sync-read RAM pipelined one ahead. With `m = 64i + j` the MAC
  index (0 ≤ m < 4096) and `c` the cycle after the compute start:

  | cycle | RAM address issued | RAM data valid | accumulator update | y write |
  |---|---|---|---|---|
  | c = 0 | byte ⌊0/4⌋ | – | – | – |
  | c = m + 1, 0 ≤ m < 4095 | byte ⌊(m+1)/4⌋ | byte ⌊m/4⌋ | j = 0: acc := t(m); else acc := acc + t(m) | – |
  | c = m + 1 with j = 63 | (as above) | | acc + t(m) is the row result | y[i] := acc + t(m) at the same edge |
  | c = 4096 | – | byte 1023 | last MAC (row 63) | y[63] |
  | c = 4097 | – | – | – | done, cycle counter latched |

  `t(m) = decode(code(m)) · sext16(x[j])`, computed as add, subtract or keep. Starting each row with
  `acc := t(m)` instead of clearing first keeps one MAC per cycle across row boundaries. So a run takes
  4097 cycles from the compute start to `done` (to be confirmed by simulation; the device reports its
  own count).
- State: `weightsValid`, `loadNext` (next expected offset, or "no load in progress"), `resultValid`.
  - reset (power-on counter or the button, pin 88): `weightsValid := 0`, no load in progress,
    `resultValid := 0`, the protocol in Hunt (§4.2);
  - a LOAD_W at offset 0 starts a load: `weightsValid := 0`, `resultValid := 0`;
  - the last chunk of a load (offset 960 accepted, so 1024 bytes in order): `weightsValid := 1`;
  - a RUN that completes: `resultValid := 1`.

## 4. Host protocol (UART 115200 8-N-1)

### 4.1 Frames

Host → device: `A5 cmd len_lo len_hi payload[len] sum`; device → host: `5A status cmd len_lo len_hi
payload[len] sum`. In both, `sum` is the 8-bit sum of every byte between the first byte and `sum`
itself (`cmd` or `status cmd`, the two length bytes, the payload); `sum` is not included. Payloads are not escaped: `A5` and `5A` may appear inside a
payload; frames are delimited by the length (§4.2).

| cmd | request payload | device action (only if the frame is valid, §4.2) | response payload |
|---|---|---|---|
| `01` ID | 0 B | none | 6 B: magic `B1 7A`, version, rows 64, cols 64, chunk size 64 |
| `02` LOAD_W | 66 B: offset (2 B LE, a multiple of 64, < 1024) + 64 B codes | see §4.3 | 2 B: the next expected offset after this frame (`FFFF` = no load in progress) |
| `03` RUN | 64 B: x[0..63] as signed bytes | needs `weightsValid`; store x, compute, store y | 132 B: y (128 B), cycle count (4 B LE) |
| `04` READ_Y | 0 B | needs `resultValid` | 132 B: y and cycle count of the last completed RUN |

Status: `00` ok, `01` bad checksum, `02` bad length (not the fixed length of the command), `03` bad
offset (§4.3), `04` unknown cmd, `05` no weights, `06` no result. Checks run in this order and the first
failing one decides the status: unknown cmd (cmd not 01–04), bad length, bad checksum, bad offset, no
weights / no result. For every status other than `00` the
response payload is empty except for LOAD_W, which always returns the next expected offset.

Sizes on the line: RUN = 69 B out + 138 B back; LOAD_W = 71 B out + 8 B back per chunk, 16 chunks;
ID = 5 B out + 12 B back.

### 4.2 Receiving, one transaction at a time

The device handles one transaction at a time: **Receive → Check → Execute → Send → Receive**.

- **Receive (Hunt/Collect).** In Hunt every byte other than `A5` is dropped. After `A5` it reads cmd and
  the two length bytes. If cmd is unknown, or the length is not the fixed length of cmd (so never more
  than 66), the frame is refused at once: the device collects nothing more and goes to *Drain*. Otherwise
  it collects the payload into the 66-byte receive buffer and `sum` into a separate register (a running
  sum is compared with it); nothing else is written while receiving.
- **Timeout.** If no byte arrives for 2 ms (27,000 cycles; about 23 byte times) in the middle of a frame,
  the partial frame is dropped silently and the device returns to Hunt.
- **Check.** checksum, offset and preconditions are checked on the buffer (cmd and length were checked
  on arrival), in the order of §4.1. On any error nothing in weights, x, y, `weightsValid`, `loadNext` or
  `resultValid` changes, and the device goes to *Drain*.
- **Drain (error path only).** The device waits until the line has been idle for 2 ms, measured from the
  last received byte, dropping anything that arrives, then sends the error response. So the rest of a
  corrupted or oversized frame is consumed before the answer, and the answer comes only on a quiet line.
- **Execute.** Only on the success path: weights/x/y and the flags are written (a chunk commit is 64
  writes; a RUN is the compute of §3).
- **Send.** The response frame is sent in full. **When the last byte of any response has been sent, the
  device is in Hunt**, on the success and the error path alike.
- **Bytes received during Check, Execute and Send are dropped** (no queue, no answer). The host sends one
  frame and waits for its response before sending the next; it may send the next frame as soon as the
  response is complete, including right after an error response. If its own timeout (e.g. 1 s) expires
  without a response, it waits 2 ms of silence and resends; RUN and READ_Y are safe to repeat, LOAD_W is
  made safe by §4.3.
- A RUN response is sent once; a repeated RUN computes again (same x, same weights → same y).

### 4.3 Weight upload: order and completeness

- A load is a sequence of 16 chunks at offsets 0, 64, …, 960, in this order.
- Offset 0 always starts a new load (also in the middle of another one): `weightsValid := 0`,
  `resultValid := 0`, the chunk is committed, `loadNext := 64`.
- A chunk at offset `o ≠ 0` is committed only if a load is in progress and `o = loadNext`; then
  `loadNext := o + 64`, and when `o = 960` the load ends: `weightsValid := 1`, `loadNext := none`.
- Any other offset (a gap, a jump ahead, a repeated chunk, or `o ≠ 0` with no load in progress) is
  answered with `bad offset`, nothing is written, and the response carries `loadNext`.
- Host rule:
  - send chunk `o`; on `ok` for `o = 960` the load is complete (the response carries `FFFF` because no
    load is in progress any more); on `ok` for `o < 960` continue with the returned offset;
  - on `bad offset` with a returned offset `< 1024`, continue from it (a lost acknowledgement: the
    repeated chunk is refused and the host moves on);
  - on `bad offset` with `FFFF` (no load in progress) or any other error, restart from offset 0.
  - The acknowledgement of chunk 960 can be lost: the host resends 960, gets `bad offset` + `FFFF` and
    restarts the whole load from offset 0. That is correct (the weights were already valid; the restart
    invalidates them and loads them again), only slower.
- So `weightsValid = 1` exactly when the 16 chunks of one load were committed in order since the last
  offset-0 chunk; a reset, a new offset-0 chunk or an incomplete load never validates old or partial
  weights.

### 4.4 Timing to report

- transfer: host wall time of a full LOAD_W (16 × (71 + 8) B, about 110 ms of line time at 11,520 B/s)
  and of a RUN (207 B, about 18 ms);
- compute: the device cycle count (expected 4097, about 0.3 ms at 13.5 MHz).

### 4.5 Link risk and the first board step

Chunked writes with a per-chunk acknowledgement keep each write short and let the host read only after
its write finished (the FTDI/BL616 recipe in §1.1). The first board issue is a link test alone (echo
frames of 1–64 bytes, error rate over a few thousand frames). If it is not reliable, the decision is
between a lower baud rate, smaller chunks, or an external USB-UART on two free pins; that choice is
brought to the user with the measurements.

## 5. Reference, tests and proof boundary

- **Lean spec** `matvecSpec : (Fin 64 → Fin 64 → Fin 4) → (Fin 64 → Int) → Fin 64 → Int` (codes and
  `decode` of §2), an executable reference on `Int`, and a lemma that for codes in {0, 1, 2} it is the
  ternary product.
- **Host reference**: an independent Python integer implementation (no numpy) used by the board script.
- **Tests (simulation, CI)**:
  - core vs spec: all zero; all +1 with x = −128 (−8192) and x = 127; all −1 with x = −128 (+8192);
    alternating signs; code 3; identity-like patterns; seeded random matrices; the cycle count;
  - protocol, driven by a simulated UART bit stream: every status code, one case each, with the check
    order of §4.1; a bad frame leaves weights, x,
    y and the three flags unchanged; truncated frame + timeout + resync; `A5` inside a payload;
  - upload: in-order load validates (`ok` at 960 ends it); a gap, a jump ahead, a repeated chunk (lost
    acknowledgement), a lost acknowledgement of chunk 960 (resend → `bad offset` + `FFFF` → full reload),
    a restart at offset 0 in the middle, RUN in the middle of a load (`no weights`), reset in the middle
    — none validates old or partial weights;
  - error recovery: right after a `bad checksum`, `bad offset`, `bad length` and `unknown cmd` response,
    a correct frame sent at once is accepted; an oversized length is drained (Drain, then `bad length`); a truncated frame is dropped
    silently after the 2 ms timeout and the device is back in Hunt;
  - transactions: bytes sent during compute/send are dropped and do not corrupt the response; a RUN
    response is sent once; READ_Y before any RUN, after reset and after a new load gives `no result`;
    repeated RUNs and a weight change between RUNs.
- **Proofs planned (small, per unit)**: the accumulator bound (no overflow in 16 bits for any W, x);
  the core's result after a run equals `matvecSpec` (a `Signal`-level theorem for the core, if it fits
  the unit; otherwise stated as not proved).
- **Status after the core unit (PR #231)**: proved only the integer bound, `psum_bound` / `row_bound` /
  `psum_fits16` in `IP/Tang20K/MatVecSpec.lean` (every partial sum of a row fits in 16 bits for any W
  and any x in -128..127). The core's result is checked against `matvecSpec` by JIT simulation tests
  (`tang20k-matvec-core-test`, 15 cases) only; there is no `Signal`-level theorem that the core equals
  `matvecSpec`, and none for the protocol layer.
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

1. **core**: Lean spec + reference; 64×64 core with the byte-wide sync-read weight memory, 16-bit
   accumulator, cycle counter, the cycle table of §3; simulation tests vs spec; the bound theorem.
   (No board.)
2. **protocol**: frame parser/encoder on `uartRxHW`/`uartTxHW`, `weightsValid`/`loadNext`/`resultValid`, the internal transaction state (Receive/Check/Execute/Drain/Send; there is no busy status on the wire), status; simulated
   bit-stream tests including errors; Python host tool + independent Python reference (unit-tested
   against the Lean reference on shared vectors).
3. **fit**: top wrapper (rPLL, pins, reset), pinned tools, synthesis + place and route on a build host:
   LUT/FF/BSRAM, Fmax, 0 hold violations; Verilator run of the top with the host encoder.
4. **board link** (needs the board): link test of §4.5; decision if unreliable.
5. **board end to end** (needs the board): weights + repeated runs + weight change, compare every y with
   the Python reference, record transfer and compute times, SHA, bitstream hash, tool versions, logs.
6. **docs**: reproduction guide for a third party and the guarantee boundary (§5).

Order: 1 and 2 in parallel; 3 after 1–2; 4 can start as soon as the board host is known (a minimal echo
bitstream does not need 1–3); 5 after 3 and 4; 6 last.
