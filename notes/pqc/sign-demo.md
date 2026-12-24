# PQC hardware signer: public test-key demo (Issue sparkle-pqc-release)

Labels: **measured** = a tool or simulation result of this tree; **estimate** = arithmetic. The VERIFY-only
place-and-route of `fit-report.md` is NOT signer fit and is never used as such here.

## 1. Synthesis of the signer top alone (step 1)

Input: `signerProfile` (official profile b = bDig = 10, h = 5, nT = 17 tied), generated Verilog from
`Tests/PQC/SignerTopHWVerilog.lean` at head 91999b51; the generated Verilog sha256 is
`d621965bbb18cd6df98111459b4f2f0bb9a8c406727b06cbc84dc730b335cae9` (equal to the one of the Icarus run in signer-plan.md section 12).
Flow: the pinned flake `fpga/tangNano20k/nix` (nixos-25.11 lock, yosys 0.55, nextpnr 0.9, apycula 0.28),
`yosys -p "read_verilog -sv F; synth_gowin -top signerProfile -json s.json"` (3 min 36 s, 8.9 GB peak).

**Measured** (yosys cell statistics, flattened; the generator inlines every unit, so there is no per-unit
breakdown, only the totals):

| resource | signer top | GW2AR-18 | ratio |
|---|---|---|---|
| LUT1+2+3+4 | 77,556 (4,129 + 9,074 + 16,886 + 47,467) | 20,736 | 3.74x |
| ALU (carry) cells | 1,065 | (in the same slices) | |
| MUX2_LUT5/6/7/8 | 28,676 (25,663 + 2,130 + 632 + 251) | (wide-mux resources of the slices) | |
| flip-flops (DFF*) | 32,496 | 15,552 | 2.09x |
| BSRAM (DPB 42 + DPX9B 5) | 47 | 46 | 1.02x |
| DSP | 0 | 48 | |

**It does not fit**: LUT4 misses by 3.7x (about 56,800 LUT over), FF by 2.1x (about 16,900 over), BSRAM by one block.
This is a yosys logic count; no placement or routing was run (nothing to route on a device this far over).

Top contributors (**estimate**, arithmetic from `fit-report.md` measured wrappers, not a breakdown of this netlist):
the top has seven Keccak-f sponges (keygen 1, digest 1, FORS 1, layer 4). A baseline sponge + core was measured
at about 10.8k LUT, 3.3k FF (fit-report), so seven are about 75k LUT and 23k FF, i.e. nearly all of the 77.6k LUT
and 70 % of the FF. The rest (about 3k LUT) is the sequencers and byte feeders.

The same netlist with the full board top (`pqc_sign_top`: PLL, reset gate, UART RX/TX, SIGN frame, signer), the pinned
flow with `-nowidelut` (as `pqc_build.sh`), **measured**: LUT1/2/3/4 66 + 6,198 + 49,204 + 16,302 = 71,770, ALU 1,167,
flip-flops 32,655, BSRAM 47 (DPB 42 + DPX9B 5), no MUX2 cells (they are mapped to LUTs by `-nowidelut`). Same conclusion:
3.46x the LUTs and 2.1x the FFs of the device, one BSRAM over. No nextpnr run and **no bitstream** was made: there is no
fit, so a place-and-route number would be meaningless (the VERIFY-only top of `fit-report.md` needed 12.4k LUT and its
core alone did not route in 60 min at 31 %; this top is 3.5 to 3.7 times the device).

### What it would take to fit (estimate, arithmetic; NOT done)

- Share the seven sponges as one (time-multiplexed, one request port per unit). The signer top's sequencer already
  runs the units one after another (digest, FORS, layers); only keygen/layer 2 and the layer's four internal sponges
  overlap in design, not in time. With one narrow sponge (measured alone: sponge + narrow core 9,895 LUT, 5,082 FF,
  routed at 96.77 MHz in `fit-report.md`) plus the sequencers (about 3k LUT, estimate from the difference above) the
  top would be about 13k LUT (63 %), about 8k FF; cost per permutation about 1.6x (narrow, estimate).
- BSRAM 47 must go to 46 or below: `signer-plan.md` section 2 names the 3 x 16,384 kept depth (-8 BSRAM, estimate).
- Why it was not done here: each unit calls its own `spongeHW` inside the generated Lean (`scripts/pqc/gen_*_hw.py`);
  sharing needs a request/response port on every unit and a mux in the top, i.e. a combinational loop through the
  sponge that the Signal DSL expresses only through registers (the keygen read loop of `signer-plan.md` section 12
  needed one extra register). That is a redesign of five generators plus a re-run of every JIT test (6 to 9 min each)
  and the whole-signature RTL run (about 33 min warm, about 4.3 h cold), not a local change; it was not attempted inside
  the plan expiry (2026-12-25) and no algorithm or profile change was made.

## 2. Demo top (step 2)

Branch merged with `origin/pqc/io-boundary-top` (PR #255, normal merge, no conflict; **its review is open: the board
top, reset gate, UART RX start re-check and the checker are used as under test, not as passed gates**).

- `fpga/tangNano20k/pqc_sign_frame.v` (hand-written Verilog; the verifier's frame is Sparkle-generated, this one is
  not) around the generated `signerProfile`; `fpga/tangNano20k/pqc_sign_top.v` is `pqc_top.v` with this frame (same PLL,
  reset gate, LOCK gating, RX re-check). Constraints `pqc_sign.cst` (copy of `pqc.cst`).
- Frame (contract 5.1: `cmd || len(2,BE) || payload` / `status || len(2,BE) || payload`):
  `0x02` KEYGEN with len 0 -> status 0, len 40, public key P || root (runs the keygen once, about 75.3 M cycles, **estimate**
  5.6 s at 13.5 MHz from the measured cycles; later calls return the key at once); `0x03` SIGN len 40 -> status 0, len 6,772,
  signature, **only after the whole signature exists in the signer** (commit before output); wrong len -> status 1,
  unknown cmd -> 2, SIGN without key -> 3, signer attempt cap -> 5. A request is not accepted until the previous response
  has been sent and the signer's buffer sweep (8,192 cycles) is done: the host must wait for the whole response.
  This KEYGEN differs from contract 5.1 (len 36 with seed and used-count): here the seed is not on the wire.
- **Seed: fixed in the bitstream** (chosen over loading once over UART: no secret ever crosses the serial line, no
  state to lose, and the key is public by construction). It is the synthetic test seed `80 81 .. 9f` of the repository
  tests (a constant in `pqc_sign_frame.v`), loaded into the signer through its own `loadEn` before keygen and before
  each sign. **TEST KEY ONLY: the seed is public; signatures made with it prove nothing.** Never exposed: seed, prf,
  WOTS/FORS secrets, chain values, sponge state have no output or read path; the outputs are the response bytes (public
  key, and the signature after commit) and LEDs (busy, phase). Not done: the usage counter / limit of contract 5.3 (the
  demo key is public), sweeping of the unit-internal memories and the kept memory (`signer-plan.md` section 5/12: gated,
  not swept), the reset sweep covers the signature buffer only.
- **Structural check** (measured): `io_boundary.py` on the synthesised `pqc_sign_top` netlist with
  `fpga/tangNano20k/io/pqc_sign_top.spec.json`: C1 (uart_rx_line IBUF -> DFFS -> DFFS), C2 (uart_tx from a DFFSE), C5 (all
  flip-flops on clk_div, one asynchronous pin `rst`) and C6 (async-assert reset, gate proved) PASS. Structure only, not a
  CDC or timing analysis; the checker's own review (PR #239) is open.

### Whole-top RTL test (Icarus 12.0, pinned flake; `scripts/pqc/rtl_sim/run_sign_top.sh`, `tb_sign_top.sv`)

Serial line at 17 clk_div cycles per bit (BITDIV 16, the board uses 116), the real PLL stub, reset gate (DBN 135,000, LKN
255), generated UART RX/TX, `pqc_sign_frame`, `signerProfile` (sha256 `d621965b...cae9`).

- **Error frames, measured (stub signer, 1.6 s)**: unknown cmd 7 -> `02 00 00`; SIGN with len 3 -> `01 00 00`; KEYGEN len 1
  -> `01 00 00`; KEYGEN len 0 -> `00 00 28` + the 40 key bytes in order; TX framing errors 0. (Stub signer only: this
  test shows the frame logic, not the signer.)
- **Warm whole-top run, measured** (kept memory loaded from the independent Python reference `kept_image.py` by
  `$readmemh`, the key-valid and keygen-b registers forced: a backdoor, the keygen is NOT run; so the key read-out registers
  are zero in this run and the signature is verified against the reference key, `--verify-pk`): message `a0..c7` (the official
  vector's 40 bytes) in over the UART frame, **6,772 signature bytes out over the UART frame, equal to the committed official
  signature (0 differences)**, signature sha256 `ba6a3600fd495fcedbe0bcaeb2a898e100b58449974a0050ad6b8a3a5875ca5d`
  (of the raw bytes), `sign_demo.py` pure-Python verifier: **ACCEPT**. Cycles: SIGN request
  sent at 158,468, response complete at 13,136,102 (12.98 M cycles including 6,775 response bytes at 170 cycles per byte over
  the serial line, i.e. about 11.8 M signer cycles as in `signer-plan.md` section 12, plus 1.15 M serial); busy low 8,033
  cycles after the last byte (the buffer sweep). Wall time 2,174 s (36 min). 0 TX framing errors.
- **Controls, measured**: the Python verifier rejects the official signature with one bit flipped at 7 positions, a changed
  message and a changed key (`--selftest`); `sign_demo.py --sim` against a runner that replays the captured response with
  one bit flipped in the signature exits 1 with REJECT (positions 3000 and 6800 of the response), with a flipped status
  byte exits 1.

## 3. Host script (step 3): `scripts/pqc/sign_demo.py`

`python3 -I`, stdlib only, serial through `termios` (115200 8N1, raw, no flow control), same frame. It sends KEYGEN (len 0) to
read the public key, then SIGN with the 40-byte message, and verifies the 6,772 bytes with a **pure-Python verifier written
for this demo**: the repository had the Lean verifier (`pqc-signer-ref verify`) and a Python reference of the keygen
(`rtl_sim/pqc_ref.py`: Keccak, adrs, `th`, secrets), but **no Python verifier**, so `verify` in the script is a port of
`verify` of `IP/PQC/LeanSphincs.lean` (digest, FORS root from the opening, three WOTS+C layers, root compare) on the
independent Keccak of `pqc_ref.py`. Checked (measured): accepts the committed official vector (`pqc-signer-ref official`),
rejects one flipped bit at 7 positions, a changed message and a changed key. It is not a proof of equivalence with the
upstream spec; the Lean `pqc-signer-ref verify` result on the same bytes was also recorded in `signer-plan.md` section 12.

```
python3 -I scripts/pqc/sign_demo.py --selftest DIR                         # DIR from: kjob lake exe pqc-signer-ref official DIR
python3 -I scripts/pqc/sign_demo.py --port /dev/cu.usbserial-XXXX --text "hello"      # needs a bitstream that fits: NONE exists
python3 -I scripts/pqc/sign_demo.py --sim scripts/pqc/rtl_sim/run_sign_top.sh --msg-hex <80 hex chars> [--verify-pk HEX]
```

`--text S` signs `SHAKE256(S)[:40]` (the profile signs a 40-byte message). Exit status 0 only if the signature verifies against
the key the device returned (and `--expect-pk`, if given, matches). `--sim RUNNER` calls `RUNNER REQ.hex RESP.hex` with
both frames in one request; `run_sign_top.sh` is that runner for the Icarus whole-top bench (environment variables
`SIGN_GEN` generated Verilog dir, `SIGN_WORK`, optional `SIGN_WARM` kept image).
The serial path was **not run against any device** (none was used); it was only exercised against the simulated frame
through the same `exchange` interface by the `--sim` runs. Serial timing is an assumption: KEYGEN timeout 60 s (estimate
5.6 s keygen at 13.5 MHz), SIGN timeout 120 s (estimate 0.9 s compute plus 0.6 s serial at 115200).

## 4. Place and route and bitstream (step 4)

**Not done: the signer does not fit** (section 1). No nextpnr run, no Fmax, no bitstream, no sha256. Therefore there is no
flashing command to give; the two lines below are what the repository flow would be **if** a fitting top existed and are not
tested for this design: `openFPGALoader -b tangnano20k <bitstream>.fs` (SRAM) or `... -f <bitstream>.fs` (flash), with the
Mac script above. Nothing was flashed.

## 5. Reproduction (simulation only)

```
# generated Verilog (kjob lake; files are written outside the source tree: /tmp/pqc_signer_profile.sv, build/pqc_uart_*.v)
kjob lake build Tests.PQC.SignerTopHWVerilog Tests.PQC.PqcBoardVerilog
kjob lake env lean Tests/PQC/SignerTopHWVerilog.lean ; kjob lake env lean Tests/PQC/PqcBoardVerilog.lean
# reference files and the warm kept image
kjob lake exe pqc-signer-ref official DIR ; python3 -I scripts/pqc/rtl_sim/kept_image.py GEN/kept.hex DIR/seed.hex
# whole top, warm (about 36 min on one core) and cold (keygen inside, about 4.3 h)
SIGN_GEN=GEN SIGN_WORK=W SIGN_WARM=GEN/kept.hex nix develop path:fpga/tangNano20k/nix -c \
  python3 -I scripts/pqc/sign_demo.py --sim scripts/pqc/rtl_sim/run_sign_top.sh --msg-hex $(tr -d '\n' < DIR/msg.hex) --verify-pk $(tr -d '\n' < DIR/pk.hex)
# synthesis and structure check
yosys -p "read_verilog -sv GEN/pqc_uart_rx.v GEN/pqc_uart_tx.v GEN/pqc_signer_profile.sv; read_verilog -sv fpga/tangNano20k/pqc_sign_frame.v fpga/tangNano20k/pqc_sign_top.v; synth_gowin -nowidelut -top pqc_sign_top -json top.json"
python3 -I scripts/fpga/io_boundary.py top.json fpga/tangNano20k/io/pqc_sign_top.spec.json
```
(`GEN` holds `pqc_signer_profile.sv`, `pqc_uart_rx.v`, `pqc_uart_tx.v`; `nix develop path:fpga/tangNano20k/nix` gives yosys 0.55,
nextpnr 0.9, apycula 0.28, openFPGALoader 1.0.0 and Icarus 12.0.)

## 6. Unconfirmed / not done

- **Fit: no.** 3.5 to 3.7x the LUTs, 2.1x the FFs, one BSRAM over. A sponge-sharing redesign is estimated at about 13k LUT but
  is unbuilt, untested and its routing (the baseline core alone did not route in 60 min; the narrow sponge did) is unknown.
- **No hardware run of any kind**: no place-and-route, Fmax, bitstream, flashing, serial transfer, board timing. The
  serial `termios` path of `sign_demo.py` and the UART at 115200 on the board are untested; the bench ran the line at 17
  cycles per bit, not 117.
- The frame layer is hand-written Verilog, not Sparkle-generated, and is checked by RTL simulation only (no JIT test).
- The review of PR #255 (reset gate, RX re-check, checker) is open; the merge keeps its state as is.
- The warm run uses a simulation backdoor for the kept memory and key-valid; the cold run (keygen inside the same simulation)
  is section 7.
- No usage counter (contract 5.3), no sweep of unit-internal or kept memories, no timing/side-channel claim. Test key only.
- Speed numbers above are cycle counts from simulation; 13.5 MHz seconds are arithmetic, not a measurement.

## 7. Cold whole-top run (measured)

Same bench and Verilog, **no backdoor**: the first frame (KEYGEN, len 0) runs the real keygen of the built-in seed inside the
simulation, then the SIGN frame follows in the same simulation (`sign_demo.py --sim ... --expect-pk <reference key>`). Result:
the public key read out over the frame **equals the reference key** `4b634383...48c4e48` (the key of the independent Python
keygen, `--expect-pk`); the KEYGEN response is complete at cycle 75,461,015 (keygen about 75.3 M cycles as in
`keygen-report.md`, plus the 43 response bytes at 170 cycles); the SIGN response (6,772 signature bytes) is complete at
cycle 88,446,027; **the signature equals the warm run's and the official vector's (same sha256 `ba6a3600...ca5d`, 6,772
bytes)**; the pure-Python verifier **ACCEPTs** it against the device's own key read-out. 0 TX framing errors; busy low 8,033
cycles after the last byte. Wall time 16,382 s (4 h 33 min) in one simulation. Not run: a second, different message (each run
costs 36 min warm; the changed-message case is covered at the signer level by `signer-plan.md` section 12).
At 13.5 MHz (arithmetic, not a measurement; no frequency, fit or timing result exists): keygen about 5.6 s, one signature about
0.87 s of compute plus about 0.6 s of serial at 115200 (6,775 bytes x 10 bits).
