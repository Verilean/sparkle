# PQC board tops: I/O boundary (reset, PLL LOCK, UART RX) and top-level RTL test

Scope: `fpga/tangNano20k/pqc_top.v` (baseline Keccak core) and `pqc_narrow_top.v` (narrow core; generated
from `pqc_top.v` by `scripts/pqc/gen_verifier_frame.py`). VERIFY only. Nothing here says that a signer or
keygen fits, and nothing here was run on a board. Each result below is labelled **simulated** (RTL
simulation of the Sparkle-generated Verilog), **structural** (netlist check) or **estimate** (tool
arithmetic or a post-route estimate).

Branch `pqc/io-boundary-top` = PR #242 head (e4c7be83, `pqc/fit`) + the I/O boundary checker of PR #239
(head 0231e976, `fpga/io-boundary`). **The review of PR #239 is not complete**; its checker is used here
as a tool under test, not as a passed gate (see "What was done to the checker").

## 1. Reset and PLL LOCK (changed in the tops)

Before: `rst_core = por | ~rst`, a combinational OR of the power-on register and the **raw button pin**;
PLL `LOCK` was not used. After (fully synchronous, no asynchronous-assert path in the wrapper):

```
lock_s <= {lock_s[0], lock};   btn_s <= {btn_s[0], rst};            // two flip-flops each, on clk_div
rst_core <= ~lock_s[1] | por | ~btn_s[1];                           // one register, active high
```

- Initial values: `lock_s = 0`, `btn_s = 11`, `rst_core = 1` (configuration values), so the core is in reset from
  configuration until LOCK has been seen high through both stages.
- The core is held in reset while LOCK is low, while the button (pin 88, active low) is pressed and during
  the power-on count (`por`, about 300 clk_div cycles).
- **Release** is synchronous: `rst_core` falls on a clk_div edge, three edges after LOCK (or the button)
  allows it. **Assertion** after a LOCK drop or a button press is also three edges later. No reset is
  asserted instantly. **Simulated**: reset released 3 cycles after LOCK rose (both tops).
- **Loss of lock.** If LOCK drops, reset is asserted three clk_div edges later, provided clk_div still runs.
  If the PLL stops its output when it loses lock, the synchroniser cannot run and the wrapper cannot
  assert reset: the core then simply has no clock. That case is not covered (the simulation model keeps the
  clock running while LOCK is low).
- **Where `rst_core` goes.** The generated frame layer uses `always_ff @(posedge clk or posedge rst)`, so yosys
  maps its ~3,000 flip-flops to asynchronous-clear cells (`DFFC`/`DFFCE`; the UART blocks use synchronous
  reset). `rst_core` is a register on clk_div, so it is glitch-free and changes only just after a clk_div edge:
  this is asynchronous assert (a short time after the edge) with release at a clk_div edge, and the usual
  recovery/removal timing applies to those pins. nextpnr's check at 13.5 MHz does not tell whether that
  recovery check was applied; this was not examined.
- The button is **not** debounced; a bounce re-asserts reset for about three cycles each time.

## 2. UART RX

Reported separately.

- **(a) Metastability synchroniser.** `rxsync <= {rxsync[0], uart_rx_line}` is two flip-flops on clk_div
  (initial 1), nothing else reads the pin or stage 1. Structural check C1 passes on both netlists. This
  reduces the chance that a pin edge close to the clock edge leaves a metastable value at the input of the
  receiver logic. It is not an MTBF figure, and no analysis was done.
- **(b) Start-bit mid-point re-check.** The receiver in use before (`uartRxHW`) had **no** re-check: it
  waited half a bit after the falling edge and went on to sample 8 data bits whatever the line did, so a
  one-sample low glitch on the idle line became a frame (byte 0xFF, stop high, `rxValid`) and the frame layer
  then took that byte as a command. Added: `uartRxHWChk` (IP/Net/UART.lean), identical except that in
  the start state, at the half-bit tick, a high line returns the receiver to idle (one more term in the
  next-state mux; `uartRxHW` is unchanged and still used by other IPs). The PQC tops use `uartRxHWChk`
  (via `pqcUartRx` and the generator `Tests/PQC/PqcBoard[Narrow]Verilog.lean`). **Simulated**: a 1-cycle and a
  quarter-bit low pulse on the idle line start no frame and the next frame is parsed correctly; with the old
  receiver in the same bench the next frame is swallowed (control, fails as intended).
- **(c) Two flip-flops do not remove arbitrary glitches.** The synchroniser passes any pulse that is wider
  than a sample: the 1-cycle pulse of the test went through both stages and was only rejected by the
  mid-point re-check. A low pulse longer than half a bit period (about 58 cycles at bitDiv 116) that is high
  again before the stop bit still starts a frame, with wrong data or a framing error (state 11); the frame
  layer's command and length checks are the next filter. Noise in the middle of a data bit is not filtered
  (a single sample at the mid-point, no majority vote). Real glitch immunity was **not** measured.

## 3. I/O boundary checker on the synthesised netlists

Flow: Sparkle-generated Verilog (`lake build Tests.PQC.PqcBoardVerilog Tests.PQC.PqcBoardNarrowVerilog`) +
the wrapper, `yosys 0.55`, `synth_gowin -nowidelut -top <top> -json` (the pinned flow of
`pqc_build.sh`/`pqc_narrow_build.sh`), then `scripts/fpga/io_boundary.py` with
`fpga/tangNano20k/io/pqc_top.spec.json` / `pqc_narrow_top.spec.json`. Script:
`fpga/tangNano20k/controls/run_pqc_controls.sh GEN OUT` (nix flake of `fpga/tangNano20k/nix`).

Netlists checked (sha256 of the yosys JSON, and of the wrapper and the three generated modules), run at
the commit that adds this note, on the generated Verilog of that tree (yosys 0.55, nextpnr 0.9, Icarus 12.0 from
the pinned flake):

| top | wrapper sha256 | generated RX+frame+TX sha256 | netlist JSON sha256 |
|---|---|---|---|
| pqc_top | 44f6f992ef48f7abae6a070c5235ce8c5d395993439862ee13a0c8c815fdf0f2 | e6e511fdf7bd9bc9db7c6e1e4859bd95a39fe196d55a77ee9b6062d5be7fc897 | 5697e1f2642940785c744247fc95658c2332baed09c4fbe47353228da924eead |
| pqc_narrow_top | a6f42edbfed4c5c49c346bbc4556bef5e290af4cf2843da61edf244cc9ed5ace | 4def8be3c9cdf929313456661f141766c870915c7f5026583eab023e40511030 | 8053f4291c4e623e1f8fc540e90d4245bbea8bd093e62d709a1831a41a021dc4 |

Result (**structural**), both tops: C1 (`uart_rx_line`: IBUF -> DFFS -> DFFS) PASS, C2 (`uart_tx`: DFFSE.Q ->
OBUF) PASS, C3 (reset source: 2 asynchronous sources, each through two clk_div stages) PASS, C4 (reset
template `rst = DFF(~LOCK_s2 | POR | button)`, LOCK through 2 plain flip-flops) PASS, C5 (all flip-flops on
clk_div; every input bit and PLL LOCK behind two stages) PASS.

Negative controls, run on the same flow for **both** tops, each flagged as required:

| variant | must FAIL | result |
|---|---|---|
| `rst_core = por | ~rst` (unsynchronised button, no LOCK; the previous wrapper) | C3, C4, C5 | all FAIL |
| LOCK term removed from the reset register (LOCK unused) | C4 | FAIL |
| `~lock` straight into the reset register | C3, C4, C5 | all FAIL |
| one RX stage (`{uart_rx_line, uart_rx_line}`) | C1 | FAIL |

### What was done to the checker (PR #239 is not reviewed)

Checked against these tops; the existing rules C1-C4 were right for them (C4 accepts the `DFFS` shape that
yosys produces; the template was read and the fixtures re-run). One gap found and fixed: the rules only
look at the pins and nets named in the SPEC, so an input pin or flip-flop that the SPEC does not list could
reach the logic unsynchronised and the run would still pass. Added **C5** (whole-design scan) with 4 fixtures
(unlisted pin into a LUT, unlisted pin through one stage, LOCK read directly, a flip-flop on another clock).
`scripts/fpga/test_io_boundary.py`: ALL PASS (Python only). Still true: the checker is a structure check,
not a CDC, metastability, glitch or timing analysis; it does not look at flip-flop set/reset pins or at which
cells the reset reaches (section 1).

## 4. Top-level RTL test (simulated)

`scripts/pqc/rtl_sim/tb_top.sv`, driver `run_top.sh GEN [pqc_top|pqc_narrow_top] [short|full]` (iverilog 12.0).
The whole wrapper is simulated: real Sparkle RX, frame layer and TX, the wrapper's reset logic; only the
rPLL is a stub (`CLKOUT = CLKIN`, `LOCK` driven by the bench, clock kept running while LOCK is low). Bit
period 117 clk_div cycles (BITDIV = 116) in every section of the "full" runs. Vectors are the repository's
synthetic/official test vectors from `make_vectors.py`; nothing is added to the tree.

| section | what | result |
|---|---|---|
| S0 | LOCK low for 2000 cycles (power-on count already expired): `rst_core` stays 1, a frame sent meanwhile gets no response, RX and frame idle; after LOCK rises reset is released 3 cycles later and the earlier frame is not processed | pass, both tops |
| S1 | error frames: cmd 0x07 len 3 and SIGN cmd 0x03 len 40 -> status 2, no payload | pass |
| S2 | button pressed 20 cycles in the middle of a VERIFY frame (50 payload bytes in): core in reset, TX idle, frame layer idle after release; next frame parsed from its start | pass |
| S3 | LOCK low (10 cycles) mid-frame: core reset, frame dropped; a frame during the low is ignored; after LOCK returns the next frame is parsed correctly | pass |
| S4 | idle-line glitches (1 cycle, a quarter bit): no frame; next frame correct | pass (fails with the old RX: control) |
| S5 | VERIFY accept (`accept_std`): status 0, payload 1; VERIFY reject (`reject_reversed`): status 0, payload 0; error frame afterwards | see below |
| model | `rst_core` equals the template model (io-boundary-plan §2.2) on every cycle | pass |

Bench controls (must fail, and do): wrapper without LOCK; wrapper with the raw button and no LOCK.

S5 results (simulated, bit period 117 cycles, i.e. the board's baud setting, `run_top.sh ... full`):

| top | accept | reject | whole run |
|---|---|---|---|
| pqc_top | PASS: frame sent in 8,168,976 clk_div cycles, all 4 response bytes by cycle 8,416,688 of the run | PASS: sent in 8,060,014 cycles | 22 checks, 0 errors, 16,488,529 cycles |
| pqc_narrow_top | PASS: sent in 8,238,896 cycles | PASS: sent in 8,074,606 cycles | 22 checks, 0 errors, 16,573,041 cycles |

The frame transfer (about 8.1 M cycles = 0.60 s at 13.5 MHz, arithmetic) dominates; the verification inside
the core adds the frame-layer cycle counts of `make_vectors.py` (142,648 for a full verify), which the
frame-layer bench `run_frame.sh` checks separately.

The narrow top was also run with the serial line at BD=16 (`short`): 22 checks, 0 errors, 2,632,816 cycles.
Wall time of the simulations (iverilog 12.0, one core): pqc_top full 4 min 19 s, pqc_narrow_top full 33 min 18 s.

## 5. Not covered

- **No board run.** Nothing was flashed. Reset, LOCK and RX behaviour are simulated with a PLL stub; the
  real rPLL's LOCK timing and the BL616 UART bridge are not modelled.
- **Real glitch immunity** of the RX (section 2c) and metastability MTBF: not measured or analysed.
- **Timing of the I/O**: no input/output delay constraints or checks; the pins are asynchronous inputs to
  the synchronisers and the outputs are registered but their pad timing is unconstrained.
- Recovery/removal timing of the asynchronous-clear pins fed by `rst_core` (section 1) was not examined.
- Clock loss with LOCK low (section 1), button debouncing, power-supply behaviour.
- Signer and keygen: no fitted top exists; **fit not established**. A VERIFY-only place and route is only
  that.
- The fit report's utilisation and timing numbers (notes/pqc/fit-report.md) are from before the reset and
  RX changes; the paragraph below is the only P&R re-run.

**Place and route of the changed narrow top (nextpnr-himbaechel 0.9, `--freq 13.5`, device GW2AR-LV18QN88C8/I7,
`pqc.cst`, netlist 8053f429..., one run, default seed):** completed, exit 0, 4 min 38 s wall. nextpnr
reports `Max frequency for clock 'clk_div': 73.16 MHz` after placement and **92.96 MHz after routing (PASS at
13.50 MHz)**; LUT4 10,191 / 20,736 (49 %), DFF 6,070 / 15,552 (39 %), ALU 380, BSRAM 4 / 46. These are
nextpnr's own **estimates**, not a measurement and not a board result; the bitstream was not packed or
flashed. The baseline top was not re-run (it did not route in the earlier report).
