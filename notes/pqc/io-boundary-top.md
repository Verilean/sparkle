# PQC board tops: I/O boundary (reset, PLL LOCK, UART RX) and top-level RTL test

Scope: `fpga/tangNano20k/pqc_top.v` (baseline Keccak core) and `pqc_narrow_top.v` (narrow core; generated
from `pqc_top.v` by `scripts/pqc/gen_verifier_frame.py`). VERIFY only. Nothing here says that a signer or
keygen fits, and nothing here was run on a board. Each result below is labelled **simulated** (RTL
simulation of the Sparkle-generated Verilog, zero-delay), **structural** (netlist check), **estimate**
(arithmetic or a post-route tool estimate) or **assumption** (not measured).

Branch `pqc/io-boundary-top` = PR #242 head (e4c7be83, `pqc/fit`) + the I/O boundary checker of PR #239
(head 0231e976, `fpga/io-boundary`). **The review of PR #239 is not complete**; its checker is used here
as a tool under test, not as a passed gate (see section 3).

Round 1 (commits up to 3002cce2) made the reset fully synchronous. Round 2 (this text) replaces it by the
requested design: **asynchronous assert on press, synchronous release after a debounce time and a stable
LOCK count.** The round-1 statement about which flops are asynchronous-clear was wrong in detail and is
corrected in 1.3.

## 1. Reset and PLL LOCK

### 1.1 The circuit (wrapper only; the generated blocks are unchanged)

```
press = ~rst                                         // raw pin 88, active low; IBUF -> one inverter (LUT1) -> PRESET pins
p1,p2 : DFFP on clk_div, PRESET = press, D = 0 / p1  // press capture (a reset synchroniser: set at once, cleared by two edges)
dcnt  : 18 bit, sync: p2 ? 0 : (dcnt != DBN ? +1 : hold)      // clk_div cycles since the button was last seen released
lock_s: two plain flip-flops on clk_div (LOCK)
lcnt  :  8 bit, sync: !lock_s[1] ? 0 : (lcnt != LKN ? +1 : hold)   // consecutive cycles with synchronised LOCK high
gate  = (dcnt == DBN) & (lcnt == LKN) & ~p2
r1,r2 : DFFP on clk_div, PRESET = press, r1 <= ~gate, r2 <= r1
rst_core = r2                                        // a flip-flop Q, not a gate; active high into all three generated blocks
```

- **Press** presets `p1,p2,r1,r2` at once (no clock needed). `rst_core` is high a flip-flop delay after the pin.
  **No debounce on press.**
- **Release** needs, at a clk_div edge, `gate = 1`: the pin has been seen high for `DBN` consecutive clk_div
  cycles (every press or bounce restarts the count, because `p2` clears `dcnt`) **and** synchronised LOCK has been high for `LKN`
  consecutive cycles. Then `r1` falls on that edge and `rst_core` falls one edge later, synchronously to clk_div.
  The `~p2` term makes a press shorter than a clock period, or one with no clock, restart the count too (found by the
  bench in this round: without it the stale counters released the reset two edges after such a press).
- **LOCK lost** clears `lcnt` after two synchroniser edges; `gate` falls and `rst_core` is asserted again
  (needs a running clk_div, see 1.4).
- `por` (the 300-cycle power-on counter of round 1) is removed: the counters start at 0, so the power-on hold is the
  debounce count (>= DBN cycles) plus the LOCK count, and a pin that is low at power-on holds reset.
- **Power-on values.** The pinned yosys flow ignores the RTL `= 1'b1` initialisers (`gowin/cells_map.v`: "the hardware
  is always initialised to the reset value regardless", `_TECHMAP_REMOVEINIT_`). The power-on value of a flop is therefore
  the value of its cell type: DFFP = 1, DFFS = 1, DFFC/DFFR/plain DFF = 0, which is what the design needs (`p1,p2,r1,r2` = 1,
  counters and `lock_s` = 0). That is read from the tool's comment and the netlist; it was **not** verified on hardware.

| parameter | value | derivation |
|---|---|---|
| counter clock | clk_div = 13.5 MHz | rPLL 27 MHz, `FCLKIN`/divider of the wrapper |
| `DBN` | 135,000 cycles, 18-bit counter (max 262,143) | **estimate (arithmetic):** 135,000 / 13.5 MHz = 10.0 ms |
| basis of `DBN` | **assumption:** an upper bound of 10 ms for contact bounce of a small mechanical button; **not measured on this board's key**, no datasheet value was consulted. A different key needs a different `DBN`. |
| `LKN` | 255 cycles, 8-bit counter | **estimate:** 255 / 13.5 MHz = 18.9 us. A design choice (a count that rejects short LOCK chatter), **not** derived from any PLL specification or measurement |

Simulated release latencies (both tops, BD=116 bench, button high from cycle 0, LOCK high from its rise): **LOCK rise to release 259 cycles
(= LKN + 4)**, **last pin rise to release 135,005 cycles (= DBN + 5)**, LOCK fall to `rst_core` high 6 clk_div edges.

### 1.2 Capture in the wrapper versus effect on the core (kept separate)

**(1) Capture of the external reset in the wrapper.** The pin is not read by any D input; it only drives the PRESET pins
of four flip-flops through the inverter (structural, checker C5/C6). The press is therefore captured asynchronously
by flip-flops `p1,p2` (for the release logic) and `r1,r2` (the reset register). Their release is synchronous (two
`r` stages) and gated. Asynchronous removal of the pin level against clk_div is what the two-stage chains absorb; no
MTBF figure was computed.

**(2) Effect on the core.** `rst_core` is the Q of `r2`. Whether a block reacts to it at once or at a clock edge depends
on how the **block** uses it. The wrapper asserting asynchronously does **not** turn synchronous-reset blocks into
asynchronous ones. From the yosys netlists (`synth_gowin -nowidelut`; structural) and the generated sources:

| block | flops (pqc_top / pqc_narrow_top) | reset type | on a press with a running clock | on a press with clk_div stopped |
|---|---|---|---|---|
| Keccak core submodule of the frame layer (`wKeccakF` / `wKeccakNarrow`) | 1,606 / 3,370 | **asynchronous clear** (`DFFC`, `DFFCE`) | cleared at once, before any edge (**simulated**: a state register is zero before the next edge) | cleared at once (**simulated**) |
| frame layer proper (`pqcFrameTop` own flops, incl. `phase`, `busy`) | 2,590 sync-reset, 31 without reset | **synchronous** (`DFFR`, `DFFRE`, ...) | at the next clk_div edge (**simulated**: `phase` unchanged until the edge) | **not cleared** until clk_div runs |
| UART RX (`pqcUartRxTop`) | 30 | synchronous | at the next edge | not cleared until clk_div runs |
| UART TX (`pqcUartTxTop`), incl. `txLine` (`DFFSE`) | 30 | synchronous | at the next edge (**simulated**: TX stays low until the edge, then idle) | **not cleared**: TX holds whatever level it had (**simulated**: stays low) |
| wrapper handshake regs (`tx_ready_r`, `just_sent`), counters | few | synchronous | at the next edge | not until clk_div runs |
| `p1,p2,r1,r2` | 4 | **asynchronous preset** | at once | at once |

Round 1 said the generated frame layer maps to asynchronous-clear flops. That is true only of the Keccak core
submodule (the only generated code with `always_ff @(posedge clk or posedge rst)`); the frame layer around it is synchronous.
A reset applied without a clock thus leaves most of the control state (frame phase, RX and TX state) unreset.

### 1.3 Clock stopped or PLL output absent

(The simulation drives the PLL stub's `CLKOUT` low with a `clk_run` switch; what the real rPLL does when it loses lock
is not known and not modelled.)

- **What the wrapper holds.** With no clk_div edge, `rst_core` stays at whatever it was, except that a press sets it to 1 at once
  (**simulated**: high 2 ns after the pin falls with the clock stopped). At power-on the four preset flops are 1 (see 1.1),
  so `rst_core` = 1 until clocks run, LOCK has been high for `LKN` cycles and `DBN` cycles have passed.
- **Cleared without a clock:** only the asynchronous ones: the Keccak core flops (while `rst_core` is high) and `p1,p2,r1,r2`.
- **Not cleared until clocks run:** frame layer proper, UART RX, UART TX, counters, handshake registers. These need **at least one clk_div edge
  with `rst_core` high.** That is guaranteed once the clock returns: `rst_core` cannot fall before `DBN` clock cycles have run after the pin was last low
  (**simulated**, S11: after a press-and-release with the clock stopped, release came 135,004 cycles after the clock returned; the stale
  counters did not release early).
- **When the outputs are defined.** `uart_tx` is the output of `txLine` (a synchronous-set flop): its level is defined as idle (1) **after the first clk_div edge with
  `rst_core` high**. Before that it is the power-on value of that cell (DFFSE, i.e. 1 under the assumption of 1.1) or, after a press
  with the clock stopped, **whatever it last was** (**simulated**: low stays low). `led` = `~{phase, busy}`, both synchronous, so the LEDs are likewise defined after the first edge.
  With no PLL output at all the outputs stay at their power-on values; nothing was run on a board.
- **LOCK lost while the clock is stopped:** the wrapper cannot assert reset (the LOCK synchroniser, counter and `r1,r2` need edges):
  **simulated**: `rst_core` stays low with LOCK low and the clock stopped; when the clock returns with LOCK still low, reset is asserted within 12 edges (S12).
  A PLL that keeps no clock when it loses lock leaves the core without a clock and without reset until the pin is pressed.

### 1.4 Debounce on release; why none on press

- **Release** is gated by `DBN` (1.1): all bounce on release is absorbed as long as the bounce pauses are shorter than `DBN`
  cycles (10 ms is the **assumed** figure); each bounce restarts the count. **Simulated** (seeded pattern, fixed LCG seed
  32'h1d872b41): 14 press bounces of 1..400 cycles low/high, then 14 release bounces with highs up to 1,200 cycles: one release,
  135,005 cycles after the last rising edge; a high of DBN-40 cycles followed by a 2-cycle dip does not release, and the full count
  restarts (S6, S7).
- **Press needs no debounce for correctness**: a press only has to reach reset, and any bounce is another press that re-asserts
  reset; reset stays asserted until the release gate holds. The asynchronous path gives the fastest assertion and works with no clock.
- **Cost of no press debounce:** any low pulse on the pin that reaches the preset pins resets the core and keeps it in reset for
  at least `DBN` cycles (about 10 ms by 1.1's arithmetic). **Simulated:** a 3 ns low pulse between clock edges reset the core and release came 135,004 cycles later (S9). How
  short a real pad pulse can be and still set the flops, and whether the IBUF filters it, is a device property that was **not examined or measured**.
  A noisy reset line would therefore reset the core spuriously; no rate was measured.
- **Stable LOCK.** LOCK passes two plain flip-flops, then `lcnt` must reach `LKN` consecutive high cycles before release; any low
  synchronised sample restarts it. **Simulated** (S8): five LOCK dips of 4..23 cycles with highs 135..234 cycles (< `LKN`): reset asserted and never released; a steady LOCK released it 259 cycles after the last rise.
  A one-cycle LOCK glitch that falls between two clk_div samples is invisible to the synchroniser; nothing was measured about real LOCK behaviour.

### 1.5 What the current circuit guarantees, and its limits

| guarantee | basis |
|---|---|
| a press asserts `rst_core` without a clock | structural (pin -> PRESET only) + simulated (M2 checks 1 ns after every press) |
| `rst_core` falls only on a clk_div edge, never before `DBN` cycles after the last pin-high transition and `LKN` cycles after the last LOCK low | simulated, monitors M1 on every release in every section (structural: the release gate function is proved exact by C6) |
| a LOCK loss re-asserts `rst_core` within 8 running edges | simulated (6 edges measured) |
| the Keccak core flops are cleared by a press even without a clock | simulated, netlist types |
| limits | the frame layer proper, UART RX/TX and the counters need a clock edge in reset; a stopped or absent clk_div leaves them (and `uart_tx`, LEDs) unreset; a pin glitch resets the core for >= `DBN` cycles; `DBN` is an assumption; recovery/removal of the 1,606 / 3,370 async-clear pins is **not checked** (section 5); the bench is zero-delay RTL; no board run |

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

Netlists checked (sha256 of the wrapper, the three generated modules and the yosys JSON; yosys 0.55, nextpnr 0.9, Icarus 12.0 from the pinned flake):

| top | wrapper sha256 | generated RX+frame+TX sha256 | netlist JSON sha256 |
|---|---|---|---|
| pqc_top | ea9686d999c7f63fcd0f5e38ee4bc9e8006f790e2e5ab1a9d8881e5d08662093 | e6e511fdf7bd9bc9db7c6e1e4859bd95a39fe196d55a77ee9b6062d5be7fc897 | e4bc0551a90441ddd8fc171bb6f40f69c224cf327192376e3f4a8340ec6508e4 |
| pqc_narrow_top | 209009544d714a3f880c4265b4cbf16f6b63574299d6b8356ef865728a035f5d | 4def8be3c9cdf929313456661f141766c870915c7f5026583eab023e40511030 | b19175a9f85694240ca4b287bb878b29d6aa1aa482404b2211831771f49aae11 |

### 3.1 The new structural rule C6 (and why C3/C4 are not relaxed)

C3 and C4 encode the **fully synchronous** template (the reset cone reads only clk_div flip-flops and synchronised inputs;
`rst = DFF(~LOCK_s2 | POR | button_sync)`). The new circuit asserts from the pin asynchronously, so it does not match them, and
**C3 and C4 are unchanged**: on the new netlists they report FAIL (control below), and the old fixtures still pass. The new tops'
SPECs instead list an explicit rule:

- **C6 (async-assert reset)**, required, with SPEC keys `reset_pin`, `reset_pin_active`, `reset_net`, `release_stages`, `capture_stages`,
  `dbn_bus`/`dbn_target`, `lock_bus`/`lock_target`. It requires: the named pin goes to exactly one IBUF, which feeds exactly one inverter
  (LUT1/INV, polarity evaluated), whose output reaches **only** PRESET pins of clk_div `DFFP` flops; those flops are exactly a press-capture chain
  (>= 2 stages, first D constant 0) and a reset-register chain (>= 2 stages, `reset_net` = last Q, each inner Q read only by the next stage);
  the first reset stage's D is a function of exactly {capture chain last Q, debounce bus, LOCK bus}, and **C6 proves it exact**: the gate's whole combinational
  cone (LUT/MUX/INV) is converted to a reduced ordered BDD over those leaves (up to 27 bits) and compared with `NOT(debounce = target AND LOCK count = target AND capture = 0)`;
  PASS means equal for **every** assignment of the leaves, so any early release (`eq(9) OR eq(10)`, `>= target-k`, another count, a LOCK count several bits early) FAILs. A cone with a cell the
  evaluator does not know, or a BDD above the node limit (`bdd_node_limit`, default 200000), gives UNKNOWN (not PASS); LOCK passes two plain clk_div flops; both counters are synchronous flops that
  structurally depend on the capture Q / on LOCK stage 2. **It does not evaluate counter behaviour** (increment, saturation): that is the bench's job.
- **C5 option `async_reset_pins`:** only a pin that is also the `reset_pin` of a C6 rule may reach an async PRESET/CLEAR net (only through inverters
  into PRESET/CLEAR pins); any other pin still needs the two-flip-flop synchroniser. A SPEC listing async pins without a matching C6 gives ERROR.

Result (**structural**) on both tops: C1 (`uart_rx_line`: IBUF -> DFFS -> DFFS) PASS, C2 (`uart_tx`: DFFSE.Q -> OBUF) PASS, C5 PASS, **C6 PASS**
(`rst` -> IBUF -> inverter -> PRESET of 4 flops, 2-stage capture, 2-stage release).

Fixtures `scripts/fpga/test_io_boundary.py` (Python only, synthetic hand-built netlists): ALL PASS, 73 checks (65 earlier + 8 early-release cases, below). Earlier in this round: 29 C6 / C5-async cases (1 positive; negatives: pin also into a LUT or a flip-flop D, an extra
preset flop, gate without LOCK, without debounce, without the capture term, one release stage, a release stage read by other logic, the inverter reading LOCK, a buffer instead of the inverter, a 2-input LUT mixing the pin with a signal, an
asynchronous-clear counter, LOCK counter not cleared by stage 2, LOCK counter reading stage 1, release register on another clock, reset register without preset, another pin into its own async preset,
wrong SPEC polarity / stage count / targets / counter bus name, unknown polarity ERROR, C5 async pin without or with a different C6 pin ERROR) and 2 cross-checks:
the fully synchronous template **fails C6** and the async netlist **fails C3/C4/C5** under the old SPEC.

Review fix (previous C6 tested the gate only at the target and at single-bit flips of it, so `eq(9) OR eq(10)` passed): 8 new negative fixtures, all FAIL under the exact check:
debounce `eq(9) OR eq(10)`, debounce `>= target-2`, debounce `>= target`, debounce a different count (5), LOCK count `eq(2)` (three bits early), LOCK count `>= 2`, LOCK `eq(4) OR eq(5)`, gate constant 0.
These are synthetic netlists (Python), **simulated/structural results, not estimates**. What C6 still does not prove: counter behaviour (increment, clear, saturation), recovery/removal timing, metastability.

Negative controls, run on the same flow for **both** tops, each flagged as required (first two rows: the committed netlist under the old rules):

| variant | must FAIL | result |
|---|---|---|
| committed async-assert netlist under C3, C4, C5 without async pin | C3, C4, C5 | all FAIL (C4/C3 not relaxed) |
| press into the reset register through logic, `posedge clk` only (no async assert) | C5, C6 | both FAIL |
| release gate without the LOCK count | C6 | FAIL |
| release gate without the debounce count | C6 | FAIL |
| release gate without the `~p2` term | C6 | FAIL |
| one release stage (`rst_core = r1`) | C6 | FAIL |
| raw button as the core reset (the old wrapper) | C5, C6 | both FAIL |
| LOCK read directly by the counter | C5, C6 | both FAIL |
| one RX stage (`{uart_rx_line, uart_rx_line}`) | C1 | FAIL |

`run_pqc_controls.sh`: "pqc controls: ALL PASS" (both tops). Still true: the checker is a structure check, not a CDC, metastability, glitch or timing analysis; it
does not tell which cells `rst_core` reaches or whether their recovery/removal timing holds (section 5).

## 4. Top-level RTL test (simulated)

`scripts/pqc/rtl_sim/tb_top.sv`, driver `run_top.sh GEN [pqc_top|pqc_narrow_top] [short|full]` (iverilog 12.0).
The whole wrapper is simulated, zero delay: real Sparkle RX, frame layer and TX, the wrapper's reset logic; only the
rPLL is a stub (`CLKOUT = CLKIN & clk_run`, `LOCK` driven by the bench independently of the clock). Bit
period 117 clk_div cycles (BITDIV = 116) in every section of the "full" runs. Vectors are the repository's
synthetic/official test vectors from `make_vectors.py`; the bounce patterns come from a fixed-seed LCG; nothing is added to the tree.
Monitors written independently of the wrapper's registers: **M1** at every release the pin has been high >= DBN and LOCK >= LKN clk_div edges,
**M2** `rst_core` is high 1 ns after every press (with or without a clock), **M3** `rst_core` is high within 8 running edges of a LOCK loss.

Unknown values fail: `check()` passes only on a known 1 (`ok !== 1'b1` fails, so 0, X and Z all fail), and every sampled UART byte is checked for X/Z in its data bits
(counted as a TX error, which the response checks include). Bench controls in `run_top.sh` (must make the bench report FAIL): `check(X)`, `check(Z)`, X injected into data bit 3 of every
sampled byte, Z injected likewise (plusargs `CHECKX`, `CHECKZ`, `INJ=x|z`; they alter the monitor only, not the DUT). Simulated, both tops.

| section | what | result |
|---|---|---|
| S0 | LOCK low for DBN+2000 cycles (debounce count complete): `rst_core` stays 1, a frame sent meanwhile gets no response; after LOCK rises reset is released 259 cycles later (LKN+4) | pass, both tops |
| S1 | error frames: cmd 0x07 len 3 and SIGN cmd 0x03 len 40 -> status 2, no payload | pass |
| S2 | press in the middle of a VERIFY frame, running clock: `rst_core` high 2 ns after the pin and before any edge, `phase` (sync flop) cleared only at the next edge; release 135,005 cycles after the pin rose; next frame parsed from its start | pass |
| S3 | LOCK low mid-frame: `rst_core` high 6 edges after the fall, frame dropped, a frame during the low ignored, release after the stable count | pass |
| S4 | idle-line glitches (1 cycle, a quarter bit): no frame; next frame correct | pass (fails with the old RX: control) |
| S6 | press with a seeded bounce pattern and release with a seeded bounce pattern | one release, 135,005 cycles after the last pin rise; no release during bounce |
| S7 | high for DBN-40, 2-cycle dip, high again | not released for another DBN-40; released DBN+5 after the dip |
| S8 | LOCK flapping (5 dips, highs < LKN) | reset never released during flapping; 259 cycles after the last rise |
| S9 | 3 ns low pulse on the pin between clock edges | `rst_core` high; release after 135,004 cycles (the cost of no press debounce) |
| S5 | VERIFY accept (`accept_std`): status 0, payload 1; VERIFY reject (`reject_reversed`): status 0, payload 0; error frame afterwards | see below |
| S11 (after the accept) | LOCK lost with the clock stopped: `rst_core` stays low (limit); press with the clock stopped: `rst_core` high, a Keccak-state register cleared, **TX not forced idle**; pin released with the clock still stopped: stays in reset; clock restarted: TX idle after the first edges, release 135,004 cycles after the restart | pass |
| S10 (after the reject) | press with a running clock: `rst_core` high, async-clear Keccak register cleared, TX (sync) still low until the next edge, then idle | pass |
| S12 | clock returns while LOCK is still low: reset asserted within 12 edges | pass |

Bench controls (each must fail, and does, both tops): wrapper without the LOCK count in the gate; without the debounce count; press made synchronous (no async assert); raw button as the core reset (the old wrapper).

S5 results (simulated, bit period 117 cycles, i.e. the board's baud setting, `run_top.sh ... full`):

| top | accept | reject | whole run |
|---|---|---|---|
| pqc_top | PASS: frame sent in 8,168,976 clk_div cycles | PASS: sent in 8,060,014 cycles | 52 checks, 0 errors, 17,652,108 cycles |
| pqc_narrow_top | PASS: sent in 8,238,896 cycles | PASS: sent in 8,074,606 cycles | 52 checks, 0 errors, 17,736,620 cycles |

The frame-transfer cycle counts equal round 1's (the reset change does not touch the VERIFY path). The frame transfer (about 8.1 M cycles = 0.60 s at 13.5 MHz, arithmetic) dominates; the verification inside
the core adds the frame-layer cycle counts of `make_vectors.py` (142,648 for a full verify), which the
frame-layer bench `run_frame.sh` checks separately. The reset sections add about 1.3 M cycles (each release waits for 135,000 cycles).

The narrow top was also run with the serial line at BD=16 (`short`): 52 checks, 0 errors, 3,742,295 cycles (accept sent in 1,378,796, reject in 1,214,506 cycles).

## 5. Not covered

- **No board run.** Nothing was flashed. Reset, LOCK and RX behaviour are simulated with a zero-delay PLL stub; the
  real rPLL's LOCK timing (and whether it keeps its clock when lock is lost) and the BL616 UART bridge are not modelled.
- **Recovery/removal of the asynchronous-clear pins fed by `rst_core`: not obtained from the pinned flow.** The Keccak core's `DFFC`/`DFFCE`
  flops (1,606 / 3,370) have their CLEAR pin on `rst_core` (`r2` Q), which changes after a clk_div edge. nextpnr 0.9 (himbaechel, `--report --detailed-timing-report`) lists
  the net `r2` with 4,092 endpoints including all 3,370 CLEAR pins, with a net **delay** per endpoint (0.60-0.63 ns minimum to 2.92-2.95 ns maximum, narrow top, one run), but
  **no slack, required time or check type for them**: its timing summary has "setup" paths ending at D pins only, the log has no recovery/removal line, and the
  critical-path list ends at a D pin. So the tool reports an arrival delay and no recovery/removal check. From that delay alone (estimate, arithmetic): the CLEAR pins see
  `rst_core` change at most about 3 ns after the clk_div edge plus clock-to-Q, against a 74 ns period; whether that satisfies the
  cell's recovery and removal times is **unknown**, because the tool does not state those times. Not claimed to pass. Closing it needs the vendor timing
  numbers or the vendor tool.
- **Real glitch immunity** of the RX (section 2c) and of the reset pin (1.4), metastability MTBF: not measured or analysed.
- **Timing of the I/O**: no input/output delay constraints or checks; the pins are asynchronous inputs to
  the synchronisers/presets and the outputs are registered but their pad timing is unconstrained.
- Bounce time of the real key (`DBN` is an assumption), PLL LOCK behaviour, power-supply behaviour.
- Signer and keygen: no fitted top exists; **fit not established**. A VERIFY-only place and route is only
  that.
- The fit report's utilisation and timing numbers (notes/pqc/fit-report.md) are from before the reset and
  RX changes; the paragraph below is the only P&R re-run.

**Place and route of the changed narrow top (nextpnr-himbaechel 0.9, `--freq 13.5`, device GW2AR-LV18QN88C8/I7,
`pqc.cst`, netlist b19175a9..., one run, default seed):** completed, exit 0, 4 min 11 s wall. nextpnr
reports `Max frequency for clock 'clk_div': 76.58 MHz` after placement and **94.98 MHz after routing (PASS at
13.50 MHz)**; LUT4 10,173 / 20,736 (49 %), DFF 6,086 / 15,552 (39 %), ALU 388, BSRAM 4 / 46. These are
nextpnr's own **estimates** (setup paths only, see the recovery/removal item), not a measurement and not a board result; the bitstream was not packed or
flashed. The baseline top was not re-run (it did not route in the earlier report).
