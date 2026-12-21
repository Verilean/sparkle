# Tang Nano 20K handheld: inventory and options

Status: work note. Inventory and options only. No implementation, no purchase,
no board flashing, no new CPU. Recommendation: **the offline walking map**
(`map-plan.md`). The brick-breaker game and the DOS PC remain as short
alternatives (section 3). Sources, revisions and the split between verified,
quoted and estimated values are in `sources.md`.

Tags: **[V]** verified now (file at a SHA, `sources.md`), **[Q]** quoted from an
earlier report, **[E]** estimate. "Main" = this repository; "sibling" = branch
`fpga/io-boundary` of this repository (PR #239, open) at 0231e976, which holds the
board tops; paths there are [V], its fit figures are [Q] from its report.

## 1. Inventory of existing assets

### 1.1 What exists, and what does not

Searched now in main (file names; content of `.lean`, `.v`, `.cst`): no HDMI/DVI
video output, framebuffer, text mode, font, SDRAM controller, SD card, audio,
button debounce, LCD driver, NMEA parser [V]. Display, SD and SDRAM are new
work. A GNSS-related UBX parser and a UART receiver exist (below).

### 1.2 Existing blocks

| Area | Path | Status | Notes |
|---|---|---|---|
| UART (8-N-1, bit divider) | `IP/Net/UART.lean`; tests under `Tests/IP/Net/` | sim | |
| UART receiver + UBX position parser | `IP/Drone/UARTGPS.lean` [V] | sim only; written for 200 MHz, 9600 baud | candidate for Stage 2; no NMEA |
| UART on the board | `fpga/tangNano20k/sign_z_uart_top.v`, `.cst` [V: pins 69/70, clk 4, rst 88] | board, per notes [Q] | rPLL 27 to 13.5 MHz, 115200 baud |
| LEDs | `fpga/tangNano20k/blinky/` | board per tutorial [Q] | pins 15 to 20, active low |
| SPI master (byte, 4 modes) | `IP/Bus/SPIHW.lean`, `IP/Bus/SPI.lean` [V header] | sim | one byte per `start`; see `map-plan.md` section 3 on whether this suffices |
| I2C master, PWM | `IP/Bus/I2CHW.lean`, `IP/Drone/PWMPump.lean` | sim | optional |
| RV32IMA SoC | `IP/RV32/` | sim: boots a Linux kernel under Verilator [Q docs]; never placed on an FPGA (no top or cst in main [V]) | not needed for the map |
| Sparkle-16 | `Examples/Sparkle16/` | sim and proofs | 16-bit toy core |
| BitNet, H.264 pieces | `IP/BitNet/`, `IP/Video/H264/` | sim | not a dependency; H.264 is not a display path |
| Board tops, flow | `fpga/tangNano20k/` (`build.sh`, signer tops, `.cst`) [V listing] | board | flow: yosys `synth_gowin`, `nextpnr-himbaechel`, `gowin_pack`, `openFPGALoader` [Q] |
| Sibling: matvec top, pinned tool flake, I/O boundary checker | sibling `fpga/`, `nix/`, `scripts/fpga/` | [V] paths at branch `fpga/io-boundary` 0231e976 (PR #239); figures quoted from its fit report | matvec fit: LUT4 1136/20736, DFF 407/15552, BSRAM 1/46, timing pass at 13.5 MHz, place-and-route only |
| 50K board | `fpga/tangNano50K/` | untested | different board |

### 1.3 Board facts and pins

Resources: 20736 LUT4, 15552 FF, 46 BSRAM (about 103 KB), 8 MB SDR SDRAM, 27 MHz,
HDMI, 40-pin RGB LCD connector, TF slot, I2S amplifier, 2 keys [Q: board wiki].
Pin numbers [Q: vendor example constraint files, facts only]: HDMI 33 to 40;
RGB LCD B 27-31, G 32-37, R 38-42, DE 48, CLK 77; SD 80-85; audio 51, 54-56;
keys 88, 87. Pins in use by Sparkle tops [V]: clk 4, rst 88, UART 69/70, LEDs
15 to 20.

Conflicts [Q lists]: HDMI (33-40) overlaps the RGB LCD pins; both cannot run
together. SD and audio pins are free of both. Header pins for buttons or other
modules are **unverified, check the schematic before wiring**; the
schematic and the board wiki's pin image have not been read.

### 1.4 Licences

What was checked [V]: root `LICENSE` and `README.md` (Apache-2.0);
`linux-patches/sparkle-bitnet.c/.h` carry GPL-2.0 SPDX lines. A per-file
audit was not done, so no statement is made that all code is Apache-2.0.
Licences of external repositories are [Q] from hosting metadata (`sources.md`).

## 2. Recommendation

Build the **offline walking map** in stages (`map-plan.md`): (1) SD tiles shown
with pan/zoom by buttons, HDMI first; (2) GNSS position/track/visited areas;
(3) portable power and enclosure later. Reasons: no CPU needed; reuses UART,
SPI, board flow, and the UBX parser; independent of BitNet; an own tile format
and style avoid format/style licences but give no rights over the map data,
whose licence and attribution still apply. Open risks are in `map-plan.md` (data licensing,
throughput, pin budget, power, HDMI serialiser).

## 3. Alternatives (shortened)

### 3.1 Self-made brick-breaker

Own game core (paddle, ball, bricks, state machine) drawn per pixel without a
framebuffer; no CPU. Needs the same new blocks as the map: video timing
generator, TMDS/HDMI output (or RGB LCD timing), button inputs, optional I2S/PWM
sound. Resource estimate [E]: under about 2,500 LUT4, under 1,500 FF, 0 to 4
BSRAM, 2 PLL. Display options are the same as the map (HDMI, 40-pin RGB, SPI
module). Open items: unverified panel and header wiring, TMDS serialiser on this
FPGA with the open flow, and licence of any font or sound used (own 8x8 font is
the simplest). Smallest milestone: test pattern, paddle, ball, bricks, game
over, restart.

### 3.2 Small DOS PC

The Sparkle RV32IMA cannot run DOS binaries (different instruction set); this
needs an x86-compatible core. Known cores [Q]: a microcode-based 8086 core
(declared Apache-2.0, microcode copyright concern, experimental, no DOS boot
claimed, not on this board), a PC/XT core (GPL-3.0, other boards), a 186-class
core (licence not checked), a 486-class core (larger board). A DOS source
release is listed under MIT [Q]. Needs also BIOS, SDRAM controller, SD,
text video, keyboard input (a six-button handheld cannot type). No working
8086/DOS machine on this FPGA was found [Q; search only]. Rights questions
(microcode origin, BIOS, GPL obligations, fonts) are unresolved. Defer.

### 3.3 NES-class core

A GPL-3.0 core exists for this board [Q]; it does not cover game ROMs or
graphics. Not a default.

## 4. Reference article

An article about an ESP32-S3 desk build was read only through a summarising tool
[Q]; it holds nothing usable for display, buttons, or power here.

## 5. Not checked

Schematic (headers, I/O bank voltages, speaker/TF); any tool or board run;
per-file licence headers in main; licence files of external repositories at the
pinned SHAs; the vendor wiki pin image;
cost and resource figures (estimates).
