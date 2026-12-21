# Tang Nano 20K handheld: inventory and comparison of two options

Status: work note. Inventory and comparison only. No implementation, no purchase,
no board flashing, no new x86 CPU design. Base: main at 5818b1460 plus the sibling
repository with board tops and FPGA flows (branch `fpga/io-boundary`, read-only).

Every figure carries a tag:

- **[M]** measured in this session (file read, grep, count, repository metadata query).
- **[C#]** taken from a cited source; `#` is the id in the report's `sources.md` (URLs are kept there, not here).
- **[E]** estimate, not checked.

"Main" below means this repository; "sibling" means the repository with board tops.

## 1. Inventory of existing assets

### 1.1 What exists for a handheld, and what does not

A search of both repositories (file names and contents for hdmi, dvi, tmds, vga,
framebuffer, font, sdram, sd card, i2s, lcd, st7789, ili9341, buzzer) found **no**
video output, framebuffer, text mode, font, SDRAM controller, SD card, audio,
button debounce, or LCD code **[M]**. The only hits were unrelated: H.264 decoder
blocks (a bitstream decoder, not a display path), docs, and the word "font" in a
diagram helper. Everything display-, storage- and sound-related for a handheld
is therefore new work.

### 1.2 Existing blocks (path, status, licence)

All code in both repositories is under the repository licence, Apache-2.0 **[M]**
(`LICENSE`). "Sim" = simulated by a test in the repository (not re-run here).
"Board" = a repository note states that it ran on a Tang Nano 20K; this session
did not verify that.

| Area | Path | Status | Notes |
|---|---|---|---|
| Video (HDMI/DVI, framebuffer, text, fonts) | none | absent [M] | see 1.1 |
| UART (8-N-1, bit divider) | `IP/Net/UART.lean`, `Tests/IP/Net/UARTTest.lean`, `Tests/IP/Net/UartHWJITTest.lean` | sim [M] | the generated signer tops use a hand-written RX/TX on pins 70/69 |
| UART on the board | sibling `fpga/tangNano20k/sign_z_uart_top.v`, `sign_z_uart.cst` | board (per sibling notes, [M] that the note says so) | rPLL 27 to 13.5 MHz, 115200 baud |
| LEDs | `fpga/tangNano20k/blinky/` (`blinky_top.v`, `blinky.cst`) | board (tutorial Ch09 states real silicon) | pin 15, active low |
| SPI master (byte, 4 modes) | `IP/Bus/SPIHW.lean`, `IP/Bus/SPI.lean`; tests `Tests/IP/Bus/SPIHWTest.lean`, `SpiHWJITTest.lean` | sim [M] | one byte per start; no burst or DMA; usable for an SPI LCD command path and for SD in SPI mode, not for pixel streaming without a new block |
| I2C master | `IP/Bus/I2CHW.lean` | sim [M] | not needed unless a touch controller is added |
| PWM | `IP/Drone/PWMPump.lean` | sim [M] | pump-oriented; trivial to replace for a buzzer tone |
| SDRAM controller | none | absent [M] | the board's SDRAM is 8 MB, 32-bit SDR [C2] |
| SD card | none | absent [M] | |
| Audio (I2S/PWM) | none | absent [M] | the board has an I2S amplifier [C2] |
| Buttons / GPIO | none beyond reset button (pin 88) and LEDs | absent [M] | |
| CPU: RV32IMA SoC | `IP/RV32/` (`SoC.lean`, `Core.lean`, `Bus.lean`, MMU, CSR, divider) | sim: boots a Linux kernel to init under Verilator [M, docs/ip-catalog/RV32.md]; never placed on an FPGA [M: no top, no cst] | memory model 32 MB, larger than the 8 MB on the board |
| CPU: Sparkle-16 | `Examples/Sparkle16/` (ISA, ALU, core, proofs) | sim and proofs [M] | 16-bit Harvard toy core, 64 KB, no toolchain |
| BitNet inference | `IP/BitNet/`, sibling matvec top | sim; matvec fits (see below) | must not be a game dependency (user direction) |
| H.264 decoder pieces | `IP/Video/H264/` | sim | not a display path |
| Board tops and constraints | main `fpga/tangNano20k/`: `build.sh`, `policy_signer*`, `sign_*`, `sign_z_uart*`; sibling adds `matvec_top.v`, `matvec.cst`, `matvec_build.sh`, pinned `nix/flake.lock`, `io/matvec_top.spec.json`, `controls/` | signer: board; matvec: place-and-route only [M, sibling `notes/tang20k/fit-report.md`] | pins in use: clk 4, rst 88, UART 69/70, LEDs 15 to 20 |
| 20K flow | `fpga/tangNano20k/build.sh`, sibling `matvec_build.sh` | board | yosys `synth_gowin`, `nextpnr-himbaechel --device GW2AR-LV18QN88C8/I7`, `gowin_pack -d GW2A-18C`, `openFPGALoader -b tangnano20k`; a pinned tool set exists in the sibling `nix/flake.lock` |
| I/O boundary checker | sibling `scripts/fpga/test_io_boundary.py`, `io/*.spec.json` | tested (sibling) | checks sync, single driver and reset on tops; useful as a gate for new tops |
| 50K board | `fpga/tangNano50K/` (`.cst` files, README) | untested here [M] | different board; only the USB-UART idea carries over |

Measured fit of an existing top on the 20K, for scale: the matvec design uses
LUT4 1136 of 20736, DFF 407 of 15552, BSRAM 1 of 46, with timing PASS at 13.5 MHz
**[M, sibling fit-report]**; the work was place-and-route only (no board run).

### 1.3 Board facts used below

- GW2AR-18: 20736 LUT4, 15552 FF, 46 BSRAM blocks (828 kbit, about 103 KB), 48 multipliers, 2 PLLs; 64 Mbit (8 MB) SDR SDRAM, 32-bit; 27 MHz crystal; 64 Mbit config flash [C2].
- Onboard: HDMI connector, 40-pin RGB LCD connector, TF slot, 6 LEDs, WS2812, 2 keys, I2S amplifier [C2].
- Pin numbers from the board vendor's example constraint files (facts only; those files carry no licence, so copy nothing but the pin numbers) [C3]:
  - HDMI TMDS: clk 33/34, data0 35/36, data1 37/38, data2 39/40.
  - RGB LCD (480x272 example, 16-bit colour, DE mode): B[4:0] 27 to 31, G[5:0] 32 to 37, R[4:0] 38 to 42, DE 48, CLK 77. LCD example has no HS/VS pins.
  - SD (4-bit lines): clk 83, cmd 82, dat0..3 84, 85, 80, 81.
  - Audio amp: PA_EN 51, I2S DIN 54, WS 55, BCK 56.
  - Keys: 88 and 87 (the Sparkle tops use 88 as reset).
  - A third-party NES core on this board uses joystick-style SPI pads on 17/18/19/20 and 52/53/71/72, and UART on 30/31 [C6].
- The USB-C port gives power, JTAG and a UART bridge (FPGA RX 70, TX 69, as in the Sparkle tops) [M].

### 1.4 Pin conflicts (from the constraint files above)

- HDMI pins 33 to 40 overlap RGB LCD pins G/R (33 to 40): **HDMI and the 40-pin LCD cannot run together** [M from [C3] pin lists].
- RGB LCD pins 27 to 42, 48, 77 do not touch the existing Sparkle pins (4, 15 to 20, 69, 70, 88) [M].
- Pins 17 to 20 are LED pins 17 to 20 as well as pad pins in the NES example: using them as inputs shares them with LEDs [M].
- SD (80 to 85) and audio (51, 54 to 56) are free of both HDMI and LCD [M].
- The exact header pin numbers for an SPI LCD and external buttons were **not** verified against the schematic (it is an external PDF; the wiki page lists only an image). Treat the free-pin list as [E] until checked.

## 2. Options

Common to both: USB-C power only (about 5 V; the board's own regulation), no battery wiring, no charger design. Power from a USB power bank or a USB-C charger is "USB" and needs no design. Total draw is assumed under 1 A [E].

### 2.1 Option A: self-made brick-breaker

Game name, shapes, sounds, and the font are own work. No CPU is needed: the game state (paddle, ball, bricks, score, lives, state machine) is a small Sparkle design, drawn per pixel from rectangles (no framebuffer). This keeps it independent from RISC-V and the BitNet work.

**A1. HDMI-first configuration (usable with existing code)**

- Reuse: board flow and rPLL/reset pattern from the signer tops; pins clk 4, rst 88; LEDs for debug; UART 69/70 for a debug console.
- New: video timing generator, TMDS encoder and 10:1 serialiser (own work from the public DVI/HDMI timing standard), button inputs with debounce, I2S or PWM tone generator, game core. The vendor HDMI example (no licence) is a pin and primitive reference only.
- Display: 640x480 at 60 Hz (25.175 MHz pixel, 10x serial) or 480p; own choice [E].
- Controls: onboard S2 (87) and S1 (88, if not used as reset); better 3 to 4 external buttons on header pins (left, right, start) [E].
- Resources [E]: under 2,500 LUT4, under 1,500 FF, 0 to 4 BSRAM, 2 PLL (pixel and serial), 0 DSP. Far below the 20K limits; the existing matvec design alone uses more LUTs [M].
- Sound: square wave to the onboard I2S amplifier (pins 51, 54, 55, 56) [C3]; needs a speaker on the board's speaker header [E].
- Licences: game logic and sounds own Apache-2.0; TMDS encoder own (algorithm from a public standard); font: own 8x8 pixel font (about 40 glyphs for score and text) or a clearly public-domain bitmap font; no ROM, no third-party graphics.

**A2. Handheld-LCD configuration**

| Module | Interface | Resolution | Logic voltage | Pin cost | Notes |
|---|---|---|---|---|---|
| 4.3" 40-pin RGB panel, board's own connector | parallel RGB565 + DE + CLK, 16 data pins | 480x272 | 3.3 V per example [C3] | 18 FPGA pins already routed to the connector | no extra wiring; pixel clock about 9 MHz [E]; the same video timing generator as A1, different timing; panel types differ, so match the connector pinout of the chosen module [E] |
| 1.3 to 2.0" SPI module, ST7789 | 4-wire SPI + DC + RST (+ backlight) | 240x240 or 240x320 | 3.3 V [E] | 6 to 7 header pins | needs a pixel-streaming SPI block (existing `SPIHW` sends one byte per start, so a new burst block is required); no full frame in BSRAM at 16 bpp (240x240x2 B = 115 KB > 103 KB [M arithmetic]), so draw by region or use the SDRAM |
| 2.4" SPI module, ILI9341 | 4-wire SPI + DC + RST | 320x240 | 3.3 V [E] | 6 to 7 pins | same as above; 320x240x2 B = 150 KB |

- Buttons: 4 to 6 (D-pad or left/right plus start/fire), pull-ups, debounce in logic. Pin budget [E]: with the RGB panel, 6 buttons on header pins that are neither LCD nor SD nor HDMI (candidate pins 52, 53, 71, 72 as used by the NES example [C6], plus 87 and 88).
- Conflicts: RGB panel excludes HDMI at the same time (see 1.4); the SPI module leaves HDMI free, so the same game can drive both (HDMI for development, LCD for the handheld) if the video back end is separated.
- Power: from USB-C; backlight current of a 4.3" panel may reach 100 to 200 mA [E], within the USB budget.
- Rough parts list and cost range [E, no purchase made]:
  - Tang Nano 20K board: about USD 25 to 30 [C10].
  - 4.3" 480x272 RGB module (40-pin) USD 10 to 25, or SPI 2.0" ST7789 module USD 4 to 10.
  - Buttons, wire, perfboard or a small adapter: USD 5 to 10.
  - Speaker 8 ohm small, 0.5 to 3 W: USD 1 to 3.
  - USB-C cable or power bank: USD 0 to 20 (probably owned).
  - Total about USD 35 to 70 for HDMI plus LCD plus buttons, about USD 30 for HDMI only (a display is assumed).
- Fit with the board [E]: one RGB panel directly on the connector is the least wiring; an SPI module is cheapest but has more new logic.

**A3. Risks**

- No HDMI/TMDS code exists here; getting a stable serialiser on a GW2A needs the vendor serialiser primitives (OSER10) or a clever shift-register scheme; the open flow's support for them must be tried [E].
- LCD module pinouts and timing (HS/VS vs DE mode, polarity) vary; the vendor example is DE mode only [C3].
- Sound: the amplifier needs a speaker connector; mis-wiring could damage nothing but silence is possible [E].
- Real-board bring-up is slow because the flow is the open one (no vendor tool): [M] from the existing notes the signer and blinky did work.

**A4. Smallest first milestone** (on the real board: power on, picture, controls, game over, restart)

1. Own video timing + test pattern on HDMI, own 5x7 font showing a title line.
2. Paddle moved by two buttons, ball, bricks, collision; lives and game over text; start button restarts; LED shows state.
3. Square-wave sound effects on the amplifier (optional for the first milestone).

Needs: HDMI monitor, 3 buttons, the 20K board; open-flow tools from the sibling pinned `nix` flake; no new IP beyond video, button and game core. Verification before the board: Sparkle simulation of the game core against a reference model; the sibling I/O boundary checker on the top.

### 2.2 Option B: small DOS PC

**State plainly: the existing Sparkle RISC-V (RV32IMA) cannot run DOS as is.** DOS is x86 real-mode software; RV32IMA is a different instruction set, so no DOS binary executes on it. Only two routes exist: (a) an x86-compatible core in logic (below); (b) an x86 emulator running as RV32 software on the Sparkle SoC, which would additionally need a board top for that SoC (none exists [M]) and memory beyond 8 MB is not available; (b) is not examined further and its speed is unmeasured [E].

**B0. Software and legal pieces**

- The public MS-DOS source release (1.25 and 2.0 sources and binaries, 4.0 source) is under the MIT licence [C8]. The repository metadata reports MIT [M]. Check before use: any file in it that carries its own notice, and whether to use the binaries or rebuild.
- CPU core, BIOS, fonts, and games each have their own licences; the DOS licence does not cover them.
- The BIOS must be redistributable. Options: write a small own BIOS (interrupts for video, disk, keyboard) in assembly, or use a BIOS with a clear open licence from a PC-compatible project (the licence must be read per file) [E]. A BIOS from a commercial board must not be used.
- The first test programs are own `.COM` files (a few bytes to a few KB) assembled with an open assembler.
- Fonts: the PC text fonts are a rights risk; use an own 8x8 or 8x16 font.

**B1. Existing cores for 8086/8088-compatible logic**

| Core | Licence | Status | Notes |
|---|---|---|---|
| 8086 core running the original microcode | Apache-2.0 declared in README; repository metadata shows none [C4]; the author warns the microcode's copyright status limits broader or commercial use | experimental; passes 16,150 single-instruction vectors; DOS boot not claimed; about 2,500 LUT on a GW5A; targets 3 boards, none is the 20K [C4] | the microcode origin makes it a rights question for a redistributable project; unresolved |
| XT-class PC core (8088 plus PC chipset: PIC, PIT, PPI, CGA, UART) | GPL-3.0 [C7] | working FreeDOS on a few boards (Cyclone V-class) [C7] | not found on a 20K; it expects PS/2 keyboard, CGA video and an SD disk image; GPL-3.0 obliges source for the combined work |
| 186-compatible core | licence not checked [C11] | documented MS-DOS/FreeDOS support, SD disk and SDR SDRAM reference design | not on a 20K as far as found; licence and size unchecked |
| 486-class core on a larger Tang board | BSD-3-Clause [C9] | boots from an SD card on a 138K-class board | far larger than the 20K |

No existing 8086/8088 + redistributable BIOS + SD disk + display configuration on the Tang Nano 20K, or on the same FPGA, was found in this session (search only; GitHub not exhaustively searched) [M].

Prior work that helps the pieces: an SDRAM controller for the 20K under Apache-2.0 [C5]; the board's HDMI and SD pins are known [C3]; a SNES and an NES core on this board show that SD plus HDMI plus SDRAM work together on it [C6].

**B2. HDMI-first configuration**

- CPU: an 8088-compatible core, either the Apache-2.0-declared one (rights risk) or the GPL-3.0 PC core (GPL obligations); estimate 2,500 to 5,000 LUT for CPU, up to 10,000 LUT with PC chipset and CGA text [E, C4 for the core alone].
- Memory: 640 KB main memory needs the SDRAM (BSRAM is only about 103 KB [M]); SDRAM controller reuse from [C5]; clocks of the core (some MHz) leave bandwidth to spare, but SDRAM latency would dominate [E].
- Video: text mode 80x25 from a 4 KB buffer in BSRAM plus an own font ROM in BSRAM; HDMI as in A1 (640x480 text via 720x400 or scaled) [E].
- Disk: SD card in SPI mode or SD mode; BIOS INT 13h turned into a hardware sector read; sector transfers need a small state machine; the existing `SPIHW` is byte-level and would work for SD SPI mode but slowly [E].
- Input: a PC keyboard needs PS/2 (2 pins, 5 V level shifting) or USB host (no code here). A terminal over the existing UART (pins 69/70, on the USB bridge) is the cheapest first input: type on the host PC [M that the UART exists].
- Resources [E]: 5,000 to 10,000 LUT4 (25 to 50 %), 10 to 20 BSRAM, 2 PLL, SDRAM; fits on paper.
- Licences: DOS MIT [C8]; core and chipset per 1; BIOS own or open; test `.COM` own; SD image own.
- Smallest first milestone: DOS prompt, then `DIR`, then an own `.COM`: needs the CPU core running an own BIOS stub (about 1 to 2 KB assembly) in BSRAM, SDRAM control, text video, UART console, SD sector read with a FAT12/16 image carrying the MIT-licensed DOS files and the own `.COM`.

**B3. Handheld-LCD configuration**

- Same logic; the display back end changes: 80x25 text is 640x200 pixels with an 8x8 font and does not fit 480x272 (60x34 characters at 8x8). Use a 40-column or 60-column mode, so programs written for 80 columns misbehave [M arithmetic].
- Input: DOS needs a full keyboard; a handheld with 6 buttons cannot type. A USB-keyboard host or a PS/2 keyboard is needed, or a UART terminal over the USB-C port (a PC attached), which defeats the "handheld" aim [E].
- Pin budget: RGB LCD 18 pins + SD 6 pins + PS/2 2 pins + audio; the LCD pins and HDMI pins conflict, as in 1.4. SD (80 to 85) does not conflict with the LCD [M].
- Parts and cost [E]: board + RGB module + SD card + PS/2 keyboard or adapter: about USD 50 to 90.
- Power: USB-C; SD card and panel add under 300 mA [E].

**B4. Risks**

- No known working 8086-class DOS machine on this FPGA; integration is the work (CPU bus, SDRAM, SD, video, BIOS, chipset), not a part of an existing flow [M].
- Rights: microcode origin of one core; GPL-3.0 of the other; BIOS choice; font.
- Performance of a microcode 8086 core against SDRAM latency; DOS may boot but run slowly [E].
- Keyboard.

## 3. Reference article

The reference article on a small handheld build (an ESP32-S3 board with a cellular-receive firmware) was fetched through a summarising fetch tool, not by search (the search engine did not return the page) [C1]. What the summary says: it describes a desk setup, not a handheld: USB cable power, serial terminal output, no display, no buttons, no battery; open-source firmware on ESP-IDF; cover image under CC BY-SA 4.0. **It contains nothing usable for the display, buttons or power of this handheld**, and I could not read the page in full, so this is a weak negative [E]. The one transferable point: USB-only power with the USB port doubling as console, which this board also has.

## 4. NES-compatible core: separate from ROM rights

An open NES core exists for this board under GPL-3.0 [C6]. The core's licence covers its Verilog, not the cartridge ROMs, graphics or sound of any game, and the board vendor's bundle of retro games is not a redistribution grant for them. Therefore **no NES core is the default** for this handheld; it would only be used with own ROMs.

## 5. Recommendation

1. **Do Option A first, HDMI first**, then move the same game core to the LCD. Reasons: nothing outside own work and the open flow is needed; resources are a fraction of the chip (about 10 %) [E]; it meets the milestone (power on, picture, controls, game over, restart) with no rights question and no model dependency; Option B reuses A's video, button and UART pieces anyway.
2. **LCD choice: the board's 40-pin RGB connector with a 480x272 panel** for the least wiring, keeping an SPI ST7789 module as a lower-cost alternative that needs a new burst SPI block.
3. **Defer Option B**, in two steps: (i) a non-binding feasibility step, such as proving an 8088 core can run an own BIOS stub and a `.COM` in simulation; (ii) only then SDRAM, SD and DOS. DOS is a longer project, has two unresolved rights questions (microcode origin and BIOS) and a keyboard problem on a handheld.

## 6. Open decisions for the user

1. Display for the first board run: HDMI monitor first, or buy a 480x272 RGB panel now (no purchase has been made)?
2. LCD type: RGB 40-pin (more pins, no new SPI block) or SPI ST7789 (cheap, small, new burst block)?
3. Controls: onboard S1 and S2 only, or add external buttons (how many, which header pins)?
4. Sound: include sound effects in the first milestone (needs a speaker on the board's speaker header)?
5. Game name, and whether the font is own-drawn (default) or a public-domain bitmap font.
6. Option B: accept deferral, or authorize the feasibility step; decide the licence stance (GPL-3.0 core acceptable? microcode-origin core acceptable?).
7. Whether to keep the HDMI and LCD back ends both after the first milestone.
8. Whether the NES-compatible core is ever wanted (only with own ROMs).
9. Verification of header pin numbers against the board schematic before any wiring.

## 7. What was not checked

Schematic pin map for header and speaker pins; any run of tools or board; the licence files of the sibling cores' source trees beyond repository metadata; the exact GPL/other files in the PC core and 186 core; the article beyond a summary; cost ranges (estimates only); resource figures for new designs (estimates).
