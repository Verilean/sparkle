# Offline walking map on the Tang Nano 20K: plan

Status: plan only. No implementation, no purchase, no board flashing, no new CPU.
Independent of the BitNet work. Not in scope: routing, address search.
Tags as in `sources.md`: **[V]** verified now, **[Q]** quoted from an earlier
report, **[E]** estimate. Anything touching real wiring that is not read from a
schematic is "unverified, check before wiring".

Goal: show visited areas and the walked track on a small offline map.

| Stage | Content | Needs |
|---|---|---|
| 0 | Measurements and schematic reading (below, section 8) | board, USB, SD card, HDMI monitor already owned |
| 1 | Pre-rendered local-area tiles on SD, shown on a display, pan/zoom by buttons. HDMI first, small LCD later. Bring-up with self-made synthetic tiles; **acceptance needs a usable local-area map** | + 4 to 6 buttons |
| 2 | External GNSS module: current position, track, visited areas | + GNSS module |
| 3 | Portable enclosure and power | later; USB power only until then |

## 1. Tile and storage format on the SD card

Design [E] (nothing built):

- **Tile**: 256x256 pixels, **4 bits per pixel indexed** (16-colour palette
  stored once per map style, RGB565 entries). One tile = 32,768 bytes = 64
  sectors of 512 bytes, so each tile is sector-aligned and needs no
  per-tile length field. 8 bpp (64 KB per tile) is the fallback if 16 colours
  look poor; RGB565 (128 KB) is not planned.
- **Zoom levels**: 4 levels, spaced by one step (each step doubles the
  resolution, tile count x4 for the same area). Pre-rendered per level; no
  on-board rendering. A level can be viewed at 1x or pixel-doubled by the
  scan-out logic (cheap, gives an in-between zoom).
- **Container**: one file, or better a raw partition / contiguous file, so that
  hardware needs only a start sector, not FAT parsing. The host tool that
  writes the card knows the start sector (stored in the header).
- **Index layout**: a header sector (magic, version, tile size, bpp, palette,
  per level: origin x/y, width, height, first sector), then tiles in
  row-major order per level. A tile's sector is
  `first + ((y - y0) * w + (x - x0)) * 64`: a dense grid needs no per-tile
  index. A missing tile is flagged by a presence bitmap (1 bit per tile).
- **Visited-area layer**: a bitmap on the card or in BSRAM, one bit per
  32x32-pixel cell at the finest level (64 bits per tile); written back at low
  rate. The track is a list of projected points (4 bytes each), appended on the
  card.
- **How many tiles** [E], at a latitude where a finest-level tile covers about
  500 m (finest tile ~250 m at one level finer):

| Area | Levels (tiles per level) | Tiles | 4 bpp | 8 bpp |
|---|---|---|---|---|
| 5 x 5 km | 9, 25, 100, 400 | ~534 | ~17 MB | ~34 MB |
| 20 x 20 km | ~144, 400, 1,600, 6,400 | ~8,500 | ~280 MB | ~560 MB |

- **SD capacity**: any ordinary card is far larger than these; capacity is not
  a constraint. The card interface is: SPI mode (existing byte-level `SPIHW`
  can be used) or 4-bit SD mode (board wires 4 data lines, see section 4).

## 2. Buffers: BSRAM vs SDRAM

BSRAM on the 20K: 46 blocks, 828 kbit, about 103 KB [Q C2]. SDRAM: 8 MB, 32-bit
SDR [Q C2]. A controller for it does not exist in this repository [V]; a
third-party one is listed in `sources.md` (read its licence file first).

Frame size (pixels x bits, bytes; KB = 1000 B, rounded) [E, arithmetic]:

| Display | Pixels | 4 bpp | 8 bpp | 16 bpp | Fits BSRAM (103 KB)? |
|---|---|---|---|---|---|
| 480x272 (RGB panel) | 130,560 | 65 KB | 131 KB | 261 KB | 4 bpp only (leaves ~38 KB) |
| 320x240 (SPI) | 76,800 | 38 KB | 77 KB | 154 KB | 4 and 8 bpp |
| 240x240 (SPI) | 57,600 | 29 KB | 58 KB | 115 KB | 4 and 8 bpp |
| 640x480 (HDMI) | 307,200 | 154 KB | 307 KB | 614 KB | none; SDRAM |

Candidate arrangement [E]:

- **Stage 1 without SDRAM**: 480x272 at 4 bpp (65 KB) in BSRAM, tiles copied
  from SD directly into the visible area; a 1-bpp overlay plane (16 KB) for
  track and position; one tile (32 KB) cannot also be staged in BSRAM, so
  stream each tile's rows from the card straight into the frame area. Total
  ~81 KB plus palette and index state: tight; not proven.
- **With SDRAM**: tile cache (3x3 tiles at 4 bpp = 295 KB, or more), full
  frame buffer(s) at 8 or 16 bpp, HDMI 640x480. More work (SDRAM controller,
  arbitration).
- **Overlay for track/position**: do not paint the track into the tile
  pixels. Keep a separate 1 bpp (or sprite-list) layer that is re-rasterised
  when the view moves; the position marker is a small sprite combined during
  scan-out. Re-rasterising cost depends on the number of track points in
  view: unmeasured.
- The display reads the buffer at the pixel rate (below); BSRAM is dual-port
  so scan-out and writes can overlap.

## 3. Throughput budget (assessment first, measurement needed)

Display rate [E]: 480x272 at 60 Hz needs a pixel clock of about 9 MHz; 640x480
at 60 Hz needs 25.175 MHz and a serial TMDS clock of ten times that (about
252 MHz). Whether the open flow and this FPGA family meet that serial rate with
the available primitives is **unverified** and must be tried. Scan-out at
9 to 25 MHz from BSRAM is well inside what the logic can do; at 4 bpp from
SDRAM the read rate is about 9 MB/s at 640x480@60 (16 bpp: about 37 MB/s),
against an SDRAM bandwidth that depends on the controller and was not measured.

SD read need for panning [E]: a full new 480x272 view at 4 bpp is 65 KB of
pixels, but at an arbitrary position it spans up to 3 tiles across (480 px over
256 px tiles) and up to 3 tiles down (272 px > 256 px), so up to **3x3 = 9
tiles = 294,912 B** when whole tiles are read. Time for 294,912 B at an
effective rate R (MB = 10^6 B):

| Effective SD read rate | Time for 9 tiles (294,912 B) |
|---|---|
| 0.25 MB/s | ~1.18 s |
| 1 MB/s | ~0.295 s |
| 3 MB/s | ~0.098 s |

Fewer tiles are read only under a pan constraint: if the view origin is kept on
a tile-aligned grid horizontally the width spans 2 tiles (480 <= 512), but the
272 px height still spans 2 or 3 rows; reading only the needed rows of each tile
(row-selective sector reads; a 256 px row at 4 bpp is 128 B, 4 rows per sector)
reduces the bytes to roughly the visible area plus sector rounding. Which of
these is used is a Stage 1 design choice; the table above is the unconstrained
worst case.

Stepwise panning (edge strips of one tile row or column) needs far less.
The acceptance question is "how long after a button press does the new view
appear"; roughly 0.5 s for a screen jump may be acceptable, to be decided on
the board.

Does the existing SPI block suffice? The existing block moves one byte per
`start`, with `done` back [V `IP/Bus/SPIHW.lean`]. That does **not** by itself
mean a new burst block is needed: a small control state machine that issues the
next `start` on `done` (streaming with control) may already give enough
throughput. The per-byte gap (cycles between `done` and the next `start`
taking effect) is not known. The SPI clock is also limited by the system
clock: the earlier signer top ran at 13.5 MHz [Q], so SCLK would be under
6.75 MHz and raw rate under 0.8 MB/s before gaps, which is in the 0.25 to
1 MB/s band above. A faster clock from the PLL is possible. **What must be
measured** (Stage 0):

1. Per-byte gap of `SPIHW` in a streaming loop at the intended clock, and the
   reuse boundary: `SPIHW` drives its own `cs`, low on `start` and high again
   after every byte [V `IP/Bus/SPIHW.lean` lines 172-175], whereas SD commands
   and multi-block reads need CS held low across many bytes. So the SD path
   uses an independent CS held by the SD controller (the block's `cs` output
   left unused), or a modified block; check this with a multi-byte waveform in
   simulation (sequence of bytes, CS, SCLK and gaps) before any wiring.
   **Done in simulation [V], not hardware**: see `stage0-spi.md`.
   `IP/Bus/SDSPIFront.lean` wraps `SPIHW` unchanged, ignores its `cs` and holds
   an independent CS across the byte sequence (CMD0 and CMD17 frames with a
   card model pass; taking CS from SPIHW fails as a negative control). Per-byte
   gap 3 cycles (bitDiv 0) to 17 cycles (bitDiv 7) plus the controller delay,
   about 8.5 SCLK periods per byte: up to about 1.5 MB/s at 27 MHz and
   0.75 MB/s at 13.5 MHz (bitDiv 0), card latency not included.
2. Sustained sector read rate of the chosen card in SPI mode, including
   multi-block read command overhead and the card's own latency.
3. Whether 4-bit SD mode is worth the new logic (it is only needed if
   measurement 2 shows the jump time is unacceptable).
4. Time to rasterise the overlay for a typical number of track points.

Only after these decide whether a burst SPI block or SD 4-bit mode is built.

## 4. Display and header compatibility

Board facts [Q C2/C3 from vendor files, not [V]]: onboard HDMI connector,
onboard 40-pin RGB LCD connector, TF slot. Pin numbers from the vendor
constraint files [Q C3]:

| Function | FPGA pins |
|---|---|
| HDMI TMDS | clk 33/34, d0 35/36, d1 37/38, d2 39/40 |
| 480x272 RGB LCD (16-bit, DE mode) | B 27 to 31, G 32 to 37, R 38 to 42, DE 48, clock 77 |
| TF slot (SD) | clk 83, cmd 82, dat0..3 84, 85, 80, 81 |
| Audio amp | PA_EN 51, I2S 54, 55, 56 |
| Keys | 88, 87 (88 is reset in the Sparkle tops [V]) |
| USB UART bridge | FPGA RX 70, TX 69 [V `sign_z_uart.cst`] |
| LEDs | 15 to 20 [V] |

- **Conflict**: HDMI pins 33 to 40 overlap the LCD G/R pins 33 to 40 [Q C3
  lists]. HDMI and the 40-pin LCD cannot run at the same time. Stage 1 uses
  one or the other (HDMI first, LCD later), or the SPI module for the
  later stage.
- **40-pin RGB panel**: the connector wiring is the board's; the **panel's own
  pinout, logic voltage, backlight supply and polarity are unverified**.
  Connector pin order, the supply pins on it and the backlight drive differ
  between panels. Read the board schematic and the panel datasheet and compare
  pin by pin **before connecting**. Wrong supply or signal on a connector
  can damage the panel or the board; no connection is harmless until checked.
- **SPI module (ST7789/ILI9341 class)**: 4-wire SPI + data/command + reset
  (+ backlight), typically 3.3 V logic; **unverified** for any specific module.
  Which header pins carry these signals and whether the header is 3.3 V
  I/O: unverified, check the schematic.
- Candidate free pins on the headers are **unverified**: 52, 53, 71, 72 (used
  by the NES example for pads [Q C6]), 87. The NES example also uses 30/31 for
  UART, which are LCD pins. Pins 17 to 20 are also LEDs [V].

## 5. GNSS (Stage 2)

- Interface: UART from the module to an FPGA input (RX), optional FPGA TX to
  configure the module, optional 1-PPS input. A UART 8N1 receiver exists
  [V `IP/Net/UART.lean` and the receiver in `IP/Drone/UARTGPS.lean`]; the
  latter also holds a parser for the UBX position message (module-specific)
  but was written for a 200 MHz clock and 9600 baud and is simulation only [V];
  NMEA text parsing (lat/lon from `$..GGA/RMC`) is not present [V]. Which
  protocol to parse depends on the chosen module.
- Voltage: many modules use 3.3 V logic, some 5 V; the FPGA I/O and the
  header voltage are **unverified**. Check the module datasheet and the board
  I/O bank voltage before wiring; use level shifting only if needed.
- Pin budget [E]: 2 pins (RX, TX), 3 with PPS. Stage 1 needs about 4 to 6
  button pins plus the SD (6 pins, onboard slot) plus the display. With HDMI,
  LCD pins are free but only if the header actually exposes them
  (unverified); the pin list above leaves about 4 to 5 candidate header pins
  (52, 53, 71, 72, 87) which is **not enough for 6 buttons plus 3 GNSS
  pins**, so either buttons are scanned in a matrix or the console UART bridge
  pins (69/70) are reused for GNSS temporarily. Reusing 69/70 is only
  possible if the onboard USB UART bridge's output on those pins is
  disconnected or high-impedance (otherwise two drivers fight on the FPGA RX
  pin); check the schematic and the bridge firmware/jumper options first.
  Decide after reading the schematic.
- Antenna: a passive or active patch antenna with sky view; indoor bring-up
  needs recorded NMEA/UBX logs replayed over the UART (a test mode, no
  hardware needed).

## 6. Power

USB power first. **No power budget is claimed.** The supply, backlight and
regulator budget is unknown and must be set from the chosen display module
and GNSS module datasheets and a measurement of the actual draw (board alone,
board + display + backlight, + SD card during read, + GNSS during
acquisition) with a USB power meter, before assuming that a particular port
or power bank is enough. Whether the board's on-board regulator can feed an
external panel/GNSS from its pins is also unverified.

## 7. Map data, style, font: distribution and attribution conditions

Description of conditions only; this is not legal clearance. Re-read the actual
licence text for the chosen data, style and font before publishing any card
image or repository content.

- **Map data**: open map databases are typically distributed under licences
  that require attribution and, for the database, share-alike for derived
  databases. A rendered map image ("produced work") usually carries its own
  attribution requirement but different share-alike conditions. The obligation
  also applies to a card image given to others. Choose the data extract, read
  its licence, and display the required attribution text inside the
  application (an "about/credits" screen).
- **Tile servers**: public tile servers have usage policies; bulk
  downloading is generally restricted or prohibited. **Do not bulk-download
  from public tile servers.** Check the policy of any server before
  fetching even a few tiles; the preferred route is to download a data extract
  that the provider allows and render it locally.
- **Style**: a map style (colours, symbol sheets) is separately licensed from
  the data; an own style avoids a style licence. Neither an own style nor an
  own tile/storage format creates any rights over the map data: the data's
  licence and attribution terms still apply to every tile rendered from it.
- **Fonts and symbols**: a rendering font has its own licence (open font
  licences often require the licence text to travel with the font, restrict
  selling the font alone and restrict reuse of the font name for modified
  versions). Bitmap font for on-device text: an own 8x8 font, or one whose
  licence is read. Licence of map symbols or icons: read per set.
- **Synthetic tiles** for bring-up (grid, labelled coordinates, circles drawn
  by a script with the own font) have no external data conditions.
- **Own code**: the repository root licence is Apache-2.0 [V]; some files
  elsewhere carry a different notice (`sources.md`). New files need an
  explicit header. Newly written HDMI/TMDS logic has implementation rights that
  were not examined; a public specification alone is not treated as
  clearance (check any patents/royalty terms of the video interface
  before shipping hardware; development use here is separate).

## 8. FPGA resources (all [E])

| Block | LUT4 | BSRAM blocks |
|---|---|---|
| Video timing + scan-out + palette | 500 to 1,500 | 0 to 2 (palette, line buffer) |
| HDMI TMDS output (if used) | 500 to 1,500 | 0 |
| Frame in BSRAM (480x272 4 bpp) + overlay | 300 to 800 | ~37 (65 KB + 16 KB over 2.3 KB per block) |
| SD SPI reader + control | 400 to 1,000 | 1 to 2 |
| Tile address/pan/zoom control, buttons | 500 to 1,500 | 1 |
| SDRAM controller (optional) | 800 to 1,500 | 0 to 4 |
| GNSS parser + track store | 500 to 1,500 | 2 to 4 |
| Total | roughly 3,000 to 9,000 of 20,736 | roughly 41 to 50 against 46 available if a frame lives in BSRAM |

The BSRAM total is not comfortable if the whole frame is held in BSRAM; the
estimate says it must be confirmed or SDRAM used. Reference scale [Q]: an
existing matvec design used LUT4 1136 and BSRAM 1 of 46 (place-and-route only).
No comparison with the earlier game estimate is made.

## 9. Stage 0: engineering work before any wiring (not user decisions)

1. (Done: sibling branch pinned at 0231e976, see `sources.md`.) Re-check the
   paths if PR #239 changes before it merges.
2. Read the board schematic: header pins, voltage of each I/O bank, the TF
   slot, the LCD connector pinout; correct section 4.
3. Measure the four items in section 3 in simulation where possible and on
   the board where not. (Item 1, SPI gap and independent CS: done in
   simulation [V], `stage0-spi.md`; items 2 to 4 and the on-board check open.)
4. Synthetic tile generator and card-image writer (host script).
5. Choose and read the data/style/font licences (section 7).

## 10. Hardware decisions for the user

These are the only genuinely missing hardware choices:

1. **Display for Stage 1**: HDMI monitor first (assumed available), and which
   small panel later (40-pin RGB 480x272 vs SPI module) with its datasheet.
2. **GNSS module** for Stage 2 (voltage level, UART rate, protocol, antenna).
3. **SD connection**: use the onboard TF slot, or an external module.
4. **Buttons**: number and arrangement, and whether the on-board keys are used.

Not user decisions (engineering): code names, font choice, schematic checks,
tile format details, SPI vs 4-bit SD.
