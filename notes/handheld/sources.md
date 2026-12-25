# Handheld notes: sources and provenance

Replaces the old `[C1..C11]` index, which was never committed. Source
repositories are described without owner names and pinned by commit SHA;
the full addresses are recorded only in the internal tracking Issue, not in this
repository. **The external retrieval path is therefore incomplete**: an outside
reader can verify a fetched revision against the SHAs here but cannot locate
the repositories from this repository alone. Whether the addresses may be
published follows the same open decision as the BitNet notes (source URLs
containing account handles); publishing them, or an equivalent public list, is
required before these notes are used as public evidence.
Revisions were read with `git ls-remote <address> HEAD` on 2026-12-21.

Three classes of statement are kept apart everywhere in these notes:

- **[V]** verified now: a file in this repository read at the SHA named below,
  or a remote HEAD SHA queried now.
- **[Q]** quoted from an earlier report (`C#` below, or the sibling branch's fit report);
  not re-checked now.
- **[E]** estimate.

## Local repository (this repository)

Base for the earlier note: `5818b1460bd0221a798fe880a1e02a950503eb4d`;
checked now at `d91e8ddc484182c8697f66cd0771fa42af69a66d` (only `notes/`
differs). Blob ids are for the file at that commit.

| File checked now | Blob | What was read |
|---|---|---|
| `LICENSE` | d645695673 | Apache License 2.0 text |
| `README.md` | (line 651) | states Apache-2.0 for the repository |
| `linux-patches/sparkle-bitnet.c`, `.h` | (SPDX line 1) | **GPL-2.0**, not Apache: a licence notice other than the root one |
| `IP/Bus/SPIHW.lean` | ef01c03b6d | header: single-byte SPI master, four modes, `start`/`done` per byte |
| `IP/Drone/UARTGPS.lean` | 53be4d6d0e | UART receiver plus UBX-NAV-PVT parser (lat/lon/height), 9600 baud default; simulation only, written for a 200 MHz clock |
| `fpga/tangNano20k/sign_z_uart.cst` | 429d28393e | pins: clk 4, rst 88, UART 69/70, LEDs 15 to 20 |
| `fpga/tangNano20k/` (listing) | - | signer, blinky and UART tops; no display, SD or SDRAM top |
| `IP/Video/` (listing) | - | only `H264*`; no display path |

Search done now (file-name list, and a content search of `.lean`, `.v`, `.cst`
for TMDS, ST7789, ILI9341, SDRAM, NMEA, framebuffer): no video output, SD,
SDRAM, LCD or framebuffer code. Content hits were H.264 decoder files, a
drone SBUS file and `IP/RV32/Bus.lean`, none a display or SDRAM path. NMEA/UBX:
only `UARTGPS.lean` (UBX).

Licence notices actually seen: root `LICENSE`/`README.md` (Apache-2.0) and the
GPL-2.0 SPDX lines above. **Not** done: a per-file header audit of the whole
tree. So these notes do not say that all code is Apache-2.0; they say the root
licence is Apache-2.0 and at least the two files above carry a different one.

## Sibling branch (board tops, FPGA flow)

"Sibling" is this same repository, branch `fpga/io-boundary` (PR #239, open, not
merged), at `0231e9767827e813b1530a486622a29c1146ee19` (remote branch head, checked
by the coder after this revision was written). Paths present at that SHA: [V]
`notes/tang20k/fit-report.md` (lines 53/60/62: LUT4 1136/20736, DFF 407/15552,
BSRAM 1/46; 13.5 MHz timing gate, place-and-route only, not run on a board),
`fpga/tangNano20k/matvec_top.v`, `matvec.cst`, `matvec_build.sh`,
`fpga/tangNano20k/nix/flake.nix` + `flake.lock` (pinned tool flake),
`scripts/fpga/io_boundary.py` (I/O boundary checker). The figures are read from
that report (a recorded result); the fit itself was not re-run for these notes.
Until PR #239 merges, these paths exist only on that branch.

## External sources (all [Q]: earlier report, plus a SHA queried now)

| Id | Description | Pinned revision (remote HEAD, now) | What the earlier report took from it |
|---|---|---|---|
| C1 | Reference article, ESP32-S3 desk build | not pinned (web page; summary only) | no display, buttons or battery; nothing usable |
| C2 | Board vendor wiki | not pinned (web page) | resources: 20736 LUT4, 46 BSRAM, 8 MB SDRAM, 27 MHz, HDMI, 40-pin LCD, TF slot, I2S amp; the pin map there is an image and was not read |
| C3 | Board vendor example repository (no licence file) | e23949a0a77381b94960cbc4e97a7c5e5ba8d222 | pin numbers from `.cst` files for HDMI, audio, 480x272 RGB LCD, NES example; facts only, copy nothing else |
| C4 | 8086 microcode-based core; README states Apache-2.0, experimental, about 2500 LUT on another FPGA family | 596d9a6616b90c31f35b0d0947d4c1b11aa7a674 | DOS option only |
| C5 | SDRAM controller for this board (Apache-2.0 per hosting metadata) | 918ae4143eed676d29b706df6ec7ebcb61e257c1 | candidate reference for an SDRAM stage; read its licence file before reuse |
| C6 | NES core for this board (GPL-3.0 per metadata); a fork; a SNES core | NES 5b24a710b176fc33575cb7a69d3afabad92f1f7d (fork: same value); SNES 5f0ef193145f67bded7f73f2c477ac8da4d85f7e | pad pins 17-20, 52/53, 71/72; UART 30/31 (header usage example) |
| C7 | PC/XT core (GPL-3.0 per metadata); a port | core bd02ffabf1f45bf4a19efbfd482f86188229c67d; port 5ba1b602da3890607a8764a26ba7b990d1c5d41b | DOS option only |
| C8 | DOS source release (MIT per metadata) | 2d04cacc5322951f187bb17e017c12920ac8ebe2 | DOS option only |
| C9 | 486-class core on a larger board (BSD-3-Clause per metadata) | b3de0a803cd44b61f482872df3546e604b8edf01 | DOS option only |
| C10 | Press article, board price about USD 25 | not pinned (web page) | price estimate |
| C11 | 186-compatible core, licence not checked | not pinned (project page) | DOS option only |

"Per metadata" means the hosting service's licence field, not a read licence
file. Licence statements about C4 to C9 are therefore [Q] and must be re-read
from the licence files at the pinned SHAs before any reuse.
