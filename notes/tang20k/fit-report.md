# Tang Nano 20K matvec: fit report

Status: work note (Issue sparkle-tang20k-bitlinear-fit). No board run: this is synthesis and place and
route only.

## Source and tools

- Source: the commit that adds this note (feat/tang20k-bitlinear). The built tree was the same files on
  top of 96287deb, uncommitted at build time.
- Verilog: `lake env lean fpga/tangNano20k/GenMatVecSynth.lean` → `fpga/tangNano20k/build/matvec.v`
  (1378 lines, 5 modules; kjob-run-sparkle-tang20k-3178). Top wrapper `fpga/tangNano20k/matvec_top.v`
  (rPLL 27 → 13.5 MHz, power-on reset + button, pins of `matvec.cst` = the signer's pins).
- Build: `fpga/tangNano20k/matvec_build.sh`, run on mkvs-macpro with
  `nix shell nixpkgs#yosys nixpkgs#nextpnr nixpkgs#python3Packages.apycula` (the host's nixpkgs):
  - Yosys 0.62 (git sha1 v0.62, g++ 15.3.0 -fPIC -O3)
  - "nextpnr-himbaechel" -- Next Generation Place and Route (Version nextpnr-0.10)
  - gowin_pack: /nix/store/ighrvnlqmzvyw30cwiah5lr5p0zxb6wz-python3.13-apycula-0.32/bin/gowin_pack
- The repository flake `fpga/tangNano20k/nix/flake.nix` names the same packages; its lock could not be
  created on this host yet (the nixpkgs fetch did not finish; kjob pods cannot reach channels.nixos.org).
  Until it is locked, the versions above are the record.

## Result

yosys `synth_gowin -top matvec_top` (cells):

```
     1222 cells
        1   DPX9B
        1   GND
        3   IBUF
      120   LUT1
      217   LUT2
      227   LUT3
      386   LUT4
      158   MUX2_LUT5
       37   MUX2_LUT6
       13   MUX2_LUT7
        4   MUX2_LUT8
        7   OBUF
       40   RAM16SDP4
        1   VCC
      312   ALU
       28   DFF
       41   DFFC
      184   DFFCE
       10   DFFE
       24   DFFR
      107   DFFRE
        4   DFFS
        9   DFFSE
```

nextpnr-himbaechel `--device GW2AR-LV18QN88C8/I7`, utilisation (non-zero rows):

```
	                 VCC:       1/      1   100%
	                 IOB:      10/    384     2%
	                LUT4:    1636/  20736     7%
	           MUX2_LUT5:     158/  10368     1%
	           MUX2_LUT6:      37/   5184     0%
	           MUX2_LUT7:      13/   2592     0%
	           MUX2_LUT8:       4/   2592     0%
	                 ALU:     366/  15552     2%
	                 GND:       1/      1   100%
	                 DFF:     647/  15552     4%
	           RAM16SDP4:      40/    648     6%
	               BSRAM:       1/     46     2%
	                 GSR:       1/      1   100%
```

Timing (nextpnr; the clock was not constrained, so the tool checks against its default 12 MHz; the
board runs the design at 13.5 MHz):

```
Max frequency for clock 'clk_div': 127.16 MHz (PASS at 12.00 MHz)
Max frequency for clock 'clk_div': 174.19 MHz (PASS at 12.00 MHz)
```

The last line is after routing. nextpnr-himbaechel reports setup timing only here; no hold analysis is
claimed.

- **Weights map to block RAM**: one `DPX9B` (BSRAM 1/46), as the contract hoped (§3); x, y and the
  receive buffer are distributed RAM (`RAM16SDP4` 40/648).
- Bitstream: `gowin_pack -d GW2A-18C` → `build/matvec.fs`, sha256
  `7331a90345c4705cf8f8d8b34afc4feca5659373705e70bd444259de7f2dff0c` (not committed; rebuild with the commands above).

## Simulation of the same top

The serial top `matVecSerial` (UART + protocol + core), which `matVecBoardTop` instantiates, is
simulated bit by bit with the host model in `lake exe tang20k-matvec-proto-test` (IP Tests). The
wrapper's rPLL, reset synchronisation and pins are not simulated.

## Not covered

Anything on the board: the link, the bridge, the real clock, and the bitstream's behaviour.
