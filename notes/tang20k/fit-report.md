# Tang Nano 20K matvec: fit report

Status: work note (Issue sparkle-tang20k-bitlinear-fit). No board run: this is synthesis and place and
route only.

## Source and tools

- Source: the commit that adds `fpga/tangNano20k/nix/flake.lock` (feat/tang20k-bitlinear).
- Verilog: `lake env lean fpga/tangNano20k/GenMatVecSynth.lean` → `fpga/tangNano20k/build/matvec.v`
  (1378 lines, 5 modules; kjob-run-sparkle-tang20k-3178). Top wrapper `fpga/tangNano20k/matvec_top.v`
  (rPLL 27 → 13.5 MHz, power-on reset + button, pins of `matvec.cst` = the signer's pins).
- Build: `nix develop path:fpga/tangNano20k/nix -c fpga/tangNano20k/matvec_build.sh`, with the
  flake locked to nixpkgs `b6018f87da91d19d0ab4cf979885689b469cdd41` (nixos-25.11, 2026-06-30):
  - Yosys 0.55 (git sha1 60f126cd00c94892782470192d6c9f7abebe7c05, g++ 14.3.0 -fPIC -O3)
  - "nextpnr-himbaechel" -- Next Generation Place and Route (Version nextpnr-refs/tags/nextpnr-0.9)
  - gowin_pack: /nix/store/b4lhibs1ysc1x6wpr5rw80fs5sbxlxm3-python3.13-apycula-0.28/bin/gowin_pack

## Result (pinned tools)

yosys `synth_gowin -top matvec_top`:

```
   Number of cells:               2003
     $scopeinfo                      6
     ALU                           312
     DFF                            28
     DFFC                           41
     DFFCE                         184
     DFFE                           10
     DFFR                           24
     DFFRE                         107
     DFFS                            4
     DFFSE                           9
     DPX9B                           1
     GND                             1
     IBUF                            3
     LUT1                          161
     LUT2                          227
     LUT3                          212
     LUT4                          376
     MUX2_LUT5                     179
     MUX2_LUT6                      48
     MUX2_LUT7                      16
```

nextpnr-himbaechel `--device GW2AR-LV18QN88C8/I7`, utilisation (non-zero rows):

```
VCC:       1/      1   100%
IOB:      10/    384     2%
LUT4:    1136/  20736     5%
MUX2_LUT5:     179/  10368     1%
MUX2_LUT6:      48/   5184     0%
MUX2_LUT7:      16/   2592     0%
MUX2_LUT8:       5/   2592     0%
ALU:     366/  15552     2%
GND:       1/      1   100%
DFF:     407/  15552     2%
RAM16SDP4:      40/    648     6%
BSRAM:       1/     46     2%
GSR:       1/      1   100%
rPLL:       1/      2    50%
BUFG:       1/     24     4%
```

Timing: `matvec_build.sh` passes `--freq 13.5` (the board clock `clk_div` = rPLL 27 MHz / 2), so nextpnr
checks against 13.5 MHz rather than its default 12 MHz, and the script exits non-zero unless the
post-route report for `clk_div` says `PASS at 13.50 MHz` (a run checked at 12 MHz, a FAIL, or a missing
report is rejected):

```
Max frequency for clock 'clk_div': 97.35 MHz (PASS at 13.50 MHz)
Max frequency for clock 'clk_div': 157.26 MHz (PASS at 13.50 MHz)
```

The constraint changed only the check: the placement and the bitstream hash are the same as the earlier
pinned run without it (which reported `PASS at 12.00 MHz`).

The last line is after routing. nextpnr-himbaechel reports setup timing only here; no hold analysis is
claimed.

- Not yet in the design (noted for the board units): the reset is not synchronised to `clk_div`
  and the rPLL `LOCK` output is not used to hold the design in reset.
- **Weights map to block RAM**: one `DPX9B` (BSRAM 1/46), as the contract hoped (§3); x, y and the
  receive buffer are distributed RAM (`RAM16SDP4` 40/648).
- Bitstream: `gowin_pack -d GW2A-18C` → `build/matvec.fs`, sha256 `b9fb649db6098ca76d6a17be56138e2f45c3317abf0bf4a6ec7b5e92f117ab16` (not committed; rebuild with
  the commands above).

## Earlier run with newer, unpinned tools

Before the lock was available, the same sources were built with the host's nixpkgs (Yosys 0.62, nextpnr
0.10, apycula 0.32): LUT4 1636/20736 (7%), DFF 647, ALU 366, BSRAM 1/46, RAM16SDP4 40, post-route Fmax
174.19 MHz, bitstream sha256 7331a903…. The design fits with either tool set; the numbers above are the
pinned record.

## Simulation of the same top

The serial top `matVecSerial` (UART + protocol + core), which `matVecBoardTop` instantiates, is
simulated bit by bit with the host model in `lake exe tang20k-matvec-proto-test` (IP Tests). The
wrapper's rPLL, reset synchronisation and pins are not simulated.

## Not covered

Anything on the board: the link, the bridge, the real clock, and the bitstream's behaviour.
