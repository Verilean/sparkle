#!/usr/bin/env bash
# Tang Nano 20K build for the ternary matvec unit (notes/tang20k/bitlinear-plan.md).
# Tools are pinned by the repository flake:  nix develop path:fpga/tangNano20k/nix -c fpga/tangNano20k/matvec_build.sh
#   1. lake env lean fpga/tangNano20k/GenMatVecSynth.lean   # -> build/matvec.v (repo root)
#   2. fpga/tangNano20k/matvec_build.sh                            # yosys -> nextpnr -> gowin_pack
#   3. fpga/tangNano20k/matvec_build.sh flash | flash-spi          # openFPGALoader (needs the board)
set -euo pipefail
cd "$(dirname "$0")"

DEVICE_PNR="GW2AR-LV18QN88C8/I7"
DEVICE_PACK="GW2A-18C"
TOP="matvec_top"
CST="matvec.cst"
B=build
FREQ_MHZ="13.5"   # clk_div = rPLL 27 MHz / 2 (matvec_top.v); nextpnr checks every clock against this

case "${1:-build}" in
  flash)     exec openFPGALoader -b tangnano20k "$B/matvec.fs" ;;
  flash-spi) exec openFPGALoader -b tangnano20k -f "$B/matvec.fs" ;;
esac

{ echo "tools:"; yosys -V; nextpnr-himbaechel --version 2>&1 | head -1
  echo "gowin_pack: $(readlink -f "$(command -v gowin_pack)")"; } | tee "$B/matvec_tools.txt"

echo "== yosys (synth_gowin, -top $TOP) =="
yosys -p "read_verilog -sv $B/matvec.v; read_verilog -sv ${TOP}.v; \
          synth_gowin -top $TOP -json $B/matvec.json" > "$B/matvec_yosys.log" 2>&1
grep -A40 "Printing statistics" "$B/matvec_yosys.log" | grep -E "cells|LUT|DFF|ALU|BSRAM|SDP|DP|SP|RAM|MUX" | tail -25 || true

echo "== I/O boundary check (scripts/fpga/io_boundary.py; C1/C2 required, C3/C4 report-only) =="
python3 -I ../../scripts/fpga/io_boundary.py "$B/matvec.json" io/matvec_top.spec.json | tee "$B/matvec_io_boundary.txt"

echo "== nextpnr-himbaechel (--device $DEVICE_PNR) =="
nextpnr-himbaechel --device "$DEVICE_PNR" --freq "$FREQ_MHZ" --vopt family=GW2A-18C --vopt cst="$CST" \
    --json "$B/matvec.json" --write "$B/matvec_pnr.json" > "$B/matvec_pnr.log" 2>&1
grep -iE "utilisation|Info: +[A-Z_0-9]+: +[0-9]+/|Max frequency|hold|error" "$B/matvec_pnr.log" | tail -30 || true
# The last (post-route) report for clk_div must pass at the board frequency, not the tool default.
last=$(grep "Max frequency for clock 'clk_div'" "$B/matvec_pnr.log" | tail -1)
case "$last" in
  *"PASS at ${FREQ_MHZ}0 MHz"*|*"PASS at ${FREQ_MHZ} MHz"*) echo "timing: $last" ;;
  *) echo "timing check failed (want PASS at $FREQ_MHZ MHz): ${last:-no clk_div report}" >&2; exit 1 ;;
esac

echo "== gowin_pack (-d $DEVICE_PACK) =="
gowin_pack -d "$DEVICE_PACK" -o "$B/matvec.fs" "$B/matvec_pnr.json"
sha256sum "$B/matvec.fs" | tee "$B/matvec_fs.sha256"
echo "OK -> $B/matvec.fs"
