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

echo "== nextpnr-himbaechel (--device $DEVICE_PNR) =="
nextpnr-himbaechel --device "$DEVICE_PNR" --vopt family=GW2A-18C --vopt cst="$CST" \
    --json "$B/matvec.json" --write "$B/matvec_pnr.json" > "$B/matvec_pnr.log" 2>&1
grep -iE "utilisation|Info: +[A-Z_0-9]+: +[0-9]+/|Max frequency|hold|error" "$B/matvec_pnr.log" | tail -30 || true

echo "== gowin_pack (-d $DEVICE_PACK) =="
gowin_pack -d "$DEVICE_PACK" -o "$B/matvec.fs" "$B/matvec_pnr.json"
sha256sum "$B/matvec.fs" | tee "$B/matvec_fs.sha256"
echo "OK -> $B/matvec.fs"
