#!/bin/bash
# Place and route of the generated top with the pinned nextpnr-himbaechel (inside the flake shell of fpga/tangNano20k/nix).
# usage: pnr_fit.sh GEN.v OUTDIR [FREQ_MHZ] [dsp|nodsp]     GEN.v = bitnet_gen_realkv.v of Tests/BitNet/BoardVerilog.lean
set -euo pipefail
GEN=$1; W=$2; F=${3:-99}; MODE=${4:-dsp}; R=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"; cat "$GEN" "$R/fit_top.v" > "$W/in.v"
"$R/synth_fit.sh" "$W/in.v" fit_top "$W/syn" "$MODE"
nextpnr-himbaechel --device GW2AR-LV18QN88C8/I7 --vopt family=GW2A-18C --vopt cst="$R/fit.cst" --json "$W/syn.json" --freq "$F" --write "$W/pnr.json" > "$W/pnr.log" 2>&1 || true
grep -E 'Device utilisation' -A14 "$W/pnr.log" | tail -16
grep -E 'Max frequency|ERROR|Program finished' "$W/pnr.log" | tail -6
