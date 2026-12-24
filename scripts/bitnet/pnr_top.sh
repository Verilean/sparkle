#!/bin/bash
# Synthesis + place and route + bitstream of the FULL BitNet board top (fpga/tangNano20k/bitnet_top.v, real configuration, KV cache in the SDRAM) with the pinned tools
# (run inside the flake shell of fpga/tangNano20k/nix; notes/bitnet-tang20k/integration.md section 4).
# usage: pnr_top.sh GENDIR OUTDIR [FREQ_MHZ] [SEED]   GENDIR = directory with bitnet_gen_realkv.v, bitnet_uart_rx.v, bitnet_uart_tx.v (Tests/BitNet/BoardVerilog.lean)
#        OUTDIR must be OUTSIDE the source tree (scratch).  Writes OUTDIR/{in.v,syn.log,syn.json,pnr.log,pnr.json,bitnet.fs}; no flashing here.
# Optional environment: NEXTPNR / GOWIN_PACK = other place-and-route / packer binaries (default: the pinned ones on PATH; integration.md section 4.7 used nextpnr-himbaechel 0.11.1 + apycula 0.35),
#   (the packer runs without PYTHONPATH: inside the pinned shell that variable points to apycula 0.28 and would mix versions - observed, integration.md 4.7),
#   PNR_TIMEOUT = wall-time cap of nextpnr in seconds (default 3600), PNR_OPTS = extra nextpnr options.
# The nextpnr target frequency applies to the PLL output (the 27 MHz pin is constrained by the same --freq, the rPLL is not a timing arc for it).
set -euo pipefail
GEN=$1; W=$2; F=${3:-40.5}; SEED=${4:-1}; R=$(cd "$(dirname "$0")" && pwd); B=$R/../../fpga/tangNano20k
mkdir -p "$W"
cat "$GEN/bitnet_gen_realkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v" "$B/bitnet_link.v" "$B/bitnet_top.v" > "$W/in.v"
SYNTH_OPTS=-nolutram "$R/synth_fit.sh" "$W/in.v" bitnet_top "$W/syn" dsp
timeout "${PNR_TIMEOUT:-3600}" "${NEXTPNR:-nextpnr-himbaechel}" --device GW2AR-LV18QN88C8/I7 --vopt family=GW2A-18C --vopt cst="$B/bitnet.cst" --json "$W/syn.json" --freq "$F" --seed "$SEED" ${PNR_OPTS:-} --write "$W/pnr.json" > "$W/pnr.log" 2>&1 || true
grep -E 'Device utilisation' -A14 "$W/pnr.log" | tail -16
grep -E 'Max frequency|ERROR|Program finished' "$W/pnr.log" | tail -8
if grep -q 'Max frequency' "$W/pnr.log" && [ -s "$W/pnr.json" ]; then
  env -u PYTHONPATH -u PYTHONHOME "${GOWIN_PACK:-gowin_pack}" -d GW2A-18C -o "$W/bitnet.fs" "$W/pnr.json" && sha256sum "$W/bitnet.fs"
fi
