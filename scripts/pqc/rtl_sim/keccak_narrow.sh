#!/usr/bin/env bash
# RTL simulation of the generated narrow Keccak-f core (IP.Crypto.Keccak256Narrow) in Icarus Verilog.
#   1. kjob lake build IP.Crypto.Keccak256Narrow && kjob lake env lean Tests/PQC/KeccakNarrowVerilog.lean
#      (writes /tmp/pqc_keccak_narrow.sv)
#   2. scripts/pqc/rtl_sim/keccak_narrow.sh [/tmp/pqc_keccak_narrow.sv]    # needs iverilog, vvp
# Pinned tools: nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/keccak_narrow.sh ...
set -euo pipefail
SV=${1:-/tmp/pqc_keccak_narrow.sv}
D=$(mktemp -d)
H=$(dirname "$0")
python3 -I "$H/keccak_narrow_vectors.py" "$D/vec.hex"
NV=$(( $(wc -l < "$D/vec.hex") / 50 ))
iverilog -g2012 -o "$D/tb.vvp" "$H/keccak_narrow_tb.sv" "$SV"
full=$(vvp -n "$D/tb.vvp" +VEC="$D/vec.hex" +NV="$NV" 2>&1)
echo "$full" | grep -E "RESULT|ERROR" || echo "RESULT missing"
rm -rf "$D"
echo "$full" | grep -q "RESULT.*PASS" && ! echo "$full" | grep -q ERROR && echo "RTL: ALL PASS" || { echo "RTL: FAIL"; exit 1; }
