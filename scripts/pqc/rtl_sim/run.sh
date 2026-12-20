#!/usr/bin/env bash
# RTL simulation of the generated verifier (IP.PQC.VerifierHW) on the official vectors.
#   1. lake env lean Tests/PQC/VerifierHWVerilog.lean        # writes /tmp/pqc_verifier_hw.sv
#   2. scripts/pqc/rtl_sim/run.sh [/tmp/pqc_verifier_hw.sv]   # needs Icarus Verilog (iverilog, vvp)
set -euo pipefail
SV=${1:-/tmp/pqc_verifier_hw.sv}
D=$(mktemp -d)
python3 -I "$(dirname "$0")/make_vectors.py" "$D"
iverilog -g2012 -o "$D/tb.vvp" "$(dirname "$0")/tb.sv" "$SV"
fail=0
while read -r n e; do
  r=$(vvp -n "$D/tb.vvp" +HEX="$D/$n.hex" +EXP="$e" | grep RESULT)
  echo "$n: $r"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
done < "$D/cases.txt"
rm -rf "$D"
[ $fail = 0 ] && echo "RTL: ALL PASS" || { echo "RTL: FAIL"; exit 1; }
