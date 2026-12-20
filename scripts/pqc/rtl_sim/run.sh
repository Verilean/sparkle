#!/usr/bin/env bash
# RTL simulation of the generated verifier core (IP.PQC.VerifierHW) on the official vectors:
# the six Spec.lean cases and the ten Foundry vectors (accept and cycle count each), back to back
# (accept_std, reject_reversed) and a reset in the middle of a run (accept_std).
#   1. lake env lean Tests/PQC/VerifierHWVerilog.lean        # writes /tmp/pqc_verifier_hw.sv
#   2. scripts/pqc/rtl_sim/run.sh [/tmp/pqc_verifier_hw.sv]   # needs Icarus Verilog (iverilog, vvp)
# Pinned tools: nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/run.sh ...
set -euo pipefail
SV=${1:-/tmp/pqc_verifier_hw.sv}
D=$(mktemp -d)
python3 -I "$(dirname "$0")/make_vectors.py" "$D"
iverilog -g2012 -o "$D/tb.vvp" "$(dirname "$0")/tb.sv" "$SV"
fail=0
run() { full=$(vvp -n "$D/tb.vvp" "$@" 2>&1); r=$(echo "$full" | grep RESULT || true); echo "${r:-RESULT missing FAIL}"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
  if echo "$full" | grep -q "ERROR"; then echo "$full" | grep ERROR; fail=1; fi; }
n=0
while read -r name e c; do
  echo -n "$name: "; run +HEX="$D/$name.hex" +EXP="$e" +CYC="$c"; n=$((n + 1))
done < "$D/cases.txt"
echo -n "accept_std: "; run +HEX="$D/accept_std.hex" +EXP=1 +CYC=142648 +MODE=1
echo -n "reject_reversed: "; run +HEX="$D/reject_reversed.hex" +EXP=0 +CYC=33686 +MODE=1
echo -n "accept_std: "; run +HEX="$D/accept_std.hex" +EXP=1 +CYC=142648 +MODE=2
rm -rf "$D"
echo "$n vectors + 2 back-to-back + 1 reset"
[ $fail = 0 ] && echo "RTL: ALL PASS" || { echo "RTL: FAIL"; exit 1; }
