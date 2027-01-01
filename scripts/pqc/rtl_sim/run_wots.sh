#!/usr/bin/env bash
# RTL simulation (Icarus) of the generated WOTS public-key unit (IP.PQC.WotsHW) against the independent Python
# reference (pqc_ref.py) on the cases of Tests/PQC/WotsHWJIT.lean, cycle count included.
#   1. kjob lake build Tests.PQC.WotsHWVerilog       # writes /tmp/pqc_wots_hw.sv
#   2. nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/run_wots.sh [/tmp/pqc_wots_hw.sv]
# Fails on a simulator ERROR, a missing RESULT line, or any FAIL. Environment: BENCH_EXPECT_MUTATE=1 corrupts
# one expected pk (negative control; the script must then exit non-zero).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
SV=${1:-/tmp/pqc_wots_hw.sv}
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
python3 -I "$HERE/make_wots_vectors.py" "$D"
iverilog -g2012 -o "$D/tb.vvp" "$HERE/tb_wots.sv" "$SV"
fail=0; n=0
while read -r name f mode layer tree leaf pk cyc; do
  if [ "${BENCH_EXPECT_MUTATE:-0} $n" = "1 0" ]; then c=${pk:0:1}; if [ "$c" = f ]; then c=0; else c=f; fi; pk="$c${pk:1}"; fi
  echo -n "$name: "
  full=$(vvp -n "$D/tb.vvp" +HEX="$D/$f.hex" +MODE="$mode" +LAYER="$layer" +TREE="$tree" +LEAF="$leaf" +EXP="$pk" +CYC="$cyc" 2>&1) || true
  r=$(echo "$full" | grep RESULT || true); echo "${r:-RESULT missing FAIL}"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
  if echo "$full" | grep -q "ERROR"; then echo "$full" | grep ERROR; fail=1; fi
  n=$((n + 1))
done < "$D/cases.txt"
echo "$n cases"
[ $fail = 0 ] && echo "RTL WotsHW: ALL PASS" || { echo "RTL WotsHW: FAIL"; exit 1; }
