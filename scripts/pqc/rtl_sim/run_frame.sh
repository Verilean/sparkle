#!/usr/bin/env bash
# RTL simulation of the framed verifier (IP.PQC.VerifierFrame) on the official vectors.
#   1. lake env lean Tests/PQC/VerifierFrameVerilog.lean          # writes /tmp/pqc_verifier_frame.sv
#   2. scripts/pqc/rtl_sim/run_frame.sh [/tmp/pqc_verifier_frame.sv] # needs iverilog, vvp
# Narrow Keccak core: lake env lean Tests/PQC/VerifierFrameNarrowVerilog.lean, then
#   scripts/pqc/rtl_sim/run_frame.sh /tmp/pqc_verifier_frame_narrow.sv
# The DUT module (verifierFrameRtl or verifierFrameNarrowRtl) is taken from the file; DUT=<name> overrides.
# Expected value = status*256 + payload byte (status*256 + 255 when there is no payload).
set -euo pipefail
SV=${1:-/tmp/pqc_verifier_frame.sv}
H=$(dirname "$0")
if [ -z "${DUT:-}" ]; then
  for m in verifierFrameRtl verifierFrameNarrowRtl; do
    if grep -Eq "^module $m( |\(|$)" "$SV"; then if [ -n "${DUT:-}" ]; then DUT=ambiguous; else DUT=$m; fi; fi
  done
fi
case "${DUT:-}" in ""|ambiguous) echo "run_frame.sh: cannot pick the DUT module in $SV; set DUT=<module>" >&2; exit 2 ;; esac
echo "DUT: $DUT ($SV)"
D=$(mktemp -d)
python3 -I "$H/make_vectors.py" "$D"
iverilog -g2012 -DFRAME_DUT="$DUT" -o "$D/tb.vvp" "$H/tb_frame.sv" "$SV"
fail=0
run() { full=$(vvp -n "$D/tb.vvp" "$@" 2>&1); r=$(echo "$full" | grep RESULT || true); echo "${r:-RESULT missing FAIL}"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
  if echo "$full" | grep -q "ERROR"; then echo "$full" | grep ERROR; fail=1; fi; }
while read -r n e _; do echo -n "$n: "; run +HEX="$D/$n.hex" +CMD=1 +LEN=6852 +EXP=$e; done < "$D/cases.txt"
echo -n "VERIFY len 6853 -> length: "; run +HEX="$D/accept_std.hex" +CMD=1 +LEN=6853 +EXP=$((1 * 256 + 255))
echo -n "unknown cmd 0x07 len 3 -> unknown: "; run +CMD=7 +LEN=3 +EXP=$((2 * 256 + 255))
echo -n "SIGN 0x03 len 40 -> unknown: "; run +CMD=3 +LEN=40 +EXP=$((2 * 256 + 255))
rm -rf "$D"
[ $fail = 0 ] && echo "RTL frame: ALL PASS" || { echo "RTL frame: FAIL"; exit 1; }
