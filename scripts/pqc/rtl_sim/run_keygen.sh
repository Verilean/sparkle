#!/usr/bin/env bash
# RTL simulation (Icarus) of the generated keygen tree unit (IP.PQC.KeygenHW) against the independent Python
# reference (pqc_ref.py): every kept node, surrogate, P, prf and root read through the read port, the pk, the
# cycle count of Tests/PQC/KeygenHWJIT.lean, a flipped-S control and a reset mid-run followed by a clean run.
#   1. kjob lake build Tests.PQC.KeygenHWVerilog      # writes /tmp/pqc_keygen_hw.sv
#   2. nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/run_keygen.sh [/tmp/pqc_keygen_hw.sv] [bmax]
# bmax (default 2; 3 is about 10 minutes of simulator time more). Fails on a simulator ERROR, a missing
# RESULT line, or any FAIL. BENCH_EXPECT_MUTATE=1 corrupts the first node of the first case (negative control).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
SV=${1:-/tmp/pqc_keygen_hw.sv}
BMAX=${2:-2}
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
python3 -I "$HERE/make_keygen_vectors.py" "$D" "$BMAX"
iverilog -g2012 -o "$D/tb.vvp" "$HERE/tb_keygen.sv" "$SV"
fail=0; n=0
while read -r name seed man mode b cyc neq; do
  if [ "${BENCH_EXPECT_MUTATE:-0} $n" = "1 0" ]; then   # flip the first nibble of the first kept node
    python3 -I -c 'import sys; p=sys.argv[1]; L=open(p).read().split("\n"); f=L[1].split(" "); f[3]=("0" if f[3][0]!="0" else "1")+f[3][1:]; L[1]=" ".join(f); open(p,"w").write("\n".join(L))' "$D/$man.man"
  fi
  echo -n "$name: "
  args=(+SEED="$D/$seed.hex" +MAN="$D/$man.man" +B="$b" +MODE="$mode" +CYC="$cyc")
  [ "$neq" = "-" ] || args+=(+NEQ="$neq")
  full=$(vvp -n "$D/tb.vvp" "${args[@]}" 2>&1) || true
  r=$(echo "$full" | grep RESULT || true); echo "${r:-RESULT missing FAIL}"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
  if echo "$full" | grep -q "ERROR"; then echo "$full" | grep ERROR; fail=1; fi
  n=$((n + 1))
done < "$D/cases.txt"
echo "$n cases"
[ $fail = 0 ] && echo "RTL KeygenHW: ALL PASS" || { echo "RTL KeygenHW: FAIL"; exit 1; }
