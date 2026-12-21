#!/usr/bin/env bash
# RTL simulation (Icarus) of the generated keygen tree unit (IP.PQC.KeygenHW or KeygenHWNarrow) against the
# independent Python reference (pqc_ref.py): every kept node, surrogate, P, prf and root read through the read
# port against the exact expected entry set, the pk, the cycle count of the JIT tests (where measured), the
# output-holding control (seed load without start), a flipped-S control and a reset mid-run.
#   1. kjob lake build Tests.PQC.KeygenHWVerilog      # or: lake build ...; lake env lean Tests/PQC/KeygenHWVerilog.lean
#                                                     # writes /tmp/pqc_keygen_hw.sv (narrow: KeygenHWNarrowVerilog)
#   2. nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/run_keygen.sh [SV] [bmax] [--only B] [--seed FILE] [--ctl]
# SV default /tmp/pqc_keygen_hw.sv. bmax (default 2; 3 is about 10 minutes of simulator time more).
# --only B: the single case b = B (1..10), e.g. `run_keygen.sh sv --only 10` (about 9 hours of simulator time,
#   2,060 entries, 75,309,890 cycles; no measured cycle count for b = 4..9 and the narrow core b >= 3:
#   "cycles not checked"). --seed FILE: 32 lines of one hex byte (default 0x80..0x9f); --ctl: holding control.
# The cycle limit passed to vvp is derived from b: 80,000 * 2^b + 1,000,000.
# KEYGEN_VEC_DIR=DIR keeps the generated seed, manifests and cases.txt in DIR. PQC_CORE=narrow selects the narrow-core cycle counts. Fails (exit 1) on a simulator ERROR, a missing RESULT
# line, a FAIL, or a nonzero vvp exit. BENCH_EXPECT_MUTATE=1 corrupts the first node of the first case,
# BENCH_EXPECT_DROP=1 drops the last manifest entry of the first case (negative controls: must fail).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
SV=/tmp/pqc_keygen_hw.sv
if [ $# -gt 0 ] && [ "${1#--}" = "$1" ]; then SV=$1; shift; fi
BMAX=2
if [ $# -gt 0 ] && [ "${1#--}" = "$1" ]; then BMAX=$1; shift; fi
VARGS=()
while [ $# -gt 0 ]; do
  case "$1" in
    --only|--seed) VARGS+=("$1" "$2"); shift 2 ;;
    --ctl) VARGS+=("$1"); shift ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
if [ -n "${KEYGEN_VEC_DIR:-}" ]; then    # keep the seed / manifest files (the driver records their sha256)
  D=$KEYGEN_VEC_DIR; mkdir -p "$D"
else
  D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
fi
python3 -I "$HERE/make_keygen_vectors.py" "$D" "$BMAX" "${VARGS[@]+"${VARGS[@]}"}"
iverilog -g2012 -o "$D/tb.vvp" "$HERE/tb_keygen.sv" "$SV"
fail=0; n=0
while read -r name seed man mode b cyc neq ctl pk2; do
  if [ "${BENCH_EXPECT_MUTATE:-0} $n" = "1 0" ]; then   # flip the first nibble of the first kept node
    python3 -I -c 'import sys; p=sys.argv[1]; L=open(p).read().split("\n"); f=L[1].split(" "); f[3]=("0" if f[3][0]!="0" else "1")+f[3][1:]; L[1]=" ".join(f); open(p,"w").write("\n".join(L))' "$D/$man.man"
  fi
  if [ "${BENCH_EXPECT_DROP:-0} $n" = "1 0" ]; then      # a missing entry: drop the last manifest line
    sed -i '$ d' "$D/$man.man"
  fi
  echo -n "$name: "
  lim=$(( 80000 * (1 << b) + 1000000 ))
  args=(+SEED="$D/$seed.hex" +MAN="$D/$man.man" +B="$b" +MODE="$mode" +LIM="$lim")
  [ "$cyc" = "-" ] || args+=(+CYC="$cyc")
  [ "$neq" = "-" ] || args+=(+NEQ="$neq")
  [ "$ctl" = "0" ] || args+=(+CTL="$ctl" +SEED2="$D/seed_ctl.hex" +PK2="$pk2")
  rc=0
  full=$(vvp -n "$D/tb.vvp" "${args[@]}" 2>&1 </dev/null) || rc=$?
  r=$(echo "$full" | grep RESULT || true); echo "${r:-RESULT missing FAIL}"
  case "$r" in *PASS*) ;; *) fail=1 ;; esac
  if echo "$full" | grep -q "ERROR"; then echo "$full" | grep ERROR; fail=1; fi
  if [ $rc != 0 ]; then echo "vvp exit status $rc"; fail=1; fi
  n=$((n + 1))
done < "$D/cases.txt"
echo "$n cases"
[ $fail = 0 ] && echo "RTL KeygenHW: ALL PASS" || { echo "RTL KeygenHW: FAIL"; exit 1; }
