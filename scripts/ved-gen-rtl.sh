#!/usr/bin/env bash
# The generated Verilog of the circuits of scripts/ved_matrix.py simulated cycle by cycle and
# compared with Lean's trace (Tests/Ved/GenTrace.lean writes `<name>.v` and `<name>.txt` for each
# accepted declaration when VED_GEN_RTL_DIR is set).
#
#   scripts/ved-gen-rtl.sh [ved_matrix.py options]     # needs `lake`, `python3` and `verilator`
#   VED_GEN_RTL_OUT=DIR VED_GEN_RTL_PREBUILT=1 scripts/ved-gen-rtl.sh   # simulate files already in DIR
#
# Each `.txt` starts with `# clocked|comb <input ports>`, then `cycle <inputs> <Lean out>` per line.
# A clocked module gets one reset pulse (`rst` high, then low: registers at their reset value), then
# per cycle: inputs set, evaluated, `out` compared, one rising clock edge.  Exit 0 only if every
# written module matches on every cycle.  Manual; not in CI.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
out=${VED_GEN_RTL_OUT:-build/ved-gen-rtl}
if [ -z "${VED_GEN_RTL_PREBUILT:-}" ]; then
  rm -rf "$out"
  mkdir -p "$out"
  python3 scripts/ved_matrix.py "$@" > "$out/Generated.lean"
  ${LAKE:-lake} build Tests.Ved.GenTrace >&2
  VED_GEN_RTL_DIR="$out" ${LAKE:-lake} env lean "$out/Generated.lean" >&2
fi
case $out in /*) abs=$out ;; *) abs=$here/$out ;; esac
fail=0
n=0
for v in "$out"/*.v; do
  nm=$(basename "$v" .v)
  # the top is the module no other module instantiates (its name occurs once, on its `module` line)
  top=""
  for m in $(grep -oE '^module [A-Za-z0-9_$]+' "$v" | awk '{print $2}'); do
    if [ "$(grep -owF "$m" "$v" | wc -l)" -eq 1 ]; then top=$m; fi
  done
  [ -n "$top" ] || { echo "$nm: no top module"; fail=1; continue; }
  read -r _ kind ports < <(head -n 1 "$out/$nm.txt")
  set_ins=""
  i=0
  for p in $ports; do
    set_ins+="dut.$p = in[$i]; "
    i=$((i + 1))
  done
  if [ "$kind" = clocked ]; then
    reset='dut.clk = 0; dut.rst = 1; dut.eval(); dut.rst = 0; dut.eval();'
    tick='dut.clk = 1; dut.eval(); dut.clk = 0; dut.eval();'
  else
    reset=''
    tick=''
  fi
  cat > "$out/tb_$nm.cpp" <<CPP
#include "V$nm.h"
#include <cstdio>
#include <cstring>
int main() {
  V$nm dut;
  FILE* f = std::fopen("$abs/$nm.txt", "r");
  if (!f) { std::puts("no $nm.txt"); return 2; }
  char line[512];
  if (!std::fgets(line, sizeof line, f)) return 2;
  $reset
  unsigned long long t, in[$i], want, n = 0, bad = 0;
  for (;;) {
    if (std::fscanf(f, "%llu", &t) != 1) break;
    for (int k = 0; k < $i; ++k) std::fscanf(f, "%llu", &in[k]);
    std::fscanf(f, "%llu", &want);
    $set_ins
    dut.eval();
    unsigned long long got = dut.out;
    if (got != want) { if (bad < 5) std::printf("MISMATCH $nm cycle %llu: rtl %llu lean %llu\n", t, got, want); ++bad; }
    ++n;
    $tick
  }
  std::printf("$nm: %llu cycles, %llu mismatches\n", n, bad);
  return (n > 0 && bad == 0) ? 0 : 1;
}
CPP
  verilator --cc "$v" --top-module "$top" --prefix "V$nm" --exe "$abs/tb_$nm.cpp" \
    --build -Mdir "$out/obj_$nm" -Wno-fatal >/dev/null
  "$out/obj_$nm/V$nm" || fail=1
  n=$((n + 1))
done
echo "ved-gen-rtl: $n modules compared"
[ "$n" -gt 0 ] && [ "$fail" -eq 0 ]
