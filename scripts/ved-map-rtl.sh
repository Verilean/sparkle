#!/usr/bin/env bash
# The generated Verilog of the map circuits of Tests/Ved/NestedMapLowerCheck.lean simulated for every
# 8-bit input and compared with Lean's value (the test writes `<name>.v` and `<name>.txt` for each
# circuit it accepts when VED_MAP_RTL_DIR is set).
#
#   scripts/ved-map-rtl.sh          # needs `lake` and `verilator` on PATH
#
# Exit 0 only if every written module matches Lean on all 256 inputs.  A refused circuit writes
# nothing (the test's table shows it).  Manual; not in CI.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
out=build/ved-map-rtl
rm -rf "$out"
mkdir -p "$out"
${LAKE:-lake} build Sparkle Sparkle.IR.Audit >&2
VED_MAP_RTL_DIR="$out" ${LAKE:-lake} env lean Tests/Ved/NestedMapLowerCheck.lean >&2
fail=0
n=0
for v in "$out"/*.v; do
  nm=$(basename "$v" .v)
  top=$(grep -m1 -oE '^module [A-Za-z0-9_$]+' "$v" | awk '{print $2}')
  cat > "$out/tb_$nm.cpp" <<CPP
#include "V$nm.h"
#include <cstdio>
int main() {
  V$nm dut;
  FILE* f = std::fopen("$here/$out/$nm.txt", "r");
  if (!f) { std::puts("no $nm.txt"); return 2; }
  unsigned long long x, want, n = 0, bad = 0;
  while (std::fscanf(f, "%llu %llu", &x, &want) == 2) {
    dut._gen_a = x; dut.eval();
    unsigned long long got = dut.out;
    if (got != want) { if (bad < 5) std::printf("MISMATCH $nm %llu: rtl %llu lean %llu\n", x, got, want); ++bad; }
    ++n;
  }
  std::printf("$nm: %llu inputs, %llu mismatches\n", n, bad);
  return (n == 256 && bad == 0) ? 0 : 1;
}
CPP
  verilator --cc "$v" --top-module "$top" --prefix "V$nm" --exe "$here/$out/tb_$nm.cpp" \
    --build -Mdir "$out/obj_$nm" -Wno-fatal >/dev/null
  "$out/obj_$nm/V$nm" || fail=1
  n=$((n + 1))
done
echo "ved-map-rtl: $n modules compared"
[ "$n" -gt 0 ] && [ "$fail" -eq 0 ]
