#!/usr/bin/env bash
# The divider's generated Verilog (c_div / c_mod, 8-bit) simulated over all 65536 input pairs and
# compared with Lean's `/` and `%` (Tests/Ved/DivRtl.lean writes the Verilog and the expected table).
#
#   scripts/ved-div-rtl.sh          # needs `lake` (Tools built) and `verilator` on PATH
#
# Exit 0 only if both modules match Lean on every pair, the zero divisor included.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
out=build/ved-div-rtl
mkdir -p "$out"
${LAKE:-lake} build Tests.Ved.U1OpSurveyCases >&2
${LAKE:-lake} env lean Tests/Ved/DivRtl.lean >&2
for op in div mod; do
  v="$out/c_$op.v"
  top=$(grep -m1 -oE '^module [A-Za-z0-9_$]+' "$v" | awk '{print $2}')
  col=$([ "$op" = div ] && echo 3 || echo 4)
  cat > "$out/tb_$op.cpp" <<CPP
#include "Vdut_$op.h"
#include <cstdio>
#include <cstdlib>
int main() {
  Vdut_$op dut;
  FILE* f = std::fopen("$out/expected.txt", "r");
  if (!f) { std::puts("no expected.txt"); return 2; }
  unsigned x, y, q, r, n = 0, bad = 0;
  while (std::fscanf(f, "%u %u %u %u", &x, &y, &q, &r) == 4) {
    dut._gen_a = x; dut._gen_b = y; dut.eval();
    unsigned want = $col == 3 ? q : r;
    if (dut.out != want) { if (bad < 10) std::printf("MISMATCH c_$op %u %u: rtl %u lean %u\n", x, y, (unsigned)dut.out, want); ++bad; }
    ++n;
  }
  std::printf("c_$op: %u pairs, %u mismatches\n", n, bad);
  return (n == 65536 && bad == 0) ? 0 : 1;
}
CPP
  verilator --cc "$v" --top-module "$top" --prefix "Vdut_$op" --exe "$here/$out/tb_$op.cpp" \
    --build -Mdir "$out/obj_$op" -Wno-fatal >/dev/null
  "$out/obj_$op/Vdut_$op"
done
