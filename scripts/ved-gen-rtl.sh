#!/usr/bin/env bash
# The generated Verilog of the circuits of scripts/ved_matrix.py simulated cycle by cycle and
# compared with Lean's trace (Tests/Ved/GenTrace.lean writes `<name>.v` and `<name>.txt` for each
# accepted declaration when VED_GEN_RTL_DIR is set).
#
#   scripts/ved-gen-rtl.sh [ved_matrix.py options]     # needs `lake`, `python3` and `verilator`
#   VED_GEN_RTL_OUT=DIR VED_GEN_RTL_PREBUILT=1 scripts/ved-gen-rtl.sh   # simulate the files in DIR
#   VED_GEN_RTL_OUT=DIR scripts/ved-gen-rtl.sh --selftest   # negative controls, from DIR's files
#
# Without VED_GEN_RTL_PREBUILT the output goes to a NEW directory: VED_GEN_RTL_OUT if given (it must
# not exist, or be empty), else a fresh `build/ved-gen-rtl.XXXXXX`.  Nothing is deleted.
#
# Each `.txt` starts with `# clocked|comb <cycles> <input ports>`, then `cycle <inputs> <Lean out>`
# per line.  A clocked module gets one reset pulse (`rst` high, then low: registers at their reset
# value), then per cycle: inputs set, evaluated, `out` compared, one rising clock edge.  The values
# after the header are read as one stream of numbers (line breaks are not checked): a module passes
# only if each cycle's number, inputs and output can all be read, the cycle numbers run 0, 1, …
# without a gap, their count is the header's, and `out` matches on every cycle.  The run passes only if every `.txt` has
# its `.v` and the reverse, and (when the directory has Generated.lean) there is one pair per
# `traceCheck` of that file.  Manual; not in CI.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"

# compare DIR: simulate every module written in DIR; exit 0 only if all of them pass
compare() {
  local out=$1 abs fail=0 n=0
  case $out in /*) abs=$out ;; *) abs=$here/$out ;; esac
  for t in "$out"/*.txt; do
    [ -e "$t" ] || continue
    [ -e "${t%.txt}.v" ] || { echo "$(basename "$t" .txt): trace without Verilog"; fail=1; }
  done
  for v in "$out"/*.v; do
    [ -e "$v" ] || continue
    local nm top kind cycles ports set_ins i reset tick
    nm=$(basename "$v" .v)
    [ -e "$out/$nm.txt" ] || { echo "$nm: Verilog without trace"; fail=1; continue; }
    # the top is the module no other module instantiates (its name occurs once, on its `module` line)
    top=""
    for m in $(grep -oE '^module [A-Za-z0-9_$]+' "$v" | awk '{print $2}'); do
      if [ "$(grep -owF "$m" "$v" | wc -l)" -eq 1 ]; then top=$m; fi
    done
    [ -n "$top" ] || { echo "$nm: no top module"; fail=1; continue; }
    read -r _ kind cycles ports < <(head -n 1 "$out/$nm.txt")
    case $kind in clocked|comb) ;; *) echo "$nm: bad header"; fail=1; continue ;; esac
    [[ $cycles =~ ^[0-9]+$ ]] && [ "$cycles" -gt 0 ] || { echo "$nm: bad cycle count"; fail=1; continue; }
    set_ins=""
    i=0
    for p in $ports; do
      set_ins+="dut.$p = in[$i]; "
      i=$((i + 1))
    done
    [ "$i" -gt 0 ] || { echo "$nm: no inputs in the header"; fail=1; continue; }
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
int main() {
  V$nm dut;
  FILE* f = std::fopen("$abs/$nm.txt", "r");
  if (!f) { std::puts("$nm: no trace"); return 2; }
  int c;
  while ((c = std::fgetc(f)) != EOF && c != '\n') {}
  $reset
  unsigned long long t, in[$i], want, n = 0, bad = 0;
  for (;;) {
    int r = std::fscanf(f, "%llu", &t);
    if (r == EOF) break;
    if (r != 1) { std::printf("$nm: unreadable line after cycle %llu\n", n); return 1; }
    if (t != n) { std::printf("$nm: cycle %llu where %llu was due\n", t, n); return 1; }
    for (int k = 0; k < $i; ++k)
      if (std::fscanf(f, "%llu", &in[k]) != 1) { std::printf("$nm: cycle %llu lacks input %d\n", t, k); return 1; }
    if (std::fscanf(f, "%llu", &want) != 1) { std::printf("$nm: cycle %llu lacks Lean's output\n", t); return 1; }
    $set_ins
    dut.eval();
    unsigned long long got = dut.out;
    if (got != want) { if (bad < 5) std::printf("MISMATCH $nm cycle %llu: rtl %llu lean %llu\n", t, got, want); ++bad; }
    ++n;
    $tick
  }
  std::printf("$nm: %llu cycles, %llu mismatches\n", n, bad);
  if (n != ${cycles}ULL) { std::printf("$nm: %llu cycles, the header says $cycles\n", n); return 1; }
  return bad == 0 ? 0 : 1;
}
CPP
    verilator --cc "$v" --top-module "$top" --prefix "V$nm" --exe "$abs/tb_$nm.cpp" \
      --build -Mdir "$out/obj_$nm" -Wno-fatal >/dev/null
    "$out/obj_$nm/V$nm" || fail=1
    n=$((n + 1))
  done
  if [ -e "$out/Generated.lean" ]; then
    local want
    want=$(grep -c '^run_cmd traceCheck ' "$out/Generated.lean" || true)
    [ "$n" -eq "$want" ] || { echo "$n modules written, $want declarations traced by Generated.lean"; fail=1; }
  fi
  echo "ved-gen-rtl: $n modules compared"
  [ "$n" -gt 0 ] && [ "$fail" -eq 0 ]
}

# negative controls: each damaged copy of one good module must FAIL the comparison
selftest() {
  local base=${VED_GEN_RTL_OUT:?set VED_GEN_RTL_OUT to a directory with a passing run}
  local v nm tmp ok=1
  v=$(ls "$base"/*.v | head -n 1)
  nm=$(basename "$v" .v)
  mkdir -p "$here/build"
  tmp=$(mktemp -d "$here/build/ved-gen-rtl-selftest.XXXXXX")
  mk() { mkdir "$tmp/$1"; cp "$base/$nm.v" "$base/$nm.txt" "$tmp/$1/"; }
  mk good
  mk truncated;  head -n 2 "$base/$nm.txt" > "$tmp/truncated/$nm.txt"
  mk gap;        sed -i '4d' "$tmp/gap/$nm.txt"
  mk column;     sed -i '3s/ [0-9]*$//' "$tmp/column/$nm.txt"
  mk wrong;      sed -i '5s/ [0-9]*$/ 999999/' "$tmp/wrong/$nm.txt"
  mk noverilog;  rm "$tmp/noverilog/$nm.v"
  mk missing;    printf 'run_cmd traceCheck ``x 1 1 1 1 f\nrun_cmd traceCheck ``y 1 1 1 1 f\n' > "$tmp/missing/Generated.lean"
  if compare "$tmp/good" >/dev/null 2>&1; then echo "selftest good: passes"; else echo "selftest good: FAILED"; ok=0; fi
  for c in truncated gap column wrong noverilog missing; do
    if compare "$tmp/$c" >/dev/null 2>&1; then echo "selftest $c: ACCEPTED"; ok=0; else echo "selftest $c: refused"; fi
  done
  echo "selftest files: $tmp"
  [ "$ok" -eq 1 ]
}

if [ "${1:-}" = --selftest ]; then
  selftest
  exit
fi

if [ -n "${VED_GEN_RTL_PREBUILT:-}" ]; then
  out=${VED_GEN_RTL_OUT:?VED_GEN_RTL_PREBUILT needs VED_GEN_RTL_OUT}
else
  if [ -n "${VED_GEN_RTL_OUT:-}" ]; then
    out=$VED_GEN_RTL_OUT
    if [ -e "$out" ] && [ -n "$(ls -A "$out")" ]; then
      echo "ved-gen-rtl: $out is not empty; give a new or empty directory" >&2
      exit 2
    fi
    mkdir -p "$out"
  else
    mkdir -p build
    out=$(mktemp -d build/ved-gen-rtl.XXXXXX)
  fi
  echo "ved-gen-rtl: output in $out" >&2
  python3 scripts/ved_matrix.py "$@" > "$out/Generated.lean"
  ${LAKE:-lake} build Tests.Ved.GenTrace >&2
  VED_GEN_RTL_DIR="$out" ${LAKE:-lake} env lean "$out/Generated.lean" >&2
fi
compare "$out"
