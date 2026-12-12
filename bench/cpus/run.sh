#!/usr/bin/env bash
# Round-trip and 3-way co-simulate every corpus under <dest>/split.
# usage: run.sh <dest> [jobs=4]
# SV_COSIM_FLAGS=--fused-local (or --fused) drives the JIT side through
# eval_tick, the fused fast path, instead of eval + tick.
# Run it under a memory limit, e.g.
#   systemd-run --user --scope -p MemoryMax=60G -p MemorySwapMax=0 bench/cpus/run.sh <dest>
# SV_ROUNDTRIP_BIN / SV_COSIM_BIN override the binaries (used by
# test_run_gate.sh to check that the gate itself fails when it must).
# Every build, roundtrip and cosim exit code is checked, and a cosim run
# that prints no summary or compares nothing counts as a failure.
set -uo pipefail
cd "$(dirname "$0")/../.."
dest="${1:?usage: run.sh <dest> [jobs]}"; jobs="${2:-4}"
bin="$PWD/.lake/build/bin"
rt_bin="${SV_ROUNDTRIP_BIN:-$bin/sv-roundtrip}"
cosim_bin="${SV_COSIM_BIN:-$bin/sv-cosim}"
if ! { [ -x "$rt_bin" ] && [ -x "$cosim_bin" ]; }; then
  lake build sv-roundtrip sv-cosim || { echo "GATE FAIL: lake build exit $?" >&2; exit 1; }
  [ -x "$rt_bin" ] && [ -x "$cosim_bin" ] || { echo "GATE FAIL: binaries missing after build" >&2; exit 1; }
fi
rm -rf "$dest/rt" "$dest/logs"; mkdir -p "$dest/rt" "$dest/logs"
count() { grep -E "^  $2" "$1" | awk '{print $NF}' | head -1; }
fail=0
gate() { echo "GATE FAIL: $*" >&2; fail=1; }
printf '%-24s %-10s %-22s %-22s\n' corpus roundtrip "leaf ok/rt/jit/skip" "hier ok/rt/jit/skip"
shopt -s nullglob
corpora=("$dest"/split/*)
[ ${#corpora[@]} -gt 0 ] || gate "no corpus under $dest/split"
for d in "${corpora[@]}"; do n=$(basename "$d")
  (cd "$dest/logs" && "$rt_bin" "$d" --jobs "$jobs" --emit "$dest/rt/$n" > "$n.rt" 2>&1)
  rc=$?; [ $rc -eq 0 ] || gate "$n: sv-roundtrip exit $rc"
  "$cosim_bin" "$d" "$dest/rt/$n" --jobs "$jobs" --cycles 300 --max-kb 4096 --zero-init ${SV_COSIM_FLAGS:-} > "$dest/logs/$n.leaf" 2>&1
  rc=$?; [ $rc -eq 0 ] || gate "$n: sv-cosim (leaf) exit $rc"
  "$cosim_bin" "$d" "$dest/rt/$n" --jobs "$jobs" --cycles 300 --max-kb 4096 --hier --zero-init ${SV_COSIM_FLAGS:-} > "$dest/logs/$n.hier" 2>&1
  rc=$?; [ $rc -eq 0 ] || gate "$n: sv-cosim (hier) exit $rc"
  row() { echo "$(count "$1" OK)/$(count "$1" 'RT mismatch')/$(count "$1" 'JIT mismatch')/$(count "$1" skipped)"; }
  nfiles=$(ls "$d" | wc -l)
  printf '%-24s %-10s %-22s %-22s\n' "$n" "$(count "$dest/logs/$n.rt" OK)/$nfiles" "$(row "$dest/logs/$n.leaf")" "$(row "$dest/logs/$n.hier")"
  [ "$(count "$dest/logs/$n.rt" OK)" = "$nfiles" ] || gate "$n: roundtrip count != $nfiles"
  grep -qE 'RT✗|JIT✗|TOOL✗' "$dest/logs/$n.leaf" "$dest/logs/$n.hier" && gate "$n: cosim mismatch/tool failure"
  okn=0
  for k in leaf hier; do
    f="$dest/logs/$n.$k"
    grep -q '^=== sv-cosim' "$f" || gate "$n: sv-cosim ($k) printed no summary"
    v=$(count "$f" OK); case "$v" in ''|*[!0-9]*) v=0;; esac
    okn=$((okn + v))
  done
  [ "$okn" -gt 0 ] || gate "$n: no valid comparison (leaf+hier OK = 0)"
done
grep -hE 'RT✗|JIT✗|TOOL✗' "$dest"/logs/*.leaf "$dest"/logs/*.hier 2>/dev/null | cut -c1-200 | sort | uniq -c | sort -rn | head -20
if [ -f "$dest/src/picorv32/picorv32.v" ]; then
  bench/cpus/picorv32_prog/run.sh "$dest/src/picorv32/picorv32.v" "$dest/rt/picorv32" "$dest/logs/prog" || gate "picorv32 program test"
fi
[ $fail -eq 0 ] && echo "GATE OK" || echo "GATE FAILED" >&2
exit $fail
