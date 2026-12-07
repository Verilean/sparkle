#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root:
#   notes/compiler/gen-scaling/perf_probe.sh notes/compiler/gen-scaling/probes/MeshRec16.lean
# Samples the probe with perf and prints the hottest symbols (self time).
set -u
kjob lake build Sparkle || exit 1
cat /proc/sys/kernel/perf_event_paranoid
perf record -F 499 -g -o /tmp/perf.data -- kjob lake env lean "$1" 2>&1 | grep -E '^SCALE|perf|error' | head
perf report -i /tmp/perf.data --no-children --stdio --sort symbol 2>/dev/null | grep -E '^ +[0-9.]+%' | head -40
echo "== callers (children)"
perf report -i /tmp/perf.data --children --stdio --sort symbol -g none 2>/dev/null | grep -E '^ +[0-9.]+%' | head -60
exit 0
