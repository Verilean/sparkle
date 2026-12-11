#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root:
#   notes/compiler/gen-scaling/run_probes.sh "2 4 8 12 16 24 32"
# Generates the probes (gen_probe.py) and prints SCALE lines; each probe capped at PROBE_TIMEOUT seconds. A variant stops
# at its first timeout (larger N would only be slower).
set -u
NS=${1:-"2 4 8 16"}
PROBE_TIMEOUT=${PROBE_TIMEOUT:-1800}
D=$PWD/notes/compiler/gen-scaling/probes
if command -v python3 >/dev/null; then python3 scripts/ci/mesh_probe.py "$D" $NS >/dev/null || exit 1; fi
kjob lake build Sparkle || exit 1
for v in ${VARIANTS:-Inl Hw}; do
  for n in $NS; do
    f=$D/Mesh$v$n.lean
    s=$(date +%s)
    timeout "$PROBE_TIMEOUT" kjob lake env lean "$f" 2>&1 | grep -E '^SCALE|error' | head -5
    rc=${PIPESTATUS[0]}
    echo "WALL variant=$v n=$n rc=$rc wall_s=$(( $(date +%s) - s ))"
    if [ "$rc" -eq 124 ]; then break; fi
  done
done
exit 0
