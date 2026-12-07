#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root:
#   notes/compiler/gen-scaling/profile_probe.sh Rec "8 12 16"
# Runs each probe with SPARKLE_PROFILE=1 and prints the SCALE line and the
# last elaborator profile tick (translate call count, whnf/inferType/unfold).
set -u
V=$1; NS=$2
D=notes/compiler/gen-scaling/probes
kjob lake build Sparkle || exit 1
for n in $NS; do
  out=$(SPARKLE_PROFILE=1 timeout "${PROBE_TIMEOUT:-900}" kjob lake env lean "$D/${PREFIX:-Mesh}$V$n.lean" 2>&1)
  echo "== $V n=$n rc=$?"
  echo "$out" | grep -E '^SCALE'
  echo "$out" | awk '/\[profile\] tick/{buf=""} /\[profile\] tick/,0{buf=buf $0 "\n"} END{printf "%s", buf}' | grep -E "tick|Meta|handle" | tail -15
  echo "$out" | grep -E "^\[slow\]" | head -60
  echo "$out" | grep -E "\[profile\] tick" | tail -25
  echo "$out" | grep -E "took|cumulative|^\s+[a-zA-Z].* [0-9.]+(ms|s)$" | grep -E "tick|Meta|handle" | tail -15
  echo "$out" | grep -E "^\[slow\]" | head -60
  echo "$out" | grep -E "\[profile\] tick" | tail -25
done
exit 0
