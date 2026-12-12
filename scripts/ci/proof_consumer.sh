#!/usr/bin/env bash
# Build the independent proof consumer (Tests/Downstream/ProofConsumer) in a fresh directory
# outside the checkout, against Sparkle pinned by repository URL + exact commit.
#
#   scripts/ci/proof_consumer.sh URL SHA WORKDIR [LOGDIR]
#
# URL     repository to require (https://... or file://... for a local commit)
# SHA     full 40-hex commit; the fixture and the toolchain must come from this same commit
#         (this checkout's HEAD must equal it)
# WORKDIR must not exist or be empty, and must not be inside the checkout
# LOGDIR  where build logs and timings.tsv go (default: WORKDIR/../proof-consumer-logs)
# LAKE    environment: the lake command (default `lake`)
#
# Fails on: a dependency HEAD different from SHA, a toolchain different from the one of the
# dependency, a failed or warned (`sorry`) build.  Times: first build, no-change rebuild,
# small-edit rebuild (a comment appended to Consume.lean).  No LEAN_PATH, no Tests.* import.
set -euo pipefail
URL=${1:?url}; SHA=${2:?sha}; WORK=${3:?workdir}
LOGDIR=${4:-"$(dirname "$WORK")/proof-consumer-logs"}
LAKE=${LAKE:-lake}
FIXTURE="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../Tests/Downstream/ProofConsumer" && pwd)"
ROOT="$(cd "$FIXTURE/../../.." && pwd)"

[[ "$SHA" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::SHA must be 40 hex digits: $SHA"; exit 1; }
# The fixture, and the toolchain compared below, come from this checkout: it must be the commit SHA.
CHECKOUT_HEAD=$(git -C "$ROOT" rev-parse HEAD 2>/dev/null) || { echo "::error::$ROOT is not a git checkout"; exit 1; }
[ "$CHECKOUT_HEAD" = "$SHA" ] || { echo "::error::checkout HEAD $CHECKOUT_HEAD != $SHA (the fixture must come from the same commit)"; exit 1; }
mkdir -p "$WORK" "$LOGDIR"
WORK="$(cd "$WORK" && pwd)"; LOGDIR="$(cd "$LOGDIR" && pwd)"
case "$WORK/" in "$ROOT"/*) echo "::error::WORKDIR is inside the checkout"; exit 1;; esac
[ -z "$(ls -A "$WORK")" ] || { echo "::error::WORKDIR is not empty"; exit 1; }
unset LEAN_PATH LEAN_SRC_PATH || true

cp -r "$FIXTURE"/. "$WORK"/
cd "$WORK"
sed -i "s|@SPARKLE_URL@|$URL|; s|@SPARKLE_REV@|$SHA|" lakefile.toml
! grep -q '@SPARKLE_' lakefile.toml
! grep -rEq '^import +(Tests|Tools)\b' ProofConsumer ProofConsumer.lean || { echo "::error::consumer imports Tests.* or Tools.*"; exit 1; }

now() { date +%s.%N; }
: > "$LOGDIR/timings.tsv"
# result.json is written only after every step and check below has passed.
rm -f "$LOGDIR/result.json"
step() { # name, log, command...
  local n=$1 l=$2; shift 2
  local t0 t1; t0=$(now)
  "$@" > "$LOGDIR/$l" 2>&1 || { echo "::error::$n failed (see $LOGDIR/$l)"; tail -40 "$LOGDIR/$l"; exit 1; }
  t1=$(now)
  printf "%s\t%s\n" "$n" "$(awk "BEGIN{printf \"%.1f\", $t1 - $t0}")" | tee -a "$LOGDIR/timings.tsv"
}

step lake_update update.log "$LAKE" update

# What Lake actually resolved.
GOT=$(git -C .lake/packages/sparkle rev-parse HEAD)
echo "resolved sparkle HEAD: $GOT (required $SHA, $URL)" | tee "$LOGDIR/resolved.txt"
[ "$GOT" = "$SHA" ] || { echo "::error::resolved HEAD $GOT != $SHA"; exit 1; }
grep -q "\"rev\": \"$SHA\"" lake-manifest.json || { echo "::error::lake-manifest.json does not pin $SHA"; exit 1; }
cmp lean-toolchain .lake/packages/sparkle/lean-toolchain \
  || { echo "::error::fixture toolchain differs from the toolchain of $SHA"; exit 1; }
echo "toolchain: $(cat lean-toolchain)" | tee -a "$LOGDIR/resolved.txt"

step first_build build1.log "$LAKE" build ProofConsumer
step rebuild_nochange build2.log "$LAKE" build ProofConsumer
echo "-- small edit (comment in Consume.lean)" >> ProofConsumer/Consume.lean
step rebuild_smalledit build3.log "$LAKE" build ProofConsumer

if grep -hiE "declaration uses .sorry.|sorryAx" "$LOGDIR"/build*.log; then
  echo "::error::sorry in the consumer build"; exit 1
fi
# The three modules and the aggregate must all have been compiled in the first build.
for m in Produce Consume Refusal; do
  grep -q "ProofConsumer.$m" "$LOGDIR/build1.log" || { echo "::error::$m not built"; exit 1; }
done
# Machine-readable completion record (the release evidence packager reads it).
printf '{"status": "ok", "required_sha": "%s", "resolved_sha": "%s", "url": "%s", "toolchain": "%s"}\n' \
  "$SHA" "$GOT" "$URL" "$(cat lean-toolchain)" > "$LOGDIR/result.json"
echo "OK: consumer built against $URL @ $SHA"
