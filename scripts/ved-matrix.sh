#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake_cmd=(lake)
if [[ -n ${KJOB_STATE_DIR:-} ]]; then lake_cmd=(kjob lake); fi
tmp=$(mktemp -d ./vedmatrixXXXXXXXX)
trap 'rm -f "$tmp/Generated.lean"; rmdir "$tmp"' EXIT
python3 scripts/ved_matrix.py "$@" > "$tmp/Generated.lean"
head -n 1 "$tmp/Generated.lean"
"${lake_cmd[@]}" build Tests.Ved.U1EqLutCheck
"${lake_cmd[@]}" env lean "$tmp/Generated.lean"
