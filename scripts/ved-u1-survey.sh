#!/usr/bin/env bash
# Run the `#ved_u1` operation survey (Tests/Ved/U1OpSurveyCases.lean) at a commit and print the
# table: one line `<case> <OK | refusal stage>` per case.
#
#   scripts/ved-u1-survey.sh [COMMIT]      # default: the working tree
#
# With COMMIT, the commit is checked out into a temporary worktree and this checkout's
# U1OpSurveyCases.lean is copied into it (it uses only `vedU1EntryS`, so the same cases run on an
# older base).  The output goes to stdout; compare two runs with `diff`.
# Set LAKE to the lake command (for example `kjob lake` inside a kjob Pod).  It builds
# `Tools.VedU1Entry` (a full Sparkle build the first time).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
lake=${LAKE:-lake}
cases=Tests/Ved/U1OpSurveyCases.lean
dir=$here
if [[ $# -ge 1 ]]; then
  dir=$(mktemp -d "${TMPDIR:-/tmp}/ved-u1-survey.XXXXXX")
  git -C "$here" worktree add --detach "$dir" "$1" >&2
  trap 'git -C "$here" worktree remove --force "$dir" >&2' EXIT
  cp "$here/$cases" "$dir/$cases"
fi
cd "$dir"
$lake build Tools.VedU1Entry >&2
out=$(VED_U1_SURVEY=1 $lake env lean "$cases" 2>&1) || true
if ! grep -q 'VED U1 SURVEY' <<<"$out"; then
  echo "ved-u1-survey: no table; lean output:" >&2
  printf '%s\n' "$out" >&2
  exit 1
fi
sed -n '/VED U1 SURVEY/,$p' <<<"$out" | sed '1d' | grep -E '^[a-z_0-9]+ [a-z:A-Z]+$'
