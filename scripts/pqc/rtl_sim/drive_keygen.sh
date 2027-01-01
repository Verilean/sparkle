#!/usr/bin/env bash
# One public entry for a single-b RTL run of the keygen unit: seed -> Python reference manifest -> generated
# Verilog -> Icarus simulation -> verdict. Equivalent of the driver used for the b = 10 run, without
# workspace-local paths.
#   drive_keygen.sh OUTDIR B [--core narrow] [--seed FILE] [--ctl] [--sv FILE]
# OUTDIR receives: head.txt (git HEAD), pqc_keygen_hw.sv + sha256.txt, vec/ (seed.hex, bB.man, cases.txt) +
# vec.sha256, sim.log (the whole simulation output), iverilog.txt, lake.log. Needs iverilog and vvp on PATH
# (e.g. under `nix develop path:fpga/tangNano20k/nix -c`), python3, and, unless --sv is given, Lean:
# LAKE (default `lake`; `LAKE="kjob lake"` inside a kjob pod) builds and runs the Verilog generator.
# Exit status 0 only if the simulation prints RESULT ... PASS with a zero vvp exit.
# b = 10 is about 9 hours of simulator time (75,309,890 cycles); run b = 3 (about 10 minutes) to check the path.
# Setup fails fast: every step is checked, outputs of an earlier run in OUTDIR (Verilog, hashes, logs, vec/) are
# removed before the run, so a stale pqc_keygen_hw.sv can never be simulated; the Verilog sha256 used is in sha256.txt.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
die() { echo "drive_keygen: $*" >&2; exit 1; }
[ $# -ge 2 ] || { sed -n '2,13p' "$0"; exit 2; }
O=$1; B=$2; shift 2
CORE=base; SEED=; CTL=; SV=
while [ $# -gt 0 ]; do
  case "$1" in
    --core) [ $# -ge 2 ] || die "--core needs a value"; CORE=$2; shift 2 ;;
    --seed) [ $# -ge 2 ] || die "--seed needs a value"; SEED=$2; shift 2 ;;
    --ctl) CTL=--ctl; shift ;;
    --sv) [ $# -ge 2 ] || die "--sv needs a value"; SV=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
case "$CORE" in base|narrow) ;; *) die "invalid --core $CORE (base or narrow)" ;; esac
case "$B" in [1-9]|10) ;; *) die "invalid b $B (1..10)" ;; esac
command -v iverilog >/dev/null || die "iverilog not on PATH"
command -v vvp >/dev/null || die "vvp not on PATH"
# take the supplied Verilog aside first (it may live in OUTDIR), then clear the outputs of any earlier run
STAGE=
if [ -n "$SV" ]; then
  [ -r "$SV" ] && [ -s "$SV" ] || die "--sv $SV missing, unreadable or empty"
  STAGE=$(mktemp); trap 'rm -f "$STAGE"' EXIT
  cp "$SV" "$STAGE" || die "cannot read $SV"
fi
mkdir -p "$O"
rm -rf "$O/pqc_keygen_hw.sv" "$O/sha256.txt" "$O/sim.log" "$O/iverilog.txt" "$O/lake.log" "$O/vec" "$O/vec.sha256" "$O/head.txt"
git -C "$ROOT" rev-parse HEAD > "$O/head.txt" || die "git rev-parse failed"
LAKE=${LAKE:-lake}
if [ "$CORE" = narrow ]; then MOD=Tests.PQC.KeygenHWNarrowVerilog; FILE=Tests/PQC/KeygenHWNarrowVerilog.lean; GEN=/tmp/pqc_keygen_hw_narrow.sv; export PQC_CORE=narrow
else MOD=Tests.PQC.KeygenHWVerilog; FILE=Tests/PQC/KeygenHWVerilog.lean; GEN=/tmp/pqc_keygen_hw.sv; fi
if [ -z "$SV" ]; then
  # the generator writes $GEN; remove it first so an old file cannot be copied if generation does not write it
  rm -f "$GEN"
  # build and run it in one environment call (a file written by the build step alone
  # was not visible afterwards under kjob)
  ( cd "$ROOT" && $LAKE build "$MOD" && $LAKE env bash -c "set -e; lean $FILE && test -s $GEN && cp $GEN '$O/pqc_keygen_hw.sv'" ) > "$O/lake.log" 2>&1 \
    || die "Verilog generation failed (see $O/lake.log)"
else
  cp "$STAGE" "$O/pqc_keygen_hw.sv" || die "cannot copy $SV"
fi
SV=$O/pqc_keygen_hw.sv
[ -s "$SV" ] || die "no Verilog at $SV"
sha256sum "$SV" > "$O/sha256.txt" || die "sha256sum failed"
# `iverilog -V` can exit nonzero (version helper lookup) while printing the version line: only the line is kept
{ iverilog -V 2>&1 || true; } | head -1 > "$O/iverilog.txt"
[ -s "$O/iverilog.txt" ] || die "iverilog -V printed nothing"
echo "Verilog $(cat "$O/sha256.txt")"
SARGS=(); [ -z "$SEED" ] || SARGS=(--seed "$SEED")
set +e
KEYGEN_VEC_DIR="$O/vec" "$HERE/run_keygen.sh" "$SV" --only "$B" "${SARGS[@]+"${SARGS[@]}"}" ${CTL:+$CTL} 2>&1 | tee "$O/sim.log"
rc=${PIPESTATUS[0]}
set -e
grep -E "RESULT|ERROR|ALL PASS|FAIL" "$O/sim.log" | head -8 || true
if [ -d "$O/vec" ]; then ( cd "$O/vec" && sha256sum *.hex *.man cases.txt ) > "$O/vec.sha256" || die "vec sha256 failed"; fi
[ $rc = 0 ] && grep -q "RESULT.*PASS" "$O/sim.log"
