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
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
[ $# -ge 2 ] || { sed -n '2,13p' "$0"; exit 2; }
O=$1; B=$2; shift 2
CORE=base; SEED=; CTL=; SV=
while [ $# -gt 0 ]; do
  case "$1" in
    --core) CORE=$2; shift 2 ;;
    --seed) SEED=$2; shift 2 ;;
    --ctl) CTL=--ctl; shift ;;
    --sv) SV=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
mkdir -p "$O"
git -C "$ROOT" rev-parse HEAD > "$O/head.txt"
LAKE=${LAKE:-lake}
if [ "$CORE" = narrow ]; then MOD=Tests.PQC.KeygenHWNarrowVerilog; FILE=Tests/PQC/KeygenHWNarrowVerilog.lean; GEN=/tmp/pqc_keygen_hw_narrow.sv; export PQC_CORE=narrow
else MOD=Tests.PQC.KeygenHWVerilog; FILE=Tests/PQC/KeygenHWVerilog.lean; GEN=/tmp/pqc_keygen_hw.sv; fi
if [ -z "$SV" ]; then
  # the generator writes $GEN; build and run it in one environment call (a file written by the build step alone
  # was not visible afterwards under kjob)
  ( cd "$ROOT" && $LAKE build "$MOD" && $LAKE env bash -c "lean $FILE && cp $GEN '$O/pqc_keygen_hw.sv'" ) > "$O/lake.log" 2>&1 \
    || { echo "Verilog generation failed (see $O/lake.log)"; exit 1; }
  SV=$O/pqc_keygen_hw.sv
else
  [ "$SV" = "$O/pqc_keygen_hw.sv" ] || cp "$SV" "$O/pqc_keygen_hw.sv"
  SV=$O/pqc_keygen_hw.sv
fi
sha256sum "$SV" > "$O/sha256.txt"
iverilog -V 2>&1 | head -1 > "$O/iverilog.txt"
SARGS=(); [ -z "$SEED" ] || SARGS=(--seed "$SEED")
KEYGEN_VEC_DIR="$O/vec" "$HERE/run_keygen.sh" "$SV" --only "$B" "${SARGS[@]+"${SARGS[@]}"}" ${CTL:+$CTL} 2>&1 | tee "$O/sim.log"
rc=${PIPESTATUS[0]}
grep -E "RESULT|ERROR|ALL PASS|FAIL" "$O/sim.log" | head -8
( cd "$O/vec" && sha256sum *.hex *.man cases.txt ) > "$O/vec.sha256"
[ $rc = 0 ] && grep -q "RESULT.*PASS" "$O/sim.log"
