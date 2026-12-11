#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: bash notes/bitnet/soc_grep.sh
# Builds the SoC, shows the FFN tail in the generated Verilog and JIT C, and keeps both files in the Job state dir.
set -u
kjob lake env bash -c '
lake build IP.RV32.SoCVerilog >/dev/null 2>&1 || { echo build failed; exit 1; }
SV=verilator/generated_soc.sv; C=verilator/generated_soc_jit.c
if [ -n "${KJOB_STATE_DIR:-}" ]; then mkdir -p "$KJOB_STATE_DIR/out" && cp $SV $C verilator/generated_soc_cppsim.h "$KJOB_STATE_DIR/out/" && echo "copied to $KJOB_STATE_DIR/out"; fi
P="_gen_(downAcc|downAcc48|elemResult|bExt_1|aExt_1|downScaled|upAcc|upScaled)\b"
echo "== SV"; grep -nE "$P" $SV | cut -c1-260 | head -30
echo "== C";  grep -nE "$P" $C | cut -c1-260 | head -40
'
