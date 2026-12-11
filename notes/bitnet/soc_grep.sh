#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: bash notes/bitnet/soc_grep.sh
# Shows how the BitNet FFN appears in the generated SoC Verilog and JIT C.
set -u
kjob lake env bash -c '
lake build IP.RV32.SoCVerilog >/dev/null 2>&1 || { echo build failed; exit 1; }
SV=verilator/generated_soc.sv; C=verilator/generated_soc_jit.c
for f in $SV $C; do echo "== $f: $(wc -l < $f) lines"; done
echo "== SV decls/assigns for FFN names"
grep -nE "_gen_(gateAcc|accExt|scaleExt|prod|xExt|gateActivated|sum|top2|bitnetOut|aiInputReg|mmioRdata)(_[0-9]+)?\b" $SV | grep -E "logic|assign" | cut -c1-260 | head -60
echo "== C lines for FFN names"
grep -nE "_gen_(gateAcc|accExt|scaleExt|prod|xExt|gateActivated|sum|top2|mmioRdata)(_[0-9]+)?\b" $C | cut -c1-260 | head -60
'
