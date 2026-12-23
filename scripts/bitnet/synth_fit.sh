#!/bin/bash
# Synthesis of a generated BitNet Verilog file for the Tang Nano 20K with the pinned yosys (run inside the flake shell of fpga/tangNano20k/nix).
# usage: synth_fit.sh IN.v TOP OUTPREFIX [nodsp|dsp]      writes OUTPREFIX.log / OUTPREFIX.json, prints one line of resource counts
#   nodsp: plain `synth_gowin -nowidelut` (the flow of board-top.md; the pinned yosys 0.55 infers no DSP block)
#   dsp  : multipliers with both operands of at least 8 bit are decomposed to 18x18 by yosys' mul2dsp and mapped to the MULT18X18 primitive
#          (scripts/bitnet/gowin_dsp_map.v); products below that size and the leftovers stay soft logic ($__soft_mul -> $mul).
set -euo pipefail
IN=$1; TOP=$2; OUT=$3; MODE=${4:-dsp}; R=$(cd "$(dirname "$0")" && pwd)
if [ "$MODE" = dsp ]; then
  yosys -q -l "$OUT.log" -p "read_verilog -sv $IN; synth_gowin -nowidelut -top $TOP -run begin:coarse; proc; wreduce; opt_expr; opt_clean; techmap -map +/mul2dsp.v -D DSP_A_MAXWIDTH=18 -D DSP_B_MAXWIDTH=18 -D DSP_A_MINWIDTH=8 -D DSP_B_MINWIDTH=8 -D DSP_NAME=\$__MUL18X18; techmap -map $R/gowin_dsp_map.v; chtype -set \$mul t:\$__soft_mul; opt_clean; synth_gowin -nowidelut ${SYNTH_OPTS:-} -top $TOP -run coarse: -json $OUT.json; stat" >/dev/null 2>&1
else
  yosys -q -l "$OUT.log" -p "read_verilog -sv $IN; synth_gowin -nowidelut -top $TOP -json $OUT.json; stat" >/dev/null 2>&1
fi
# the last `stat` block of the log
awk -v n="$(basename "$OUT")" '/Number of cells/ {delete c} /^ +(LUT[1-4]|ALU|DFF[A-Z]*|DPB|DPX9B|SDPX9B|RAM16SDP4|MULT18X18) +[0-9]+$/ {c[$1]+=$2} END{l=c["LUT1"]+c["LUT2"]+c["LUT3"]+c["LUT4"]; ff=0; for(k in c) if(k ~ /^DFF/) ff+=c[k]; printf "%-22s LUT4 %6d ALU %5d FF %5d BSRAM %3d RAM16SDP4 %3d MULT18X18 %3d\n", n, l, c["ALU"], ff, c["DPB"]+c["DPX9B"]+c["SDPX9B"], c["RAM16SDP4"], c["MULT18X18"]}' "$OUT.log"
