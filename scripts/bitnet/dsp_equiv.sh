#!/bin/bash
# Equivalence control for the DSP mapping of scripts/bitnet/synth_fit.sh: simulate the generated RTL and the mapped gate netlist
# (synth_gowin + MULT18X18 cells, behavioural model scripts/bitnet/mult18x18_sim.v) with the same random inputs.
# (memories are mapped to logic: the simulation cell library has no block RAM models)
# usage: dsp_equiv.sh RTL.v TOP WORKDIR [CYCLES]    (needs yosys, iverilog, python3 on PATH: run inside the pinned flake shell)
set -euo pipefail
RTL=$1; TOP=$2; W=$3; CYC=${4:-20000}; R=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"
Y=$(dirname "$(dirname "$(command -v yosys)")")/share/yosys
yosys -q -l "$W/equiv_syn.log" -p "read_verilog -sv $RTL; synth_gowin -nowidelut -top $TOP -run begin:coarse; proc; wreduce; opt_expr; opt_clean; techmap -map +/mul2dsp.v -D DSP_A_MAXWIDTH=18 -D DSP_B_MAXWIDTH=18 -D DSP_A_MINWIDTH=8 -D DSP_B_MINWIDTH=8 -D DSP_NAME=\$__MUL18X18; techmap -map $R/gowin_dsp_map.v; chtype -set \$mul t:\$__soft_mul; opt_clean; synth_gowin -nowidelut -top $TOP -nobram -run coarse: -noiopads; rename $TOP ${TOP}_net; write_verilog -noattr $W/net.v"
python3 -I "$R/dsp_equiv.py" "$RTL" "$TOP" "${TOP}_net" "$CYC" > "$W/tb.sv"
iverilog -g2012 -o "$W/sim.vvp" "$W/tb.sv" "$RTL" "$W/net.v" "$Y/gowin/cells_sim.v" "$R/mult18x18_sim.v"
vvp "$W/sim.vvp" | tail -8
