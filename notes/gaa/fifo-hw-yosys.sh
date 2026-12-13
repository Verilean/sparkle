#!/bin/sh
# usage: full.sh file.sv top  -> generic-gate cells, LUT4 cells and LUT4 levels
f=$1; top=$2
yosys -p "read_verilog -sv $f; hierarchy -top $top; synth -top $top -flatten; tee -o gen_$top.txt stat; ltp -noff" > gen_ltp_$top.log 2>&1
yosys -p "read_verilog -sv $f; hierarchy -top $top; synth -top $top -flatten -lut 4; tee -o lut_$top.txt stat; ltp -noff" > lut_ltp_$top.log 2>&1
printf '%s: generic cells %s (ff %s), gate-level longest path %s; LUT4 mapping: lut cells %s, longest path (LUT levels) %s\n' "$top" \
  "$(grep -E '^ +[0-9]+ cells$' gen_$top.txt | awk '{print $1}')" \
  "$(grep -E 'DFF' gen_$top.txt | awk '{s+=$1} END{print s}')" \
  "$(grep -o 'length=[0-9]*' gen_ltp_$top.log | head -1)" \
  "$(grep -E '\$lut' lut_$top.txt | awk '{print $1}')" \
  "$(grep -o 'length=[0-9]*' lut_ltp_$top.log | head -1)"
