#!/usr/bin/env bash
# Run from the repository root with lake and verilator on PATH.
set -euo pipefail
lake build Tests.Ved.U1EqLutCheck
root=$PWD
work=$(mktemp -d)
echo "Simulation outputs in $work"
lake env bash -c 'cd "$1" && lean "$2/Tests/Ved/NestedMapProbe.lean"' _ "$work" "$root"
cd "$work"
cat > tb.sv <<'SV'
module tb;
  logic [7:0] a;
  wire [3:0] s;
  wire [15:0] e;
  sliceNot s1(a,s);
  extendNot e1(a,e);
  initial begin
    a = 0;
    #1;
    $display("a=%0d slice=%0d extend=%0d",a,s,e);
    if (s !== 4'd15 || e !== 16'd255) $fatal(1, "Lean expects 15 and 255");
    $finish;
  end
endmodule
SV
verilator --binary -j 2 --top-module tb sliceNot.v extendNot.v tb.sv
obj_dir/Vtb
