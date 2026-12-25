#!/usr/bin/env python3
"""Write a random-vector testbench that drives a generated module and its DSP-mapped netlist with the same inputs and compares every output
bit each cycle (a cycle whose RTL output still holds X from an uninitialised memory is skipped).  usage: dsp_equiv.py RTL.v TOP NETLIST_TOP CYCLES > tb.sv"""
import re, sys
rtl, top, nettop, cycles = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
txt = open(rtl).read()
hdr = txt[txt.index("module " + top):]
hdr = hdr[:hdr.index(");")]
ports = []
for m in re.finditer(r"(input|output)\s+logic\s*(\[(\d+):0\])?\s*(\w+)", hdr):
    w = int(m.group(3)) + 1 if m.group(3) else 1
    ports.append((m.group(1), w, m.group(4)))
ins = [p for p in ports if p[0] == "input" and p[2] not in ("clk", "rst")]
outs = [p for p in ports if p[0] == "output"]
print("`timescale 1ns/1ps\nmodule tb;\n  reg clk = 0, rst = 1; integer errs = 0, i;")
for _, w, n in ins: print(f"  reg [{w-1}:0] {n};")
for _, w, n in outs: print(f"  wire [{w-1}:0] a_{n}, b_{n};")
conn = lambda pre: ", ".join([".clk(clk), .rst(rst)"] + [f".{n}({n})" for _, _, n in ins] + [f".{n}({pre}{n})" for _, _, n in outs])
print(f"  {top} dut_a({conn('a_')});\n  {nettop} dut_b({conn('b_')});")
print("  always #5 clk = ~clk;")
print("  initial begin")
for _, w, n in ins: print(f"    {n} = 0;")
print("    repeat (3) @(negedge clk); rst = 0;")
print(f"    for (i = 0; i < {cycles}; i = i + 1) begin")
for _, w, n in ins:
    print(f"      {n} = {{" + ", ".join(["$urandom"] * ((w + 31) // 32)) + f"}}; if (($urandom & 3) == 0) {n} = {n} & {{{w}{{$urandom}}}};")
print("      @(negedge clk);")
for _, w, n in outs: print(f"      if ((^a_{n}) !== 1'bx && a_{n} !== b_{n}) begin errs = errs + 1; if (errs < 5) $display(\"MISMATCH cycle %0d {n}: rtl %h net %h\", i, a_{n}, b_{n}); end")
print("    end")
print("    if (errs == 0) $display(\"EQUIV PASS %0d cycles\", i); else $display(\"EQUIV FAIL %0d mismatches\", errs);")
print("    $finish;\n  end\nendmodule")
