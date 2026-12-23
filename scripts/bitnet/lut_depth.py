#!/usr/bin/env python3
"""Longest combinational paths (in LUT levels) of a yosys JSON netlist (synth_gowin), register to register.

usage: lut_depth.py NETLIST.json TOP [N]

Path = from a flip-flop Q / block-RAM output / input port to a flip-flop input / block-RAM input / output port through LUT1-4, ALU and MUX2 cells.
Level count: every LUT or MUX2 cell counts 1; an ALU cell counts 1 when entered through a data input (I0..I3) and 0 when entered through CIN (a carry
hop is much faster than a LUT, an assumption of this script, not a measured delay), so `levels` approximates "LUT levels with carry chains collapsed".
`hops` is the plain number of cells on the path.  This is a STRUCTURAL depth, not a timing result: no wire, placement or speed-grade information.
Prints the N deepest endpoints (default 8) with the register name of the endpoint.
"""
import json, re, sys, collections
sys.setrecursionlimit(1000000)
nl = json.load(open(sys.argv[1])); m = nl["modules"][sys.argv[2]]; N = int(sys.argv[3]) if len(sys.argv) > 3 else 8
COMB = re.compile(r"^(LUT\d|ALU|MUX2.*)$"); SEQ = re.compile(r"^(DFF|DPB|DPX9B|SP|SDPB|RAM16SDP4)")
names = {}
for n, v in m["netnames"].items():
    for b in v["bits"]:
        if isinstance(b, int) and (b not in names or len(n) < len(names[b])): names[b] = n
drv = {}
for cn, c in m["cells"].items():
    for pin, bits in c["connections"].items():
        if c["port_directions"].get(pin) == "output":
            for b in bits:
                if isinstance(b, int): drv[b] = (cn, c, pin)
memo = {}
def depth(bit):
    d = drv.get(bit)
    if d is None or not COMB.match(d[1]["type"]): return (0, 0)
    cn, c, opin = d
    if cn in memo: return memo[cn]
    memo[cn] = (0, 0)
    best = (0, 0)
    for pin, bits in c["connections"].items():
        if c["port_directions"].get(pin) != "input": continue
        for b in bits:
            if not isinstance(b, int): continue
            lv, hp = depth(b)
            add = 0 if (c["type"] == "ALU" and pin == "CIN") else 1
            cand = (lv + add, hp + 1)
            if cand > best: best = cand
    memo[cn] = best
    return best
ends = []
for cn, c in m["cells"].items():
    if SEQ.match(c["type"]):
        for pin, bits in c["connections"].items():
            if c["port_directions"].get(pin) == "input" and not pin.startswith("CLK"):
                for b in bits:
                    if isinstance(b, int): ends.append((depth(b), names.get(b, "?"), c["type"] + "." + pin))
for pn, p in m["ports"].items():
    if p["direction"] == "output":
        for b in p["bits"]:
            if isinstance(b, int): ends.append((depth(b), pn, "port"))
ends.sort(reverse=True)
seen = set(); out = []
for (lv, hp), n, k in ends:
    key = re.sub(r"\[\d+\]", "", n)
    if key in seen: continue
    seen.add(key); out.append((lv, hp, n, k))
    if len(out) >= N: break
print(f"deepest endpoints of {sys.argv[2]} (levels = LUT levels, carry hops not counted; hops = cells on the path):")
for lv, hp, n, k in out: print(f"  levels {lv:4d}  hops {hp:4d}  {k:12s} {n}")
