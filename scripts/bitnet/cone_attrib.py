#!/usr/bin/env python3
"""Attribute the LUTs / ALUs of a yosys JSON netlist (synth_gowin) to the registers, memories and output ports they feed.

usage: cone_attrib.py NETLIST.json TOP [N]

Each combinational cell (LUTn, ALU, MUX2*) is charged to every sink group in whose fan-in cone it lies (a sink is the D/CE/SET/RESET input of a
flip-flop, an input of a block RAM, or an output port bit), split equally between those groups.  The group name is the name of the register /
memory / port the sink belongs to, with a trailing `_<digits>` instance suffix removed.  This is an ATTRIBUTION by reading the netlist (an
ESTIMATE of who needs the logic), not a synthesis result per unit: logic shared by several groups is split, and ABC may have merged logic across
group borders.  Prints the N largest groups (default 40) and the totals.
"""
import json, re, sys, collections

nl = json.load(open(sys.argv[1])); top = sys.argv[2]; N = int(sys.argv[3]) if len(sys.argv) > 3 else 40
m = nl["modules"][top]
names = {}
for n, v in m["netnames"].items():
    if n.startswith("$"):
        continue
    for i, b in enumerate(v["bits"]):
        if isinstance(b, int) and (b not in names or len(n) < len(names[b])):
            names[b] = n
COMB = re.compile(r"^(LUT\d|ALU|MUX2.*)$"); FF = re.compile(r"^DFF"); BRAM = {"DPB", "DPX9B", "SP", "SPX9", "SDPB", "SDPX9B", "RAM16SDP4"}
driver = {}
for cn, c in m["cells"].items():
    for pin, bits in c["connections"].items():
        if c["port_directions"].get(pin) == "output":
            for b in bits:
                if isinstance(b, int): driver[b] = (cn, c)
def group(bit):
    n = names.get(bit, "?")
    n = re.sub(r"\[\d+\]$", "", n)
    n = re.sub(r"(_\d+)+$", "", n)
    n = re.sub(r"_(prime|DFF.*|Q)$", "", n)
    return n
sinks = collections.defaultdict(list)   # group -> list of bits
for cn, c in m["cells"].items():
    t = c["type"]
    if FF.match(t):
        q = c["connections"]["Q"][0]
        g = group(q)
        for pin, bits in c["connections"].items():
            if c["port_directions"].get(pin) == "input" and pin != "CLK":
                sinks[g] += [b for b in bits if isinstance(b, int)]
    elif t in BRAM:
        outs = [b for pin, bits in c["connections"].items() if c["port_directions"].get(pin) == "output" for b in bits if isinstance(b, int)]
        g = ("mem:" + group(outs[0])) if outs else "mem:?"
        for pin, bits in c["connections"].items():
            if c["port_directions"].get(pin) == "input" and pin not in ("CLKA", "CLKB", "CLK"):
                sinks[g] += [b for b in bits if isinstance(b, int)]
for pn, p in m["ports"].items():
    if p["direction"] == "output":
        for b in p["bits"]:
            if isinstance(b, int): sinks["port:" + pn].append(b)
weight = collections.defaultdict(float); cnt_groups = collections.defaultdict(set)
for g, bits in sinks.items():
    seen = set(); stack = list(bits)
    while stack:
        b = stack.pop()
        d = driver.get(b)
        if not d or d[0] in seen: continue
        cn, c = d
        if not COMB.match(c["type"]): continue
        seen.add(cn); cnt_groups[cn].add(g)
        for pin, bb in c["connections"].items():
            if c["port_directions"].get(pin) == "input":
                stack += [x for x in bb if isinstance(x, int)]
share = collections.Counter(); unattr = 0
types = collections.Counter(c["type"] for c in m["cells"].values())
for cn, gs in cnt_groups.items():
    for g in gs: share[g] += 1.0 / len(gs)
tot_comb = sum(1 for c in m["cells"].values() if COMB.match(c["type"]))
print(f"combinational cells {tot_comb}, attributed {len(cnt_groups)}; groups {len(share)}")
agg = collections.Counter()
for g, v in share.items(): agg[g] += v
for g, v in agg.most_common(N): print(f"{v:9.0f}  {g}")
