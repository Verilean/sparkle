#!/usr/bin/env python3
"""I/O boundary structure check on a yosys JSON netlist (notes/fpga/io-boundary-plan.md).

Usage: io_boundary.py NETLIST.json SPEC.json      exit 0 iff every required rule is PASS

Rules (each PASS / FAIL / UNKNOWN / ERROR; only PASS passes):
  C1 input sync         pin -> IBUF -> DFF (stage 1) -> DFF (stage 2), SPEC clock and edge, D-only
  C2 registered output  OBUF input is a DFF Q on the SPEC clock
  C3 reset source       the reset net's combinational cone reads only SPEC-clock DFF Qs and constants
  C4 reset template     rst = DFF(D = ~Q2 | POR | btnSync), Q2 = DFF(Q1), Q1 = DFF(LOCK), CE high
  C5 whole-design scan  every flip-flop is on the SPEC clock and edge; every top input pin other than the
                        PLL clock input, and the PLL LOCK output, feeds only a two-flip-flop synchroniser
                        (so an input that the SPEC does not list cannot reach the logic unsynchronised)

This is a structure check of the named pins and nets only. It is not a CDC, metastability, glitch
or timing analysis.
"""
import json
import sys

# Gowin primitives this checker knows: flip-flops (pin roles) and combinational cells.
FF_TYPES = {"DFF", "DFFE", "DFFS", "DFFSE", "DFFR", "DFFRE", "DFFC", "DFFCE", "DFFP", "DFFPE",
            "DFFN", "DFFNE", "DFFNS", "DFFNSE", "DFFNR", "DFFNRE", "DFFNC", "DFFNCE", "DFFNP", "DFFNPE"}
FF_CONTROL = ("CE", "SET", "RESET", "CLEAR", "PRESET")
COMB_TYPES = {"LUT1", "LUT2", "LUT3", "LUT4", "MUX2", "MUX2_LUT5", "MUX2_LUT6", "MUX2_LUT7",
              "MUX2_LUT8", "INV", "ALU"}
# ALU (carry-chain adder) is traced through by C3 like any combinational cell; C4 does not evaluate it.
KNOWN = FF_TYPES | COMB_TYPES | {"IBUF", "OBUF", "rPLL", "VCC", "GND", "ALU", "RAM16SDP4", "DPX9B",
                                 "$scopeinfo"}


class _Drivers:
    """bit -> its single driver. A bit with more than one driver cannot be resolved: looking it up
    raises LookupError, so the rule reports ERROR instead of silently using one of them."""

    def __init__(self, drivers):
        self.d = drivers

    def get(self, bit, default=None):
        ds = self.d.get(bit)
        if not ds:
            return default
        if len(ds) > 1:
            raise LookupError(f"bit {bit} has {len(ds)} drivers ({', '.join(x[2]['type'] if x[2] else x[0] for x in ds)})")
        return ds[0]


class Netlist:
    def __init__(self, data, top):
        if top not in data.get("modules", {}):
            raise LookupError(f"top module {top!r} not in the netlist")
        m = data["modules"][top]
        self.m = m
        sub = [c for c in m["cells"].values() if c["type"] in data["modules"]
               and not data["modules"][c["type"]].get("attributes", {}).get("blackbox")
               and c["type"] not in KNOWN and not c["type"].startswith("$")]
        if sub:
            raise LookupError(f"netlist is not flattened: instance of {sub[0]['type']}")
        self._drivers, self.loads = {}, {}
        for name, p in m["ports"].items():
            for b in p["bits"]:
                if p["direction"] == "input":
                    self._drivers.setdefault(b, []).append(("$port", name, None))
                else:
                    self.loads.setdefault(b, []).append(("$port", name, None))
        for name, c in m["cells"].items():
            for pin, bits in c["connections"].items():
                d = c["port_directions"].get(pin)
                for b in bits:
                    if d == "output":
                        self._drivers.setdefault(b, []).append((name, pin, c))
                    else:
                        self.loads.setdefault(b, []).append((name, pin, c))
        self.driver = _Drivers(self._drivers)

    def port_bit(self, name):
        p = self.m["ports"].get(name)
        if p is None or len(p["bits"]) != 1:
            raise LookupError(f"pin {name!r} not found or not 1 bit")
        return p["bits"][0]

    def net_bit(self, name):
        """A 1-bit net, or `name[i]` for bit i of a wider net."""
        idx = None
        if name.endswith("]") and "[" in name:
            name, _, i = name[:-1].rpartition("[")
            idx = int(i)
        n = self.m["netnames"].get(name)
        if n is None:
            raise LookupError(f"net {name!r} not found")
        if idx is None:
            if len(n["bits"]) != 1:
                raise LookupError(f"net {name!r} is {len(n['bits'])} bits")
            return n["bits"][0]
        if idx >= len(n["bits"]):
            raise LookupError(f"net {name!r} has no bit {idx}")
        return n["bits"][idx]


def ff_clock_ok(c, clk_bit, edge):
    neg = c["type"].startswith("DFFN")
    return c["connections"]["CLK"] == [clk_bit] and neg == (edge == "neg")


def ff_controls(c):
    return [b for pin in FF_CONTROL for b in c["connections"].get(pin, [])]


def sole(nl, bit, cell, pin):
    """Require `bit` to have exactly one driver, `cell`.`pin`. A second driver raises LookupError
    (via `_Drivers.get`), so the rule reports ERROR; a different single driver is also an ERROR."""
    d = nl.driver.get(bit)
    if d is None or d[2] is not cell or d[1] != pin:
        raise LookupError(f"bit {bit} is not driven only by {cell['type'] if cell else '?'}.{pin}")


def check_c1(nl, pin, clk_bit, edge, sync_net=None):
    pb = nl.port_bit(pin)
    nl.driver.get(pb)                      # the pin itself must have a single driver
    loads = nl.loads.get(pb, [])
    if len(loads) != 1 or loads[0][2] is None or loads[0][2]["type"] != "IBUF":
        return "FAIL", f"{pin}: pin does not go to exactly one IBUF ({[l[2]['type'] if l[2] else l[0] for l in loads]})"
    ib = loads[0][2]["connections"]["O"][0]
    sole(nl, ib, loads[0][2], "O")
    stages, cur = [], ib
    for k in (1, 2):
        ls = nl.loads.get(cur, [])
        if len(ls) != 1:
            return "FAIL", f"{pin}: {'IBUF output' if k == 1 else 'stage 1'} has {len(ls)} loads (expected one stage-{k} D)"
        name, p, c = ls[0]
        if c is None or c["type"] not in KNOWN:
            return "UNKNOWN", f"{pin}: stage {k} is {c['type'] if c else name}"
        if c["type"] not in FF_TYPES or p != "D":
            return "FAIL", f"{pin}: {'IBUF output' if k == 1 else 'stage 1'} goes to {c['type']}.{p}, not a flip-flop D"
        if not ff_clock_ok(c, clk_bit, edge):
            return "FAIL", f"{pin}: stage {k} ({c['type']}) is not on the SPEC clock/edge"
        stages.append(c)
        cur = c["connections"]["Q"][0]
        sole(nl, cur, c, "Q")
    raw = {ib, stages[0]["connections"]["Q"][0]}
    for k, c in enumerate(stages, 1):
        if raw & set(ff_controls(c)):
            return "FAIL", f"{pin}: the pin or stage 1 drives a control pin of stage {k}"
    if sync_net is not None and stages[1]["connections"]["Q"][0] != nl.net_bit(sync_net):
        return "FAIL", f"{pin}: stage 2 is not {sync_net} (only one synchroniser stage before other logic)"
    return "PASS", f"{pin}: IBUF -> {stages[0]['type']} -> {stages[1]['type']}"


def check_c2(nl, pin, clk_bit, edge):
    pb = nl.port_bit(pin)
    drv = nl.driver.get(pb)
    if drv is None or drv[2] is None or drv[2]["type"] != "OBUF":
        return "FAIL", f"{pin}: not driven by an OBUF"
    src = nl.driver.get(drv[2]["connections"]["I"][0])
    if src is None or src[2] is None:
        return "FAIL", f"{pin}: OBUF input driven by {src}"
    c = src[2]
    if c["type"] not in KNOWN:
        return "UNKNOWN", f"{pin}: OBUF input from {c['type']}"
    if c["type"] not in FF_TYPES or src[1] != "Q":
        return "FAIL", f"{pin}: OBUF input from {c['type']}.{src[1]}, not a flip-flop Q"
    if not ff_clock_ok(c, clk_bit, edge):
        return "FAIL", f"{pin}: the output flip-flop is not on the SPEC clock/edge"
    return "PASS", f"{pin}: {c['type']}.Q -> OBUF"


def comb_inputs(c):
    return [b for pin, bits in c["connections"].items()
            if c["port_directions"].get(pin) == "input" for b in bits]


def cone_sources(nl, bit):
    """Sources of the combinational cone of `bit`: (bit, driver) for every non-combinational driver."""
    seen, out, todo = set(), [], [bit]
    while todo:
        b = todo.pop()
        if b in seen:
            continue
        seen.add(b)
        if isinstance(b, str):           # constant "0"/"1"
            out.append((b, None))
            continue
        d = nl.driver.get(b)
        if d is not None and d[2] is not None and d[2]["type"] in COMB_TYPES:
            todo.extend(comb_inputs(d[2]))
        else:
            out.append((b, d))
    return out


def synced(nl, src, clk_bit, edge):
    """An asynchronous source bit feeds only a two-flip-flop synchroniser on the SPEC clock."""
    l1 = nl.loads.get(src, [])
    if not l1 or any(c is None or c["type"] not in FF_TYPES or p != "D" or not ff_clock_ok(c, clk_bit, edge)
                     for _, p, c in l1):
        return False
    for _, _, c1 in l1:
        q1 = c1["connections"]["Q"][0]
        sole(nl, q1, c1, "Q")
        l2 = nl.loads.get(q1, [])
        if not l2 or any(c is None or c["type"] not in FF_TYPES or p != "D" or not ff_clock_ok(c, clk_bit, edge)
                         for _, p, c in l2):
            return False
    return True


def check_c3(nl, reset_net, clk_bit, edge):
    """Trace back from the reset net through combinational cells and SPEC-clock flip-flops (all inputs
    but CLK). Every asynchronous source reached (an input buffer, a PLL output, a flip-flop on another
    clock or edge) must feed only a two-flip-flop synchroniser on the SPEC clock."""
    seen, todo, asyncs = set(), [nl.net_bit(reset_net)], 0
    while todo:
        b = todo.pop()
        if b in seen or isinstance(b, str):
            continue
        seen.add(b)
        d = nl.driver.get(b)
        if d is None:
            return "FAIL", f"{reset_net}: undriven bit {b} behind the reset net"
        name, pin, c = d
        if c is None:
            return "FAIL", f"{reset_net}: top input {name!r} reaches the reset logic without an input buffer"
        t = c["type"]
        if t not in KNOWN:
            return "UNKNOWN", f"{reset_net}: the reset logic reaches {t}"
        if t in ("VCC", "GND"):
            continue
        if t in COMB_TYPES:
            todo.extend(comb_inputs(c))
        elif t in FF_TYPES and pin == "Q" and ff_clock_ok(c, clk_bit, edge):
            todo.extend(b2 for p2, bits in c["connections"].items()
                        if c["port_directions"].get(p2) == "input" and p2 != "CLK" for b2 in bits)
        elif t in ("IBUF", "rPLL") or t in FF_TYPES:
            asyncs += 1
            if not synced(nl, b, clk_bit, edge):
                what = f"{t}.{pin}" + (" (another clock/edge)" if t in FF_TYPES else "")
                return "FAIL", f"{reset_net}: asynchronous source {what} reaches the reset logic without two synchroniser stages"
        else:
            return "UNKNOWN", f"{reset_net}: the reset logic reaches {t}.{pin}"
    return "PASS", f"{reset_net}: {asyncs} asynchronous sources, each through two SPEC-clock stages"


def eval_bit(nl, b, env, depth=0):
    """Value of `b` given env (bit -> bool) for the cone leaves; LUT/MUX/INV only."""
    if b in env:
        return env[b]
    if b == "0" or b == "1":
        return b == "1"
    d = nl.driver.get(b)
    if d is None or d[2] is None or depth > 64:
        raise LookupError(f"cannot evaluate bit {b}")
    c = d[2]
    t = c["type"]
    if t in ("VCC", "GND"):
        return t == "VCC"
    if t == "INV":
        return not eval_bit(nl, c["connections"]["I"][0], env, depth + 1)
    if t.startswith("LUT"):
        k = int(t[3:])
        idx = 0
        for i in range(k):
            if eval_bit(nl, c["connections"][f"I{i}"][0], env, depth + 1):
                idx |= 1 << i
        init = c["parameters"]["INIT"]
        return init[len(init) - 1 - idx] == "1"
    if t.startswith("MUX2"):
        s = eval_bit(nl, c["connections"]["S0"][0], env, depth + 1)
        return eval_bit(nl, c["connections"]["I1" if s else "I0"][0], env, depth + 1)
    raise LookupError(f"cannot evaluate {t}")


def plain_ff(c):
    """A flip-flop with CE tied high and no set/reset of its own."""
    if c["type"] == "DFF":
        return True
    if c["type"] == "DFFE":
        return c["connections"]["CE"] == ["1"]
    return False


def check_c4(nl, spec, clk_bit, edge):
    plls = [c for c in nl.m["cells"].values() if c["type"] == spec.get("pll_type", "rPLL")]
    if len(plls) != 1:
        raise LookupError(f"expected one {spec.get('pll_type', 'rPLL')}, found {len(plls)}")
    lock = plls[0]["connections"]["LOCK"][0]
    sole(nl, lock, plls[0], "LOCK")
    if not nl.loads.get(lock):
        return "FAIL", "LOCK is unused"
    rbit = nl.net_bit(spec["reset_net"])
    d = nl.driver.get(rbit)
    if d is None or d[2] is None or d[2]["type"] not in FF_TYPES or d[1] != "Q":
        return "FAIL", f"{spec['reset_net']} is not driven by a flip-flop Q"
    R = d[2]
    # Synthesis may fold one term of the OR into a SYNCHRONOUS set (DFFS) or reset (DFFR) pin;
    # those are accepted when the whole next-state function still matches the template.
    # Asynchronous set/clear (DFFP/DFFC) and a real enable are not the template.
    sync_ok = {"DFF", "DFFS", "DFFR", "DFFE", "DFFSE", "DFFRE"}
    if (R["type"] not in sync_ok or not ff_clock_ok(R, clk_bit, edge)
            or ("CE" in R["connections"] and R["connections"]["CE"] != ["1"])):
        return "FAIL", "the reset flip-flop has an enable, an asynchronous set/clear, or another clock/edge"
    # Q1 = DFF(LOCK), Q2 = DFF(Q1)
    q = []
    cur = lock
    for k in (1, 2):
        ff = [c for _, p, c in nl.loads.get(cur, []) if c is not None and c["type"] in FF_TYPES and p == "D"]
        if len(ff) != 1 or not plain_ff(ff[0]) or not ff_clock_ok(ff[0], clk_bit, edge):
            return "FAIL", f"LOCK stage {k} is missing, not plain, or not on the SPEC clock"
        cur = ff[0]["connections"]["Q"][0]
        sole(nl, cur, ff[0], "Q")
        q.append(cur)
    por = nl.net_bit(spec["por_net"])
    btn = nl.net_bit(spec["button_sync_net"])
    dbit = R["connections"]["D"][0]
    sbit = R["connections"].get("SET", [None])[0] if R["type"] in ("DFFS", "DFFSE") else None
    rbit2 = R["connections"].get("RESET", [None])[0] if R["type"] in ("DFFR", "DFFRE") else None
    leaves = {b for x in (dbit, sbit, rbit2) if x is not None and not isinstance(x, str)
              for b, drv in cone_sources(nl, x)
              if not isinstance(b, str) and not (drv and drv[2] and drv[2]["type"] in ("VCC", "GND"))}
    if leaves != {q[1], por, btn}:
        return "FAIL", f"the reset flip-flop's D reads {len(leaves)} sources, not exactly LOCK stage 2, POR and the button"
    for v in range(8):
        env = {q[1]: bool(v & 1), por: bool(v & 2), btn: bool(v & 4)}
        pressed = env[btn] if spec.get("button_active", "high") == "high" else not env[btn]
        want = (not env[q[1]]) or env[por] or pressed
        nxt = eval_bit(nl, dbit, env)
        if sbit is not None and eval_bit(nl, sbit, env):
            nxt = True
        if rbit2 is not None and eval_bit(nl, rbit2, env):
            nxt = False
        if nxt != want:
            return "FAIL", "the reset flip-flop's D is not ~LOCK_s | POR | button pressed"
    return "PASS", "rst = DFF(~LOCK_s2 | POR | button), LOCK through 2 plain flip-flops"


def check_c5(nl, clk_bit, edge):
    """Whole-design scan, independent of the names in SPEC: one clock domain, and no asynchronous
    input (top input pin, PLL LOCK) that is not behind a two-flip-flop synchroniser."""
    bad = [c["type"] for c in nl.m["cells"].values()
           if c["type"] in FF_TYPES and not ff_clock_ok(c, clk_bit, edge)]
    if bad:
        return "FAIL", f"{len(bad)} flip-flops are not on the SPEC clock/edge (first: {bad[0]})"
    n_in = 0
    for name, p in nl.m["ports"].items():
        if p["direction"] != "input":
            continue
        for b in p["bits"]:
            n_in += 1
            for _, pin, c in nl.loads.get(b, []):
                if c is None or c["type"] not in KNOWN:
                    return "UNKNOWN", f"input {name}: reaches {c['type'] if c else 'a port'}"
                if c["type"] == "rPLL" and pin == "CLKIN":
                    continue                     # the PLL clock input, with or without an IBUF
                if c["type"] != "IBUF":
                    return "FAIL", f"input {name}: reaches {c['type']} without an input buffer"
                ob = c["connections"]["O"][0]
                sole(nl, ob, c, "O")
                ls = nl.loads.get(ob, [])
                if ls and all(x[2] is not None and x[2]["type"] == "rPLL" and x[1] == "CLKIN" for x in ls):
                    continue                     # the PLL clock input
                if not synced(nl, ob, clk_bit, edge):
                    return "FAIL", f"input {name}: not behind a two-flip-flop synchroniser on the SPEC clock"
    n_pll = 0
    for c in nl.m["cells"].values():
        if c["type"] == "rPLL":
            n_pll += 1
            lock = c["connections"]["LOCK"][0]
            if nl.loads.get(lock) and not synced(nl, lock, clk_bit, edge):
                return "FAIL", "PLL LOCK: not behind a two-flip-flop synchroniser on the SPEC clock"
    return "PASS", f"all flip-flops on the SPEC clock; {n_in} input bits and {n_pll} PLL LOCK output each clock or behind two stages"


def run(netlist_path, spec_path):
    spec = json.load(open(spec_path))
    results = []
    try:
        nl = Netlist(json.load(open(netlist_path)), spec["top"])
        clk = nl.net_bit(spec["clock"]["net"])
        edge = spec["clock"].get("edge", "pos")
    except (LookupError, KeyError) as e:
        return [("resolve", "required", "ERROR", str(e))]
    rules = spec.get("rules", {})
    if not rules:
        return [("resolve", "required", "ERROR", "no rules in SPEC")]
    if edge not in ("pos", "neg"):
        return [("resolve", "required", "ERROR", f"clock edge {edge!r} is not 'pos' or 'neg'")]
    for rid, r in rules.items():
        level = r.get("level", "required")
        if level not in ("required", "report"):
            results.append((rid, "required", "ERROR", f"level {level!r} is not 'required' or 'report'"))
            continue
        if rid == "C4" and r.get("button_active", "high") not in ("high", "low"):
            results.append((rid, level, "ERROR", f"button_active {r.get('button_active')!r} is not 'high' or 'low'"))
            continue
        try:
            if rid == "C1" or rid == "C2":
                pins = r.get("pins", [])
                if not pins:
                    raise LookupError("no pins listed")
                for p in pins:
                    if rid == "C1":
                        st, msg = check_c1(nl, p, clk, edge, r.get("sync_nets", {}).get(p))
                    else:
                        st, msg = check_c2(nl, p, clk, edge)
                    results.append((rid, level, st, msg))
                continue
            if rid == "C3":
                st, msg = check_c3(nl, r["reset_net"], clk, edge)
            elif rid == "C4":
                st, msg = check_c4(nl, r, clk, edge)
            elif rid == "C5":
                st, msg = check_c5(nl, clk, edge)
            else:
                st, msg = "ERROR", f"unknown rule {rid}"
        except (LookupError, KeyError) as e:
            st, msg = "ERROR", str(e)
        results.append((rid, level, st, msg))
    return results


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    results = run(*argv)
    ok = True
    for rid, level, st, msg in results:
        print(f"{rid} [{level}] {st}: {msg}")
        if level == "required" and st != "PASS":
            ok = False
    print("io-boundary: " + ("required rules PASS" if ok else "FAILED (required rule not PASS)"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
