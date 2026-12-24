#!/usr/bin/env python3
"""Fixture tests of io_boundary.py (notes/fpga/io-boundary-plan.md §3): small hand-built netlists,
one passing and several failing cases per rule. Python only, no yosys. Exit 0 iff all pass."""
import json
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import io_boundary as iob  # noqa: E402

FF_PINS = {"D": "input", "CLK": "input", "Q": "output", "CE": "input", "SET": "input",
           "RESET": "input", "CLEAR": "input", "PRESET": "input"}


class B:
    """A tiny netlist builder: nets are ints, constants "0"/"1"."""

    def __init__(self):
        self.n = 10
        self.ports, self.cells, self.nets = {}, {}, {}

    def net(self, name=None):
        self.n += 1
        if name:
            self.nets[name] = {"bits": [self.n]}
        return self.n

    def port(self, name, direction):
        b = self.net(name)
        self.ports[name] = {"direction": direction, "bits": [b]}
        return b

    def cell(self, typ, conns, params=None, dirs=None):
        name = f"c{len(self.cells)}"
        if dirs is None:
            dirs = {p: FF_PINS.get(p, "output" if p in ("O", "F", "Q", "LOCK", "CLKOUT") else "input")
                    for p in conns}
        self.cells[name] = {"type": typ, "connections": {p: [b] for p, b in conns.items()},
                            "port_directions": dirs, "parameters": params or {}}
        return name

    def ff(self, d, clk, typ="DFF", **ctl):
        q = self.net()
        self.cell(typ, dict(D=d, CLK=clk, Q=q, **ctl))
        return q

    def lut(self, ins, init):
        f = self.net()
        conns = {f"I{i}": b for i, b in enumerate(ins)}
        conns["F"] = f
        self.cell(f"LUT{len(ins)}", conns, {"INIT": init})
        return f

    def ibuf(self, pin):
        o = self.net()
        self.cell("IBUF", {"I": pin, "O": o})
        return o

    def obuf(self, i, pin):
        self.cell("OBUF", {"I": i, "O": pin})

    def json(self, top="top"):
        return {"modules": {top: {"ports": self.ports, "cells": self.cells, "netnames": self.nets}}}


def base():
    """A board top in the shape of the approved template: everything passes."""
    b = B()
    clkin = b.port("clk", "input")
    clk = b.net("clk_div")
    lock = b.net("lock")
    b.cell("rPLL", {"CLKIN": clkin, "CLKOUT": clk, "LOCK": lock})
    rx = b.port("uart_rx_line", "input")
    s1 = b.ff(b.ibuf(rx), clk, "DFFS", SET="0")
    s2 = b.ff(s1, clk, "DFFS", SET="0")
    b.nets["rx_sync"] = {"bits": [s2]}
    btn = b.port("rst", "input")
    b1 = b.ff(b.ibuf(btn), clk)
    bs = b.ff(b1, clk)
    b.nets["btn_sync"] = {"bits": [bs]}
    por = b.ff("1", clk)
    b.nets["por"] = {"bits": [por]}
    q1 = b.ff(lock, clk)
    q2 = b.ff(q1, clk)
    # D = ~q2 | por | bs : LUT3 with I0=q2, I1=por, I2=bs
    init = "".join("1" if ((not (i & 1)) or (i & 2) or (i & 4)) else "0" for i in reversed(range(8)))
    d = b.lut([q2, por, bs], init)
    r = b.ff(d, clk)
    b.nets["core_rst"] = {"bits": [r]}
    tx = b.port("uart_tx", "output")
    txq = b.ff(s2, clk, "DFFSE", CE="1", SET="0")
    b.obuf(txq, tx)
    return b


SPEC = {"top": "top", "clock": {"net": "clk_div", "edge": "pos"},
        "rules": {"C1": {"level": "required", "pins": ["uart_rx_line"], "sync_nets": {"uart_rx_line": "rx_sync"}},
                  "C2": {"level": "required", "pins": ["uart_tx"]},
                  "C3": {"level": "required", "reset_net": "core_rst"},
                  "C4": {"level": "required", "reset_net": "core_rst", "pll_type": "rPLL",
                         "por_net": "por", "button_sync_net": "btn_sync"},
                  "C5": {"level": "required"}}}


def run(b, spec=SPEC):
    with tempfile.TemporaryDirectory() as t:
        n, s = os.path.join(t, "n.json"), os.path.join(t, "s.json")
        json.dump(b.json(), open(n, "w"))
        json.dump(spec, open(s, "w"))
        return {rid: (st, msg) for rid, _lvl, st, msg in iob.run(n, s)}


def find(b, pred):
    return next(c for c in b.cells.values() if pred(c))


def ff_with_d(b, bit):
    return find(b, lambda c: c["type"].startswith("DFF") and c["connections"]["D"] == [bit])


def mutate(f):
    b = base()
    f(b)
    return b


# --- mutations -----------------------------------------------------------------

def one_stage(b):          # stage 2 reads the IBUF directly: stage 1 dropped
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["uart_rx_line"]["bits"])
    s1 = ff_with_d(b, ib["connections"]["O"][0])
    s2 = ff_with_d(b, s1["connections"]["Q"][0])
    s2["connections"]["D"] = ib["connections"]["O"]
    del b.cells[next(k for k, v in b.cells.items() if v is s1)]


def other_clock(b):
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["uart_rx_line"]["bits"])
    s1 = ff_with_d(b, ib["connections"]["O"][0])
    s2 = ff_with_d(b, s1["connections"]["Q"][0])
    s2["connections"]["CLK"] = [b.net()]


def negedge(b):
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["uart_rx_line"]["bits"])
    ff_with_d(b, ib["connections"]["O"][0])["type"] = "DFFNS"


def raw_on_control(b):
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["uart_rx_line"]["bits"])
    s1 = ff_with_d(b, ib["connections"]["O"][0])
    s2 = ff_with_d(b, s1["connections"]["Q"][0])
    s2["connections"]["SET"] = ib["connections"]["O"]


def stage1_branch(b):
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["uart_rx_line"]["bits"])
    s1 = ff_with_d(b, ib["connections"]["O"][0])
    b.lut([s1["connections"]["Q"][0]], "01")


def lut_before_obuf(b):
    ob = find(b, lambda c: c["type"] == "OBUF")
    ob["connections"]["I"] = [b.lut(ob["connections"]["I"], "01")]


def tx_other_clock(b):
    ob = find(b, lambda c: c["type"] == "OBUF")
    src = find(b, lambda c: c["connections"].get("Q") == ob["connections"]["I"])
    src["connections"]["CLK"] = [b.net()]


def raw_button_in_reset(b):     # the button IBUF output goes into the reset LUT instead of btn_sync
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["rst"]["bits"])
    lut = find(b, lambda c: c["type"] == "LUT3")
    lut["connections"]["I2"] = ib["connections"]["O"]


def other_clock_in_reset(b):
    por = b.nets["por"]["bits"][0]
    find(b, lambda c: c["connections"].get("Q") == [por])["connections"]["CLK"] = [b.net()]


def lock_unused(b):
    pll = find(b, lambda c: c["type"] == "rPLL")
    pll["connections"]["LOCK"] = [b.net()]


def lock_masked(b):              # ~q2 ANDed with another input: LUT function changes
    lut = find(b, lambda c: c["type"] == "LUT3")
    lut["parameters"]["INIT"] = "".join(
        "1" if ((not (i & 1)) and (i & 2)) or (i & 4) else "0" for i in reversed(range(8)))


def lock_polarity(b):            # q2 | por | btn instead of ~q2
    lut = find(b, lambda c: c["type"] == "LUT3")
    lut["parameters"]["INIT"] = "".join(
        "1" if (i & 1) or (i & 2) or (i & 4) else "0" for i in reversed(range(8)))


def lock_only_observed(b):       # LOCK read by unrelated logic; reset without LOCK stage
    lut = find(b, lambda c: c["type"] == "LUT3")
    lut["connections"]["I0"] = ["0"]


def reset_ff_with_enable(b):
    r = b.nets["core_rst"]["bits"][0]
    c = find(b, lambda c: c["connections"].get("Q") == [r])
    c["type"] = "DFFE"
    c["connections"]["CE"] = [b.net()]
    c["port_directions"]["CE"] = "input"


def reset_ff_sync_set(b):        # yosys shape: POR term on a synchronous SET, the rest in the LUT
    r = b.nets["core_rst"]["bits"][0]
    c = find(b, lambda c: c["connections"].get("Q") == [r])
    lut = find(b, lambda c: c["type"] == "LUT3")
    c["type"] = "DFFS"
    c["connections"]["SET"] = lut["connections"]["I1"]          # por
    c["port_directions"]["SET"] = "input"
    lut["connections"]["I1"] = ["0"]                             # D = ~q2 | btn


def reset_ff_async_preset(b):
    r = b.nets["core_rst"]["bits"][0]
    c = find(b, lambda c: c["connections"].get("Q") == [r])
    c["type"] = "DFFP"
    c["connections"]["PRESET"] = [b.net()]
    c["port_directions"]["PRESET"] = "input"


def obuf_two_drivers(b):        # a LUT and the DFF both drive the OBUF input; the DFF comes last
    ob = find(b, lambda c: c["type"] == "OBUF")
    i = ob["connections"]["I"][0]
    src = find(b, lambda c: c["connections"].get("Q") == [i])
    b.cells["zz_lut"] = {"type": "LUT1", "connections": {"I0": [b.net()], "F": [i]},
                         "port_directions": {"I0": "input", "F": "output"}, "parameters": {"INIT": "01"}}
    # move the DFF after the LUT in the cell order
    k = next(k for k, v in b.cells.items() if v is src)
    b.cells[k + "_last"] = b.cells.pop(k)


def extra_driver(b, bit):       # a LUT output also drives `bit` (loads unchanged)
    b.cells["zz_extra"] = {"type": "LUT1", "connections": {"I0": [b.net()], "F": [bit]},
                           "port_directions": {"I0": "input", "F": "output"}, "parameters": {"INIT": "01"}}


def rx_ibuf_two_drivers(b):
    ib = find(b, lambda c: c["type"] == "IBUF")
    extra_driver(b, ib["connections"]["O"][0])


def rx_stage1_two_drivers(b):
    ib = find(b, lambda c: c["type"] == "IBUF")
    s1 = ff_with_d(b, ib["connections"]["O"][0])
    extra_driver(b, s1["connections"]["Q"][0])


def lock_stage1_two_drivers(b):
    pll = find(b, lambda c: c["type"] == "rPLL")
    s1 = ff_with_d(b, pll["connections"]["LOCK"][0])
    extra_driver(b, s1["connections"]["Q"][0])


def lock_two_drivers(b):
    pll = find(b, lambda c: c["type"] == "rPLL")
    extra_driver(b, pll["connections"]["LOCK"][0])


def unlisted_input(b):          # an input pin that SPEC does not list goes straight into a LUT
    x = b.port("extra_in", "input")
    b.lut([b.ibuf(x), b.nets["por"]["bits"][0]], "0110")


def unlisted_input_one_stage(b):  # ... or through one flip-flop only
    x = b.port("extra_in", "input")
    q = b.ff(b.ibuf(x), b.nets["clk_div"]["bits"][0])
    b.lut([q, b.nets["por"]["bits"][0]], "0110")


def lock_raw_to_logic(b):       # LOCK also read directly by a LUT (the reset path still has its stages)
    b.lut([b.nets["lock"]["bits"][0], b.nets["por"]["bits"][0]], "0110")


def ff_other_clock_elsewhere(b):  # a flip-flop on the raw input clock, not in any listed path
    b.ff(b.nets["por"]["bits"][0], b.ports["clk"]["bits"][0])


def unknown_cell(b):
    ob = find(b, lambda c: c["type"] == "OBUF")
    src = find(b, lambda c: c["connections"].get("Q") == ob["connections"]["I"])
    src["type"] = "MYSTERY"


# --- C6: asynchronous assert, synchronous release (the PQC tops) ---------------------------------

def base6():
    """pin -> IBUF -> inverter -> PRESET of P1,P2 (capture) and R1,R2 (release); gate = counters at target (dbn 4 bits = 10,
    lock 3 bits = 5) and ~P2; counters synchronous, cleared by P2 / LOCK stage 2. C1, C2, C5 and C6 pass."""
    b = B()
    clkin = b.port("clk", "input")
    clk = b.net("clk_div")
    lock = b.net("lock")
    b.cell("rPLL", {"CLKIN": clkin, "CLKOUT": clk, "LOCK": lock})
    rx = b.port("uart_rx_line", "input")
    s1 = b.ff(b.ibuf(rx), clk, "DFFS", SET="0")
    s2 = b.ff(s1, clk, "DFFS", SET="0")
    b.nets["rx_sync"] = {"bits": [s2]}
    pin = b.port("rst", "input")
    ib = b.ibuf(pin)
    pre = b.net()
    b.cell("LUT1", {"I0": ib, "F": pre}, {"INIT": "01"})
    p1 = b.ff("0", clk, "DFFP", PRESET=pre)
    p2 = b.ff(p1, clk, "DFFP", PRESET=pre)
    q1 = b.ff(lock, clk)
    q2 = b.ff(q1, clk)
    def counter(name, n, src, init):
        qs = [b.net() for _ in range(n)]
        for q in qs:
            d = b.lut([src, q], init)
            b.cell("DFFR", dict(D=d, CLK=clk, Q=q, RESET="0"))
        b.nets[name] = {"bits": qs}
        return qs
    d = counter("dcnt", 4, p2, "0001")
    l = counter("lcnt", 3, q2, "0010")
    # eq_d: d == 10 (0b1010), eq_l: l == 5 (0b101)
    eqd = b.lut(d, "".join("1" if i == 10 else "0" for i in reversed(range(16))))
    eql = b.lut(l, "".join("1" if i == 5 else "0" for i in reversed(range(8))))
    # gate = ~(eqd & eql & ~p2): LUT3 I0=eqd I1=eql I2=p2
    g = b.lut([eqd, eql, p2], "".join("0" if (i & 1) and (i & 2) and not (i & 4) else "1" for i in reversed(range(8))))
    r1 = b.ff(g, clk, "DFFP", PRESET=pre)
    r2 = b.ff(r1, clk, "DFFP", PRESET=pre)
    b.nets["core_rst"] = {"bits": [r2]}
    tx = b.port("uart_tx", "output")
    txq = b.ff(s2, clk, "DFFSE", CE="1", SET="0")
    b.obuf(txq, tx)
    return b


SPEC6 = {"top": "top", "clock": {"net": "clk_div", "edge": "pos"},
         "rules": {"C1": {"level": "required", "pins": ["uart_rx_line"], "sync_nets": {"uart_rx_line": "rx_sync"}},
                   "C2": {"level": "required", "pins": ["uart_tx"]},
                   "C5": {"level": "required", "async_reset_pins": ["rst"]},
                   "C6": {"level": "required", "reset_pin": "rst", "reset_pin_active": "low", "reset_net": "core_rst",
                          "pll_type": "rPLL", "release_stages": 2, "capture_stages": 2,
                          "dbn_bus": "dcnt", "dbn_target": 10, "lock_bus": "lcnt", "lock_target": 5}}}


def mutate6(f):
    b = base6()
    f(b)
    return b


def cell_where(b, typ, **conn):
    return next(c for c in b.cells.values() if c["type"] == typ and all(c["connections"].get(k) == [v] for k, v in conn.items()))


def pre_net(b):
    return cell_where(b, "LUT1")["connections"]["F"][0]


def m6_pin_to_logic(b):          # the raw pin (IBUF output) also feeds a LUT
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["rst"]["bits"])["connections"]["O"][0]
    b.lut([ib, ib], "0110")


def m6_pin_to_ff_d(b):           # ... or the D of a flip-flop (a synchroniser branch)
    ib = find(b, lambda c: c["type"] == "IBUF" and c["connections"]["I"] == b.ports["rst"]["bits"])["connections"]["O"][0]
    clk = b.nets["clk_div"]["bits"][0]
    b.ff(ib, clk)


def m6_extra_preset(b):          # an unrelated flip-flop also async-set by the pin
    b.ff("0", b.nets["clk_div"]["bits"][0], "DFFP", PRESET=pre_net(b))


def gate_lut(b):
    return next(c for c in b.cells.values() if c["type"] == "LUT3" and c["connections"].get("F") == ff_gate_d(b))


def ff_gate_d(b):
    p1 = cell_where(b, "DFFP", D="0")
    p2 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == p1["connections"]["Q"])
    return [x["connections"]["D"][0] for x in b.cells.values() if x["type"] == "DFFP" and x is not p1 and x is not p2
            and x["connections"]["D"] != p2["connections"]["Q"] and x["connections"]["D"] != p1["connections"]["Q"]
            and not any(y["connections"]["Q"] == x["connections"]["D"] for y in b.cells.values() if y["type"] == "DFFP")][0:1]


def m6_gate_no_lock(b):          # gate = ~(eqd & ~p2)
    g = gate_lut(b)
    g["parameters"]["INIT"] = "".join("0" if (i & 1) and not (i & 4) else "1" for i in reversed(range(8)))


def m6_gate_no_debounce(b):      # gate = ~(eql & ~p2)
    g = gate_lut(b)
    g["parameters"]["INIT"] = "".join("0" if (i & 2) and not (i & 4) else "1" for i in reversed(range(8)))


def m6_gate_no_capture(b):       # gate = ~(eqd & eql): p2 not in the function
    g = gate_lut(b)
    g["parameters"]["INIT"] = "".join("0" if (i & 1) and (i & 2) else "1" for i in reversed(range(8)))


def m6_one_release_stage(b):     # reset net = R1.Q (R2 removed)
    r1 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == ff_gate_d(b))
    b.nets["core_rst"] = {"bits": [r1["connections"]["Q"][0]]}


def m6_release_q_branch(b):      # R1.Q also read by logic
    r1 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == ff_gate_d(b))
    b.lut([r1["connections"]["Q"][0], r1["connections"]["Q"][0]], "0110")


def m6_preset_from_lock(b):      # the inverter reads LOCK, the pin reaches nothing
    inv = cell_where(b, "LUT1")
    inv["connections"]["I0"] = [b.nets["lock"]["bits"][0]] if "lock" in b.nets else inv["connections"]["I0"]


def m6_buffer_not_inverter(b):   # pressed pin level does not preset
    cell_where(b, "LUT1")["parameters"]["INIT"] = "10"


def m6_inverter_with_other_input(b):   # preset = ~pin & x : a two-input LUT
    inv = cell_where(b, "LUT1")
    other = b.ff("0", b.nets["clk_div"]["bits"][0])
    inv["type"] = "LUT2"
    inv["connections"]["I1"] = [other]
    inv["port_directions"]["I1"] = "input"
    inv["parameters"]["INIT"] = "0001"


def m6_counter_async(b):         # one debounce counter flop with an asynchronous clear
    q = b.nets["dcnt"]["bits"][0]
    c = next(c for c in b.cells.values() if c["connections"].get("Q") == [q])
    c["type"] = "DFFC"
    c["connections"]["CLEAR"] = ["0"]
    c["connections"].pop("RESET", None)


def m6_counter_not_cleared(b):   # a lock counter bit that ignores LOCK stage 2
    q = b.nets["lcnt"]["bits"][0]
    c = next(c for c in b.cells.values() if c["connections"].get("Q") == [q])
    lutc = next(x for x in b.cells.values() if x["connections"].get("F") == c["connections"]["D"])
    lutc["connections"]["I0"] = [q]


def m6_lock_one_stage(b):        # the LOCK counters read stage 1
    q1 = next(c for c in b.cells.values() if c["type"] == "DFF" and c["connections"]["D"] == [b.nets["lock"]["bits"][0]])["connections"]["Q"][0]
    for q in b.nets["lcnt"]["bits"]:
        c = next(c for c in b.cells.values() if c["connections"].get("Q") == [q])
        lutc = next(x for x in b.cells.values() if x["connections"].get("F") == c["connections"]["D"])
        lutc["connections"]["I0"] = [q1]


def m6_release_other_clock(b):   # R2 on the raw input clock
    r1 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == ff_gate_d(b))
    r2 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == r1["connections"]["Q"])
    r2["connections"]["CLK"] = b.ports["clk"]["bits"]


def m6_reset_reg_not_preset(b):  # R2 is a plain DFF
    r1 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == ff_gate_d(b))
    r2 = find(b, lambda c: c["type"] == "DFFP" and c["connections"]["D"] == r1["connections"]["Q"])
    r2["type"] = "DFF"
    del r2["connections"]["PRESET"]


def m6_other_pin_async(b):       # another input pin into an async preset of its own flip-flop
    o = b.port("other", "input")
    inv = b.net()
    b.cell("LUT1", {"I0": b.ibuf(o), "F": inv}, {"INIT": "01"})
    b.ff("0", b.nets["clk_div"]["bits"][0], "DFFP", PRESET=inv)


def _eq_lut(b, width, pred):
    """The comparison LUT of the counter bus of `width` bits: replace its INIT by pred(value)."""
    c = next(x for x in b.cells.values() if x["type"] == f"LUT{width}" and len(set(x["connections"][f"I{i}"][0] for i in range(width))) == width
             and x["connections"]["F"] != ff_gate_d(b))
    c["parameters"]["INIT"] = "".join("1" if pred(i) else "0" for i in reversed(range(1 << width)))


def m6_early_9_or_10(b):         # debounce: eq(9) OR eq(10)  (9 = 1001, 10 = 1010: two bits differ)
    _eq_lut(b, 4, lambda v: v in (9, 10))


def m6_early_ge_8(b):            # debounce: count >= target - 2
    _eq_lut(b, 4, lambda v: v >= 8)


def m6_early_ge_target(b):       # debounce: count >= target (also releases after the target)
    _eq_lut(b, 4, lambda v: v >= 10)


def m6_early_other_count(b):     # debounce: a different count entirely (5 = 0101 vs 10 = 1010: all bits differ)
    _eq_lut(b, 4, lambda v: v == 5)


def m6_early_lock_2(b):          # LOCK counter: eq(2) instead of eq(5): three bits differ
    _eq_lut(b, 3, lambda v: v == 2)


def m6_early_lock_ge_2(b):       # LOCK counter: count >= 2
    _eq_lut(b, 3, lambda v: v >= 2)


def m6_early_lock_4_or_5(b):     # LOCK counter: eq(4) OR eq(5) (one bit differs, but a second release value)
    _eq_lut(b, 3, lambda v: v in (4, 5))


def m6_gate_constant_release(b):  # gate LUT is constant 0: always released
    gate_lut(b)["parameters"]["INIT"] = "0" * 8


def spec6(**kv):
    s = json.loads(json.dumps(SPEC6))
    for k, v in kv.items():
        rid, key = k.split("__")
        s["rules"][rid][key] = v
    return s


CASES6 = [
    ("C6 template passes (C1, C2, C5, C6)", base6(), SPEC6, {"C1": "PASS", "C2": "PASS", "C5": "PASS", "C6": "PASS"}),
    ("C6 pin also into a LUT", mutate6(m6_pin_to_logic), SPEC6, {"C6": "FAIL", "C5": "FAIL"}),
    ("C6 pin also into a flip-flop D", mutate6(m6_pin_to_ff_d), SPEC6, {"C6": "FAIL"}),
    ("C6 preset net reaches an extra flip-flop", mutate6(m6_extra_preset), SPEC6, {"C6": "FAIL"}),
    ("C6 release gate without the LOCK count", mutate6(m6_gate_no_lock), SPEC6, {"C6": "FAIL"}),
    ("C6 release gate without the debounce count", mutate6(m6_gate_no_debounce), SPEC6, {"C6": "FAIL"}),
    ("C6 release gate without the capture chain", mutate6(m6_gate_no_capture), SPEC6, {"C6": "FAIL"}),
    ("C6 early release: debounce eq(9) OR eq(10) (2-bit difference)", mutate6(m6_early_9_or_10), SPEC6, {"C6": "FAIL"}),
    ("C6 early release: debounce count >= target-2", mutate6(m6_early_ge_8), SPEC6, {"C6": "FAIL"}),
    ("C6 release not closed: debounce count >= target", mutate6(m6_early_ge_target), SPEC6, {"C6": "FAIL"}),
    ("C6 early release: debounce a different count entirely", mutate6(m6_early_other_count), SPEC6, {"C6": "FAIL"}),
    ("C6 early release: LOCK count eq(2), three bits early", mutate6(m6_early_lock_2), SPEC6, {"C6": "FAIL"}),
    ("C6 early release: LOCK count >= 2", mutate6(m6_early_lock_ge_2), SPEC6, {"C6": "FAIL"}),
    ("C6 second release value: LOCK count eq(4) OR eq(5)", mutate6(m6_early_lock_4_or_5), SPEC6, {"C6": "FAIL"}),
    ("C6 gate constant 0 (always released)", mutate6(m6_gate_constant_release), SPEC6, {"C6": "FAIL"}),
    ("C6 only one release stage", mutate6(m6_one_release_stage), SPEC6, {"C6": "FAIL"}),
    ("C6 release stage read by other logic", mutate6(m6_release_q_branch), SPEC6, {"C6": "FAIL"}),
    ("C6 preset inverter reads LOCK, not the pin", mutate6(m6_preset_from_lock), SPEC6, {"C6": "FAIL"}),
    ("C6 buffer instead of inverter (wrong polarity)", mutate6(m6_buffer_not_inverter), SPEC6, {"C6": "FAIL"}),
    ("C6 preset from a 2-input LUT (pin mixed with a signal)", mutate6(m6_inverter_with_other_input), SPEC6, {"C6": "FAIL"}),
    ("C6 asynchronous-clear counter flip-flop", mutate6(m6_counter_async), SPEC6, {"C6": "FAIL"}),
    ("C6 LOCK counter not cleared by LOCK stage 2", mutate6(m6_counter_not_cleared), SPEC6, {"C6": "FAIL"}),
    ("C6 LOCK counter reads stage 1 (one stage only)", mutate6(m6_lock_one_stage), SPEC6, {"C6": "FAIL"}),
    ("C6 release register on another clock", mutate6(m6_release_other_clock), SPEC6, {"C6": "FAIL", "C5": "FAIL"}),
    ("C6 reset register without asynchronous preset", mutate6(m6_reset_reg_not_preset), SPEC6, {"C6": "FAIL"}),
    ("C5 another pin into its own async preset", mutate6(m6_other_pin_async), SPEC6, {"C5": "FAIL"}),
    ("C6 SPEC polarity high on an active-low netlist", base6(), spec6(C6__reset_pin_active="high"), {"C6": "FAIL"}),
    ("C6 SPEC release_stages 3 on a 2-stage netlist", base6(), spec6(C6__release_stages=3), {"C6": "FAIL"}),
    ("C6 SPEC debounce target mismatch", base6(), spec6(C6__dbn_target=11), {"C6": "FAIL"}),
    ("C6 SPEC lock target mismatch", base6(), spec6(C6__lock_target=4), {"C6": "FAIL"}),
    ("C6 SPEC names a counter bus that is not in the netlist -> FAIL", base6(), spec6(C6__dbn_bus="no_such_bus"), {"C6": "FAIL"}),
    ("C6 SPEC unknown polarity -> ERROR", base6(), spec6(C6__reset_pin_active="lo"), {"C6": "ERROR"}),
    ("C5 async_reset_pins without a C6 rule -> ERROR", base6(),
     {**SPEC6, "rules": {k: v for k, v in SPEC6["rules"].items() if k != "C6"}}, {"C5": "ERROR"}),
    ("C5 async_reset_pins names a pin other than C6's -> ERROR", base6(), spec6(C5__async_reset_pins=["uart_rx_line"]), {"C5": "ERROR"}),
    ("C5 async pin (SPEC) whose IBUF also feeds a flip-flop D", mutate6(m6_pin_to_ff_d), SPEC6, {"C5": "FAIL"}),
    # the fully synchronous netlist is NOT accepted by C6, and the async netlist is NOT accepted by C3/C4
    ("C6 on the fully synchronous template -> FAIL", base(), SPEC6, {"C6": "FAIL"}),
    ("async netlist under the sync SPEC (C3, C4, C5) -> FAIL", base6(), SPEC, {"C3": "FAIL", "C4": "FAIL", "C5": "FAIL"}),
]


CASES = [
    ("all rules pass on the template", base(), {"C1": "PASS", "C2": "PASS", "C3": "PASS", "C4": "PASS", "C5": "PASS"}),
    ("C1 one stage only", mutate(one_stage), {"C1": "FAIL"}),
    ("C1 stage 2 on another clock", mutate(other_clock), {"C1": "FAIL"}),
    ("C1 negative-edge stage, SPEC posedge", mutate(negedge), {"C1": "FAIL"}),
    ("C1 raw pin on a stage's SET", mutate(raw_on_control), {"C1": "FAIL"}),
    ("C1 branch from stage 1 into a LUT", mutate(stage1_branch), {"C1": "FAIL"}),
    ("C2 LUT before the OBUF", mutate(lut_before_obuf), {"C2": "FAIL"}),
    ("C2 output flip-flop on another clock", mutate(tx_other_clock), {"C2": "FAIL"}),
    ("C3 raw button in the reset cone", mutate(raw_button_in_reset), {"C3": "FAIL"}),
    ("C3 flip-flop of another clock in the cone", mutate(other_clock_in_reset), {"C3": "FAIL"}),
    ("C4 LOCK unused", mutate(lock_unused), {"C4": "FAIL"}),
    ("C4 LOCK masked by AND", mutate(lock_masked), {"C4": "FAIL"}),
    ("C4 inverted LOCK polarity", mutate(lock_polarity), {"C4": "FAIL"}),
    ("C4 LOCK not in the reset function", mutate(lock_only_observed), {"C4": "FAIL"}),
    ("C4 reset flip-flop with an enable", mutate(reset_ff_with_enable), {"C4": "FAIL"}),
    ("C4 POR folded into a synchronous SET (same function)", mutate(reset_ff_sync_set), {"C4": "PASS"}),
    ("C4 reset flip-flop with an asynchronous preset", mutate(reset_ff_async_preset), {"C4": "FAIL"}),
    ("C5 unlisted input pin straight into a LUT", mutate(unlisted_input), {"C5": "FAIL"}),
    ("C5 unlisted input pin through one flip-flop", mutate(unlisted_input_one_stage), {"C5": "FAIL"}),
    ("C5 LOCK read directly by logic", mutate(lock_raw_to_logic), {"C5": "FAIL"}),
    ("C5 flip-flop on another clock outside the listed paths", mutate(ff_other_clock_elsewhere), {"C5": "FAIL"}),
    ("unknown cell on a path -> UNKNOWN", mutate(unknown_cell), {"C2": "UNKNOWN"}),
    ("two drivers on the OBUF input (LUT + DFF, DFF last) -> ERROR", mutate(obuf_two_drivers), {"C2": "ERROR"}),
    ("two drivers on the RX IBUF output -> ERROR", mutate(rx_ibuf_two_drivers), {"C1": "ERROR"}),
    ("two drivers on RX stage 1 Q -> ERROR", mutate(rx_stage1_two_drivers), {"C1": "ERROR"}),
    ("two drivers on LOCK -> ERROR", mutate(lock_two_drivers), {"C4": "ERROR"}),
    ("two drivers on LOCK stage 1 Q -> ERROR", mutate(lock_stage1_two_drivers), {"C4": "ERROR"}),
]


def resolution_cases():
    out = []
    s = json.loads(json.dumps(SPEC))
    s["rules"]["C1"]["pins"] = ["no_such_pin"]
    out.append(("unresolved pin -> ERROR", base(), s, {"C1": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["rules"]["C1"]["pins"] = []
    out.append(("no pins listed -> ERROR", base(), s, {"C1": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["top"] = "other"
    out.append(("wrong top -> ERROR", base(), s, {"resolve": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["rules"] = {}
    out.append(("no rules -> ERROR", base(), s, {"resolve": "ERROR"}))
    b = base()
    b.nets["core_rst"]["bits"].append(b.net())
    out.append(("reset net of 2 bits -> ERROR", b, SPEC, {"C3": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["rules"]["C2"]["level"] = "requird"
    out.append(("misspelt level -> ERROR", base(), s, {"C2": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["clock"]["edge"] = "rising"
    out.append(("unknown clock edge -> ERROR", base(), s, {"resolve": "ERROR"}))
    s = json.loads(json.dumps(SPEC))
    s["rules"]["C4"]["button_active"] = "lo"
    out.append(("unknown button polarity -> ERROR", base(), s, {"C4": "ERROR"}))
    return out


def main():
    ok = True
    for name, b, want in CASES:
        got = run(b)
        good = all(got.get(k, ("missing",))[0] == v for k, v in want.items())
        print(f"  {'ok  ' if good else 'FAIL'} {name}: " + ", ".join(f"{k}={got.get(k, ('missing', ''))[0]}" for k in want))
        ok &= good
    for name, b, spec, want in CASES6:
        got = run(b, spec)
        good = all(got.get(k, ("missing",))[0] == v for k, v in want.items())
        print(f"  {'ok  ' if good else 'FAIL'} {name}: " + ", ".join(f"{k}={got.get(k, ('missing', ''))[0]}" for k in want))
        ok &= good
    for name, b, spec, want in resolution_cases():
        got = run(b, spec)
        good = all(got.get(k, ("missing",))[0] == v for k, v in want.items())
        print(f"  {'ok  ' if good else 'FAIL'} {name}: " + ", ".join(f"{k}={got.get(k, ('missing', ''))[0]}" for k in want))
        ok &= good
    # an overall run with a non-PASS required rule must exit non-zero
    with tempfile.TemporaryDirectory() as t:
        n, s = os.path.join(t, "n.json"), os.path.join(t, "s.json")
        json.dump(mutate(lock_unused).json(), open(n, "w"))
        json.dump(SPEC, open(s, "w"))
        code = iob.main([n, s])
    good = code == 1
    print(f"  {'ok  ' if good else 'FAIL'} required C4 FAIL makes the run exit 1 (got {code})")
    ok &= good
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
