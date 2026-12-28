#!/usr/bin/env python3
"""gen_unit_step.py — value-level transcription of a generated `circuit do` unit (notes/pqc/shared-sponge.md, section 15).

Reads one generated unit file (e.g. IP/PQC/DigestHWPortMem.lean), and prints Lean definitions:
  <P>Step  : the register next-state function (state = the HList of the unit's registers, inputs = the unit's
             signal parameters at one cycle, plus the value at that cycle of every `Signal.memory` let);
  <P>Let_<name> : the value of a chosen let (e.g. a memory port) at one cycle.
The output is NOT trusted: the Lean side checks, by kernel `rfl`, that the generated circuit's next-state signal
at cycle t + 1 IS `<P>Step` of the state and inputs at cycle t (a wrong transcription is a kernel error).

Translation (textual, on the generator's regular output): `Signal dom T` -> `T`, `Signal.pure x` -> `x`,
`Signal.mux` -> `vmux`, `===` -> `==`, `X.map (F)` -> `(F X)`, `sp.f` -> the argument passed for the
pass-through field `f` of `spClient`, `Signal.memory ...` lets -> step parameters.
Sub-unit calls (a let `u := Sparkle.IP.PQC.<Mod>.<fn> args`, other than `spClient`; only the HT layer has them):
every field `u.f` the body reads becomes a step parameter `u_f` (its type read from the sub-unit's output structure in
IP/PQC/<Mod>.lean), and for every argument `k` of the call a definition `<P>Sub_<u>_<k>` (the argument's value at one
cycle) is printed, so the Lean side can state, by kernel `rfl`, with which inputs each sub-unit is called. Files
without sub-unit calls are printed exactly as before.

usage: gen_unit_step.py FILE DEFNAME PREFIX [--let NAME ...]
"""
import re
import sys

PASS = {"inReady": 6, "outValid": 7, "outByte": 8, "done": 9, "inValid": 3, "inByte": 4, "inLast": 5}


def match_paren(s, i):
    """index of the paren matching s[i] == '('"""
    assert s[i] == "(", (s[i:i + 40])
    d = 0
    for j in range(i, len(s)):
        if s[j] == "(":
            d += 1
        elif s[j] == ")":
            d -= 1
            if d == 0:
                return j
    raise ValueError("unbalanced")


def match_paren_back(s, j):
    assert s[j] == ")"
    d = 0
    for i in range(j, -1, -1):
        if s[i] == ")":
            d += 1
        elif s[i] == "(":
            d -= 1
            if d == 0:
                return i
    raise ValueError("unbalanced")


def split_args(s):
    """split a space-separated application argument list at top level"""
    out, d, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            d += 1
        elif ch == ")":
            d -= 1
        if ch == " " and d == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def rw_map(s):
    while True:
        k = s.find(".map (")
        if k < 0:
            return s
        # receiver
        if s[k - 1] == ")":
            a = match_paren_back(s, k - 1)
        else:
            a = k
            while a > 0 and (s[a - 1].isalnum() or s[a - 1] in "_'."):
                a -= 1
        recv = s[a:k]
        f0 = k + len(".map ")
        f1 = match_paren(s, f0)
        fn = s[f0:f1 + 1]
        s = s[:a] + "(" + fn + " " + recv + ")" + s[f1 + 1:]


SUBS = {}  # sub-unit let name -> {field: type}


def translate(e, sp_args, mems):
    e = re.sub(r"Signal dom \(BitVec (\d+)\)", r"(BitVec \1)", e)
    e = e.replace("Signal dom Bool", "Bool")
    e = e.replace("Signal.pure ", "")
    e = e.replace("Signal.mux ", "vmux ")
    e = e.replace("===", "==")
    e = rw_map(e)

    def sp_sub(m):
        f = m.group(1)
        if f not in PASS:
            raise ValueError(f"sp.{f} is a client register, not a pass-through field")
        return "(" + sp_args[PASS[f]] + ")"
    if sp_args is not None:
        e = re.sub(r"\bsp\.(\w+)", sp_sub, e)
    for u in SUBS:
        e = re.sub(rf"\b{u}\.(\w+)", rf"{u}_\1", e)
    if "Signal" in e:
        raise ValueError("untranslated: " + e[:200])
    return e


def main():
    path, dname, prefix = sys.argv[1], sys.argv[2], sys.argv[3]
    want_lets = []
    if "--let" in sys.argv:
        want_lets = sys.argv[sys.argv.index("--let") + 1:]
    src = open(path).read().split("\n")
    i = next(k for k, l in enumerate(src) if re.match(rf"def {dname}\b", l))
    sig = ""
    k = i
    while ":=" not in src[k]:
        sig += src[k] + " "
        k += 1
    sig += src[k]
    params = re.findall(r"\((\w+) : Signal dom ((?:\(BitVec \d+\))|Bool)\)", sig)
    regs, lets, writes = [], [], {}
    k += 1
    while not src[k].strip().startswith("return"):
        l = src[k].strip()
        k += 1
        if not l or l.startswith("--") or l == "circuit do":
            continue
        m = re.match(r"let (\w+) ← Signal\.reg (.*)$", l)
        if m:
            regs.append((m.group(1), m.group(2)))
            continue
        m = re.match(r"let (\w+) := (.*)$", l)
        if m:
            lets.append((m.group(1), m.group(2)))
            continue
        m = re.match(r"(\w+) <~ (.*)$", l)
        if m:
            writes[m.group(1)] = m.group(2)
            continue
        raise ValueError("unparsed line: " + l[:120])
    sp_args = None
    mems = []
    body = []
    subcalls = []
    for n, e in lets:
        m = re.match(r"Sparkle\.IP\.PQC\.(\w+)\.(\w+) (.*)$", e)
        if m and m.group(1) != "SpPort":
            subcalls.append((n, split_args(m.group(3))))
            SUBS[n] = sub_fields(m.group(1))
    for n, e in lets:
        if "Sparkle.IP.PQC.SpPort.spClient" in e:
            sp_args = split_args(e.split("Sparkle.IP.PQC.SpPort.spClient", 1)[1].strip())
            assert len(sp_args) == 10, sp_args
            continue
        if e.startswith("Signal.memory "):
            mems.append((n, e))
            continue
    out = []
    pty = lambda t: t.replace("(BitVec", "(BitVec")
    plist = " ".join(f"({p} : {t})" for p, t in params)
    mlist = " ".join(f"({n} : BitVec {w})" for n, w in [(n, mem_width(e, regs, params, lets)) for n, e in mems])
    if subcalls:
        used = []
        text = " ".join(e for _, e in lets) + " " + " ".join(writes.values())
        for u, _ in subcalls:
            for f, t in SUBS[u].items():
                if re.search(rf"\b{u}\.{f}\b", text):
                    used.append(f"({u}_{f} : {t})")
        mlist = (mlist + " " + " ".join(used)).strip()
    hdr = []
    for idx, (r, _) in enumerate(regs):
        hdr.append(f"  let {r} := s" + ".2" * idx + ".1")
    for n, e in lets:
        if "Sparkle.IP.PQC.SpPort.spClient" in e or e.startswith("Signal.memory ") or n in SUBS:
            continue
        hdr.append(f"  let {n} := {translate(e, sp_args, mems)}")
    tup = ""
    for r, _ in reversed(regs):
        v = translate(writes[r], sp_args, mems) if r in writes else r
        tup = f"({v}, {tup})" if tup else f"({v}, ())"
    out.append(f"/-- The register next-state function of `{dname}` (generated by scripts/pqc/gen_unit_step.py; checked by kernel rfl). -/")
    out.append(f"def {prefix}Step (s : HList {prefix}S) {plist} {mlist} : HList {prefix}S :=")
    out += hdr
    out.append("  " + tup)
    for u, args in subcalls:
        for k, a in enumerate(args):
            out.append("")
            out.append(f"/-- Argument {k} of the sub-unit call `{u}` of `{dname}` at one cycle (generated). -/")
            out.append(f"def {prefix}Sub_{u}_{k} (s : HList {prefix}S) {plist} {mlist} :=")
            out += hdr
            out.append("  " + translate(a, sp_args, mems))
    for wl in want_lets:
        if "." not in wl:
            # a plain let: its value at one cycle
            out.append("")
            out.append(f"/-- The let `{wl}` of `{dname}` at one cycle (generated). -/")
            out.append(f"def {prefix}Let_{wl} (s : HList {prefix}S) {plist} {mlist} :=")
            out += hdr
            out.append("  " + wl)
            continue
        # a memory port: NAME = memlet.wa / .wd / .we / .ra
        mn, port = wl.split(".")
        e = dict(mems)[mn]
        args = split_args(e[len("Signal.memory "):])
        val = translate(args[["wa", "wd", "we", "ra"].index(port)], sp_args, mems)
        out.append("")
        out.append(f"/-- The `{port}` port of the memory `{mn}` of `{dname}` at one cycle (generated). -/")
        out.append(f"def {prefix}Port_{mn}_{port} (s : HList {prefix}S) {plist} {mlist} :=")
        out += hdr
        out.append("  " + val)
    print("\n".join(out))


def sub_fields(mod):
    """the fields of the output structure of IP/PQC/<mod>.lean (name -> value type)"""
    src = open(f"IP/PQC/{mod}.lean").read()
    m = re.search(r"structure \w+ \(dom : DomainConfig\) where\n((?:  .*\n)+)", src)
    out = {}
    for f, t in re.findall(r"^\s+(\w+)\s*: Signal dom ((?:\(BitVec \d+\))|Bool)", m.group(1), re.M):
        out[f] = t
    return out


def mem_width(e, regs, params, lets=()):
    # the data width = the width of the write data argument's type; read from an ascription or a parameter
    args = split_args(e[len("Signal.memory "):])
    wd = args[1]
    m = re.search(r"Signal dom \(BitVec (\d+)\)\)?$", wd)
    if m:
        return m.group(1)
    for p, t in params:
        if wd == p:
            return re.search(r"\d+", t).group(0)
    for r, init in regs:
        if wd == r or wd.startswith(f"({r} :"):
            return re.search(r"#(\d+)", init).group(1)
    for n, le in lets:
        if wd == n:
            m = re.search(r": Signal dom \(BitVec (\d+)\)\)$", le)
            if m:
                return m.group(1)
    raise ValueError("memory data width unknown: " + wd)


if __name__ == "__main__":
    main()
