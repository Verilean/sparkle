#!/usr/bin/env python3
"""gen_unit_split.py — split a generated value-level step file (scripts/pqc/gen_unit_step.py output) into one Lean
definition per let and per register (notes/pqc/shared-sponge.md, section 15.8).

Why: the step function of a unit is one term with ~130 lets; a proof that unfolds it as a whole case-splits over the
whole transcription (minutes per lemma, and large proof terms). After the split, a proof unfolds only the registers
and lets it talks about.

Reads the step file (e.g. IP/PQC/Proof/ForsStep.lean, definitions `<P>Step`, `<P>Port_<mem>_<port>`, `<P>Let_<n>`)
and prints, over a state record `St` (fields L = registers, Msec .. = memories, Dsec .. = read latches) and an input
record `InV`:
  <P>r_<reg> s        : the register (projection of s.L)
  <P>l_<let> s x      : one let at one cycle
  <P>n_<reg> s x      : the register's next value
  <P>p_<mem>_<port> s x : a memory port
  <P>StepS s x        : the tuple of next values
  <P>u_<sub>_<k> s x  : argument k of a sub-unit call (from `<P>Sub_<sub>_<k>`; only the HT layer has them)
The output is NOT trusted: the Lean side checks by kernel `rfl` that the step function of the state machine IS the
split one (a wrong split is a kernel error).

usage: gen_unit_split.py STEPFILE PREFIX STATETYPE INPUTTYPE INMAP LATMAP
  INMAP:  comma list name=field for the step's input parameters (e.g. spInReady=rdy)
  LATMAP: comma list memlet=field for the memory read values (e.g. secByte=Dsec)
"""
import re
import sys


def split_top_commas(s):
    out, d, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            d += 1
        elif ch == ")":
            d -= 1
        if ch == "," and d == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def untuple(t):
    """'(a, (b, (c, ())))' -> [a, b, c]"""
    out = []
    t = t.strip()
    while t != "()":
        assert t[0] == "(" and t[-1] == ")", t[:80]
        parts = split_top_commas(t[1:-1])
        assert len(parts) == 2, (len(parts), t[:200])
        out.append(parts[0])
        t = parts[1]
    return out


def main():
    path, P, ST, IN, inmap, latmap = sys.argv[1:7]
    inm = dict(kv.split("=") for kv in inmap.split(","))
    latm = dict(kv.split("=") for kv in latmap.split(","))
    src = open(path).read().split("\n")
    # the step function
    i = next(k for k, l in enumerate(src) if l.startswith(f"def {P}Step "))
    k = i + 1
    regs, lets = [], []
    while src[k].startswith("  let "):
        m = re.match(r"  let (\w+) := (.*)$", src[k])
        n, e = m.group(1), m.group(2)
        mr = re.match(r"s((?:\.2)*)\.1$", e)
        if mr:
            regs.append((n, len(mr.group(1)) // 2))
        else:
            lets.append((n, e))
        k += 1
    tup = src[k].strip()
    nexts = untuple(tup)
    assert len(nexts) == len(regs), (len(nexts), len(regs))
    # ports and lets
    ports = []
    for j, l in enumerate(src):
        m = re.match(rf"def {P}(Port_\w+|Let_\w+|Sub_\w+) ", l)
        if m:
            kk = j + 1
            while src[kk].startswith("  let "):
                kk += 1
            ports.append((m.group(1), src[kk].strip()))
    regn = {n for n, _ in regs}
    letn = {n for n, _ in lets}
    ident = r"(?<![\w.#'])[A-Za-z_]\w*(?![\w'])"
    # lets that read the cycle's inputs (transitively): only those take `x`
    usex = set()
    for n, e in lets:
        ws = set(re.findall(ident, e))
        if ws & set(inm) or ws & usex:
            usex.add(n)

    def xa(w):
        return " x" if w in usex else ""

    def tr(e):
        def sub(m):
            w = m.group(0)
            if w in regn:
                return f"({P}r_{w} s)"
            if w in letn:
                return f"({P}l_{w} s{xa(w)})"
            if w in inm:
                return f"x.{inm[w]}"
            if w in latm:
                return f"s.{latm[w]}"
            return w
        return re.sub(ident, sub, e)

    out = []
    for n, idx in regs:
        out.append(f"/-- The register `{n}`. -/")
        out.append(f"abbrev {P}r_{n} (s : {ST}) := s.L" + ".2" * idx + ".1")
    for n, e in lets:
        out.append(f"/-- The let `{n}` at one cycle. -/")
        xs = f" (x : {IN})" if n in usex else ""
        out.append(f"def {P}l_{n} (s : {ST}){xs} := {tr(e)}")
    for (n, _), e in zip(regs, nexts):
        out.append(f"/-- The next value of the register `{n}`. -/")
        out.append(f"def {P}n_{n} (s : {ST}) (x : {IN}) := {tr(e)}")
    for pn, e in ports:
        nm = pn.replace("Port_", "p_").replace("Let_", "q_").replace("Sub_", "u_")
        out.append(f"/-- `{pn}` at one cycle. -/")
        out.append(f"def {P}{nm} (s : {ST}) (x : {IN}) := {tr(e)}")
    tupS = "()"
    for n, _ in reversed(regs):
        tupS = f"({P}n_{n} s x, {tupS})"
    out.append("/-- The tuple of the next register values. -/")
    out.append(f"def {P}StepS (s : {ST}) (x : {IN}) : HList {P}S := {tupS}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
