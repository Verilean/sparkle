#!/usr/bin/env python3
"""Refuse two `#sim` targets whose declaration names end in the same component.

`#sim f` writes the generated simulator to `.lake/build/gen/sim/<last component
of f>_jit.c` (and `.sv`), so `#sim A.top` and `#sim B.top` write the same file.
Whichever module is elaborated last owns it; a module replayed from a build
cache does not rewrite it, and its `top.Sim.load` then compiles the other
design.  Tests that use such a pair can pass or fail depending on build order.

  python3 -I scripts/ci/sim_names.py   # exit 1 and list the clashes
"""
import re
import subprocess
import sys

SIM_RE = re.compile(r"^\s*#sim\s+(?:\[[^\]]*\]\s*)?([^\s(]+)")


def main():
    files = subprocess.run(["git", "ls-files", "*.lean"], capture_output=True,
                           text=True, check=True).stdout.split()
    seen = {}
    for f in files:
        for n, line in enumerate(open(f, errors="replace"), 1):
            m = SIM_RE.match(line)
            if m:
                short = m.group(1).split(".")[-1]
                seen.setdefault(short, []).append(f"{f}:{n}")
    clashes = {k: v for k, v in seen.items() if len(v) > 1}
    for short, where in sorted(clashes.items()):
        print(f"clash: {short}_jit.c written by " + ", ".join(where))
    if clashes:
        sys.exit("#sim targets must have distinct last name components "
                 "(rename one; see the docstring)")
    print(f"#sim targets: {len(seen)} names, no clash")


if __name__ == "__main__":
    main()
