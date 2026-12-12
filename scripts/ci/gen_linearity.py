#!/usr/bin/env python3
"""Check that Verilog generation time grows about linearly with design size.

Usage: gen_linearity.py [--small N] [--large N] [--max-ratio R] [--variants V,...]

Generates N x N processing-element meshes with scripts/ci/mesh_probe.py at a
small and a large size, synthesizes each (`lake env lean`), and compares the
time per IR statement (elaboration + optimizer + emission). With linear
generation the time per statement stays about the same; the check fails when
it grows by more than --max-ratio from the small to the large size.

Variants (see mesh_probe.py):
  inl  one `let` per PE, PE inlined
  hw   one `let` per PE, PE as a @[hardware_module]
  rec  mesh built by recursion over a List of signals, outputs folded by a
       recursive function (the shape that used to re-reduce its list term at
       every step)

Run from the repository root after `lake build Sparkle`.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run_probe(path: Path, timeout: int) -> dict:
    try:
        out = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True,
                             timeout=timeout)
    except subprocess.TimeoutExpired:
        raise SystemExit(f"probe timed out after {timeout} s: {path.name} "
                         "(generation time is far from linear)")
    m = re.search(r"^SCALE (.*)$", out.stdout, re.M)
    if out.returncode != 0 or not m:
        sys.stderr.write(out.stdout[-2000:] + out.stderr[-2000:])
        raise SystemExit(f"probe failed: {path.name} (exit {out.returncode})")
    return dict(kv.split("=", 1) for kv in m.group(1).split())


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--small", type=int, default=8)
    ap.add_argument("--large", type=int, default=16)
    ap.add_argument("--max-ratio", type=float, default=2.5)
    ap.add_argument("--variants", default="inl,hw,rec")
    ap.add_argument("--timeout", type=int, default=600, help="seconds per probe")
    a = ap.parse_args()
    failed = False
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([sys.executable, str(HERE / "mesh_probe.py"), d, str(a.small), str(a.large)],
                       check=True, stdout=subprocess.DEVNULL)
        for v in a.variants.split(","):
            rows = []
            for n in (a.small, a.large):
                r = run_probe(Path(d) / f"Mesh{v.capitalize()}{n}.lean", a.timeout)
                ms = int(r["elab_ms"]) + int(r["opt_ms"]) + int(r["emit_ms"])
                rows.append((n, ms, int(r["stmts"])))
            (n0, t0, s0), (n1, t1, s1) = rows
            # 1 ms floor: a tiny design can round to 0 ms.
            per0, per1 = max(t0, 1) / s0, max(t1, 1) / s1
            ratio = per1 / per0
            ok = ratio <= a.max_ratio
            failed |= not ok
            print(f"{'ok  ' if ok else 'FAIL'} {v}: {n0}x{n0} {t0} ms / {s0} stmts, "
                  f"{n1}x{n1} {t1} ms / {s1} stmts, time per statement x{ratio:.2f} "
                  f"(limit x{a.max_ratio})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
