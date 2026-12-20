#!/usr/bin/env python3
"""Test of run_scale.py with a fake `lean` (no Lean needed): the timeout reaches the run, a run that
prints SCALE but exits non-zero is a failure, a run without SCALE is a failure, a failed import-only
run stops everything, and the exit codes. Exit 0 iff all pass."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAKE = '''import json, os, sys, time
p = os.path.basename(sys.argv[1]).removesuffix(".lean")
rule = json.loads(os.environ.get("FAKE_RULES", "{}")).get(p, "ok")
if rule == "sleep": time.sleep(3)
if rule == "importfail": sys.exit(1)
if p.startswith("Mesh") and rule != "noscale":
    print(f"SCALE variant=x n=1 pes=1 elab_ms=1 opt_ms=1 emit_ms=1 stmts=1 bytes=1 hash=1")
if rule == "scale_rc1": sys.exit(1)
'''


def run(rules, timeout=600, variants="inl,hw", sizes="4,8,16"):
    with tempfile.TemporaryDirectory() as t:
        out = Path(t) / "out"
        out.mkdir()
        (Path(t) / "fake.py").write_text(FAKE)
        for v in variants.split(","):
            for n in sizes.split(","):
                (out / f"Mesh{v.capitalize()}{n}.lean").write_text("")
        (out / "ImportOnly.lean").write_text("")
        env = dict(os.environ, RUN_SCALE_LEAN=f"{sys.executable} -I {t}/fake.py", RUN_SCALE_SKIP_GEN="1",
                   SCALE_SHA="test", FAKE_RULES=json.dumps(rules))
        r = subprocess.run([sys.executable, str(HERE / "run_scale.py"), str(out), "--sizes", sizes,
                            "--variants", variants, "--timeout", str(timeout)],
                           env=env, capture_output=True, text=True)
        rows = [json.loads(l) for l in (out / "scale.jsonl").read_text().splitlines()]
        return r.returncode, rows


def by(rows, v, n=None):
    return [r for r in rows if r["variant"] == v and (n is None or r["n"] == n)]


def main():
    checks = []
    rc, rows = run({})
    checks.append(("all ok: exit 0, 7 rows, all ok, RSS recorded",
                   rc == 0 and len(rows) == 7 and all(r["status"] == "ok" and r["maxrss_mb"] for r in rows)))
    rc, rows = run({"MeshInl8": "sleep"}, timeout=1)
    t = by(rows, "inl", 8)
    checks.append(("timeout reaches the run: status timeout, timeout_s 1, wall < 3 s",
                   len(t) == 1 and t[0]["status"] == "timeout" and t[0]["timeout_s"] == 1 and t[0]["wall_s"] < 3))
    checks.append(("timeout stops that variant only; exit 1",
                   rc == 1 and not by(rows, "inl", 16) and len(by(rows, "hw")) == 3))
    rc, rows = run({"MeshHw8": "scale_rc1"})
    h = by(rows, "hw", 8)
    checks.append(("SCALE printed but rc 1 is a failure (status rc), variant stops, exit 1",
                   rc == 1 and h and h[0]["status"] == "rc" and not by(rows, "hw", 16)))
    rc, rows = run({"MeshInl4": "noscale"})
    i = by(rows, "inl", 4)
    checks.append(("rc 0 without SCALE is a failure (status no-result)",
                   rc == 1 and i and i[0]["status"] == "no-result" and not by(rows, "inl", 8)))
    rc, rows = run({"ImportOnly": "importfail"})
    checks.append(("import-only failure: exit 2, nothing else measured",
                   rc == 2 and len(rows) == 1 and rows[0]["status"] == "rc"))
    ok = True
    for name, good in checks:
        print(f"  {'ok  ' if good else 'FAIL'} {name}")
        ok &= bool(good)
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
