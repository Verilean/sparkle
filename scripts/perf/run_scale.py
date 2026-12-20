#!/usr/bin/env python3
"""Generation time and peak memory vs. design size (performance contract, docs/Performance.md).

Usage: run_scale.py OUTDIR [--sizes 4,8,16,32,48,64] [--variants inl,hw,rec,bus] [--timeout 600]

Run from the repository root after `lake build Sparkle`. For each variant and size it writes the
mesh probe (scripts/ci/mesh_probe.py), runs `lake env lean` on it, and records:
  - the probe's own stage times (elab_ms = synthesizeHierarchical, opt_ms, emit_ms) and IR size
    (ir_nodes, ir_refs, ir_consts, regs, insts, signals, signal_bits, bytes);
  - wall_s and peak RSS (maxrss_mb) of the whole `lean` process, which includes loading the imports
    and elaborating the probe's definitions;
  - the same for an import-only file (variant "import"), so that the definition-elaboration share
    can be separated.
A variant stops at its first timeout or failure. Output: OUTDIR/scale.jsonl, one JSON object per run.
"""
import argparse, json, os, subprocess, sys, time
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--sizes", default="4,8,16,32,48,64")
ap.add_argument("--variants", default="inl,hw,rec,bus")
ap.add_argument("--timeout", type=int, default=600)
ap.add_argument("--rep", default="1")
a = ap.parse_args()
out = Path(a.outdir); out.mkdir(parents=True, exist_ok=True)
sizes = [int(x) for x in a.sizes.split(",")]
subprocess.run([sys.executable, "scripts/ci/mesh_probe.py", str(out)] + [str(n) for n in sizes],
               check=True, stdout=subprocess.DEVNULL)
(out / "ImportOnly.lean").write_text("import Sparkle\nimport Sparkle.Compiler.Elab\n")


def run(path):
    t0 = time.monotonic()
    p = subprocess.Popen(["lake", "env", "lean", str(path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    timed_out = False
    try:
        so, se = p.communicate(timeout=a.timeout)
    except subprocess.TimeoutExpired:
        p.kill(); so, se = p.communicate(); timed_out = True
    # rusage of this child only: wait4 already reaped by communicate, so use RUSAGE_CHILDREN deltas
    return p.returncode, timed_out, time.monotonic() - t0, so.decode(), se.decode()


def maxrss_mb():
    import resource
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024


log = open(out / "scale.jsonl", "a")
def record(d):
    log.write(json.dumps(d) + "\n"); log.flush(); print(json.dumps(d), flush=True)

# RUSAGE_CHILDREN is a running maximum over all children, so each measurement runs in a fresh
# Python child process that runs exactly one lean.
if os.environ.get("RUN_SCALE_ONE"):
    rc, to, wall, so, se = run(Path(os.environ["RUN_SCALE_ONE"]))
    print(json.dumps({"rc": rc, "timeout": to, "wall_s": round(wall, 2), "maxrss_mb": round(maxrss_mb(), 1),
                      "stdout": so[-2000:], "stderr": se[-2000:]}))
    sys.exit(0)


def one(path):
    env = dict(os.environ, RUN_SCALE_ONE=str(path))
    r = subprocess.run([sys.executable, __file__, str(out)], env=env, capture_output=True, text=True)
    return json.loads(r.stdout.strip().splitlines()[-1])


def fields(line):
    d = {}
    for tok in line.split()[1:]:
        k, _, v = tok.partition("=")
        d[k] = int(v) if v.lstrip("-").isdigit() else v
    return d


head = os.environ.get("SCALE_SHA") or subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
r = one(out / "ImportOnly.lean")
record({"variant": "import", "sha": head, "rep": a.rep, "wall_s": r["wall_s"], "maxrss_mb": r["maxrss_mb"], "rc": r["rc"]})
for v in a.variants.split(","):
    for n in sizes:
        r = one(out / f"Mesh{v.capitalize()}{n}.lean")
        line = next((l for l in r["stdout"].splitlines() if l.startswith("SCALE ")), None)
        d = {"variant": v, "n": n, "sha": head, "rep": a.rep, "wall_s": r["wall_s"], "maxrss_mb": r["maxrss_mb"],
             "rc": r["rc"], "timeout": r["timeout"]}
        if line:
            d.update(fields(line))
        else:
            d["error"] = (r["stderr"] or r["stdout"])[-600:]
        record(d)
        if r["timeout"] or not line:
            break
