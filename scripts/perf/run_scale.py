#!/usr/bin/env python3
"""Generation time and peak memory vs. design size (docs/reference/Compiler_Performance.md).

Usage: run_scale.py OUTDIR [--sizes 4,8,16,32,48,64] [--variants inl,hw,rec,bus] [--timeout 600]
                    [--rep 1]

Linux only (peak RSS from os.wait4). Run from the repository root after `lake build Sparkle`; on a
shared machine run it under `memlimit` or in a kjob (`kjob run ... -- kjob lake env bash -c ...`).

It writes the mesh probes (scripts/ci/mesh_probe.py) once, then runs one `lean` process per probe
and records:
  - the probe's own stage times (elab_ms = synthesizeHierarchical, opt_ms, emit_ms) and IR size
    (ir_nodes, ir_refs = occurrences of references, ir_consts, regs, insts, signals, signal_bits,
    bytes; counts are summed over module DEFINITIONS, see scripts/ci/mesh_probe.py);
  - wall_s and peak RSS (maxrss_mb) of that `lean` process. Wall time also includes loading the
    imports, elaborating everything in the probe file, the probe's own hashing/statistics and process
    start/exit; the residual wall − stages is not broken down further;
  - the same for an import-only file (variant "import").

A run is "ok" only if `lean` exits 0 within the timeout AND prints a SCALE line (the import-only run
prints none and needs only exit 0). Otherwise its status is "timeout", "rc" or "no-result". A variant
stops at its first non-ok run; if the import-only run is not ok nothing else runs. Every run is one
JSON line in OUTDIR/scale.jsonl. Exit code: 0 if every run was ok, 1 if any variant stopped at a
failed run (the data is still written), 2 if the import-only run failed.

The `lean` command is `lake env lean` unless RUN_SCALE_LEAN is set, and probe generation is skipped
with RUN_SCALE_SKIP_GEN=1 (both for the runner's own test, scripts/perf/test_run_scale.py).
"""
import argparse
import json
import os
import shlex
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run_one(cmd, path, timeout):
    """Run `cmd path` with a timeout. Returns (timed_out, rc, wall_s, maxrss_kb, stdout, stderr).
    Output goes to temporary files (no pipe can fill up); the child is reaped with os.wait4, so the
    peak RSS is this child's own."""
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        t0 = time.monotonic()
        p = subprocess.Popen(cmd + [str(path)], stdout=fo, stderr=fe)
        timed_out = False
        while True:
            pid, sts, ru = os.wait4(p.pid, os.WNOHANG)
            if pid == p.pid:
                break
            if time.monotonic() - t0 > timeout:
                os.kill(p.pid, signal.SIGKILL)
                pid, sts, ru = os.wait4(p.pid, 0)
                timed_out = True
                break
            time.sleep(0.05)
        wall = time.monotonic() - t0
        p.returncode = os.waitstatus_to_exitcode(sts)   # already reaped; keep Popen quiet
        fo.seek(0)
        fe.seek(0)
        return (timed_out, p.returncode, wall, ru.ru_maxrss,
                fo.read().decode(errors="replace"), fe.read().decode(errors="replace"))


def fields(line):
    d = {}
    for tok in line.split()[1:]:
        k, _, v = tok.partition("=")
        d[k] = int(v) if v.lstrip("-").isdigit() else v
    return d


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--sizes", default="4,8,16,32,48,64")
    ap.add_argument("--variants", default="inl,hw,rec,bus")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--rep", default="1")
    a = ap.parse_args(argv)
    out = Path(a.outdir)
    out.mkdir(parents=True, exist_ok=True)
    sizes = [int(x) for x in a.sizes.split(",")]
    cmd = shlex.split(os.environ.get("RUN_SCALE_LEAN", "lake env lean"))
    if not os.environ.get("RUN_SCALE_SKIP_GEN"):
        probe = Path(__file__).resolve().parent.parent / "ci" / "mesh_probe.py"
        subprocess.run([sys.executable, str(probe), str(out)] + [str(n) for n in sizes],
                       check=True, stdout=subprocess.DEVNULL)
        (out / "ImportOnly.lean").write_text("import Sparkle\nimport Sparkle.Compiler.Elab\n")
    head = os.environ.get("SCALE_SHA") or subprocess.run(
        ["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    log = open(out / "scale.jsonl", "a")

    def measure(path, variant, n=None, needs_result=True):
        to, rc, wall, rss, so, se = run_one(cmd, path, a.timeout)
        line = next((l for l in so.splitlines() if l.startswith("SCALE ")), None)
        if to:
            status = "timeout"
        elif rc != 0:
            status = "rc"
        elif needs_result and line is None:
            status = "no-result"
        else:
            status = "ok"
        d = {"variant": variant, "n": n, "sha": head, "rep": a.rep, "status": status, "rc": rc,
             "timeout_s": a.timeout, "wall_s": round(wall, 2), "maxrss_mb": round(rss / 1024, 1)}
        if line:
            d.update(fields(line))
            d["variant"], d["n"] = variant, n     # the runner's own labels win over the probe's
        if status != "ok":
            d["error"] = (se or so)[-600:]
        log.write(json.dumps(d) + "\n")
        log.flush()
        print(json.dumps(d), flush=True)
        return status

    if measure(out / "ImportOnly.lean", "import", needs_result=False) != "ok":
        print("run_scale: the import-only run failed; nothing else was measured", file=sys.stderr)
        return 2
    stopped = 0
    for v in a.variants.split(","):
        for n in sizes:
            if measure(out / f"Mesh{v.capitalize()}{n}.lean", v, n) != "ok":
                stopped += 1
                break
    print(f"run_scale: {stopped} variant(s) stopped at a failed run", file=sys.stderr)
    return 0 if stopped == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
