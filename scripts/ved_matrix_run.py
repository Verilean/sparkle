"""Run the generated U1 matrix (scripts/ved_matrix.py) once and classify Lean's messages.

    python3 -I scripts/ved_matrix_run.py --seed 269 --out DIR [--timeout 1800] [--allow-unsupported]
    python3 -I scripts/ved_matrix_run.py --selftest

The generated file's commands give the expected count of each outcome; Lean's messages give the
observed ones, counted separately:

  proof       positive U1 theorems accepted (`checkPos`)
  trace       declarations whose synthesized module matched Lean on every cycle (`traceCheck`)
  expected    refusals the generator pins (`#ved_u1` on a child instance, at [order])
  controls    IR mutants refused by the proof (`ctl`) and, separately, differing from Lean on the
              trace (`traceKill`)
  unsupported declarations `traceCheck` could not synthesize (reported, never a pass)
  timeout     Lean did not finish within --timeout (inconclusive, never a pass)
  errors      every other error message (a failed check)

The run passes only if Lean exits 0, every expected count is met, there are no errors and no
timeout, and (unless --allow-unsupported, for seed exploration) nothing is unsupported.  The control
counts are fixed: every mutation kind of ved_matrix.py (MUTANTS) plus `badExtension`, whatever the
seed selects, so a kind that no selected tuple fits fails the run instead of lowering the count.  DIR gets Generated.lean, lean.log,
result.json and summary.md (the seed and a replay command included).  Exit 0 pass, 1 fail, 2 timeout.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import ved_matrix  # noqa: E402  (MUTANTS: the fixed number of controls)

CONTROLS_TRACE = len(ved_matrix.MUTANTS)
CONTROLS_PROOF = len(ved_matrix.MUTANTS) + 1  # and badExtension


def expected_counts(src, controls=(CONTROLS_PROOF, CONTROLS_TRACE)):
    """the counts the run must report, and the problems of the generated file itself (a control
    count other than the fixed one: a mutation kind skipped, or an unexpected extra)"""
    want = {
        "proof": len(re.findall(r"^run_cmd checkPos ", src, re.M)),
        "trace": len(re.findall(r"^run_cmd traceCheck ", src, re.M)),
        "expected": len(re.findall(r'^run_cmd expectRefused "order" ', src, re.M)),
        "controls_proof": controls[0],
        "controls_trace": controls[1],
    }
    problems = [f"generated file: {line.lstrip('- ')}" for line in src.splitlines()
                if line.endswith(": no selected tuple fits")]
    for k, pat in (("controls_proof", r"^run_cmd do ctl "), ("controls_trace", r"^run_cmd traceKill ")):
        n = len(re.findall(pat, src, re.M))
        if n != want[k]:
            problems.append(f"generated file: {n} {k} commands, {want[k]} fixed")
    return want, problems


ERROR = re.compile(r":\d+:\d+: error: (.*)")


def classify(log):
    got = {k: 0 for k in ("proof", "trace", "expected", "controls_proof", "controls_trace", "unsupported")}
    errors, unsupported = [], []
    for line in log.splitlines():
        m = ERROR.search(line)
        if m:
            errors.append(m.group(1)[:300])
        elif re.fullmatch(r"OK \S+\.ved_u1", line):
            got["proof"] += 1
        elif re.fullmatch(r"\S+ OK \d+ cycles", line):
            got["trace"] += 1
        elif re.fullmatch(r"\S+ refused: .*", line):
            got["unsupported"] += 1
            unsupported.append(line[:300])
        elif line == "refused [order], clean":
            got["expected"] += 1
        elif line == "refused [proof], clean":
            got["controls_proof"] += 1
        elif re.fullmatch(r"\S+ \S+: differs from Lean at cycle \d+", line):
            got["controls_trace"] += 1
    return got, errors, unsupported


def verdict(want, got, errors, allow_unsupported, returncode=0):
    problems = list(errors)
    if returncode != 0:
        problems.append(f"lean exited {returncode}")
    for k, n in want.items():
        have = got[k] + (got["unsupported"] if k == "trace" else 0)
        if have != n:
            problems.append(f"{k}: {have} reported, {n} expected")
    if got["unsupported"] and not allow_unsupported:
        problems.append(f"unsupported: {got['unsupported']} declarations not synthesized")
    return problems


def selftest():
    src = ("run_cmd checkPos ``a_map 1\nrun_cmd traceCheck ``a_map 4 1 1 64 f\n"
           'run_cmd expectRefused "order" ``b_map (x)\nrun_cmd traceCheck ``b_map 4 1 1 64 f\n'
           "run_cmd traceKill \"dropReg a_map\" ``a_map 4 1 1 64 f (dropReg)\n"
           "run_cmd do ctl `mut_dropReg ``a_map (m)\n")
    want, gp = expected_counts(src, controls=(1, 1))
    assert gp == [], gp
    ok_log = ("OK Tests.X.a_map.ved_u1\na_map OK 64 cycles\nrefused [order], clean\nb_map OK 64 cycles\n"
              "dropReg a_map: differs from Lean at cycle 1\nrefused [proof], clean\n")
    got, errors, _ = classify(ok_log)
    assert verdict(want, got, errors, False) == [], verdict(want, got, errors, False)
    # a mutant the trace does not distinguish is an error, and the control count falls short
    bad = ok_log.replace("dropReg a_map: differs from Lean at cycle 1",
                         "G.lean:9:0: error: dropReg a_map: the mutant agrees with Lean on all 64 cycles")
    got, errors, _ = classify(bad)
    v = verdict(want, got, errors, False)
    assert any("agrees with Lean" in p for p in v) and any(p.startswith("controls_trace") for p in v), v
    # a synthesis refusal is counted as unsupported: a failure unless allowed
    uns = ok_log.replace("b_map OK 64 cycles", "b_map refused: unsupported operator")
    got, errors, _ = classify(uns)
    assert got["unsupported"] == 1 and verdict(want, got, errors, True) == []
    assert verdict(want, got, errors, False) == ["unsupported: 1 declarations not synthesized"]
    # a missing positive (the message never printed) fails by count even without an error line
    got, errors, _ = classify(ok_log.replace("OK Tests.X.a_map.ved_u1\n", ""))
    assert verdict(want, got, errors, False) == ["proof: 0 reported, 1 expected"]
    # every outcome printed, but Lean exited non-zero: a failure
    got, errors, _ = classify(ok_log)
    assert verdict(want, got, errors, False, returncode=1) == ["lean exited 1"]
    # a mutation kind no selected tuple fits: the generated file is short of the fixed control count
    short = src.replace("run_cmd traceKill \"dropReg a_map\" ``a_map 4 1 1 64 f (dropReg)\n",
                        "-- dropReg: no selected tuple fits\n")
    _, gp = expected_counts(short, controls=(1, 1))
    assert any("no selected tuple fits" in p for p in gp) and any("controls_trace" in p for p in gp), gp
    # the real generator at the default seed emits exactly the fixed number of controls
    real = subprocess.run([sys.executable, "-I", os.path.join(HERE, "ved_matrix.py")],
                          check=True, capture_output=True, text=True).stdout
    _, gp = expected_counts(real)
    assert gp == [], gp
    print("selftest ok")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seed", type=int, default=269)
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--allow-unsupported", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    opts = ap.parse_args()
    if opts.selftest:
        selftest()
        return 0
    if not opts.out:
        ap.error("--out is required")
    os.makedirs(opts.out, exist_ok=True)
    src = subprocess.run([sys.executable, "-I", os.path.join(HERE, "ved_matrix.py"), "--seed", str(opts.seed)],
                         check=True, capture_output=True, text=True).stdout
    gen = os.path.join(opts.out, "Generated.lean")
    with open(gen, "w") as f:
        f.write(src)
    want, gen_problems = expected_counts(src)
    start = time.monotonic()
    timed_out = False
    returncode = None
    try:
        p = subprocess.run(opts.lake.split() + ["env", "lean", os.path.abspath(gen)], cwd=ROOT,
                           capture_output=True, text=True, timeout=opts.timeout)
        log = p.stdout + p.stderr
        returncode = p.returncode
    except subprocess.TimeoutExpired as e:
        timed_out = True
        log = ((e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")) + \
              ((e.stderr or b"").decode() if isinstance(e.stderr, bytes) else (e.stderr or ""))
    seconds = round(time.monotonic() - start)
    with open(os.path.join(opts.out, "lean.log"), "w") as f:
        f.write(log)
    got, errors, unsupported = classify(log)
    problems = ["timeout"] if timed_out else \
        gen_problems + verdict(want, got, errors, opts.allow_unsupported, returncode)
    status = "timeout" if timed_out else ("pass" if not problems else "fail")
    header = src.splitlines()[0].lstrip("- ")
    result = {"seed": opts.seed, "status": status, "seconds": seconds, "selection": header,
              "expected": want, "observed": got, "problems": problems, "unsupported": unsupported}
    with open(os.path.join(opts.out, "result.json"), "w") as f:
        json.dump(result, f, indent=2)
    rows = [("positive proofs", "proof"), ("traces equal to Lean", "trace"),
            ("expected refusals ([order], child instance)", "expected"),
            ("controls refused by the proof", "controls_proof"),
            ("controls differing from Lean on the trace", "controls_trace")]
    md = [f"### Generated matrix, seed {opts.seed}: {status} ({seconds} s)", "", header, "",
          "| outcome | observed | expected |", "| --- | --- | --- |"]
    md += [f"| {label} | {got[k]} | {want[k]} |" for label, k in rows]
    md += [f"| unsupported (not synthesized) | {got['unsupported']} | 0 |",
           f"| other errors | {len(errors)} | 0 |", f"| timeout | {int(timed_out)} | 0 |", ""]
    if problems:
        md += ["Problems:", ""] + [f"- {p}" for p in problems[:20]] + [""]
    md += [f"Replay: `bash scripts/ved-matrix.sh --seed {opts.seed}`", ""]
    with open(os.path.join(opts.out, "summary.md"), "w") as f:
        f.write("\n".join(md))
    print("\n".join(md))
    return {"pass": 0, "fail": 1, "timeout": 2}[status]


if __name__ == "__main__":
    sys.exit(main())
