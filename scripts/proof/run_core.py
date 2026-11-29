#!/usr/bin/env python3
"""Run the small public proof corpus (Tests/ProofCorpus/manifest.tsv) and summarise it.

    python3 -I scripts/proof/run_core.py --out DIR [--lake "lake"] [--cases ID,ID] [--no-build]
    python3 -I scripts/proof/run_core.py --summarize DIR     # regenerate summary.md from results.jsonl
    python3 -I scripts/proof/run_core.py --selftest          # classifier checks, no Lean needed

Runs from the repository root of a checkout, with the Lake/Lean of this repository only.  Everything it
writes (logs, results.jsonl, meta.json, summary.md) goes under --out, which must be outside the source
tree and new or empty (one run per directory).  Every case is one `lake env lean --json FILE`; the outcome is decided from the messages Lean
printed, not from the exit code alone (a file whose refusal is pinned with `#guard_msgs` exits 0).

Outcomes
  accepted                 no error; if the row names a theorem: its type matches the statement regex
                           and its axiom closure is inside {propext, Classical.choice, Quot.sound}
  expected-refusal         errors only, and EVERY error message matches the row's message regex
  timeout-or-resource-limit  wall-clock limit, kill signal, heartbeat / recursion / memory message.
                           Decided FIRST: it wins over everything below, also when the text starts with
                           `VED U1 REFUSED ...` (the entry reports a heartbeat inside its proof,
                           kernel or checker step as such a refusal; docs/reference/PublicAPI.md, 7)
  infrastructure-error     the tool or an import is missing, the source is missing, the build step failed
  unexpected-result        anything else (including a probe that does not match)

A row passes when the outcome equals `expected_outcome`.  The exit status is 0 only if every selected
row passes.
"""
import argparse
import datetime
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MANIFEST = os.path.join("Tests", "ProofCorpus", "manifest.tsv")
BUILD_TARGETS = ["SparkleProof.Single", "Tools.VedU1Entry"]
STD3 = {"propext", "Classical.choice", "Quot.sound"}
OUTCOMES = ["accepted", "expected-refusal", "timeout-or-resource-limit",
            "infrastructure-error", "unexpected-result"]
COLUMNS = ["case_id", "source", "entry", "expected_outcome", "expected_theorem",
           "expected_statement_regex", "expected_message_regex", "limits"]

RESOURCE_RE = re.compile(
    r"maximum number of heartbeats|\(deterministic\) timeout|maximum recursion depth|"
    r"out of memory|stack overflow|std::bad_alloc|Killed", re.I)
INFRA_RE = re.compile(
    r"unknown module prefix|unknown package|object file .* does not exist|no such file|"
    r"failed to read file|could not resolve|couldn't resolve|failed to fetch|cannot find", re.I)
AXIOMS_RE = re.compile(r"^'(?P<n>[^']+)' depends on axioms: \[(?P<a>.*)\]$", re.S)
NOAXIOMS_RE = re.compile(r"^'(?P<n>[^']+)' does not depend on any axioms$")


def read_manifest(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    if lines[0].split("\t") != COLUMNS:
        raise SystemExit(f"{path}: unexpected header {lines[0]!r}")
    for l in lines[1:]:
        cells = l.split("\t")
        if len(cells) != len(COLUMNS):
            raise SystemExit(f"{path}: row with {len(cells)} cells: {l[:80]!r}")
        row = dict(zip(COLUMNS, cells))
        if row["expected_outcome"] not in OUTCOMES:
            raise SystemExit(f"{path}: bad expected_outcome in {row['case_id']}")
        row["limits"] = dict(kv.split("=", 1) for kv in row["limits"].split(";") if kv)
        rows.append(row)
    if not rows:
        raise SystemExit(f"{path}: the manifest has no case")
    ids = [r["case_id"] for r in rows]
    dup = sorted({i for i in ids if ids.count(i) > 1})
    if dup:
        raise SystemExit(f"{path}: duplicate case ids {dup}")
    return rows


def select_cases(rows, spec):
    """The rows named by --cases (manifest order).  The given ids must be exactly known ids: an empty
    selection, an empty item, a repeated id and an unknown id are all refused."""
    if spec is None:
        return rows
    want = [w.strip() for w in spec.split(",")]
    if not spec.strip() or "" in want:
        raise SystemExit("--cases: empty selection or empty item")
    dup = sorted({w for w in want if want.count(w) > 1})
    if dup:
        raise SystemExit(f"--cases: duplicate case ids {dup}")
    known = {r["case_id"] for r in rows}
    unknown = [w for w in want if w not in known]
    if unknown:
        raise SystemExit(f"--cases: unknown case ids {unknown}; known: {sorted(known)}")
    return [r for r in rows if r["case_id"] in want]


def parse_messages(text):
    """The JSON message objects Lean printed (one per line); other lines are returned separately."""
    msgs, other = [], []
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("{") and '"severity"' in line and '"data"' in line:
            try:
                d = json.loads(line)
                msgs.append((d["severity"], d["data"]))
                continue
            except (ValueError, KeyError):
                pass
        if line:
            other.append(line)
    return msgs, other


def probe_result(msgs, theorem, stmt_re):
    """(ok, detail, theorem_check, axiom_audit) for the appended `#check` / `#print axioms` probe."""
    typ, axioms = None, None
    for sev, data in msgs:
        if sev != "information":
            continue
        if data.startswith(theorem + " "):      # `name : type` or `name (binders) : type`
            typ = data[len(theorem) + 1:]
        m = AXIOMS_RE.match(data)
        if m and m["n"] == theorem:
            axioms = {a.strip() for a in m["a"].split(",") if a.strip()}
        m = NOAXIOMS_RE.match(data)
        if m and m["n"] == theorem:
            axioms = set()
    if typ is None:
        return False, f"theorem {theorem} not found (no `#check` answer)", "missing", "-"
    flat = " ".join(typ.split())
    if stmt_re and not re.search(stmt_re, flat):
        return False, f"statement {flat!r} does not match /{stmt_re}/", "statement mismatch", "-"
    if axioms is None:
        return False, "no axiom audit line", "ok", "missing"
    if not axioms <= STD3:
        return False, f"axioms outside the standard three: {sorted(axioms - STD3)}", "ok", \
            "REJECTED " + ",".join(sorted(axioms - STD3))
    return True, f"statement ok; axioms {sorted(axioms)}", "ok", "std3 " + ",".join(sorted(axioms))


def classify(row, rc, timed_out, msgs, other, probe_msgs=None):
    """(outcome, detail).  Pure function of what was observed; see the module docstring."""
    errors = [d for s, d in msgs if s == "error"]
    if timed_out:
        return "timeout-or-resource-limit", f"wall-clock limit {row['limits'].get('timeout_s')}s hit"
    if rc is not None and (rc < 0 or rc in (137, 139)):
        return "timeout-or-resource-limit", f"process killed (rc {rc})"
    for d in errors + other:
        if RESOURCE_RE.search(d):
            return "timeout-or-resource-limit", "resource-limit message: " + RESOURCE_RE.search(d)[0]
    for d in errors + other:
        if INFRA_RE.search(d):
            return "infrastructure-error", d.splitlines()[0][:200]
    if rc not in (0, 1):
        return "infrastructure-error", f"unexpected exit code {rc}"
    if not errors and rc == 0:
        if any(s == "warning" and "sorry" in d for s, d in msgs):
            return "unexpected-result", "warning mentions sorry"
        if row["expected_theorem"]:
            ok, detail, _, _ = probe_result(probe_msgs if probe_msgs is not None else msgs,
                                            row["expected_theorem"], row["expected_statement_regex"])
            return ("accepted", detail) if ok else ("unexpected-result", detail)
        return "accepted", "no error"
    if errors and rc == 1:
        rx = row["expected_message_regex"]
        if rx and all(re.search(rx, d) for d in errors):
            return "expected-refusal", f"{len(errors)} error(s), all match the expected message"
        return "unexpected-result", "error not matching the expected message: " + errors[0].splitlines()[0][:200]
    return "unexpected-result", f"rc {rc} with {len(errors)} error message(s)"


SELECT_CASES = 11
RUNDIR_CASES = 6
PROBE_CASES = 9


def selftest_select():
    """Controls for --cases: only exact, known, non-repeated ids select; the rest must be refused."""
    rows = [{"case_id": c} for c in ("a", "b", "c")]
    bad = []

    def refused(name, spec):
        try:
            got = [r["case_id"] for r in select_cases(rows, spec)]
        except SystemExit:
            return
        bad.append((name, f"selected {got}", "refused"))

    def selects(name, spec, want):
        try:
            got = [r["case_id"] for r in select_cases(rows, spec)]
        except SystemExit as e:
            got = f"refused: {e}"
        if got != want:
            bad.append((name, got, want))

    refused("only a typo", "zz")
    refused("known plus unknown", "a,zz")
    refused("empty string", "")
    refused("blank items", " , ")
    refused("trailing comma", "a,")
    refused("duplicate id", "a,a")
    selects("normal subset", "c,a", ["a", "c"])
    selects("single", "b", ["b"])
    selects("no --cases", None, ["a", "b", "c"])
    # the manifest itself: header only, and a repeated id
    import tempfile
    head = "\t".join(COLUMNS)
    row = "\t".join(["x", "f.lean", "e", "accepted", "", "", "", ""])
    for name, body in (("empty manifest", head + "\n"), ("duplicate manifest ids", f"{head}\n{row}\n{row}\n")):
        with tempfile.TemporaryDirectory() as d:
            mp = os.path.join(d, "m.tsv")
            open(mp, "w").write(body)
            try:
                read_manifest(mp)
                bad.append((name, "read", "refused"))
            except SystemExit:
                pass
    return bad


def selftest_probe():
    """Controls for the type check of an accepted theorem (`probe_result`), with the statement pin of
    the manifest row `accept-public-lemmas` (the whole type, hypotheses and conclusion)."""
    row = next(r for r in read_manifest(os.path.join(ROOT, MANIFEST)) if r["case_id"] == "accept-public-lemmas")
    th, rx = row["expected_theorem"], row["expected_statement_regex"]
    hyps = ("(ins : Nat → String → Nat) (hok : InputsOk delay8.ved_contract delay8.ved_mod ins) "
            "(K t : Nat)\n  (ht : t + 1 < K) :\n  ")
    concl = ("∃ envs,\n    (runModule (declWidth delay8.ved_mod) delay8.ved_mod.body (seedFwd delay8.ved_mod K ins) K\n"
             "          (st0 delay8.ved_contract delay8.ved_mod) fun x x_1 => 0) =\n        some envs ∧\n"
             "      ∃ env, envs[t + 1]? = some env ∧ env \"out\" = ins t \"_gen_x\"")
    std = ("information", f"'{th}' depends on axioms: [propext, Classical.choice, Quot.sound]")

    def msgs(concl_=concl, hyps_=hyps, axioms=std, name=th):
        out = [("information", f"{name} {hyps_}{concl_}")] if name else []
        return out + ([axioms] if axioms else [])
    cases = [
        ("probe: normal", probe_result(msgs(), th, rx)[0], True),
        ("probe: theorem missing", probe_result(msgs(name=None), th, rx)[0], False),
        ("probe: no axiom audit", probe_result(msgs(axioms=None), th, rx)[0], False),
        ("probe: non-standard axiom",
         probe_result(msgs(axioms=("information", f"'{th}' depends on axioms: [propext, ax_fake]")), th, rx)[0], False),
        ("probe: same hypotheses, conclusion True", probe_result(msgs(concl_="True"), th, rx)[0], False),
        ("probe: same hypotheses, other output value",
         probe_result(msgs(concl_=concl.replace('ins t "_gen_x"', 'ins (t + 1) "_gen_x"')), th, rx)[0], False),
        ("probe: same hypotheses, other cycle",
         probe_result(msgs(concl_=concl.replace("envs[t + 1]?", "envs[t]?")), th, rx)[0], False),
        ("probe: weaker hypothesis (no InputsOk)",
         probe_result(msgs(hyps_=hyps.replace("(hok : InputsOk delay8.ved_contract delay8.ved_mod ins) ", "")), th, rx)[0], False),
        ("probe: extra trailing conclusion",
         probe_result(msgs(concl_=concl + " ∧ True"), th, rx)[0], False),
    ]
    return [(n, got, want) for n, got, want in cases if got != want]


def selftest_rundir():
    """Controls for --out with a fake `lake` (no Lean): a run directory holds one run only, so the
    results of candidate A can never be summarised under the build failure of candidate B."""
    import tempfile
    bad = []
    with tempfile.TemporaryDirectory() as d:
        fake = os.path.join(d, "lake")
        with open(fake, "w") as f:
            f.write('#!/bin/sh\nif [ "$1" = build ]; then echo build; exit ${FAKE_BUILD_RC:-0}; fi\n'
                    'if [ "$2" = lean ] && [ "$3" = --version ]; then echo "Lean (version fake)"; fi\nexit 0\n')
        os.chmod(fake, 0o755)

        def run(*args, rc="0"):
            return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "--lake", fake, *args],
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                  env=dict(os.environ, FAKE_BUILD_RC=rc))

        def snapshot(o):
            return {n: open(os.path.join(o, n), "rb").read() for n in sorted(os.listdir(o))
                    if os.path.isfile(os.path.join(o, n))}

        a = os.path.join(d, "run")
        r = run("--out", a, "--cases", "accept-delay8")
        if r.returncode not in (0, 1) or not os.path.isfile(os.path.join(a, "summary.md")):
            bad.append(("run A completes", f"rc {r.returncode}", "summary.md written"))
        before = snapshot(a)
        r = run("--out", a, "--cases", "accept-delay8", rc="1")        # candidate B, same directory
        if r.returncode == 0 or snapshot(a) != before:
            bad.append(("B build failure reusing A's dir", f"rc {r.returncode}, dir changed: {snapshot(a) != before}",
                        "refused, dir untouched"))
        r = run("--out", a, "--cases", "accept-delay8")                 # also a successful rerun
        if r.returncode == 0 or snapshot(a) != before:
            bad.append(("rerun into a used dir", f"rc {r.returncode}", "refused, dir untouched"))
        e = os.path.join(d, "empty")
        os.makedirs(e)
        r = run("--out", e, "--cases", "accept-delay8")
        if r.returncode not in (0, 1) or not os.path.isfile(os.path.join(e, "summary.md")):
            bad.append(("empty existing dir", f"rc {r.returncode}", "accepted"))
        f_ = os.path.join(d, "fail")                                   # B alone: build failure, fresh dir
        r = run("--out", f_, "--cases", "accept-delay8", rc="1")
        r2 = run("--summarize", f_)
        if r.returncode == 0 or r2.returncode == 0 or os.path.exists(os.path.join(f_, "summary.md")):
            bad.append(("summarise a build-failed run", f"rc {r.returncode}/{r2.returncode}", "both non-zero, no summary"))
        # results of another run placed next to this meta.json do not summarise
        shutil.copy(os.path.join(a, "results.jsonl"), os.path.join(f_, "results.jsonl"))
        if run("--summarize", f_).returncode == 0:
            bad.append(("A's results under B's meta", "summarised", "refused"))
    return bad


def selftest():
    row = {"limits": {"timeout_s": "1"}, "expected_theorem": "", "expected_statement_regex": "",
           "expected_message_regex": r"\[proof\]"}
    refused = "VED U1 REFUSED f [proof]: errors were logged while elaborating the proof"
    heartbeat = ("VED U1 REFUSED f [proof]: (deterministic) timeout at `whnf`, "
                 "maximum number of heartbeats (200000) has been reached")
    cases = [
        ("plain refusal", classify(row, 1, False, [("error", refused)], []), "expected-refusal"),
        # the trap: the expected-message regex matches the text, the limit still wins
        ("heartbeat inside [proof]", classify(row, 1, False, [("error", heartbeat)], []),
         "timeout-or-resource-limit"),
        ("recursion depth", classify(row, 1, False, [("error", "maximum recursion depth has been reached")], []),
         "timeout-or-resource-limit"),
        ("wall clock", classify(row, None, True, [], []), "timeout-or-resource-limit"),
        ("oom kill", classify(row, 137, False, [], []), "timeout-or-resource-limit"),
        ("missing import", classify(row, 1, False, [("error", "unknown module prefix 'X'")], []),
         "infrastructure-error"),
        ("exit 0, refusal text printed but no error", classify(row, 0, False, [("information", refused)], []),
         "accepted"),
        ("other error", classify(row, 1, False, [("error", "type mismatch")], []), "unexpected-result"),
        ("refusal plus another error", classify(row, 1, False, [("error", refused), ("error", "boom")], []),
         "unexpected-result"),
        ("rc 1 without message", classify(row, 1, False, [], []), "unexpected-result"),
    ]
    bad = [(n, got, want) for n, (got, _), want in cases if got != want]
    bad += selftest_select()
    bad += selftest_rundir()
    bad += selftest_probe()
    for n, got, want in bad:
        print(f"SELFTEST FAIL {n}: {got} != {want}")
    print(f"selftest: {len(cases) + SELECT_CASES + RUNDIR_CASES + PROBE_CASES - len(bad)}/{len(cases) + SELECT_CASES + RUNDIR_CASES + PROBE_CASES} ok")
    return 1 if bad else 0


def sh(cmd, **kw):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kw)


def run_case(row, out, lake):
    cid = row["case_id"]
    cdir = os.path.join(out, "cases", cid)
    os.makedirs(cdir, exist_ok=True)
    log = os.path.join(cdir, "lean.log")
    res = {"case_id": cid, "source": row["source"], "entry": row["entry"],
           "expected_outcome": row["expected_outcome"], "expected_theorem": row["expected_theorem"],
           "limits": row["limits"], "log": os.path.relpath(log, out)}
    src = os.path.join(ROOT, row["source"])
    if not os.path.isfile(src):
        res.update(outcome="infrastructure-error", exit_code=None, detail="source file missing",
                   theorem_check="-", axiom_audit="-")
        return res
    # Probe: the original file plus `#check` / `#print axioms` of the expected theorem (appended, so
    # the pinned `#guard_msgs` of the file are unchanged).
    text = open(src, encoding="utf-8").read()
    if row["expected_theorem"]:
        text += f"\n\n#check {row['expected_theorem']}\n#print axioms {row['expected_theorem']}\n"
    run_src = os.path.join(cdir, os.path.basename(src))
    with open(run_src, "w", encoding="utf-8") as f:
        f.write(text)
    timeout = float(row["limits"].get("timeout_s", "900"))
    cmd = lake + ["env", "lean", "--json", run_src]
    t0 = time.time()
    timed_out, rc, output = False, None, ""
    try:
        p = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             start_new_session=True)
        try:
            output, _ = p.communicate(timeout=timeout)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
            output, _ = p.communicate()
    except FileNotFoundError as e:
        res.update(outcome="infrastructure-error", exit_code=None, detail=f"cannot run {cmd[0]}: {e}",
                   theorem_check="-", axiom_audit="-")
        return res
    secs = round(time.time() - t0, 1)
    with open(log, "w", encoding="utf-8") as f:
        f.write(output)
    msgs, other = parse_messages(output)
    outcome, detail = classify(row, rc, timed_out, msgs, other)
    theorem_check = axiom_audit = "-"
    if row["expected_theorem"] and not timed_out:
        _, _, theorem_check, axiom_audit = probe_result(msgs, row["expected_theorem"],
                                                        row["expected_statement_regex"])
    res.update(outcome=outcome, exit_code=rc, detail=detail, seconds=secs,
               theorem_check=theorem_check, axiom_audit=axiom_audit)
    return res


def candidate_meta(lake):
    def out(cmd):
        try:
            return sh(cmd, cwd=ROOT).stdout.strip()
        except OSError as e:
            return f"unavailable ({e})"
    dirty = bool(out(["git", "status", "--porcelain", "--untracked-files=no"]))
    ver = sh(lake + ["env", "lean", "--version"], cwd=ROOT).stdout.strip().splitlines()
    return {"candidate_sha": out(["git", "rev-parse", "HEAD"]), "worktree_dirty": dirty,
            "toolchain_file": open(os.path.join(ROOT, "lean-toolchain")).read().strip(),
            "lean_version": next((l for l in ver if l.startswith("Lean")), ver[-1] if ver else ""),
            "os": platform.platform(), "python": platform.python_version(),
            "started": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "command": " ".join(shlex.quote(a) for a in sys.argv)}


def summarize(out):
    """summary.md, generated from results.jsonl and meta.json only."""
    meta = json.load(open(os.path.join(out, "meta.json")))
    if meta.get("status") != "complete":
        raise SystemExit(f"{out}: the run is not complete (status {meta.get('status')!r}); nothing to summarise")
    rows = [json.loads(l) for l in open(os.path.join(out, "results.jsonl")) if l.strip()]
    if not rows or [r["case_id"] for r in rows] != meta.get("cases"):
        raise SystemExit(f"{out}: results.jsonl does not hold exactly the cases of meta.json")
    counts = {o: sum(1 for r in rows if r["outcome"] == o) for o in OUTCOMES}
    passed = sum(1 for r in rows if r["outcome"] == r["expected_outcome"])
    L = ["# Proof corpus result", "",
         f"- candidate: `{meta['candidate_sha']}`" + (" (worktree has uncommitted changes)" if meta["worktree_dirty"] else ""),
         f"- toolchain: `{meta['toolchain_file']}` ({meta['lean_version']})",
         f"- OS: {meta['os']}",
         f"- started: {meta['started']}",
         f"- build step: {meta.get('build', 'skipped')}",
         f"- **{passed}/{len(rows)} cases gave the expected outcome**; "
         + ", ".join(f"{o}: {n}" for o, n in counts.items() if n), "",
         "| case | expected | outcome | rc | s | theorem / statement | axiom audit | log |",
         "|---|---|---|---:|---:|---|---|---|"]
    for r in rows:
        mark = "" if r["outcome"] == r["expected_outcome"] else " **MISMATCH**"
        L.append(f"| {r['case_id']} | {r['expected_outcome']} | {r['outcome']}{mark} | {r['exit_code']} | "
                 f"{r.get('seconds', '')} | {r['theorem_check']} | {r['axiom_audit']} | {r['log']} |")
    L += ["", "Details:", ""] + [f"- {r['case_id']}: {r['detail']}" for r in rows]
    with open(os.path.join(out, "summary.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    with open(os.path.join(out, "results.tsv"), "w", encoding="utf-8") as f:
        f.write("case_id\texpected\toutcome\texit_code\ttheorem_check\taxiom_audit\tlog\n")
        for r in rows:
            f.write("\t".join(str(r[k]) for k in ("case_id", "expected_outcome", "outcome", "exit_code",
                                                  "theorem_check", "axiom_audit", "log")) + "\n")
    return passed == len(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", help="output directory (outside the source tree)")
    ap.add_argument("--lake", default="lake", help='the lake command, e.g. "kjob lake" (default: lake)')
    ap.add_argument("--cases", help="comma-separated case ids (default: all)")
    ap.add_argument("--no-build", action="store_true", help="skip `lake build` of the public targets")
    ap.add_argument("--summarize", metavar="DIR", help="regenerate summary.md from DIR/results.jsonl")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    if a.summarize:
        return 0 if summarize(a.summarize) else 1
    if not a.out:
        ap.error("--out is required")
    out = os.path.abspath(a.out)
    if (out + os.sep).startswith(ROOT + os.sep):
        raise SystemExit("--out must be outside the source tree")
    lake = shlex.split(a.lake)
    rows = select_cases(read_manifest(os.path.join(ROOT, MANIFEST)), a.cases)
    # One run per directory: nothing of an earlier run (results, summary, logs) may sit next to the
    # meta.json of this one, also when this run stops at the build.
    if os.path.lexists(out) and (not os.path.isdir(out) or os.listdir(out)):
        raise SystemExit(f"--out {out} exists and is not an empty directory; use a new directory per run")
    os.makedirs(out, exist_ok=True)
    meta = candidate_meta(lake)
    meta["cases"] = [r["case_id"] for r in rows]
    if not a.no_build:
        t0 = time.time()
        b = sh(lake + ["build"] + BUILD_TARGETS, cwd=ROOT)
        open(os.path.join(out, "build.log"), "w").write(b.stdout)
        meta["build"] = f"`lake build {' '.join(BUILD_TARGETS)}` rc {b.returncode}, {time.time() - t0:.0f}s (build.log)"
        if b.returncode != 0:
            meta["status"] = "build-failed"
            json.dump(meta, open(os.path.join(out, "meta.json"), "w"), indent=1)
            print("infrastructure-error: the build of the public targets failed; see", out + "/build.log")
            return 2
    meta["status"] = "running"
    json.dump(meta, open(os.path.join(out, "meta.json"), "w"), indent=1)
    with open(os.path.join(out, "results.jsonl"), "w") as f:
        for r in rows:
            res = run_case(r, out, lake)
            f.write(json.dumps(res) + "\n")
            f.flush()
            print(f"{res['case_id']:<24} expected {r['expected_outcome']:<26} got {res['outcome']}")
    meta["status"] = "complete"
    json.dump(meta, open(os.path.join(out, "meta.json"), "w"), indent=1)
    ok = summarize(out)
    print(open(os.path.join(out, "summary.md")).read())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
