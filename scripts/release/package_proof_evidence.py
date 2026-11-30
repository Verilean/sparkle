#!/usr/bin/env python3
"""Package the release evidence of one candidate commit (stdlib only).

    python3 -I scripts/release/package_proof_evidence.py --sha SHA --out NEWDIR \
        --corpus DIR --consumer-logs DIR [--repo CHECKOUT] [--timings FILE]
    python3 -I scripts/release/package_proof_evidence.py --verify DIR_OR_TGZ
    python3 -I scripts/release/package_proof_evidence.py --selftest

--sha            40 hex digits; must equal HEAD of the checkout that is read (--repo, default: the
                 checkout this script is in), and that checkout's tracked files must be clean.
--out            a new or empty directory.  It receives  sparkle-proof-evidence-<sha12>/  and
                 sparkle-proof-evidence-<sha12>.tar.gz  (the same content).
--corpus         the --out directory of an already finished `scripts/proof/run_core.py` run
                 of the whole manifest: meta.json status "complete", candidate_sha = SHA,
                 worktree_dirty false, cases = every manifest case in order; results.jsonl holds each
                 manifest case exactly once with outcome = the manifest's expected_outcome.  A --cases
                 run or a run with a mismatch is not release evidence and is refused.
--consumer-logs  the LOGDIR of a `scripts/ci/proof_consumer.sh` run that finished: result.json, which
                 the script writes only after every build and check passed, with status ok and
                 required_sha = resolved_sha = SHA (timings.tsv and the build logs are copied too).
--timings        optional file with run names, exit codes and durations, copied as RUNS.txt.

The package holds: SHA, lean-toolchain, lake-manifest.json, manifest.tsv (Tests/ProofCorpus), corpus/
(raw results, summary, logs), consumer/ (logs), release-notes/0.2.1.md, policy/ (PublicAPI.md and the
promises of section 4 of the release plan), and SHA256SUMS over every other file.

--verify extracts a .tar.gz into a new temporary directory (never into the source tree) and checks
every checksum, that no file is missing or extra, and the same corpus and consumer conditions as
packaging against the SHA file and the packaged manifest.tsv.  Exit 0 only if all hold.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
RELEASE_NOTES = os.path.join("docs", "releases", "0.2.1.md")
PROMISES_SRC = os.path.join("notes", "release", "0.2.0-release-todo.md")


class Refuse(Exception):
    pass


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git(repo, *args):
    r = subprocess.run(["git", "-C", repo] + list(args), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if r.returncode != 0:
        raise Refuse(f"git {' '.join(args)} failed in {repo}: {r.stderr.strip()}")
    return r.stdout.strip()


def promises_section(text):
    """Section 4 of the release plan (the proof promises), from its heading to the next `## `."""
    m = re.search(r"^## 4\..*?(?=^## 5\.)", text, re.S | re.M)
    if not m:
        raise Refuse(f"{PROMISES_SRC}: section 4 not found")
    return m.group(0).rstrip() + "\n"


def manifest_cases(path):
    """(case_id, expected_outcome) of every row of a corpus manifest.tsv; duplicates are kept."""
    lines = [l.rstrip("\n") for l in open(path, encoding="utf-8") if l.strip()]
    if not lines:
        return []
    head = lines[0].split("\t")
    if "case_id" not in head or "expected_outcome" not in head:
        raise ValueError(f"{path}: no case_id / expected_outcome column")
    i, j = head.index("case_id"), head.index("expected_outcome")
    return [(c[i], c[j]) for c in (l.split("\t") for l in lines[1:])]


def corpus_problems(sha, manifest, corpus):
    """A release corpus record: a complete run on `sha`, clean worktree, exactly the manifest's cases
    (no case missing, extra or repeated) and every outcome equal to the manifest's expected outcome."""
    problems = []
    try:
        meta = json.load(open(os.path.join(corpus, "meta.json")))
        rows = [json.loads(l) for l in open(os.path.join(corpus, "results.jsonl")) if l.strip()]
        want = manifest_cases(manifest)
    except (OSError, ValueError) as e:
        return [f"cannot read the corpus record: {e}"]
    if meta.get("status") != "complete":
        problems.append(f"corpus run is not complete (status {meta.get('status')!r})")
    if meta.get("candidate_sha") != sha:
        problems.append(f"corpus ran on {meta.get('candidate_sha')}, not {sha}")
    if meta.get("worktree_dirty") is not False:
        problems.append("corpus did not record a clean worktree (worktree_dirty must be false)")
    ids = [c for c, _ in want]
    if not ids or len(set(ids)) != len(ids):
        problems.append("manifest.tsv has no case or a repeated case_id")
    if meta.get("cases") != ids:
        problems.append("corpus meta.json cases is not the full manifest in order (a --cases run?)")
    expected = dict(want)
    got = [r.get("case_id") for r in rows]
    for c in sorted({c for c in got if got.count(c) > 1}):
        problems.append(f"corpus result repeated: {c}")
    for c in [c for c in ids if c not in got]:
        problems.append(f"corpus result missing: {c}")
    for r in rows:
        c = r.get("case_id")
        if c not in expected:
            problems.append(f"corpus result for a case not in the manifest: {c!r}")
            continue
        if r.get("expected_outcome") != expected[c]:
            problems.append(f"{c}: recorded expected_outcome {r.get('expected_outcome')!r} != manifest {expected[c]!r}")
        if r.get("outcome") != expected[c]:
            problems.append(f"{c}: outcome {r.get('outcome')!r} != expected {expected[c]!r}")
    return problems


def consumer_problems(sha, consumer):
    """A release consumer record: result.json, written by proof_consumer.sh only after every build and
    check passed, with the resolved and the required SHA both equal to `sha`."""
    try:
        res = json.load(open(os.path.join(consumer, "result.json")))
    except (OSError, ValueError) as e:
        return [f"consumer result.json missing or unreadable (the run did not finish): {e}"]
    problems = []
    if res.get("status") != "ok":
        problems.append(f"consumer status {res.get('status')!r}, not 'ok'")
    for k in ("required_sha", "resolved_sha"):
        if res.get(k) != sha:
            problems.append(f"consumer {k} {res.get(k)!r} != {sha}")
    return problems


def check_empty_out(out):
    if os.path.exists(out) and (not os.path.isdir(out) or os.listdir(out)):
        raise Refuse(f"--out {out} exists and is not an empty directory")


def check_inputs(sha, repo, corpus, consumer):
    if not SHA_RE.match(sha):
        raise Refuse(f"--sha must be 40 lowercase hex digits: {sha!r}")
    head = git(repo, "rev-parse", "HEAD")
    if head != sha:
        raise Refuse(f"--sha {sha} != HEAD {head} of {repo}")
    if git(repo, "status", "--porcelain", "--untracked-files=no"):
        raise Refuse(f"{repo} has uncommitted changes to tracked files")
    for rel in ["lean-toolchain", "lake-manifest.json", os.path.join("Tests", "ProofCorpus", "manifest.tsv"),
                RELEASE_NOTES, os.path.join("docs", "reference", "PublicAPI.md"), PROMISES_SRC]:
        if not os.path.isfile(os.path.join(repo, rel)):
            raise Refuse(f"{repo}: {rel} is missing")
    problems = corpus_problems(sha, os.path.join(repo, "Tests", "ProofCorpus", "manifest.tsv"), corpus) \
        + consumer_problems(sha, consumer)
    if problems:
        raise Refuse("; ".join(problems))


def copy_tree(src, dst):
    shutil.copytree(src, dst, symlinks=False)


def write_sums(pkg):
    lines = []
    for dp, dn, fn in os.walk(pkg):
        dn.sort()
        for f in sorted(fn):
            p = os.path.join(dp, f)
            rel = os.path.relpath(p, pkg).replace(os.sep, "/")
            if rel != "SHA256SUMS":
                lines.append(f"{sha256(p)}  {rel}\n")
    lines.sort(key=lambda l: l.split("  ", 1)[1])
    with open(os.path.join(pkg, "SHA256SUMS"), "w") as f:
        f.writelines(lines)


def package(sha, out, repo, corpus, consumer, timings=None):
    check_empty_out(out)
    check_inputs(sha, repo, corpus, consumer)
    os.makedirs(out, exist_ok=True)
    name = f"sparkle-proof-evidence-{sha[:12]}"
    pkg = os.path.join(out, name)
    os.mkdir(pkg)
    with open(os.path.join(pkg, "SHA"), "w") as f:
        f.write(sha + "\n")
    shutil.copyfile(os.path.join(repo, "lean-toolchain"), os.path.join(pkg, "lean-toolchain"))
    shutil.copyfile(os.path.join(repo, "lake-manifest.json"), os.path.join(pkg, "lake-manifest.json"))
    shutil.copyfile(os.path.join(repo, "Tests", "ProofCorpus", "manifest.tsv"), os.path.join(pkg, "manifest.tsv"))
    copy_tree(corpus, os.path.join(pkg, "corpus"))
    copy_tree(consumer, os.path.join(pkg, "consumer"))
    os.makedirs(os.path.join(pkg, "release-notes"))
    shutil.copyfile(os.path.join(repo, RELEASE_NOTES), os.path.join(pkg, "release-notes", "0.2.1.md"))
    os.makedirs(os.path.join(pkg, "policy"))
    shutil.copyfile(os.path.join(repo, "docs", "reference", "PublicAPI.md"), os.path.join(pkg, "policy", "PublicAPI.md"))
    with open(os.path.join(pkg, "policy", "PROOF-PROMISES.md"), "w") as f:
        f.write("# Proof promises that a release must not weaken (excerpt of the release plan, section 4)\n\n")
        f.write(promises_section(open(os.path.join(repo, PROMISES_SRC), encoding="utf-8").read()))
    if timings:
        shutil.copyfile(timings, os.path.join(pkg, "RUNS.txt"))
    write_sums(pkg)
    tgz = pkg + ".tar.gz"
    with tarfile.open(tgz, "w:gz") as t:
        t.add(pkg, arcname=name)
    return pkg, tgz


def verify(path):
    """Return the list of problems (empty: ok).  A tarball is extracted into a fresh temp directory."""
    tmp = None
    problems = []
    try:
        if os.path.isfile(path) and path.endswith((".tar.gz", ".tgz")):
            tmp = tempfile.mkdtemp(prefix="evidence-verify-")
            with tarfile.open(path) as t:
                for m in t.getmembers():
                    dest = os.path.realpath(os.path.join(tmp, m.name))
                    if not dest.startswith(os.path.realpath(tmp) + os.sep) or not (m.isfile() or m.isdir()):
                        return [f"unsafe member in archive: {m.name}"]
                t.extractall(tmp, filter="data") if hasattr(tarfile, "data_filter") else t.extractall(tmp)
            tops = os.listdir(tmp)
            if len(tops) != 1:
                return [f"archive has {len(tops)} top-level entries, expected 1"]
            pkg = os.path.join(tmp, tops[0])
        elif os.path.isdir(path):
            pkg = path
        else:
            return [f"{path}: neither a directory nor a .tar.gz"]
        sp = os.path.join(pkg, "SHA256SUMS")
        if not os.path.isfile(sp):
            return ["SHA256SUMS is missing"]
        listed = {}
        for l in open(sp):
            l = l.rstrip("\n")
            if not l:
                continue
            m = re.match(r"^([0-9a-f]{64})  (.+)$", l)
            if not m:
                problems.append(f"malformed line in SHA256SUMS: {l!r}")
                continue
            listed[m.group(2)] = m.group(1)
        present = set()
        for dp, _, fn in os.walk(pkg):
            for f in fn:
                present.add(os.path.relpath(os.path.join(dp, f), pkg).replace(os.sep, "/"))
        present.discard("SHA256SUMS")
        for rel in sorted(listed):
            p = os.path.join(pkg, rel)
            if not os.path.isfile(p):
                problems.append(f"missing: {rel}")
            elif sha256(p) != listed[rel]:
                problems.append(f"checksum mismatch: {rel}")
        for rel in sorted(present - set(listed)):
            problems.append(f"not in SHA256SUMS: {rel}")
        try:
            sha = open(os.path.join(pkg, "SHA")).read().strip()
        except OSError as e:
            problems.append(f"cannot read SHA: {e}")
            return problems
        if not SHA_RE.match(sha):
            problems.append("SHA file is not 40 hex digits")
        problems += corpus_problems(sha, os.path.join(pkg, "manifest.tsv"), os.path.join(pkg, "corpus"))
        problems += consumer_problems(sha, os.path.join(pkg, "consumer"))
        return problems
    finally:
        if tmp:
            shutil.rmtree(tmp, ignore_errors=True)


def selftest():
    fails = []

    def check(name, cond):
        print(("ok   " if cond else "FAIL ") + name)
        if not cond:
            fails.append(name)

    def refused(fn, why=None):
        try:
            fn()
        except Refuse as e:
            return why is None or why in str(e)
        return False

    with tempfile.TemporaryDirectory() as td:
        repo = os.path.join(td, "repo")
        os.makedirs(os.path.join(repo, "Tests", "ProofCorpus"))
        os.makedirs(os.path.join(repo, "docs", "releases"))
        os.makedirs(os.path.join(repo, "docs", "reference"))
        os.makedirs(os.path.join(repo, "notes", "release"))
        manifest = "case_id\tsource\texpected_outcome\na\tx\taccepted\nb\ty\texpected-refusal\n"
        files = {"lean-toolchain": "leanprover/lean4:v0\n", "lake-manifest.json": "{}\n",
                 "Tests/ProofCorpus/manifest.tsv": manifest, RELEASE_NOTES: "notes\n",
                 "docs/reference/PublicAPI.md": "api\n",
                 PROMISES_SRC: "## 3. x\n\n## 4. promises\n\n1. one\n\n## 5. next\n"}
        for k, v in files.items():
            open(os.path.join(repo, k), "w").write(v)
        for c in (["init", "-q"], ["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]):
            subprocess.run(["git", "-C", repo] + c, check=True)
        sha = git(repo, "rev-parse", "HEAD")
        wrong = "0" * 40
        good_rows = [{"case_id": "a", "expected_outcome": "accepted", "outcome": "accepted"},
                     {"case_id": "b", "expected_outcome": "expected-refusal", "outcome": "expected-refusal"}]
        good_meta = {"status": "complete", "candidate_sha": sha, "worktree_dirty": False, "cases": ["a", "b"]}

        def corpus_dir(name, meta=None, rows=None):
            d = os.path.join(td, name)
            os.makedirs(d)
            json.dump(good_meta if meta is None else meta, open(os.path.join(d, "meta.json"), "w"))
            with open(os.path.join(d, "results.jsonl"), "w") as f:
                for r in (good_rows if rows is None else rows):
                    f.write(json.dumps(r) + "\n")
            open(os.path.join(d, "summary.md"), "w").write("s\n")
            return d

        def consumer_dir(name, result=None, write=True):
            d = os.path.join(td, name)
            os.makedirs(d)
            open(os.path.join(d, "resolved.txt"), "w").write(f"resolved sparkle HEAD: x (required {sha}, url)\n")
            open(os.path.join(d, "timings.tsv"), "w").write("lake_update\t1.0\n")
            if write:
                r = {"status": "ok", "required_sha": sha, "resolved_sha": sha} if result is None else result
                json.dump(r, open(os.path.join(d, "result.json"), "w"))
            return d

        corpus, consumer = corpus_dir("corpus"), consumer_dir("consumer")
        n = [0]

        def pk(c=corpus, k=consumer, s=None):
            n[0] += 1
            return package(sha if s is None else s, os.path.join(td, f"o{n[0]}"), repo, c, k)

        out = os.path.join(td, "out")
        pkg, tgz = package(sha, out, repo, corpus, consumer)
        check("package written (dir and tarball)", os.path.isdir(pkg) and os.path.isfile(tgz))
        check("verify accepts the directory", verify(pkg) == [])
        check("verify accepts the tarball", verify(tgz) == [])
        check("promises excerpt holds section 4 only",
              "1. one" in open(os.path.join(pkg, "policy", "PROOF-PROMISES.md")).read()
              and "## 5." not in open(os.path.join(pkg, "policy", "PROOF-PROMISES.md")).read())
        check("wrong SHA refused", refused(lambda: pk(s=wrong)))
        check("malformed SHA refused", refused(lambda: pk(s=sha[:12])))
        check("non-empty out refused", refused(lambda: package(sha, out, repo, corpus, consumer)))
        # corpus controls
        check("corpus of another SHA refused",
              refused(lambda: pk(c=corpus_dir("c-sha", meta=dict(good_meta, candidate_sha=wrong))), "corpus ran on"))
        check("corpus on a dirty worktree refused",
              refused(lambda: pk(c=corpus_dir("c-dirty", meta=dict(good_meta, worktree_dirty=True))), "clean worktree"))
        check("corpus still running refused",
              refused(lambda: pk(c=corpus_dir("c-run", meta=dict(good_meta, status="running"))), "not complete"))
        check("corpus with a mismatched outcome refused (status complete)",
              refused(lambda: pk(c=corpus_dir("c-mis", rows=[good_rows[0], dict(good_rows[1], outcome="accepted")])),
                      "b: outcome"))
        check("partial --cases run refused (status complete)",
              refused(lambda: pk(c=corpus_dir("c-part", meta=dict(good_meta, cases=["a"]), rows=good_rows[:1])),
                      "full manifest"))
        check("corpus with a missing case refused",
              refused(lambda: pk(c=corpus_dir("c-miss", rows=good_rows[:1])), "missing: b"))
        check("corpus with a repeated case refused",
              refused(lambda: pk(c=corpus_dir("c-dup", rows=good_rows + good_rows[1:])), "repeated: b"))
        check("corpus with an empty {} result row refused",
              refused(lambda: pk(c=corpus_dir("c-empty", rows=good_rows + [{}])), "not in the manifest"))
        check("corpus whose expected_outcome differs from the manifest refused",
              refused(lambda: pk(c=corpus_dir("c-exp", rows=[good_rows[0], dict(good_rows[1], expected_outcome="accepted",
                                                                               outcome="accepted")])),
                      "!= manifest"))
        # consumer controls
        check("consumer that resolved another SHA refused (required SHA right)",
              refused(lambda: pk(k=consumer_dir("k-got", result={"status": "ok", "required_sha": sha,
                                                                  "resolved_sha": wrong})), "resolved_sha"))
        check("consumer stopped before the end (no result.json) refused",
              refused(lambda: pk(k=consumer_dir("k-mid", write=False)), "did not finish"))
        check("consumer for another required SHA refused",
              refused(lambda: pk(k=consumer_dir("k-req", result={"status": "ok", "required_sha": wrong,
                                                                  "resolved_sha": wrong})), "required_sha"))
        # control: dirty checkout refused
        open(os.path.join(repo, "lean-toolchain"), "w").write("changed\n")
        check("dirty checkout refused", refused(lambda: pk()))
        open(os.path.join(repo, "lean-toolchain"), "w").write(files["lean-toolchain"])
        # verify re-checks the contents, not only the checksums: a package whose corpus or consumer record
        # is bad but whose SHA256SUMS was rewritten to match is still refused
        bad = os.path.join(td, "bad")
        shutil.copytree(pkg, bad)
        with open(os.path.join(bad, "corpus", "results.jsonl"), "w") as f:
            f.write(json.dumps(good_rows[0]) + "\n")
        json.dump({"status": "ok", "required_sha": sha, "resolved_sha": wrong},
                  open(os.path.join(bad, "consumer", "result.json"), "w"))
        write_sums(bad)
        vb = verify(bad)
        check("verify refuses a re-summed package with a missing corpus case", any("missing: b" in p for p in vb))
        check("verify refuses a re-summed package whose consumer resolved another SHA",
              any("resolved_sha" in p for p in vb))
        # checksum controls (directory and tarball)
        with open(os.path.join(pkg, "corpus", "summary.md"), "a") as f:
            f.write("tampered\n")
        check("checksum mismatch detected in a directory", any("checksum mismatch" in p for p in verify(pkg)))
        tampered = os.path.join(td, "tampered")
        shutil.copytree(pkg, os.path.join(tampered, os.path.basename(pkg)))
        t2 = os.path.join(td, "t2.tar.gz")
        with tarfile.open(t2, "w:gz") as t:
            t.add(os.path.join(tampered, os.path.basename(pkg)), arcname=os.path.basename(pkg))
        check("checksum mismatch detected in a tarball", any("checksum mismatch" in p for p in verify(t2)))
        os.remove(os.path.join(pkg, "lean-toolchain"))
        check("missing file detected", any("missing: lean-toolchain" in p for p in verify(pkg)))
        open(os.path.join(pkg, "extra.txt"), "w").write("x")
        check("extra file detected", any("not in SHA256SUMS" in p for p in verify(pkg)))
    print("selftest:", "FAILED " + ", ".join(fails) if fails else "all controls behave as required")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--sha")
    ap.add_argument("--out")
    ap.add_argument("--corpus")
    ap.add_argument("--consumer-logs")
    ap.add_argument("--repo", default=ROOT)
    ap.add_argument("--timings")
    ap.add_argument("--verify", metavar="DIR_OR_TGZ")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    try:
        if a.selftest:
            return selftest()
        if a.verify:
            problems = verify(a.verify)
            for p in problems:
                print("PROBLEM:", p)
            print("verify:", "FAILED" if problems else "OK (every checksum matches, no file missing or extra)")
            return 1 if problems else 0
        if not (a.sha and a.out and a.corpus and a.consumer_logs):
            ap.error("--sha, --out, --corpus and --consumer-logs are required (or --verify / --selftest)")
        out = os.path.abspath(a.out)
        if (out + os.sep).startswith(os.path.abspath(a.repo) + os.sep):
            raise Refuse("--out is inside the source tree")
        pkg, tgz = package(a.sha, out, os.path.abspath(a.repo), os.path.abspath(a.corpus),
                           os.path.abspath(a.consumer_logs), a.timings)
        print("wrote", pkg)
        print("wrote", tgz)
        print("sha256", sha256(tgz), os.path.basename(tgz))
        return 0
    except Refuse as e:
        print("REFUSED:", e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
