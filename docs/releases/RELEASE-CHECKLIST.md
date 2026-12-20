# Cutting v0.2.2 from the final SHA

Record of the v0.2.2 cut: the tag `v0.2.2` exists and points at
`6b71f38ac6ee513ee92500f4b72b870d06c2e0b0`. The steps below are kept as the procedure for the next
cut.

Nothing here is done by a script on its own: each step is run by a person, and a step is checked
only when its output (a run ID, a SHA, a command's exit code) is written down in the release record.
No existing gate is reduced: the full VED set, `ved-corpus`, `proof-consumer` and `docs-examples`
all stay required. Until step 5 is done the tag `v0.2.2` does not exist, and no page may say that
it does or that a run on it has passed.

Let `SHA` be the 40-hex commit that is to be tagged. Every record below names that same `SHA`.

1. **Freeze the commit.** `git rev-parse HEAD` on the release branch is `SHA`, the working tree is
   clean, `docs/releases/0.2.2.md` and the README name version 0.2.2, and `version := v!"0.2.2"` is in
   `lakefile.lean`. `lean-toolchain` and the `rev` pins the documents show are those of `SHA`.
2. **Exact-head CI is green.** On `SHA` itself (not a merge commit of a pull request), the following
   workflows succeeded; write each run ID, attempt number and head SHA down (`gh run view ID --json
   headSha,attempt,conclusion`), and check that `headSha` is `SHA`:
   * `.github/workflows/ved.yml`: the whole set, including `ved-full` (not only the `ved-pr` subset),
     `ved-corpus` and `docs-examples`;
   * `.github/workflows/downstream-smoke.yml`, including the `proof-consumer` job;
   * `.github/workflows/build.yml`, `ip-tests.yml`, `docs.yml`, `research-ux.yml`, `ci-config.yml`,
     `lean-compat.yml` as they run for the branch.
   A re-run attempt counts only if the attempt number is recorded.
3. **Local checks on `SHA`.** `python3 -I scripts/research/check_links.py` and `python3 -I
   scripts/ci/ved_paths.py --check` exit 0; `python3 -I scripts/proof/run_core.py --selftest` and
   `python3 -I scripts/release/package_proof_evidence.py --selftest` exit 0.
   **`lake check` on `SHA`, by hand.** `lake check --paranoid` does not fit a hosted runner, so no
   workflow runs it ([BuildAndCI.md](../research/BuildAndCI.md), section "`lake check --paranoid`");
   plain `lake check` also runs in `lean-compat.yml`, and is repeated here on the same machine. On a machine with at
   least 32 GB, with the pinned toolchain (`lean-toolchain` of `SHA`), after `lake build`: run `lake check`
   and `lake check --paranoid`; record both exit codes, the "Uses axioms" line and the machine's memory.
   They exist only from Lean 4.35, so they are not run on the 4.32.1 row.
4. **Package the evidence** for `SHA`, from runs that started cold (a fresh build directory and no shared
   `.lake`; a run that hit a cache is recorded as such and is not evidence of a first install):
   ```bash
   python3 -I scripts/proof/run_core.py --out /path/outside/checkout/corpus
   scripts/ci/proof_consumer.sh https://github.com/Verilean/sparkle.git SHA /path/outside/checkout/consumer /path/outside/checkout/consumer-logs
   python3 -I scripts/release/package_proof_evidence.py --sha SHA --out /path/outside/checkout/evidence \
       --corpus /path/outside/checkout/corpus --consumer-logs /path/outside/checkout/consumer-logs
   # extract elsewhere and re-check every checksum:
   python3 -I scripts/release/package_proof_evidence.py --verify /path/outside/checkout/evidence/sparkle-proof-evidence-<sha12>.tar.gz
   ```
   (For `proof_consumer.sh`, `SHA` must already be reachable at the URL; for a local candidate use a
   `file://` URL.) Keep the tarball's `sha256` next to the release record.
5. **Tag and push.** `git tag v0.2.2 SHA` and then push the tag. **Pushing a `v*` tag starts the tutorial
   Docker publication workflow, `.github/workflows/docker-image.yml`** (it builds the tutorial image
   for `linux/amd64` and `linux/arm64` and publishes it). Only push the tag when that is wanted.
6. **Check the Docker build.** Open the `docker-image.yml` run started by the tag; it must succeed for
   both architectures (the v0.2.0 build failed because the Dockerfile lacked `COPY IP ./IP`). Record
   its run ID. If it fails, the release is not complete: fix forward with a new patch version; do not
   move the tag.
7. **Check the introduction on the real tag.** In a clean directory, follow
   [How_To_Use.md](../reference/How_To_Use.md) with `PIN=v0.2.2`; record the result.
8. **GitHub Release (optional).** If one is made, attach the evidence tarball and its `sha256`, and put
   in the notes the run IDs, attempt numbers and `SHA` from steps 2, 4 and 6. A binary distribution is
   not required.

Do not move or re-create a tag that has been pushed. `v0.2.0` stays at `eeb3ed1e`; `v0.2.1` stays where it is.
