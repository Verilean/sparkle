# PR #199 review fixes: where to put them (decision for the user)

**Background.** PR #199 (constant-time small signer) comes from an external fork; GitHub allows
maintainers to push to its branch. The review asked for two changes:
- P2-1: the multiplier test could wait forever;
- P2-2: there was no reproducible end-to-end signature check.

The fixes are ready on `fix/pr199-tests` (this repository), on top of the PR head 0c475bbb. They are:
- a bounded wait and a no-start control in the multiplier test;
- `sign-core-small-e2e-jit` on four fixed public vectors, with the expected values from an independent
  Python reference;
- a manual/weekly workflow that keeps the log per commit;
- an evidence note.

Run locally with kjob b37d: everything passes, and each signature takes 150,856,126 cycles and about
3–5 minutes.

**Options**
- **A. Push the commits to the PR #199 branch.** One PR; the review can be re-done and merged together.
  This changes the contributor's branch, so they will see new commits. This can be undone (revert
  commits). The cost is small.
- **B. Leave PR #199 as is; open a follow-up PR from `fix/pr199-tests` after #199 is merged.** The
  contributor's branch is untouched. #199 would then be merged without the requested tests, or held
  until the follow-up is ready. This adds one more PR and one more review.

**Recommendation: A.** The reviewer held the merge until these tests exist, so they belong in the same
change, and maintainer edits are enabled on the PR. Both options can be changed later.

**If nothing is decided:** #199 stays held. Other work is not blocked.
