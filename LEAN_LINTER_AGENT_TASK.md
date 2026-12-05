# Agent task: enable Lean's linter and address its warnings

Work in this repository only. The goal is to enable Lean's built-in linter for
the project, resolve the warnings it reports, and run that check in CI.

## Required sequence

1. Inspect the current Lean toolchain, Lake configuration, existing CI workflows,
   and contribution guidance. Identify the supported way to enable Lean's
   built-in linter for every maintained project target.
2. Create a dedicated branch that enables the linter and captures the initial
   warning set. Keep this change separable from warning fixes.
3. Create a follow-up branch from the linter-enabling branch and fix the
   reported warnings in source. Preserve behavior and public APIs. Do not silence
   warnings globally or add per-file/per-declaration suppressions unless the
   warning is demonstrably intentional and the reason is documented narrowly.
4. Add a CI job that runs the same linter-enabled project check. Reuse the
   repository's existing Lean and Lake setup, caching, and workflow conventions.
5. Run the documented local checks and the new CI command. Report the exact
   commands, results, any warnings that remain, and the branches/commits created.
6. Push the branches to your fork and open a pull request against the upstream
   repository. Explain that the PR enables the linter, fixes its warnings, and
   runs the check in CI.

## Constraints

- Keep changes limited to linter configuration, warning fixes, CI, and directly
  necessary documentation.
- Do not change unrelated formatting, refactor unrelated code, or update
  dependencies/toolchains as part of this task.
- Follow the repository's existing contribution and CI requirements.
- If the linter produces an unusually large warning set, first report a
  categorized count and representative examples, then continue with a staged
  cleanup that keeps each commit reviewable.

## Completion report

Include the linter options enabled, the scope of Lean targets checked, the
warning count before and after fixes, local validation results, CI workflow/job
name, and links to the fork branches and pull request.
