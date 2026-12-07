# Decision: fix generation-time scaling? (sparkle-gen-scaling)

Background: README.md in this directory. A mesh built by recursion over `List (Signal ..)` takes
0.15 s / 2.3 s / 46 s / > 20 min to elaborate at 8 / 12 / 16 / 24 per side, because each step of
a recursive consumer reduces the unevaluated list-building term again. Meshes written with one
`let` per PE are fast (32x32 in about 4 s). Emission has a smaller quadratic term (3 s at 48x48).

Options:

A. Fix in one PR, in this order (recommended):
   1. elaborator: cache the reduced form of non-signal subterms (lists of signals) so list
      recursion is reduced once;
   2. emitter: one width map per module (removes the PEs^2 term);
   3. elaborator `varMap` as a hash map;
   4. CI linearity check (two sizes, ratio threshold), including the list-recursive generator.
   Cost: compiler change on the main elaboration path; needs the full corpus / IP / VED CI and a
   before/after output comparison (generated text must stay the same: the change only affects how
   often terms are reduced). Risk: a cache keyed on terms must not merge terms that differ under
   the local context; it is scoped per synthesis run.
B. Only 2-4 (no elaborator cache). Cheap and safe; the list-recursive blow-up stays, documented
   with the `let`-per-PE workaround.
C. Document only (README / troubleshooting page): workaround, no compiler change.

Users see: A makes list-recursive generators usable at 32x32 and beyond; B/C leave them slow.
Reversible: all options. If no decision: nothing changes; the workaround stays.
Evidence: kjob gen-scale-2/3/prof3..6/slow1 (sparkle-dev), host perf of MeshRec16.
