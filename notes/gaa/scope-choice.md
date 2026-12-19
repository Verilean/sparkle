# Scope choice after B (Verilator repair): #138, GAA (a)+(b), or F (2026-12-12)

Issue: sparkle-gaa-design. Design note: notes/gaa/design.md at 6e656103 (reviewer-approved as a design document;
nothing implemented or proved yet). Triage of the old PRs: notes/triage/own-prs-2026-12-12.md (workspace copy).

## The choice
What to start after PR #224 (Verilator repair). The three options are independent; none blocks another.

| Option | What you get | Effort / risk | Reversible? |
|---|---|---|---|
| **#138 `circuit seq do`** | Cheap way to write FSMs (`waitUntil`, `while`, `halt`) as sequences; lowered to plain `circuit do`, elaborator unchanged. Needs: merge main, frozen timing traces against hand-written FSMs, CI, review. | Small; low risk (macro only). | Yes (additive syntax). |
| **GAA stage (a)+(b)** | (a) a small typed rule core, footprints, T1 (cycle = serial run of fired rules), T2, T3 (per-rule invariants hold for the design), proved in Lean; (b) from the same definitions, counter and GCD circuits with T4 and a check on the actually returned IR. Stage (c) (user syntax) only if (a)(b) go through. | Medium; research risk: T4 / the bridge to the real IR may not go through, and that is the decision point. | Yes; (a)(b) add new files, nothing in the compiler changes. |
| **F (rest of #142)** | Testing existing SV designs from Lean: foreign-SV import by port name, AXI-Lite / AXI-Stream agents, later UVM export. Builds on #224. | Large (4.7k lines in #142); review cost; UVM needs its own tools. | Yes. |

## What each choice means for the project
- #138: better FSM writing now; no new guarantees.
- GAA (a)(b): a new way to get rule-local invariants for future designs; it does not fix existing VED gaps. If (b) fails,
  the record of why is the result and syntax work (c) is not started.
- F: interoperability and outside-facing testing (the TLM interest in issue #146); no new proofs.

## Recommendation
Start GAA (a)+(b) as the main line (it fits the project's proof focus and is the one you found interesting), and take
#138 as a small separate PR alongside it, since it is cheap and independent. Leave F until after #224 merges and only
if there is a concrete user; if taken, start with foreign-SV import + AXI-Lite only.

## If nothing is chosen
Nothing breaks. The old PRs (#137-#143) stay open as they are; #224 continues on its own.
