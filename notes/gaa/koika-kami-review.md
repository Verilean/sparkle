# GAA (PR #225) against the access-conflict problems of Bluespec, Kôika and Kami

Status: analysis for review (Issue sparkle-gaa-koika). Target: feat/gaa-core 96ed1cf2.
Statements about the other systems are as described in their project documentation and papers. They are
summarised here at the level needed for the comparison. They were not re-checked against those systems'
sources.

## 0. The problem in one paragraph

In a rule-based design, several rules touch the same registers. The designer thinks about one rule at a
time: "if the guard holds, do these writes, atomically". The hardware wants many rules to fire in the same
cycle. The access-conflict question is which rules may fire together, and what a cycle means when they do.
The cycle must still be explainable as "these rules ran one after another" (one-rule-at-a-time, ORAAT).
The systems differ in who decides, how precisely, and what is proved:

- Bluespec: the compiler decides by a static, conservative conflict analysis. The schedule it picks is
  hard to predict. There is no proof in the tool.
- Kôika: the user gives the schedule. Per-register logs with ports 0/1 detect conflicts dynamically, on
  the path the rule actually executed. ORAAT and compiler correctness are proved in Coq.
- Kami: its main point is modularity. Modules with methods are proved to refine spec modules, and the
  refinements compose. Method inlining is a proved transformation. Per-cycle scheduling efficiency is not
  its focus.

## 1. Problem by problem

| # | Problem | Bluespec | Kôika | Kami | #225 (Sparkle GAA) | Solved here? |
|---|---|---|---|---|---|---|
| P1 | Parallel firing must still mean ORAAT (atomicity) | by construction of the static schedule, no proof | proved (log semantics refines ORAAT) | ORAAT-style step semantics, proved refinements | proved: T1/T2 (`Sparkle/Gaa/Theorems.lean`), T1P/T2P (`PortsTheorems.lean`) for every schedule | **yes** |
| P2 | Static conflict analysis is conservative and loses concurrency | yes (guard-aware, still static) | fixed by dynamic logs over the executed path | not the focus | footprints are syntactic per rule (union over all `if` arms, design §4.4). The decision to drop a rule depends on which earlier rules actually fired this cycle, but not on which arm a rule takes | **partly**: as conservative as Bluespec, less precise than Kôika |
| P3 | Schedule and priority are hard to predict | compiler-chosen, urgency separate from serial order | user list | — | user list: `schedule [...]` or source order. One list = priority = serial order. `#gaa_conflicts NAME` prints each pair's relation | **yes for predictability**; the priority of an omitted `schedule` is still implicit (§3) |
| P4 | Bypass / same-cycle forwarding (EHR) | EHRs | ports 0/1 | — | ports 0/1 (`r@1`, `<~@1`, `Ports.lean`). Port check table, ports-design §4 | **yes, for two ports**; no 3+ port EHR |
| P5 | Two writes to one register in one cycle | allowed, later wins | via ports | not allowed in one step | port 0 then port 1 allowed; `next = w1 else w0 else old`. Same-port double write not allowed | **yes, as Kôika** |
| P6 | Circuit = semantics (compiler correctness) | none | proved once for the compiler | via extraction; the Coq-to-Bluespec step is outside the proof | `Sys.T4_toSignal` / `SysP.T4_toSignal` (`GenT4.lean`, `GenPT4.lean`): general for every rule system, down to the `Signal` circuit. Signal to Verilog: per design, by VED U1 (counter, GCD, mf, FIFO, pair, pipeline), not general | **yes to Signal**; per design to Verilog |
| P7 | Method calls: conflicts between calls | method conflict matrix per module | flat design | methods with labels; refinement composes | methods are flattened into the caller (FL1, `MethodsTheorems.lean`). Conflicts then come from the substituted footprints. Static refusals: same method twice in one rule, two calls writing one register, caller and callee writing one register, action call inside `if` (methods-design §4) | **yes for flattened designs** |
| P8 | Modular verification: prove a module once, reuse it behind its interface | separate compilation, no proof | no | **main result** | none. No separate compilation, no method contracts, no module-refines-spec theorem. Instance properties are proved per template on the flattened rules (FIFO: `FifoTheorems.lean`, T3 lifting) | **no** |

## 2. What #225 actually does in a cycle

1. Rules are visited in schedule order, from the highest priority.
2. A rule fires if its guard holds in its view and its port check against the log of already fired rules
   passes (`RuleP.fires`, `Ports.lean`). Stage (a) without ports: `compatible`, `Core.lean`.
3. A rule that fails the check does not fire this cycle. This is the same as a false guard, not an error.
4. T1P: the end state equals running the fired rules one after another (`serial`). T2P: every one of
   those runs is an enabled ORAAT step. T3P: an invariant preserved by every rule holds on every cycle.
5. Measured effect of ports on the FIFO (notes/gaa/fifo-hw-report.md §4): 992 transfers vs 496 with all
   ports at 0, at 274 vs 268 yosys cells against a hand-written FIFO. The longest path is 11 vs 12, against
   8 for the all-port-0 version.

## 3. Open points (not done in #225)

- P2: path-sensitive footprints, the Kôika precision. Needs a footprint per executed path and a new T1
  proof. Cost: more logic per rule (per-path flags).
- P3: an implicit priority when `schedule` is omitted. Proposed: refuse `rules do` with conflicting rules
  unless `schedule` is written; emit `WILL_FIRE_<rule>` named signals in the Verilog; add a per-rule "can
  be beaten by" line in `#gaa_conflicts`.
- P4: more than two ports.
- P8: Kami-style modules: method contracts (which pairs may fire in one cycle, and in which order),
  RDY/EN ports, a module-refines-spec theorem that composes. This is the largest gap.
- P6: a general Signal-to-Verilog theorem, instead of per-design U1.
- Memories are not GAA registers.

## 4. Questions for the reviewer

1. Is each "Solved here?" cell supported by the cited theorem or file at 96ed1cf2?
2. Is anything in §1 overstated, especially P1 (the theorems cover every schedule, but only the
   syntactic-footprint check) and P6 (general to `Signal`, per design to Verilog)?
3. Is the priority of §3 right: P3 follow-ups first (small, user-visible), then P8 (large), then P2?
