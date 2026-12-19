# GAA (PR #225) against the access-conflict problems of Bluespec, Kôika and Kami

Status: analysis for review (Issue sparkle-gaa-koika), revision 2 after review of 4566e5f2.
Target: feat/gaa-core. Claims about #225 cite files and theorems in this branch. Claims about the other
systems are limited to what the sources below state; they were not checked against those systems' code.

Sources:
- [K] Kôika project README (repository `koika`): sections on the one-rule-at-a-time semantics, the
  compiler-correctness theorem, and "Modular designs" (example `conflicts_modular.v`). Paper: "Kôika: A Core
  Language for Rule-Based Hardware Design", PLDI 2020.
- [M] "Kami: A Platform for High-Level Parametric Hardware Specification and its Modular Verification",
  ICFP 2017.
- [B] Bluespec standard Prelude reference, "Registers and wires" (bluespec.dev, libraries reference).

## 0. The problem in one paragraph

In a rule-based design, several rules touch the same registers. The designer thinks about one rule at a
time: "if the guard holds, do these writes, atomically". The hardware wants many rules to fire in the same
cycle. The access-conflict question is which rules may fire together, and what a cycle means when they do:
it should still be explainable as "these rules ran one after another" (one-rule-at-a-time, ORAAT).

- Bluespec: the compiler builds the schedule from a static conflict analysis. Same-cycle forwarding uses
  special register and wire primitives [B].
- Kôika: the user gives the schedule; per-register logs with read/write ports 0/1 decide conflicts on the
  path the rule executed. The README states a proof that this semantics refines ORAAT and a proof of the
  circuit compiler against it [K]. Kôika also describes modules with methods [K, Modular designs].
- Kami: modules with methods, a labelled-transition semantics, and refinement between modules that composes;
  method inlining is a proved transformation [M]. Per-cycle scheduling efficiency is not its subject.

## 1. Problem by problem

| # | Problem | Bluespec | Kôika | Kami | #225 (Sparkle GAA) | Status in #225 |
|---|---|---|---|---|---|---|
| P1 | Parallel firing must mean ORAAT | the scheduler's purpose; no machine-checked theorem cited here | refinement of ORAAT proved in Coq [K] | ORAAT-style steps, refinement proved in Coq [M] | T1/T2 (`Theorems.lean`), T1P/T2P/T3P (`PortsTheorems.lean`), see §2 for the exact scope | **yes, within the typed rule core** |
| P2 | Static conflict analysis may reject accesses that never happen together | static analysis (guard-aware) | log check on the executed path [K] | not its subject | footprints are the union over all `if` arms of a rule (design §4.4). A rule whose conflicting access is on an arm not taken is still rejected. Which earlier rules actually fired this cycle is taken into account. No comparison of accepted concurrency with Bluespec was made | **partly** |
| P3 | Schedule and priority are hard to see | compiler-chosen order | user list [K] | — | user list: `schedule [...]`, or source order when omitted; one list = priority = serial order. `#gaa_conflicts NAME` prints each ordered pair | **list given by the user; the omitted-`schedule` case is implicit (§3)** |
| P4 | Same-cycle forwarding | register/wire primitives [B] | ports 0/1 [K] | — | ports 0/1 (`r@1`, `<~@1`, `Ports.lean`, port table in ports-design §4) | **yes for two ports**; no third port |
| P5 | Two writes to one register in one cycle | per the primitive used [B] | via ports [K] | — | across fired rules: a port-0 write then a port-1 write is allowed, `next = w1 else w0 else old`. Two writes at one port, or two writes inside one rule, are not | **two-port case only** |
| P6 | The circuit follows the semantics | no machine-checked compiler theorem cited here | compiler correctness to circuits proved in Coq [K] | refinement proved on Kami's semantics; the backend after it is outside those theorems [M] | see §2: general typed-core-to-`Signal` theorem; per-instance equality of generated circuits; per-instance returned-IR certificates (U1); no theorem about emitted Verilog text | **to `Signal` in general; to the returned IR for selected circuits; Verilog text not covered** |
| P7 | Conflicts between method calls | per-module conflict information | modules and methods described [K, Modular designs] | methods with labels; refinement composes [M] | methods are inlined into the caller; FL1/FL2 (`MethodsTheorems.lean`) hold when `flatten = .ok`. Static refusals (methods-design §4): same method twice in one rule, two calls writing one register, caller and callee writing one register, action call inside `if` | **yes for flattened designs** (`flatten = .ok`) |
| P8 | Prove a module once and reuse it behind its interface | separate compilation | — | main result [M] | none: no separate compilation, no method contracts, no module-refines-spec theorem. Properties of an instance are proved per template on the flattened rules (FIFO: `FifoTheorems.lean`, lifted by T3) | **no** |

## 2. What is proved in #225, with its scope

1. **Cycle = serial run (T1P, `PortsTheorems.lean`).** For every schedule, state `s` and input `x`:
   `cycleP sched s x = serial x ((firedP sched s x).map RuleP.erase) s`. Rules are visited in schedule order;
   a rule fires if its guard holds in its view and its port check against the log of already fired rules
   passes (`RuleP.fires`, `Ports.lean`). A rule that fails the check does not fire this cycle, like a false
   guard. Stage (a) without ports: `compatible`/`fired`/`cycle` (`Core.lean`) and T1.
2. **Refinement (T2P).** With every erased scheduled rule in the specification's rule list (`hsub`), the
   cycle is a sequence of enabled ORAAT steps of the specification, with the input fixed within the cycle.
   Observations are at cycle boundaries.
3. **Invariants (T3P).** An invariant preserved by every specification rule holds after every cycle.
4. **Not claimed:** fairness, liveness, or that the schedule fires as many rules as possible.
5. **Circuit, general (`Sys.T4_toSignal`, `GenT4.lean`; `SysP.T4_toSignal`, `GenPT4.lean`).** For every rule
   system and input streams, the registers of `toSignal` start at `init` and step by `cycle`/`cycleP`, and the
   output is the return expression of the same cycle.
6. **Generated circuits, per instance.** The circuit a generator produces is shown equal to `toSignal`
   (`T4_of_eq`) for each generated design.
7. **Returned IR, selected instances (U1).** `U1Stmt` (`Tools/VedU1Contract.lean`, with `OutputsStmt`) states
   that the IR returned by the Sparkle compiler for a circuit executes like that circuit. It is proved for the
   counter, GCD, mf, FIFO, pair and pipeline instances. The pipeline (`gaa-pipe`) is checked on the pinned
   toolchain and v4.35.0, not on v4.32.1 (u1-fanout-report, toolchain section).
8. **Not covered:** the emitted Verilog text, and external synthesis. No theorem in #225 relates the returned
   IR to the Verilog emitter's output.
9. **FIFO measurement** (notes/gaa/fifo-hw-report.md §4; 1000 cycles, warm-up 8, window 992, one enq and one
   deq offered every cycle): the port FIFO G and the all-port-0 version Z of the same rules give 992 vs 496
   transfers. SyncFIFO S and the hand-written `circuit do` FIFO H also give 992. So the ports remove the
   half rate of the all-port-0 encoding; no throughput gain over S or H was measured. Area: 274 (G) vs 268
   (H) yosys cells; longest path 11 (G), 12 (H), 8 (Z).

## 3. Open points (not done in #225), in the proposed order

1. **Make schedule decisions visible.** Emit named `WILL_FIRE_<rule>` signals in the Verilog that keep their
   meaning (the rule actually fires this cycle), and add a per-rule "can be blocked by" line to
   `#gaa_conflicts`. An opt-in warning or strict mode for conflicting rules without an explicit `schedule`,
   rather than refusing designs that are accepted today.
2. **One small modular theorem (P8 start).** An interface/refinement/substitution theorem for one template:
   replacing an instance by a spec module with the same methods preserves the caller's behaviour. Separate
   compilation and RDY/EN ports only after that.
3. **Path-sensitive footprints (P2),** only after a representative design is blocked by the union
   footprints, with the extra logic per rule measured. The order between 2 and 3 is not fixed without that
   evidence.
4. Others: more than two ports; a theorem from the returned IR to the emitted Verilog; memories as GAA
   state.

## 4. Questions for the reviewer

1. Does each "Status in #225" cell match §2 and the cited files at the reviewed head?
2. Are the comparison cells now limited to what [K], [M] and [B] state?
