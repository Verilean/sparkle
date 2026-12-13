import Sparkle.Gaa.RulesDo
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit B: a 20-rule `rules do` system, measured.

  Design: five channels `c0 .. c4` (8-bit registers); inputs `go`, `sel` (3 bit, the channel), `op`
  (2 bit, the operation) and `d` (8 bit).  Per channel four rules `ld`, `inc`, `dec`, `clr`: 20 rules,
  5 registers.  The four rules of a channel write the same register (6 conflicting pairs per channel),
  rules of different channels are compatible (they may fire in the same cycle only if `sel` is equal,
  so in this design at most one fires; the scheduler does not know that).  Each guard is
  `go ∧ sel = k ∧ op = j`, the five `go ∧ sel = k` are shared through `let`s (substituted).

  Pass threshold, fixed BEFORE the measurement (committed first):
  * what is measured: elaboration of this module (the `rules do` command, the `gaa_circuit` it calls,
    the generated `eq_toSignal` (`rfl`) and `T4` theorems, and the axiom check), all dependencies
    already built; `lean Tests/Gaa/RulesDo20.lean` alone, so the figure includes loading the imports;
  * environment: this Pod, 8 CPUs (cgroup `cpu.max` 8.0), 24 GiB memory limit, node hayabusa, which
    is what `kjob -c 8` provides; Lean 4.36.0, default options (no raised `maxHeartbeats`, no raised
    `maxRecDepth`);
  * threshold: wall time under 120 s and peak resident set under 8 GiB (`time -v`, "Maximum resident
    set size");
  * why: the existing 2- and 3-rule modules elaborate in a few seconds, and the generator is
    quadratic in the number of rules (the will-fire chain asks `compatible` for every earlier pair:
    190 pairs here, 3 for GCD), so 20 times the 3-rule figure is the budget; 8 GiB is half of the
    smallest CI runner;
  * U1 (the returned-IR check, `#ved_u1_deep`) is NOT run on this example and is not required for it:
    for the 3-rule GCD it already took 7 min 47 s (notes/gaa/gen-report.md).
-/

namespace Tests.Gaa.RulesDo20
open Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

rules ctl20 (go : Bool) (sel : BitVec 3) (op : BitVec 2) (d : BitVec 8) do
  reg c0 : BitVec 8 := 0#8
  reg c1 : BitVec 8 := 0#8
  reg c2 : BitVec 8 := 0#8
  reg c3 : BitVec 8 := 0#8
  reg c4 : BitVec 8 := 0#8
  let s0 := go &&& (sel == 0)
  let s1 := go &&& (sel == 1)
  let s2 := go &&& (sel == 2)
  let s3 := go &&& (sel == 3)
  let s4 := go &&& (sel == 4)
  rule ld0 when s0 &&& (op == 0) => c0 <~ d
  rule inc0 when s0 &&& (op == 1) => c0 <~ c0 + 1
  rule dec0 when s0 &&& ((op == 2) &&& (c0 != 0)) => c0 <~ c0 - 1
  rule clr0 when s0 &&& (op == 3) => c0 <~ 0
  rule ld1 when s1 &&& (op == 0) => c1 <~ d
  rule inc1 when s1 &&& (op == 1) => c1 <~ c1 + 1
  rule dec1 when s1 &&& ((op == 2) &&& (c1 != 0)) => c1 <~ c1 - 1
  rule clr1 when s1 &&& (op == 3) => c1 <~ 0
  rule ld2 when s2 &&& (op == 0) => c2 <~ d
  rule inc2 when s2 &&& (op == 1) => c2 <~ c2 + 1
  rule dec2 when s2 &&& ((op == 2) &&& (c2 != 0)) => c2 <~ c2 - 1
  rule clr2 when s2 &&& (op == 3) => c2 <~ 0
  rule ld3 when s3 &&& (op == 0) => c3 <~ d
  rule inc3 when s3 &&& (op == 1) => c3 <~ c3 + 1
  rule dec3 when s3 &&& ((op == 2) &&& (c3 != 0)) => c3 <~ c3 - 1
  rule clr3 when s3 &&& (op == 3) => c3 <~ 0
  rule ld4 when s4 &&& (op == 0) => c4 <~ d
  rule inc4 when s4 &&& (op == 1) => c4 <~ c4 + 1
  rule dec4 when s4 &&& ((op == 2) &&& (c4 != 0)) => c4 <~ c4 - 1
  rule clr4 when s4 &&& (op == 3) => c4 <~ 0
  schedule [ld0, inc0, dec0, clr0, ld1, inc1, dec1, clr1, ld2, inc2, dec2, clr2, ld3, inc3, dec3, clr3, ld4, inc4, dec4, clr4]
  return c0 ++ c1 ++ c2 ++ c3 ++ c4

theorem ctl20_rules : ctl20.sys.sched.length = 20 := rfl

#gaa_assert_axioms ctl20.eq_toSignal ctl20.T4

end Tests.Gaa.RulesDo20
