# GAA unit D (core): port semantics, T1P, T2P, T3P, Compat — report

Issue: sparkle-gaa-ports. Branch kjob/gaa-ports (started at b7022b37). The specification
`notes/gaa/ports-design.md` §2-§6 is implemented as written. No deviation.

## Files
- `Sparkle/Gaa/Ports.lean`: `Port`, `EP` (with `regAt`), `RuleP`, `RuleP.ofList`, `erase`, `lift0`
  (`E.lift0`, `Rule.lift0`), footprints `rd p` / `wr p` (abbrevs `r0 r1 w0 w1`), `Log`
  (`R1 : Bool`, `w0 w1 : Option` per register), `view`, `check`, `fires`, `upd`, `runLog`,
  `firedFrom`, `firedP`, `cycleP`.
- `Sparkle/Gaa/PortsTheorems.lean`: the theorems below.
- `Tests/Gaa/PortsTest.lean`: the §6 controls and `#print axioms`.
- `lakefile.lean`: the two modules added to the roots of the `Sparkle.Gaa` lib, the test to the
  roots of the `Tests.Gaa.CoreTest` lib. Core, Theorems, Lower*, Examples are unchanged.

## Theorem statements
```lean
theorem T1P (sched : List (RuleP Γ Δ)) (s : St Γ) (x : In Δ) :
    cycleP sched s x = serial x ((firedP sched s x).map RuleP.erase) s

theorem visit_steps (rules : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    ∀ (l : List (RuleP Γ Δ)) (L : Log Γ) (t : St Γ),
      (∀ r ∈ l, r.erase ∈ rules) → (∀ i, t i = L.commit s i) →
      serial x ((firedFrom s x L l).map RuleP.erase) t = (runLog s x L l).commit s ∧
      Steps rules x t ((firedFrom s x L l).map RuleP.erase) ((runLog s x L l).commit s)
-- prefix invariant (i) t = commit L; (ii) view_agree/guardV_erase/body_erase: a rule that passes
-- `check` has a view equal to the serial state on every register it reads (RuleP.view_agree)

theorem T2P (rules : List (Rule Γ Δ)) (sched : List (RuleP Γ Δ))
    (hsub : ∀ r ∈ sched, r.erase ∈ rules) (s : St Γ) (x : In Δ) :
    Steps rules x s ((firedP sched s x).map RuleP.erase) (cycleP sched s x)

theorem T3P (rules : List (Rule Γ Δ)) (sched : List (RuleP Γ Δ))
    (hsub : ∀ r ∈ sched, r.erase ∈ rules) (Inv : St Γ → Prop)
    (hinv : ∀ r ∈ rules, ∀ (s : St Γ) (x : In Δ), Inv s → r.guardV s x = true → Inv (r.body s x))
    (s : St Γ) (x : In Δ) : Inv s → Inv (cycleP sched s x)

theorem Compat (sched : List (Rule Γ Δ)) (s : St Γ) (x : In Δ) :
    firedP (sched.map Rule.lift0) s x = (fired sched s x).map Rule.lift0 ∧
    cycleP (sched.map Rule.lift0) s x = cycle sched s x
-- also compat_fired, compat_cycle separately

theorem erase_lift0 (r : Rule Γ Δ) : r.lift0.erase = r
```
In `visit_steps` the prefix invariant is the hypothesis `∀ i, t i = L.commit s i`, carried through
each fired rule. Each step of `Steps` is the stage (a) `run` of an erased rule whose guard holds at
its own prefix state `t`, not at the cycle start (`RuleP.guardV_erase`). The check is used only for
fired rules (`view_agree` takes `r.check L = true`).

## Axioms
`#print axioms` (in `Tests/Gaa/PortsTest.lean`) for T1P, T2P, T3P, Compat, erase_lift0, visit_steps:
`[propext, Quot.sound]` each. No `sorry`, no `native_decide` (grepped).

## Controls (all `example ... := by decide +kernel`, x = y = z = 0, result: pass)
| Control | Result |
|---|---|
| port-0 snapshot | fired 1, (x,y,z) = (1,0,0) = serial [a]; serial a;b = y=1 shown as not claimed |
| forwarded value | fired 2, (1,1,0) = serial a;b |
| forwarded guard | fired 2, (1,2,0); stage (a) `fired` of the erased rules fires 1 |
| unfired earlier write | fired 1 (b), (0,0,0); `w0 X = none`, `R1 X = false` after [a]; start x=9 gives y=9 |
| ordered multiple writes | fired 2, x=2 |
| wrong order refused | fired 1, x=1 |
| two port-0 writes | fired 1, x=1 |
| port-0 write after port-1 read | fired 1, (0,0,0); `R1 X = true` after [a] |
| reverse dependency | a sees x=0 (y=0); from x=4, y=4 and b blocked (x=4) |
| T1P non-commutation | fired 2, (1,0,0) = serial a;b |
| read1 after W1 | fired 1, (1,0,0) |
| read0 after W1 | fired 1, (1,0,0) |
| two W1 | fired 1, x=1 |
| failed check leaves no log | fired 2 (a, c), (1,0,2); `w0 Z = none` after [a, b] |
| own write invisible | (1,0,0): y = old x; from x=5: (6,5,0) |
| mixed ports in one rule | fired 1, (5,0,0); [b] alone from x=3 gives y=6 |
| output observation time | `ret` = 0 at t=0, 1 at t=1; the port-1 view of x in cycle 0 is 1 |
| compat | never-fire system a,b,c lifted: same state and fired count; stage (a) counter (6 start/input cases incl. wraparound) and GCD (6 cases incl. load) from `Examples.lean` lifted: same fired count and state; the theorem `Compat` instantiated on counter and GCD |

## Build commands
```
kjob lake build Sparkle.Gaa.Core Sparkle.Gaa.Theorems Sparkle.Gaa.Ports Sparkle.Gaa.PortsTheorems Tests.Gaa.PortsTest Tests.Gaa.CoreTest
```
Exit code 0; last line `Build completed successfully (15 jobs).` Coordinator: add this to the CI
step list (no CI step was added here).

## Deviations from the frozen specification
None. All statements were provable as written. Notes:
- The prefix invariant (i) needs only the W1 test of the table (a port-0 write needs no earlier
  W1); the R1 and W0 entries matter for the hardware refusal, not for T1P. They are kept as frozen.
- `RuleP.ofList` (first write wins, as `Rule.ofList`) was added to build rules.
- The managerctl call at start (`show sparkle-gaa-ports`) timed out; no plan state was recorded
  from this session.

## What the generator (unit A) needs from this API
- Flag chain per register `i`: visiting the schedule in order, state `(R1, w0, w1)` starts at
  `(false, none, none)`; a fired rule `r` sets `R1 |= r.r1 i`, `w0 := value` if `r.w0 i`,
  `w1 := value` if `r.w1 i` (`RuleP.upd`). Flags `W0 = w0.isSome`, `W1 = w1.isSome`. Fire signal of
  rule `r` = guard (in the view) ∧ `RuleP.check`; a non-fired rule passes the chain through.
  Static footprints come from `RuleP.rd p i` / `RuleP.wr p i`.
- Bypass mux per port-1 read: `Log.view1`, `view p1 i = if W0 i then w0 i else s i` where the log is
  the one before this rule; port 0 reads `s i`. Guard and every right-hand side use this view.
- Register next value: `Log.commit`, `w1 ?? w0 ?? s i` after the last rule. Rule semantics to
  match: `runLog`, `firedFrom`; the theorems T1P/T2P/T3P/Compat are stated on `firedP`/`cycleP`.
- Not done here: T4P, the generator, the FIFO.
