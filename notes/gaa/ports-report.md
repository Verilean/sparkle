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

## T4P: circuit generator and general T4 for port-annotated rules

Branch `kjob/gaa-t4p` (from `feat/gaa-core` 5fec5381). No `sorry`, no `native_decide` (grepped in the new files), no edit of `Sparkle/Compiler/Elab.lean`, no `Fifo*` file.

### Choice: (b), a separate `gaa_circuitP` sharing the emitter
- `gaa_circuitP f (x y …) := sys` with `sys : SysP Γ Δ w` (`Sparkle/Gaa/GenPCmd.lean`). The expression emitter `genE`/`genB` of `GenCmd.lean` is now one function for both commands: it accepts `E` and `EP` constructors (matched by name) and takes a register-read callback (`rdE` for `gaa_circuit`; port 1 reads become the per-rule view lets in `gaa_circuitP`). `gaa_circuit` calls it with `rdE`, so its output is the same text.
- Why not (a) (`gaa_circuit` takes `SysP`, `Sys` via `lift0`): the old systems would then be emitted from the ported shape (log chain, view lets), so every old U1 result (GCD takes 6 to 8 min, pair is already open) would have to be re-derived on a different emitted shape, with a risk to results that pass now. (b) keeps them unchanged and the new command is only the part that differs (views, fire, bypass chains).
- Link to the old theorem by `lift0`/Compat (`GenPT4.lean`): `Sys.T4_via_lift0`: from `sys.lift0.T4 x o` it derives the four clauses of the stage (a) `Sys.T4` (state 0, step by `cycle`, hold when `fired = []`, output) for the register trace of the lifted circuit, using `Compat`. `Sys.state_lift0`: the lifted circuit and `Sys.toSignal` have the same register trace.

### Statement (quoted, `Sparkle/Gaa/GenP.lean`, `GenPT4.lean`)
```lean
def SysP.T4 {w : Nat} (sys : SysP Γ Δ w) (x : ∀ j : Fin Δ.length, SigW (Δ.get j))
    (o : SigW w) : Prop :=
  sys.state x 0 = sys.init ∧
  (∀ t, sys.state x (t + 1) = cycleP sys.sched (sys.state x t) (inAt x t)) ∧
  (∀ t, o.val t = sys.out.denote (sys.state x t) (inAt x t))

theorem SysP.T4_toSignal {w : Nat} (sys : SysP Γ Δ w)
    (x : ∀ j : Fin Δ.length, SigW (Δ.get j)) : sys.T4 x (sys.toSignal x)
```
`sys.state x t` is `fun i => (projT Γ i (Signal.loop (sys.body x))).val t`: the register tuple of the generated loop. The return expression is a stage (a) `E` on the cycle-start state and that cycle's input (frozen output observation).

### Circuit (`SysP.toSignal`)
- Per rule `k` an entry `(rule, fire, val)`; `val i` = the right-hand side written to `i`, in the view of rule `k`.
- View of rule `k`: port 0 = the register; port 1 = bypass chain over the earlier entries writing `i` at port 0 (`mux fire val`, latest wins as in the log).
- `fire_k = guard_k(view_k) ∧ ⋀ {¬fire_q | q earlier, conflictP q k}`. `conflictP` is the §4 port-check table as a relation of two rules (`r0`: earlier W0/W1; `r1`: earlier W1; `w0`: earlier R1/W0/W1; `w1`: earlier W1). The log flags R1/W0/W1 are not separate signals: each is the OR of the fire signals of earlier rules with that footprint; `check_eq` proves `RuleP.check L = ⋀ ¬(fire_q ∧ conflictP q r)` from the flag relation. w0/w1 are mux chains with the value; no separate valid bit is needed (the validity is the OR of fires).
- Commit: `w1 ?? w0 ?? register` = two mux chains over all entries (`nextP`).
- Proof: `Rel t P L` (entries `P` realise log `L` at cycle `t`: chains = `getD` of the log value, flags = ORs of fires) holds for the empty visit and is preserved by each rule (`Rel.step`); so `nextP_val : (nextP …).val t = cycleP … i`; then the loop iterate as in the stage (a) T4. `EP.sig_val`/`EP.sigB_val` are the `EP` versions of the `E` lemmas (copied proof, the type differs).

### Axioms (assert output, build log of `Tests.Gaa.GenPAxioms`, `GenVedPFwd`, `GenVedPOw`)
```
gaa_assert_axioms: SysP.T4_toSignal ok, axioms: [propext, Classical.choice, Quot.sound]
gaa_assert_axioms: SysP.T4_of_eq ok, … Sys.T4_via_lift0 ok, … Sys.state_lift0 ok, … EP.sig_val, EP.sigB_val, nextP_val, entsP_rel, Rel.step, check_eq: all ok, same axioms
gaa_assert_axioms: fwdSig.eq_toSignal / fwdSig.T4 / fwdSig.ved_u1 / Tests.Gaa.GenVedPFwd.fwd_endpoint ok, axioms: [propext, Classical.choice, Quot.sound]
gaa_assert_axioms: owSig.eq_toSignal / owSig.T4 / owSig.ved_u1 / Tests.Gaa.GenVedPOw.ow_endpoint ok, axioms: [propext, Classical.choice, Quot.sound]
```
`gaa_circuitP` input controls (`GenPAxioms.lean`, `#guard_msgs`): a `Nat` term and a wrong number of input names are refused with exact errors.

### Examples (`Sparkle/Gaa/GenPExamples.lean`, all by `gaa_circuitP`)
| design | synth | JIT vs `cycleP` (64 cycles) | `#verify_elab_deep` + `#ved_u1_deep` | module time |
|---|---|---|---|---|
| fwd: `x,y` 4-bit, input `k`; `a: x := x@0+1 @0`; `b: when x@1 == k => y := x@1 @0`; out `x++y` | ok | pass; 34 cycles with the forwarded guard firing (two rules), 34 cycles where `cycleP` differs from the stage (a) `cycle` of the erased rules | PROVEN, "VED U1 OK" | 7.7 s |
| ow: `x` 4-bit, inputs `ea eb`; `a: ea => x := x@0+1 @0`; `b: eb => x := x@1 + x@1 @1`; out `x` | ok | pass; 23 cycles with W0 and W1 on one register (x := 2(x+1)), 23 differing from the erased cycle | PROVEN, "VED U1 OK" | 7.6 s |

Endpoint theorems `fwd_endpoint`, `ow_endpoint` : `(∀ inputs, SysP.T4 sys … (sig …)) ∧ U1Stmt sig.ved_contract sig.ved_mod sig`. U1 closed on the first attempt for both; no budget was raised and the emitted shape was not changed after the first try. In fwd the stimulus offers `k = x+1` in half of the cycles (model-driven), so the forwarded guard fires; the hardware output matches the `cycleP` iterate in every cycle and the iterate differs from the no-port semantics in the counted cycles.

### Old results (re-run after the emitter change)
Unchanged and passing: counter, GCD (U1 357 s), mf (U1 ok), pair (`#verify_elab_deep` and `T4` only, as before), `GenCmdTest` controls, `AxiomCheckTest`, Inv, Ports tests; old JIT exe `gaa-gen-jit-test` ALL PASS (pair 19, mf 11 two-fire cycles). Pair `#ved_u1_deep` is still not proved (open since unit A).

### Commands (exit code, count line)
| command | exit | result |
|---|---|---|
| `kjob lake build Sparkle.Gaa.GenP` | 0 | Build completed successfully (225 jobs). |
| `kjob lake build Sparkle.Gaa.GenPT4` (final) | 0 | Build completed successfully (235 jobs). |
| `kjob lake build Sparkle.Gaa.GenCmd Sparkle.Gaa.GenExamples Tests.Gaa.GenCmdTest` | 0 | Build completed successfully (239 jobs). |
| `kjob lake build Sparkle.Gaa.GenPExamples` | 0 | Build completed successfully (241 jobs). |
| `kjob lake build Tests.Gaa.GenVedPFwd Tests.Gaa.GenVedPOw` | 0 | Build completed successfully (359 jobs). 2 min 38 s with the VED dependency chain |
| `kjob lake build Tests.Gaa.GenPAxioms Tests.Gaa.GenPJitTest` | 0 | Build completed successfully (255 jobs). |
| `kjob lake exe gaa-genp-jit-test` | 0 | ALL PASS (fwd 64/34/34, ow 64/23/23) |
| CI list: all GAA modules incl. the new ones (`Sparkle.Gaa.GenP … Tests.Gaa.GenPJitTest`, old counter/GCD/mf/pair, Inv, Ports) | 0 | Build completed successfully (391 jobs). 6 min 14 s |
| `kjob lake exe gaa-gen-jit-test` | 0 | ALL PASS |

CI: `.github/workflows/build.yml` GAA build step extended with the new modules, a new step runs `lake exe gaa-genp-jit-test`. `lakefile.lean`: new modules in lib `Sparkle.Gaa.Gen` and `Tests.Gaa.GenVed`, lib `Tests.Gaa.GenPJitTest`, exe `gaa-genp-jit-test`. The CI run itself was not executed here.

### Not done
- FIFO circuit, events/conservation, baselines and measurements (after gaa-fifo).
- Compat for the circuit is shown at the statement level (`Sys.T4_via_lift0`, `Sys.state_lift0`); the emitted text of `gaa_circuit` was not diffed against the pre-refactor text (the `rfl` theorems and the unchanged U1 results are the evidence).
- Port reads in the return expression (refused by type, as frozen); methods; reset in the middle of a run.
- U1 for the pair design (open since unit A); no new design larger than the two examples was tried, so the U1 cost of larger ported systems is not measured.
