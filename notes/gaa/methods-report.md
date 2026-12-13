# GAA unit E (core): flattened methods, FIFO template, two-stage pipeline — report

Issue sparkle-gaa-methods. Branch kjob/gaa-methods, started at feat/gaa-core 2297e8f3 (frozen
`notes/gaa/methods-design.md`, not edited). No `sorry`, no `native_decide`, no `bv_decide` in any new file
(grepped); finite BitVec facts use `decide +kernel`. `Elab.lean` is not edited; no `Tests.Ved.*` is
built. Not pushed; no state change of the Issue.

**Result.** Everything in the brief is implemented and checked, **except the returned-IR U1 endpoint
(§6.6)**, which does not close. Cause and measurements in "U1" below. The statement of the endpoint
theorem is written (`Tests/Gaa/MethodsVedPipe.lean`, `pipe_endpoint`) and kept out of CI.

## Files

New (all prefixed `Methods`; lakefile libs `Sparkle.Gaa` (core), `Sparkle.Gaa.MethodsGen` (generated
circuits), `Tests.Gaa.CoreTest`, `Tests.Gaa.MethodsAxioms`, `Tests.Gaa.MethodsJitTest`,
`Tests.Gaa.MethodsVed`; CI: two new steps in `.github/workflows/build.yml`):

| file | content |
|---|---|
| `Sparkle/Gaa/Methods.lean` | templates, instances, `EC` / `ACall` / `RuleC`, the direct semantics, `flatten`, refusals, call-site and template checks |
| `Sparkle/Gaa/MethodsTheorems.lean` | substitution, FL1 (i)-(iv), visit-level corollary, FL2, `flattenOut_denote` |
| `Sparkle/Gaa/MethodsContext.lean` | a call in any calling context (generic, any template) |
| `Sparkle/Gaa/MethodsFifo.lean` | FIFO template; single-instance flattening = `Fifo.fifoSched`; call builders |
| `Sparkle/Gaa/MethodsFifoLemmas.lean` | local method lemmas of the FIFO: instance level and in context |
| `Sparkle/Gaa/MethodsPipe.lean` | the pipeline as `RuleC` values, the flattened rules written out and proved equal to `flatten` |
| `Sparkle/Gaa/MethodsPipeTheorems.lean` | the pipeline at the `cycleP` level: fired list, next state, events, readiness, conservation, bounds |
| `Sparkle/Gaa/MethodsPipeLocal.lean` | the local lemmas instantiated on `stage1` |
| `Sparkle/Gaa/MethodsPipeCircuit.lean` | the same on any `x`, `o` with `SysP.T4 sys x o` (decoding the returned vector) |
| `Sparkle/Gaa/MethodsPipeGen.lean` | `gaa_circuitP pipeSig`, `pipeSig0` (all ports at 0), theorems on `pipeSig` |
| `Tests/Gaa/MethodsRefuse.lean`, `MethodsTest.lean` | refusals and semantic controls, pipeline controls |
| `Tests/Gaa/MethodsAxioms.lean` | `#gaa_assert_axioms` on every main and generated theorem |
| `Tests/Gaa/MethodsJitTest.lean`, `Tests/Drivers/GaaMethodsJitTestMain.lean` | JIT exe `gaa-methods-jit-test` |
| `Tests/Gaa/MethodsVedPipe.lean` | the U1 attempt (lib `Tests.Gaa.MethodsVed`, not in CI) |

## Definitions (Methods.lean), in short

* `Ren ΓT Γ`: a renaming of the template registers into the design registers, widths preserved;
  `Ren.view` reads an instance out of a design view. `VMeth` (guard, body, parameters, result width) and
  `AMeth` (guard, writes `(register, port, rhs)`, parameters) over the template registers, with port
  annotated expressions `EP`. `Template`, `Inst`, `Design.ofInsts` (callee tables, `owned` registers).
* `EC Γ Δ w`: `EP` plus two constructors: `vcall ce args` (value call; `ce` is the callee: instance,
  method, renaming, method) and `vvalid ce args` (`f.first.valid`, the guard as a value).
  `ACall`: a top-level action call; `RuleC D Δ`: own guard, own writes (≤ 1 per register by typing),
  the list of action calls. An action call cannot be written inside an expression or an `if` at this
  level (see Deviations 1).
* Call-by-substitution: `EP.inst ρ σ` substitutes the parameters and renames the registers.
  `EC.val` (the substituted term), `EC.gds` (the guards of the calls after substitution; the calls in
  an unused argument vanish with it, those in an untaken `mux` branch stay).
* **Direct semantics** (not through `flatten`): `EC.denote` (call-by-value: arguments evaluated in the
  caller's view, then the body), `EC.cg` (the call guards, evaluated directly), `ACall.ok`, `ACall.wv`,
  `RuleC.guardV` (own guard ∧ every call guard), `RuleC.check` and `RuleC.rd/wr` (footprints on the
  substituted, renamed terms), `RuleC.upd` (all writes commit together, every rhs reads the same view),
  `runLogC`, `firedC`, `cycleC`.
* `RuleC.flatten : RuleC D Δ → Except FlattenError (RuleP Γ Δ)`; `flattenAll`; `flattenOk rc := rc.toP`
  (the payload when `flatten rc = .ok _`, `flatten_eq_ok`); `flattenOut D o` for `return`.

## Statements (as in the Lean files)

```lean
-- substitution (MethodsTheorems.lean)
theorem EP.inst_denote (ρ : Ren ΓT Γ) (σ : ∀ j : Fin Pr.length, EP Γ Δ (Pr.get j)) (v : Port → St Γ)
    (x : In Δ) (e : EP ΓT Pr w) :
    (e.inst ρ σ).denote v x = e.denote (ρ.view v) (fun j => (σ j).denote v x)
theorem EC.val_denote (v) (x) (e : EC Γ Δ w) : e.val.denote v x = e.denote v x
theorem EC.gds_cg (v) (x) (e : EC Γ Δ w) : (∀ g ∈ e.gds, g.denote v x = 1#1) ↔ e.cg v x = true

-- FL1, per step
theorem FL1 {rc : RuleC D Δ} {r : RuleP Γ Δ} (h : rc.flatten = .ok r) (L : Log Γ) (s : St Γ) (x : In Δ) :
    (∀ p i, r.rd p i = rc.rd p i ∧ r.wr p i = rc.wr p i) ∧
    r.check L = rc.check L ∧ r.fires L s x = rc.fires L s x ∧ r.upd L s x = rc.upd L s x

-- visit-level corollary (induction over the schedule)
theorem flatten_visit {sched : List (RuleC D Δ)} {rs : List (RuleP Γ Δ)}
    (h : flattenAll sched = .ok rs) (s : St Γ) (x : In Δ) :
    cycleP rs s x = cycleC sched s x ∧ firedP rs s x = (firedC sched s x).map flattenOk
theorem flattenAll_ok (h : flattenAll sched = .ok rs) :
    rs = sched.map flattenOk ∧ ∀ rc ∈ sched, rc.refusal = none
theorem flatten_runLog (h : flattenAll sched = .ok rs) (s) (x) (L : Log Γ) :
    runLog s x L rs = runLogC s x L sched

-- FL2 (atomicity)
theorem FL2_abort (h : rc.flatten = .ok r) (L) (s) (x) (hc : rc.callsOk (L.view s) x = false) :
    r.fires L s x = false ∧ runLog s x L [r] = L ∧ firedFrom s x L [r] = [] ∧
      (runLog s x L [r]).commit s = L.commit s
theorem FL2_commit (h : rc.flatten = .ok r) (L) (s) (x) (hf : r.fires L s x = true) :
    runLog s x L [r] = rc.upd L s x ∧
      ∀ i p (b : BitVec (Γ.get i)), (p, b) ∈ rc.wv (L.view s) x i →
        (p = .p0 → (rc.upd L s x).w0 i = some b) ∧ (p = .p1 → (rc.upd L s x).w1 i = some b)
-- also FL2_abort_call (one false action-call guard) and FL2_abort_guard (a false value-call guard)

-- the returned value method
theorem flattenOut_denote (h : flattenOut D o = .ok e) (s) (x) : e.denote s x = o.denote (fun _ => s) x
```

FL1 is proved against the directly defined `RuleC` semantics: `flatten` builds `RuleC.toP` (the guard
is `andAll rc.gds`, the writes are the head of `rc.wl i`), and the proof uses that, when nothing is
refused, `rc.wl i` has at most one element (`RuleC.wl_length_le`), the substitution lemma, and
`EC.gds_cg` (the collected guards hold iff the directly evaluated call guards hold). `RuleC.run` is not
defined as `RuleP.run ∘ flatten`.

### Local method lemmas (MethodsFifoLemmas.lean, MethodsContext.lean)

Instance level, on the template's own writes (`enqM.writes`, `deqM.writes`, `firstM.body`):
`enq_guard_iff : … = 1#1 ↔ cc t ≠ 4#3`, `enq_local : Inv t → cc t ≠ 4#3 → queue (nextG false true a t) =
queue t ++ [a] ∧ Inv (…) ∧ (queue t).length < 4`, `deq_local : … queue (nextG true false 0#32 t) =
(queue t).tail ∧ … ∧ queue t ≠ []`, `first_guard_iff`, `first_body`, `first_local : (queue t).head? =
some (firstVal t)`, `full_body`.

In any calling context (`rc : RuleC D Δ`, `L`, `s`, `x`; prefix state `T = L.commit s`, instance state
`ρ.iview T`):

```lean
theorem enq_in_context (hr : rc.refusal = none) (hf : rc.fires L s x = true)
    {ρ : Ren G Γ} {e : EC Γ Δ 32} (ha : callEnq n j ρ e ∈ rc.calls)
    (hH : rc.wl (ρ.f H) = []) (hI : Inv (ρ.iview (L.commit s))) :
    cc (ρ.iview (L.commit s)) ≠ 4#3 ∧ (Fifo.queue (ρ.iview (L.commit s))).length < 4 ∧
      Fifo.queue (ρ.iview ((rc.upd L s x).commit s)) =
        Fifo.queue (ρ.iview (L.commit s)) ++ [e.denote (L.view s) x] ∧
      Inv (ρ.iview ((rc.upd L s x).commit s))
```

`deq_in_context` (hyps: the four data registers unwritten by others) gives "not empty" and
`queue' = (queue).tail`; `first_in_context` (hyp: the rule's footprint contains the registers `first`
reads at port 0; true whenever the call occurs) gives value = `firstVal`, `cg ↔ queue ≠ []`, and
`head? = some value`. The hypotheses are exactly those of §6.3: the representation invariant of the
instance (`count ≤ 4`) on the prefix state, the prefix log `L` (through `T`), `rc` not refused, `rc`
fires (guard and port check). The "not full" of `enq` is a statement about the **prefix queue**, the
one the rule's port-1 view sees (after an earlier `deq` of the cycle), not the cycle-start queue. The
generic part (`MethodsContext.lean`: `call_guard_iview`, `call_write_iview`, `call_unwritten_iview`)
holds for any template. `MethodsPipeLocal.lean` instantiates them on `stage1` (the hypotheses are
discharged by `rfl` / `decide +kernel`): after `output`, `f2` gets `g (head f1)` appended and `f1` loses
its head.

### Pipeline (MethodsPipeTheorems.lean, MethodsPipeCircuit.lean, MethodsPipeGen.lean)

Schedule `[output, stage1, input]`; `g v = v * 3 + 7`. On `cycleP sched s x` (event conditions `oF sF iF`
from the cycle-start state):

```lean
theorem firedP_sched : firedP sched s x =
    (if oF s x then [rO] else []) ++ (if sF s x then [rS] else []) ++ (if iF s x then [rI] else [])
theorem rS_check_L1 : rS.check (L1 s x) = true        -- the port check of stage1 passes after output
theorem rI_check_L2 : rI.check (L2 s x) = true        -- and that of input after output, stage1
theorem cycleP_sched : cycleP sched s x = nextP s x   -- both FIFOs: nextG (optional deq) (optional enq)
theorem stage1_ready (h : Inv s) : rS ∈ firedP sched s x ↔
    q1 s ≠ [] ∧ (if oF s x then (q2 s).tail else q2 s).length < 4
theorem conservation (h : IsTraceP st inp) (t : Nat) :
    (accepted st inp t).map gFun = emitted st inp t ++ q2 (st t) ++ (q1 (st t)).map gFun
theorem bounds (h : IsTraceP st inp) (t : Nat) : (q1 (st t)).length ≤ 4 ∧ (q2 (st t)).length ≤ 4
```

`stage1_ready` is the corollary for the fixed schedule: the check passes whenever the guard holds
(`rS_check_L1`, `rI_check_L2` are theorems, not assumptions), then readiness is the two FIFO conditions
only. `IsTraceP`: `st 0 = init`, `st (t+1) = cycleP sched (st t) (inp t)` (initial empty state; lists over
cycles `< t`; queues at state `t`). Conservation is a safety statement; eventual delivery is not claimed.

On the generated circuit (`pipeSig`, from `gaa_circuitP pipeSig (inValid inData outReady) := sys`; the
returned vector is `in_ok ++ out_ok ++ out_data ++ out_valid`, 35 bits): with `pipeIns iv id rdy` the
port tuple and `pipeSig.T4 iv id rdy : SysP.T4 sys _ (pipeSig iv id rdy)`,

```lean
theorem pipeSig_events : (inOkOf ((pipeSig iv id rdy).val t) = true ↔ rI ∈ firedP sched (sys.state x t) (inAt x t)) ∧
                         (outOkOf (…) = true ↔ rO ∈ firedP sched (sys.state x t) (inAt x t))
theorem pipeSig_stage1 : rS ∈ firedP sched (sys.state x t) (inAt x t) ↔ q1 (sys.state x t) ≠ [] ∧
    (if oF … then (q2 …).tail else q2 …).length < 4
theorem pipeSig_conservation : (acceptedC x o t).map gFun = emittedC o t ++ q2 (sys.state x t) ++
    (q1 (sys.state x t)).map gFun        -- emittedC = out_data at the out_ok cycles < t
theorem pipeSig_bounds : (q1 (sys.state x t)).length ≤ 4 ∧ (q2 (sys.state x t)).length ≤ 4
```

(`circuit_events`, `circuit_stage1`, `circuit_conservation`, `circuit_bounds` state them for any
`x`, `o` with `SysP.T4 sys x o`.) The rules the circuit is made from are the written-out `rO rS rI`;
`flatten_sched : flattenAll schedC = .ok sched` proves that `flatten` returns them (`rfl` on the guard and
on each of the twelve registers), `flatten_out : flattenOut design outC = .ok outE`.

## Assertion output (`Tests/Gaa/MethodsAxioms.lean`, 79 theorems; the build fails on any other axiom)

```
[propext, Quot.sound]:
  EP.inst_denote EC.val_denote EC.gds_cg ACall.gds_ok ACall.wv_wl RuleC.wv_wl RuleC.gds_iff
  RuleC.wl_length_le RuleC.toP_rd RuleC.toP_wr RuleC.toP_check RuleC.toP_guardV RuleC.toP_fires
  RuleC.toP_upd FL1 flattenAll_ok runLog_flatten firedFrom_flatten flatten_visit flatten_runLog
  FL2_abort FL2_abort_guard FL2_commit flattenOut_denote call_guard call_view_agree commit_upd_none
  commit_upd_single call_write_value call_guard_iview call_write_iview call_unwritten_iview
  FifoT.deq_flatten FifoT.enq_flatten FifoT.sched_flatten FifoT.queueG_step FifoT.queue_nextG
  FifoT.inv_nextG FifoT.enq_local FifoT.deq_local FifoT.first_local FifoT.enq_guard_iff
  FifoT.deq_guard_iff FifoT.first_guard_iff FifoT.first_body FifoT.full_body FifoT.enq_in_context
  FifoT.deq_in_context FifoT.first_in_context Pipe.flatten_sched Pipe.flatten_out Pipe.cycleP_sched
  Pipe.firedP_sched Pipe.events_fired Pipe.stage1_ready Pipe.input_ready Pipe.inv_cycle
  Pipe.conservation Pipe.bounds Pipe.rS_check_L1 Pipe.rI_check_L2 Pipe.q1_cycle Pipe.q2_cycle
  Pipe.out_spec
[propext]:  RuleC.flatten_eq_ok RuleC.flatten_ok_iff
[propext, Classical.choice, Quot.sound]:   (the generated circuits and what is built on T4P)
  FL2_abort_call Pipe.pipeSig.eq_toSignal Pipe.pipeSig.T4 Pipe.pipeSig0.eq_toSignal Pipe.pipeSig0.T4
  Pipe.circuit_events Pipe.circuit_stage1 Pipe.circuit_conservation Pipe.circuit_bounds
  Pipe.pipeSig_events Pipe.pipeSig_stage1 Pipe.pipeSig_conservation Pipe.pipeSig_bounds
```

(Format of the real output: `gaa_assert_axioms: Sparkle.Gaa.Methods.FL1 ok, axioms: [propext, Quot.sound]`;
grouped here by axiom set. `Tests/Gaa/MethodsTest.lean` repeats the pipeline ones.)

## Controls

Refusals (`Tests/Gaa/MethodsRefuse.lean`; test design: two caller registers, an instance `aux` of a
template without registers, two FIFO instances `f`, `g`). Each refusal is an `Except.error` with its own
message (`FlattenError.msg`; `#guard (allErrors.map FlattenError.msg).Nodup` over 17 errors) and has a
control that is accepted:

| §4 case | where | error | accepted control |
|---|---|---|---|
| same method twice in a rule (action; also value) | `flatten` | `sameMethodTwice` | `f.enq` + `g.enq`, `f.deq` + `g.deq`, `f.first` + `g.first` |
| two calls writing one register (`enq` and `deq`) | `flatten` | `callsWriteSameRegister 3` | `f.enq` + `g.deq` |
| caller and callee writing one register | `flatten` | `callerCalleeWriteSameRegister 3` | caller writes its own `x` |
| direct write of an instance register | `flatten` | `directWrite 3` | |
| direct read (also through an argument) | `flatten` | `directRead 3` | read of the caller's own register |
| `return` through a value method reading port 1 (also through an argument) | `flattenOut` | `returnReadsPort1 0` | the same at port 0 |
| action call in `if`/`match` | `resolveCall` | `actionCallInBranch` | at top level (`.stmt`) |
| action call in an expression | `resolveCall` | `actionCallInExpr` | value call in an expression |
| method body calling a method | `Template.check` | `methodCallsMethod` | `Template.check tpl = none` |
| unknown instance / method, wrong arity / width | `resolveCall` | `unknownInstance`, `unknownMethod`, `wrongArity`, `wrongWidth` | |
| recursion between templates, an instance inside its own template | `checkTemplates` | `recursiveTemplate` | |
| (extra) nested template, not recursive; two instances on one register | `checkTemplates`, `checkDisjoint` | `nestedTemplate`, `instancesOverlap` | `f`, `g` disjoint |

Semantic controls (spec level, `#guard`; `example … := by decide +kernel` for the short ones; each also
compared with the direct visit `cycleC`):

* **unused argument vs untaken mux branch**: `k1 (x@0)` (ignores its argument) after an earlier rule
  wrote `x@0`: footprint has no read of `x`, the rule fires (2 fire, `y = 5`); `idm (x@0)` returns it: the
  port check fails (1 fires). A value call in an unused argument (`k1 (f.first)`, `f` empty) vanishes
  with it: fires; the same call in an untaken `mux` branch keeps its guard: does not fire with `f` empty,
  fires with `f` non-empty.
* **start view**: `stage1` with `f1 = [10, 11]`, `f2` empty: `q2 = [g 10]`, `q1 = [11]`; with `input`
  offering 77 at the same time: `q1 = [77]`, `q2 = [g 10]`. `rPeek` (`y := f.first; f.deq`): `y` is the old
  head. Local lemma `first_in_context` states the same.
* **two instances**: `f.enq 11; g.enq 22` fire in one cycle; the same method name on two instances.
* **false callee guard**: with `f` full the rule `x := x + 1; f.enq 9` holds `x`, `y`, `f` and `g`
  (also with `g` non-empty); with room it commits the caller's and the callee's writes together.
* **alpha-renaming**: `f`, `g` have the same register names and are placed on disjoint registers
  (`checkDisjoint = none`); the same instance twice is refused.
* **sharing**: `[consume, produce]` on one FIFO fire together when full (`firedP … = 2`, queue
  `[2,3,4,9]`), none with `deqReady` low.
* **pipeline** (`Tests/Gaa/MethodsTest.lean`): with both FIFOs full all three rules fire in one cycle
  (`[2,3,4,9]`, `[6,7,8,g 1]`); without `outReady` nothing fires; `return` on an empty FIFO has
  `valid = false`.
* **throughput** (spec level and from the circuit): sustained input and output, 16 cycles: `in_ok` every
  cycle, `out_ok` from cycle 2 on (14 outputs), data `g 1, g 2, …` in order; the all-port-0 pipeline
  (`sched0`, and the circuit `pipeSig0`) gives 7 outputs in 16 cycles (`out_ok` every second cycle).
* **back-pressure**: `outReady` low: `in_ok` high for 8 cycles (4 items in `f1`, 4 in `f2`), then low;
  queues `[5,6,7,8]`, `[g 1 .. g 4]`; with `outReady` raised at cycle 12 the accepted inputs resume.
* **conservation** on scripted and pseudo-random runs (every prefix of a 60-cycle random run), and the
  invariant `count ≤ 4`.
* **JIT exe** `gaa-methods-jit-test` (CI): the circuits `pipeSig` and `pipeSig0` run through the JIT
  against the `cycleP` iterate on 4 scripts each (40, 40, 40, 128 cycles; observations equal in every
  cycle), and the throughput / back-pressure / `out_valid` controls read off the circuit's own outputs.
  Output: `ALL PASS`.

## U1 (returned IR) — not closed

`Tests/Gaa/MethodsVedPipe.lean` = the `fwd` / `ow` pattern: `#verify_elab_deep pipeSig`, `#ved_u1_deep
pipeSig`, endpoint `pipe_endpoint : (∀ iv id rdy, SysP.T4 sys (…) (pipeSig iv id rdy)) ∧ U1Stmt
pipeSig.ved_contract pipeSig.ved_mod pipeSig`.

**What happens.** `#verify_elab_deep pipeSig` fails after about 5 min (323 s in the module): deterministic
timeouts at `whnf` / `isDefEq` / `synthesize pending MVars` at the 200 000-heartbeat limit of the stage
(and one at 1 600 000), so `pipeSig_deep…` and `pipeSig.ved_u1` are not produced and `#ved_u1_deep` has
nothing to start from (`Unknown constant pipeSig.ved_u1`). `eq_toSignal` and `T4` are fine.
`set_option maxHeartbeats 0` does not lift the stage limits; there is no global option for the `simp`
step limit (`set_option maxSteps` is "unknown option"). No budget was raised.

**Cause, in the emitted shape (measured).** It is the size of the emitted term, with no sharing:

| circuit (elaborated `def`, `Expr.sizeWithoutSharing`) | nodes | VED |
|---|---|---|
| `counter` 1 977, `ow` 2 175, `fwd` 3 690, `mf` 3 923, `pair` 4 834, `gcd` 5 216 | ≤ 5 216 | `#verify_elab_deep` ok; U1 ok for counter, gcd (357 s), mf, fwd, ow; **pair open since unit A** |
| the FIFO rules `Fifo.fifoSched` (6 registers, 2 rules) through `gaa_circuitP` | 44 736 | `#verify_elab_deep` fails: generated `_deep_trace` proof, `simp` "maximum number of steps exceeded" (1 600 000 heartbeats) |
| `pipeSig` (12 registers, 3 rules) | **254 640** | `#verify_elab_deep` fails (above) |

(The second row is `Fifo.fifoSched` itself, with output `Fifo.firstE`; it is not the pipeline, it shows
that one FIFO is already beyond the reach of the checker. It was run as a scratch probe and removed.)

The emitted text of `pipeSig` has 65 statements and 52 066 characters; per statement, 45 % of it is
the four data-register writes of `f2` in `stage1` (`gaa_val1_8 … 11`, 5.8 k characters each), another
28 % the next-value chains and the returned expression. Why they are large:
1. the argument of `f2.enq` (`g (f1.first)`: a 3-deep `mux` chain over `head`, 4 register reads,
   a multiply and an add, 4.3 k characters) and the slot computation are emitted again in **each of the
   four data registers** (`mux (slot == k) v d_k`); the emitter has no common-subexpression sharing, a
   write expression is a tree. The call-by-substitution is the same: the template writes each data
   register with its own copy of the parameter.
2. every 1-bit comparison used as a `mux` condition is emitted as `beq (mux (beq a b) 1 0) 1`
   (286 type ascriptions, 143 `Signal.pure` constants, 60 `beq`, 75 `mux`).
3. the proof is one `simp` script over the whole circuit (`Tools/VedU1Deep.lean`: "a circuit with many
   registers AND several inputs can exceed the default heartbeat budget of the checker").

The two largest circuits that close are about 50 times smaller. What would have to change is outside E:
sharing in `genE` (let-bound repeated subterms; the four data writes of a FIFO share `slot`, `v`),
direct Bool comparison for conditions, and a per-register / per-rule proof in DeepElab. The pipeline
itself needs no change for that: the `flatten` of the rules and `T4P` are independent of it.

## Commands (exit code, count line, time)

All with `kjob lake build` / `kjob lake exe` in the worktree; times are wall clock of the command
(node-local, dependencies already built by earlier runs unless noted).

| command | exit | count line / result | time |
|---|---|---|---|
| `kjob lake build Sparkle.Gaa.Methods Sparkle.Gaa.MethodsTheorems Sparkle.Gaa.MethodsContext Sparkle.Gaa.MethodsFifo Sparkle.Gaa.MethodsFifoLemmas Sparkle.Gaa.MethodsPipe Sparkle.Gaa.MethodsPipeTheorems Sparkle.Gaa.MethodsPipeLocal Sparkle.Gaa.MethodsPipeCircuit Sparkle.Gaa.MethodsPipeGen Tests.Gaa.MethodsRefuse Tests.Gaa.MethodsTest Tests.Gaa.MethodsAxioms Tests.Gaa.MethodsJitTest` (the CI step) | 0 | `Build completed successfully (275 jobs).` | 93 s |
| `kjob lake exe gaa-methods-jit-test` | 0 | `ALL PASS` | 23 s (incl. linking) |
| `kjob lake build Tests.Gaa.MethodsVedPipe` (not in CI) | 1 | `#verify_elab_deep` timeouts, see U1 | 342 s |
| `kjob lake build <the existing GAA CI list: Core … FifoTest>` (regression) | 0 | `Build completed successfully (397 jobs).` | 312 s |

Module times worth knowing: `Sparkle.Gaa.MethodsPipeGen` (two `gaa_circuitP`, each with
`set_option maxHeartbeats 4000000`) about 90 s; `cycleP_sched` (`maxHeartbeats 8000000`, 96 `rfl`
goals) 9 s. Earlier single-module builds of Methods, MethodsTheorems, MethodsFifo, MethodsPipe: 1-3 s.

## Deviations from the frozen specification

1. **Where the refusals are checked.** §3 says `flatten` fails exactly on the refusals of §4. In the
   typed core, `RuleC` is well typed by construction, so some §4 cases cannot be written as a `RuleC`:
   an action call in an `if` or in an expression, an unknown instance or method, a wrong number or width of
   arguments, a method body that calls a method, recursion. These are refused by the call-site and
   declaration checks a surface elaborator calls (`resolveCall`, `Template.check`, `checkTemplates`,
   `checkDisjoint`; all give `Except FlattenError`, or `Option` with `…E` wrappers, same
   `FlattenError` type, own messages and controls). `flatten` refuses: same method twice, two calls writing
   one register, caller and callee writing one register, direct read/write of an instance register;
   `flattenOut` refuses a port-1 read in `return`. Two refusals are added: a template that instantiates
   another one without recursion (`nestedTemplate`, not in E) and two instances on one register
   (`instancesOverlap`).
2. `flatten` is `RuleC.flatten : RuleC D Δ → Except …`: the design `D` (which registers belong to
   instances) is in the type of `RuleC`. `flattenOk` is total (`rc.toP`); `flatten rc = .ok r → flattenOk rc
   = r`. The statement "the fired lists are related by `map flattenOk`" is `flatten_visit`.
3. **Same method twice** is checked on source call sites and also covers value calls (the table does
   not say "action"); substitution copies of a term are not new call sites. A direct read of an
   instance register inside an argument is refused even if the argument is unused (the access is written
   in the source).
4. **FIFO template**: besides `enq`, `deq`, `first` (`first.valid` is the constructor `vvalid`), a value
   method `full` (guard 1, body `count@0 = 4`) so that `in_ok` is observed through methods without
   reading instance registers. `first`'s guard is `count@0 ≠ 0` (as `deq`'s). The returned vector is
   `in_ok ++ out_ok ++ out_data ++ out_valid`; `out_ok = outReady ∧ f2.first.valid`, `in_ok = inValid ∧
   (¬f1.full ∨ f1.first.valid ∧ (¬f2.full ∨ out_ok))`; `in_ok` equals the firing of `input` on states
   with the invariant (`out_spec`).
5. **Local lemmas**: "any calling context" is stated for `rc` with the call listed in `rc.calls`, `rc`
   not refused and firing after `L`, the instance invariant on the prefix state, and "nobody else writes
   the registers of the instance the method does not write" (`rc.wl … = []`, a consequence of the
   refusals for the FIFO's own methods; dischargeable by `rfl`, done for `stage1`). For the value method
   `first` the footprint hypothesis (`∀ k, rc.rd .p0 (ρ.f k)`) replaces "the call occurs in the rule".
6. **U1** is not closed (above). Everything else of §6.6 is in place.
7. Local `set_option maxHeartbeats` on the two `gaa_circuitP` commands (4 000 000, the generator's
   `whnfD` of the rules takes about 45 s each) and on `cycleP_sched` (8 000 000). They are generation /
   `rfl` budgets, not a U1 budget.
8. Extras not asked for: the all-port-0 circuit `pipeSig0` (for the hardware-side throughput control),
   `MethodsPipeLocal.lean` (the local lemmas on `stage1`), `FL2_abort_call` / `FL2_abort_guard`.

## Not done / open

* U1 for the pipeline (generator sharing and DeepElab scaling, outside E).
* Surface syntax for methods (waits for `rules do`); the refusals that need it are checked on the names
  and signatures a surface elaborator would pass (`RawCall`).
* Separately compiled modules, action-value methods, path-sensitive call guards (§7).

# Surface syntax (unit E, part 2)

Branch `kjob/gaa-msyn` (from `feat/gaa-core` 5086d45e). No `sorry`, no `native_decide`, no `bv_decide`, no
raised budget (no `set_option maxHeartbeats` in any new file), no new axiom; every generated and main theorem
is under `#gaa_assert_axioms` (allowlist `propext, Classical.choice, Quot.sound`). `Elab.lean` and `Tools/*`
are not edited. Not pushed; no state change of the Issue.

Files: `Sparkle/Gaa/RulesDo.lean` (syntax and elaborator; the `rules do` of unit B, extended),
`Sparkle/Gaa/MethodsSurface.lean` (what the elaborator needs from the core), `Sparkle/Gaa/MethodsRulesFifo.lean`
(the FIFO as a `rules module`), `Sparkle/Gaa/MethodsRulesPipe.lean` (the pipeline in `rules do`, the equalities,
the theorems on its circuit); tests `Tests/Gaa/MethodsRules{Refusals,Controls,Size,Ved}.lean`, one added block
in `Tests/Gaa/MethodsJitTest.lean`; lakefile libs `Sparkle.Gaa.RulesDo` (two more roots), `Sparkle.Gaa` (one more
root), `Tests.Gaa.MethodsRules` (new), `Tests.Gaa.MethodsVed` (one more root, not in CI); one new CI step.

## Grammar

```
rules module NAME do                         -- a module template
  reg r : BitVec 8 := 0#8                    -- Bool | BitVec n, literal init
  let t := <expr>                            -- substituted, as in `rules do`
  method m (p : BitVec 32) when <guard> => r <~ <expr>; s <~@1 <expr>     -- action method
  method v : BitVec 32 when <guard> := <expr>                              -- value method ("when" optional)
  -- no rule, schedule or return; `inst g : T` is accepted by the parser and refused (below)

rules NAME (inValid : Bool) (inData : BitVec 32) (outReady : Bool) do      -- as before
  inst f : NAME'                             -- instance of a module template; its registers are `f.r`
  reg … ; let … ; rule a when g => stmts ; schedule […] ; return <expr>    -- as before, plus:
  stmt ::= … | f.m <arg> <arg> …             -- action call: top-level statement of a rule only
  expr ::= … | f.v <arg> …                   -- value call (arguments as `term:max`; parenthesize)
         | f.v.valid <arg> …                 -- the guard of a value method; `return` only
```

Method statements are those of a rule (writes with ports, `let`, `if`/`else` with the hold). Parameters are
read like inputs; register reads `r`, `r@1` as in a rule. `return` may use `f.v` (total, evaluated on the
cycle-start state, its guard is not ANDed anywhere) and `f.v.valid`. Without an `inst` item, a `rules` command
is the unit B command (all its tests are unchanged and pass). `module` and `inst` are non-reserved words (a
first version made `module` a scoped keyword; it broke an identifier of `RulesDoShare.lean`, build exit 1,
fixed).

## How it elaborates

* `rules module NAME` emits `NAME.Γ` (abbrev), `NAME.inits`, `NAME.method.<m>` (`AMeth` / `VMeth`, the
  expressions as `EP` terms over the template registers and the parameters) and `NAME : Template`
  (`name`, `regs`, `regNames`, `vms`, `ams`, `nested`); it keeps a copy of the checked terms (`TplInfo`) in an
  environment extension, which `inst` reads (also from another module).
* `rules NAME … do` with `inst` items: registers `f.r` are appended to the design registers in item order
  (so `f1`, `f2` of the pipeline are registers 0-5 and 6-11, as in `Pipe.ρ1`, `Pipe.ρ2`).
  Emitted: `NAME.ren.<f>` (`Ren.at`), `NAME.insts`, `NAME.design := Design.ofInsts NAME.insts`; per rule
  `NAME.ruleC.<r> : RuleC NAME.design NAME.Δ` (callees are `NAME.design.acs.get k` / `.vcs.get k`); the
  returned expression `NAME.outC : EC …`.
* **The refusals come from the core.** The elaborator evaluates (`Lean.Meta.evalExpr`) `RuleC.flattenMsg`
  on each `ruleC` and `flattenOutMsg` on `outC` (so the core's `flatten` and `flattenOut` decide), and
  `resolveMsg` (the core's `resolveCall`) on every written call, with the instance, method, widths of the
  elaborated arguments and where the call stands (`stmt`, `branch`, `expr`), and `checkTemplatesMsg`
  (`Template.check` and `checkTemplates`) on a skeleton of the template (`Template.sk`: names, signatures,
  calls, nested; the core functions only look at these). The error is `rules do: <FlattenError.msg>` (or
  `rules module: …`) at the rule name / the call / the module name.
* **Flattening, emitted and checked.** For an accepted rule the elaborator writes the flattened `RuleP`
  out (`NAME.rule.<r>`; the same substitution as `EP.inst` / `EC.val` / `EC.gds` / `RuleC.toP`, computed on the
  checked terms, so that the circuit generator and its sharing see an ordinary `SysP`) and the returned
  expression (`NAME.out`), and proves by `rfl` that `flatten` returns them: `NAME.flatten_rule.<r> : flattenOk
  NAME.ruleC.<r> = NAME.rule.<r>`, `NAME.refusalFree` (`decide +kernel`), `NAME.flatten_sched : flattenAll
  NAME.schedC = .ok NAME.sched`, `NAME.flatten_out : flattenOut NAME.design NAME.outC = .ok NAME.out`,
  `NAME.disjoint : checkDisjoint NAME.insts = none`. A bug of the elaborator's substitution is a kernel
  error here, not a wrong circuit. Then `NAME.sys : SysP` and the circuit `NAME` with `NAME.eq_toSignal` and
  `NAME.T4` through the `rules do` emission (`gaa.shareLets`, shared subterms).

## Refusals (each `#guard_msgs` on the exact message, 23 of them in `Tests/Gaa/MethodsRulesRefusals.lean`; control = accepted design)

| §4 case | source | message (after `rules do: ` / `rules module: `) | control |
|---|---|---|---|
| same action method twice | `f.enq d; f.enq d` | `refused: the same action method (instance 0, method 0) is called twice in one rule` | `sm3`: `f.enq d; g.enq d` |
| same value method twice | `y <~ f.first + f.first` | `refused: the same value method (instance 0, method 0) is called twice in one rule` | `sm3` |
| two calls write one register | `f.enq d; f.deq` | `refused: two calls in one rule write the same register 1` | `cw2`: `f.enq d; g.deq` |
| rule and call write one register | `f.enq d; f.count <~ 1` | `refused: the rule and a call it makes both write register 1` | `ce2`: own register |
| direct write | `f.head <~ 1` | `refused: the rule writes register 0 of an instance directly` | |
| direct read | `y <~ f.count` | `refused: the rule reads register 1 of an instance directly` | |
| `return` reads port 1 | `return p.peek` (`r@1`) | `refused: the returned value method reads register 0 at port 1` | `rp2`: port 0 |
| … through an argument | `return p.idp p.peek` | same | |
| action call in `if` | `if go then f.deq` | `refused: action call f.deq inside if/match (only top-level action calls)` | `ab2`: top level |
| action call in an expression | `y <~ f.enq d` | `refused: action method f.enq used inside an expression` | `ab2` (value call in an expression) |
| unknown instance | `g.enq d` | `refused: unknown instance g` | |
| unknown method (statement, expression) | `f.foo d`, `y <~ f.bar` | `refused: unknown method f.foo` / `f.bar` | |
| wrong arity | `f.enq`, `f.deq d` | `refused: wrong number of arguments (expected 1, got 0)` / `(expected 0, got 1)` | |
| wrong width | `f.enq d` with `d : BitVec 8` | `refused: argument 0 has width 8, expected 32` | |
| method calls a method | `method b … := a + 1`; `… => r <~ v; a` | `rules module: refused: method Bad.b calls another method` (`Bad2.t`) | `Ok` |
| recursion | `inst me : Rec` in `Rec` | `rules module: refused: template Rec instantiates itself (recursion)` | |
| nested template (extra, not in E) | `inst i : Fifo` in `Outer` | `rules module: refused: template Outer instantiates template Fifo inside (not in this version)` | |

Errors of the surface that are not in the core's list (own messages, controls `vd1`, `vs1`, `Bad3`): a
`f.m.valid` in a rule (`` `f.m.valid` is only allowed in `return` (rule `a`) ``; control `vd2`: in `return`, also
through a `let`), a value method used as a statement, an item other than `reg`/`let`/`inst`/`method` in a module.
**Not writable in the surface:** `instancesOverlap` (placements are generated, one after the other, so they
are disjoint; the check runs as the theorem `NAME.disjoint`, `decide +kernel`); a method call whose arity or
widths differ *inside* an unused argument (the core's `resolveCall` sees every written call).
**Limit:** a rule-local `let` that holds a value call and is used twice is substituted twice, so the core sees two
call sites and refuses it as `sameMethodTwice` (the core counts source call sites; in `return`, where the core
does not count sites, a `let` of calls can be used any number of times: the pipeline does this).

Semantic controls on surface designs (`Tests/Gaa/MethodsRulesControls.lean`, 28 `#guard`): unused argument
`k.k1 x` gives no read of `x` after a write of `x@0` (2 rules fire) and `k.idm x` does (1 fires); a value call in
an unused argument vanishes (fires on an empty FIFO) and in an untaken `mux` branch it stays (does not fire,
fires when non-empty); two instances `f.enq d; g.enq e` fire together (counts 1 and 1, data 11 and 22); a full
FIFO holds the caller's own register as well (`x <~ x + 1; f.enq 9`: both change with room, nothing with `count = 4`);
`y <~ f.first; f.deq` reads the start view (`y = 7`, the queue advances); `[consume, produce]` on one FIFO fire
together when full and neither with `consume` low; `return f.first.valid` is 0 on an empty FIFO and 1 on a
non-empty one; the surface pipeline fires all three rules with both FIFOs full.

## The equalities (`MethodsRulesFifo.lean`, `MethodsRulesPipe.lean`)

```
Fifo_eq            : Fifo = FifoT.tpl                       -- rfl  (the Template value: names, regs, regNames, vms, ams)
pipeRules_insts    : pipeRules.insts = [Pipe.f1, Pipe.f2]   -- rfl
pipeRules_design   : pipeRules.design = Pipe.design         -- rfl
pipeRules_ΓΔ       : pipeRules.Γ = Pipe.ΓP ∧ pipeRules.Δ = Pipe.ΔP, pipeRules_init : pipeRules.init = Pipe.init   -- rfl
pipeRules_output   : pipeRules.ruleC.output = Pipe.output   -- rfl;   pipeRules_outC : pipeRules.outC = Pipe.outC  -- rfl
pipeRules_input / _stage1 : pipeRules.ruleC.input = Pipe.input, … stage1 = Pipe.stage1   -- simp only + congr + funext
pipeRules_schedC   : pipeRules.schedC = Pipe.schedC
pipeRules_sched    : pipeRules.sched = Pipe.sched           -- rfl  (the flattened rules rO rS rI)
pipeRules_out      : pipeRules.out = Pipe.outE              -- rfl
pipeRules_sys      : pipeRules.sys = Pipe.sys               -- rfl
```
The `match` functions of the call arguments are the only part that is not `rfl` for the elaborator (the two
sides have their own `match_1` constants; the kernel accepts them); `input` and `stage1` are proved by
`congr` and `funext` per argument. `pipeRules.T4` is the general T4P for `pipeRules.sys`; `pipeRules_T4` turns
it into `SysP.T4 Pipe.sys …` by rewriting with `pipeRules_sys`, and the theorems of `MethodsPipeCircuit.lean` apply:

```lean
theorem pipeRules_conservation (iv id rdy t) :
    (Pipe.acceptedC (Pipe.pipeIns iv id rdy) (pipeRules iv id rdy) t).map Pipe.gFun =
      Pipe.emittedC (pipeRules iv id rdy) t ++ Pipe.q2 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t) ++
        (Pipe.q1 (Pipe.sys.state (Pipe.pipeIns iv id rdy) t)).map Pipe.gFun :=
  Pipe.circuit_conservation (pipeRules_T4 iv id rdy) t
```
likewise `pipeRules_events`, `pipeRules_stage1_ready`, `pipeRules_bounds`. The circuit itself is also run:
`gaa-methods-jit-test` has the surface circuit `pipeRules` through the JIT on the same four scripts, equal to the
`cycleP` iterate and to the hand-flattened `pipeSig` (8 new checks, `ALL PASS`). `pipeRules` and `pipeSig` are
different `def`s (the emission shares subterms in one), their equality is the JIT comparison, not `rfl`.

## Line counts

Non-blank, non-comment lines of the definitions, and non-whitespace characters.

| part | surface | hand (`RuleC` level) |
|---|---|---|
| FIFO template | `rules module Fifo`: 20 lines, 474 chars | `FifoT` abbrevs, `enqM`, `deqM`, `firstM`, `fullM`, `tpl` (`MethodsFifo.lean` 22-87): 51 lines, 1369 chars; plus the call builders `callEnq`…`vcallFull` (162-185): 13 lines, 421 chars |
| pipeline | `rules pipeRules`: 11 lines, 393 chars | `MethodsPipe.lean` 21-89 (placements, instances, design, `gE`, `gFun`, callee abbreviations, `output`/`stage1`/`input`, `schedC`, `outOk`…`outC`, `outE`): 41 lines, 1418 chars |
| total | **31 lines, 867 chars** | **105 lines, 3208 chars** |

Not counted on the hand side: the written-out flattened rules and their proofs (`MethodsPipe.lean` 109-217,
76 lines, 2818 chars) and the one-instance flattening proofs of `MethodsFifo.lean` (91-159, 52 lines); the surface
command generates and proves these (`NAME.rule.*`, `flatten_*`).

## Term size and the returned-IR check

`Expr.sizeWithoutSharing` of the elaborated `def` (`Tests/Gaa/MethodsRulesSize.lean`, `#guard_msgs`):

| circuit | nodes | depth |
|---|---|---|
| `pipeSig` (`gaa_circuitP`, no sharing; the 254 640 of the core report) | 254 640 | 133 |
| `pipeSig0` (all ports at 0) | 251 936 | 121 |
| **`pipeRules` (surface, `rules do` sharing)** | **197 290** | 139 |

The sharing saves 22.5 % of the nodes; the circuits that close the VED check are ≤ 5 216 nodes, so `pipeRules` is
37 times above the largest of them. (The `circuit do` text still copies each shared `let` into every statement:
syntax-report round 2, "floor 3", here 65 statements.)

**U1 attempt, once** (`Tests/Gaa/MethodsRulesVed.lean`, `#verify_elab_deep pipeRules` with
`sparkle.deepNoNative true`, then `#ved_u1_deep pipeRules`, the `pipeSig` file's pattern; no budget raised, no
tool changed): `kjob lake build Tests.Gaa.MethodsRulesVed` **exit 1**, module time **530 s**, command wall time
9 min 16 s (includes building the dependencies), peak RSS 4 428 312 kB. `#verify_elab_deep`: 32 errors
`(deterministic) timeout` (4 `isDefEq` and 13 `whnf` and 13 `synthesize pending MVars` at 200 000 heartbeats, 1 `whnf`
at 1 600 000), ending `generated proof pipeRules_deep_trace FAILED (sorryAx)`. `#ved_u1_deep`: `VED U1 REFUSED …
[proof]: errors were logged while elaborating the proof; first: simp failed: maximum number of steps exceeded`
(for `pipeSig` the command had nothing to start from, `Unknown constant pipeSig.ved_u1`; here the deep trace
constant is unknown and the U1 proof is attempted and refused at the `simp` step limit). The endpoint theorem
`pipeRules_endpoint` is therefore not produced (its statement is in the file). Same failure class as `pipeSig`
(element 3 of the core report's cause: one `simp` script over the whole term); a 22 % smaller term does not change it.
For the fan-out fix: the measurement is on `pipeRules`, whose statements are 4 data writes of `f2` in `stage1`
(each with the 4.3 k-character `f1.first` argument) plus the returned expression; sharing within a statement is
done, sharing across statements is what `circuit do` does not offer.

## Commands (exit code, count line)

All with `kjob lake build` / `kjob lake exe` in the worktree.

| command | exit | count line / result | time |
|---|---|---|---|
| `Sparkle.Gaa.MethodsSurface` | 0 | `Build completed successfully (54 jobs).`  | |
| `Sparkle.Gaa.RulesDo` (during development, 5 builds) | 1 ×4, 0 | errors: missing `Ex` cases, `evalExpr` unsafe, a doc comment before `mutual`, a structure instance; last `(278 jobs).` | |
| `Sparkle.Gaa.RulesDoConflicts … Tests.Gaa.GenStatements` (8 modules: the `rules do` regression) after the first change | 1 | `RulesDoShare.lean:42` `module` was a keyword: fixed (`&"module "`) | |
| same 8 modules + `MethodsRulesPipe`, after the fix | 0 | `Build completed successfully (289 jobs).` | |
| `Tests.Gaa.MethodsRulesRefusals` | 0 | `(259 jobs).`, 23 `#guard_msgs`, 11 `ok, axioms` | |
| **A** `Sparkle.Gaa.MethodsSurface Sparkle.Gaa.RulesDo Sparkle.Gaa.MethodsRulesFifo Sparkle.Gaa.MethodsRulesPipe Tests.Gaa.MethodsRulesRefusals Tests.Gaa.MethodsRulesControls Tests.Gaa.MethodsRulesSize` (the new CI step) | 0 | `Build completed successfully (273 jobs).`, 49 `ok, axioms` lines | 29 s |
| **B** the `rules do` CI step: `Sparkle.Gaa.RulesDo Sparkle.Gaa.RulesDoConflicts Sparkle.Gaa.RulesDoExamples Tests.Gaa.RulesDoRefusals Tests.Gaa.RulesDoControls Tests.Gaa.RulesDoLines Tests.Gaa.RulesDo20 Tests.Gaa.GenCircuit20 Tests.Gaa.RulesDoShare Tests.Gaa.GenStatements Tests.Gaa.RulesDoShareVed` | 0 | `Build completed successfully (389 jobs).`, 68 `ok, axioms` lines | 119 s |
| **C** the unit E core CI step (14 modules, `Sparkle.Gaa.Methods` … `Tests.Gaa.MethodsJitTest`) | 0 | `Build completed successfully (283 jobs).`, 95 `ok, axioms` lines | 21 s |
| `kjob lake exe gaa-methods-jit-test` | 0 | `ALL PASS` (23 `ok` lines, 8 new for the surface circuit) | 21 s |
| `Tests.Gaa.MethodsRulesVed` (not in CI) | **1** | U1 not closed, see above | 530 s (module), 9 min 16 s |
| `Tests.Gaa.MethodsJitTest` (first edit) | 1, 1, 0 | `pipeRules.Sim` name resolution, `open … (x)` syntax; final `(273 jobs).` | |

Not run: the first GAA CI step (generator, VED, Fifo) — none of its files is changed (`RulesDo.lean` is not in it).
Module time: `MethodsRulesPipe` (surface pipeline with its circuit and the theorems on it) 5.6 s.

## Not done / limits

* **U1 of the pipeline is still open** (above): the size is the cause, the surface syntax does not change it.
* Only the first error of a command is reported (as in unit B).
* The error position of a core refusal that is not tied to one call (`flatten`'s) is the rule name; of
  `flattenOut`, the `return` item. The messages contain register / instance / method *numbers* (the core's
  `FlattenError` has no names there).
* A `let` holding a value call, used twice in one rule, is refused as `sameMethodTwice` (limit above).
* `#gaa_conflicts` was not run on designs with instances.
* A template cannot instantiate another one (refused, as the design says); a template's methods cannot call
  methods (refused); action-value methods, separately compiled modules, path-sensitive guards: not in E.
