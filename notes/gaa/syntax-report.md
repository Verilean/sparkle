# GAA unit B report: the `rules do` surface syntax, refusals, conflict table, lint

Branch `kjob/gaa-syntax` (from `feat/gaa-core` b5ccd895). No `sorry`, no `native_decide`, no new axiom. `Elab.lean` and the generator files (`GenCmd.lean`, `GenPCmd.lean`) are not edited. New files only: `Sparkle/Gaa/RulesDo.lean` (syntax, checks, emission), `RulesDoConflicts.lean` (`#gaa_conflicts`), `RulesDoExamples.lean`; `Tests/Gaa/RulesDo{Refusals,Controls,Lines,20}.lean`; lakefile libs `Sparkle.Gaa.RulesDo`, `Tests.Gaa.RulesDo`; one CI step.

## What it is

`rules NAME (inputs : types) do items` is a command. It checks the items, translates every expression into the typed core (`E`, or `EP` when a port-1 read or write occurs) and emits

- `NAME.Γ`, `NAME.Δ`, `NAME.init`, `NAME.rule.<r>` (one `Rule`/`RuleP` each), `NAME.out`, `NAME.sys : Sys Γ Δ w` (`SysP` if some rule uses port 1), `NAME.ruleNames`;
- the circuit `NAME` (same `circuit do` text as `gaa_circuit` / `gaa_circuitP` produce for that system), `NAME.eq_toSignal`, `NAME.T4` (same statements as the generator's).

The user never writes `E` terms. All five examples elaborate to the same `Sys`/`SysP` value as the existing hand-built ones, and to the same circuit (`counter = counterSig := rfl`, etc.).

## Grammar

```
rules NAME (x y : Bool) (d : BitVec 8) do        -- inputs = the binder list; types Bool | BitVec n
  reg r : BitVec 8 := 0#8                        -- Bool | BitVec n; init = literal (n#w, numeral, true/false)
  let t := <expr>                                -- top level or rule-local / branch-local
  rule up when <guard> => r <~ <expr>; s <~@1 <expr>     -- "when <guard>" optional (guard = true); ';' optional between statements
  rule dn => if c then r <~ a else s <~ b        -- statements: write, write at port, let, if/else (else optional)
  schedule [up, dn]                              -- optional (round 2): omitted = the order of the `rule` items; given: once, complete, no duplicate, no unknown
  return <expr>                                  -- exactly once
expr ::= n#w | numeral (width from context) | true | false | name | r@0 | r@1
       | a + b | a - b | a * b | a &&& b | a ||| b | a ^^^ b | a <<< b | a >>> b | ~~~a | -a
       | a == b | a != b | a ≠ b | a < b | a ≤ b | a > b | a ≥ b | a <ₛ b | a ≤ₛ b | a >ₛ b | a ≥ₛ b
       | a ++ b | a[hi : lo] | mux c a b | if c then a else b | (e)
```

`!=`, `>`, `≥` are sugar (`not (eq)`, swapped `lt`/`le`); everything else is one core constructor.

Choices and why:

- **Inputs come from the binder list**, not `input x : T` items. The binders are exactly the parameters of the generated `def NAME`, types and names are in one place, the order of `Δ` is the order written, and it saves one line per input (relevant to the line-count claim). Cost: none found.
- **`let` is substituted** (round 2: in the core value; the circuit now shares it, see Round 2). The core has no `let` (`Rule`/`Sys` hold `E` trees), so a shared value is copied into the `E` term at each use. The emitted circuit then contains the expression at each use (`circuit do` has no sharing of those subterms either: `genE` prints the tree). Test: `al_subst` in `RulesDoControls.lean`: `let y := x; let t := y + d; r <~ t + t` is `add (add x d) (add x d)`. Sharing in the circuit would need a core `let`; not done.
- **Keywords.** `reg`, `rule`, `when`, `schedule` are non-reserved (`&"…"`, item category `behavior := both`). The leading command keyword `rules` cannot be non-reserved: a non-reserved leading identifier of the `command` category does not parse ("unexpected identifier; expected command", tried first). It is therefore a `scoped` keyword: `open Sparkle.Gaa.RulesDo` turns it on, files that do not open the namespace can still use `rules` as an identifier. The signed compares `<ₛ ≤ₛ >ₛ ≥ₛ` are scoped too.
- **Hold port.** `if c then r <~@p a` without else emits `mux c a r@p`: the hold is read at the port of the write (as the FIFO's `dslot` does), control `br4`. With `<~` it is `r@0`.
- **Reads see the rule's view** (the core's atomic right-hand sides): `r`/`r@0` is the cycle-start value, `r@1` the value an earlier fired rule wrote at port 0 in this cycle (else the cycle-start value); a rule never sees its own writes: `r <~ a; s <~ r` reads the old `r`.
- **Double write** is per path: `if c then r <~ 1 else r <~ 2` is fine, a write before an `if` that writes again is refused (`dw2`).
- **Aliasing.** The brief says "shadowing or aliasing of register/input names by `let`". I read it as: a `let` that reuses a register, input or earlier `let` name is refused. `let y := x` (a new name for a register) stays accepted, as in design §3.3 ("alias (positive)"); the read set keeps `x` (`al_read`). If the intent was to refuse `let y := x` itself, that is one more check; it is not done.
- **Mode:** no port-1 read or write in any rule → `Sys` through the `gaa_circuit` recipe; any → `SysP` through `gaa_circuitP` (`modeSys`, `modeSysP`, `modeSysP2` in the controls: the port-1 use in a write only is enough).
- **Name hygiene** for inputs (they become binders of the `circuit do` text): an input named like the system, `gaa_*`, `_cdo*`, `Signal`, `BitVec`, `Bool`, `Sparkle` is refused.

## Refusals (28 controls after round 2, 29 in round 1; each `#guard_msgs` on the exact message; every message carries the source position)

| control | case | message |
|---|---|---|
| `dw1` | double write, one rule | `rules do: register `r` is written twice in rule `a`` |
| `dw2` | double write on one path (write before, then branch write) | `rules do: register `r` is written twice in rule `a`` |
| `uk1` | unknown register (write) | `rules do: unknown register `q` (registers: r)` |
| `uk2` | unknown name (read) | `rules do: unknown register, input or let `q` (in scope: r, go)` |
| `wi` | write to an input | `rules do: write to input `d`: only registers can be written` |
| `sc1` | rule missing from the schedule | `rules do: the schedule is missing the rule(s) b` |
| `sc2` | unknown name in the schedule | `rules do: unknown rule `zz` in the schedule` |
| `sc3` | duplicate schedule entry | `rules do: duplicate schedule entry `a`` |
| `sc4` | duplicate rule name | `rules do: duplicate rule name `a`` |
| `sc5` | (round 1: no schedule; round 2: no longer an error, the declaration order is used, see controls `om1`..`omDown`) | |
| `lt1` | let shadows a register | `rules do: `let r` shadows the register `r`` |
| `lt2` | let shadows an input (rule-local) | `rules do: `let d` shadows the input `d`` |
| `lt3` | let rebinds a let | `rules do: `let t` rebinds the let `t`` |
| `lt4` | register declared after a `let` of the same name (review fix) | `rules do: `reg r` clashes with the earlier `let r`` |
| `hp1` | helper function | `rules do: `myAdd r 1#8` is not in the rule expression grammar: `myAdd` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed)` |
| `hp2` | lambda | `rules do: `(fun v => v + 1#8) r` is not in the rule expression grammar (allowed: constants, register and input reads `r`, `r@1`, `+ - * &&& ||| ^^^ <<< >>> ~~~`, unary `-`, `== != < ≤ > ≥`, `<ₛ ≤ₛ >ₛ ≥ₛ`, `++`, `x[hi : lo]`, `mux c a b`, `if c then a else b`)` |
| `hp3` | hidden state (`Signal.register`) | `rules do: `Signal.register 0#8 r` is not in the rule expression grammar: `Signal.register` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed)` |
| `hp4` | projection / qualified name | `rules do: `r.toNat` is not in the rule expression grammar: `r.toNat` is a qualified name or a projection, an arbitrary Lean term` |
| `pi1` | port annotation on an input | `rules do: port annotation on input `d`: inputs have no ports` |
| `pi2` | port other than 0/1 | `rules do: `r@2`: a register has ports 0 and 1` |
| `pr1` | port-1 read in `return` | `rules do: a port-1 read in `return` is refused: `r@1` is observed at the cycle start, only port-0 reads (`r` or `r@0`) are allowed` |
| `pr2` | port-1 read in `return` through a `let` | `rules do: a port-1 read in `return` is refused: `t` is observed at the cycle start, only port-0 reads (`r` or `r@0`) are allowed` |
| `wd1` | width mismatch in a write | `rules do: width mismatch writing `r`: the register has 8 bit(s), `d` has 4` |
| `wd2` | literal does not fit | `rules do: the literal `300#8` does not fit in 8 bit(s)` |
| `wd3` | guard of the wrong width | `rules do: the guard `go` has 2 bit(s), a 1-bit guard is needed` |
| `dc1` | duplicate declaration (register vs input) | `rules do: duplicate declaration of `go`` |
| `ty1` | unsupported input type | `rules do: unsupported type `Nat`; allowed: `Bool`, `BitVec n`` |
| `rt1` | no `return` | `rules do: missing `return`` |
| `nm1` | input named like the system | `rules do: the input `nm1` has the name of the system` |
| `nm2` | input name capturing a generated name | `rules do: the input name `gaa_r0` is reserved (it would capture a name of the generated circuit)` |

Also tested in `RulesDoControls.lean`: the lint warning (below), and the operator set.

## Branches (hold)

`br`: `rule a when go => if c then r <~ r + 1` is `Rule.ofList go [⟨r, mux c (r + 1) r⟩]` (`br_hold`, `rfl`). `br2`: `if c then s <~ 1` puts `s` in the read set and the write set (decided). `br3`: both arms, a branch-local `let`: `mux c (d + 1) d` for `r`, `mux c 1 s` for `s`. `br4`: the port-1 hold.

## Conflict table: `#gaa_conflicts NAME`

Computed with `whnf` on `NAME.sys` from the same relation the circuit uses: `compatible a b` for a `Sys`, `¬conflictP a b` for a `SysP`. One line per ordered pair `(a, b)`: the serial order a then b. `conflict-free` = both orders allowed; `a < b` = "a and b may fire in the same cycle in this serial order (a earlier), not in the order b then a"; `conflict` = may not fire together with a earlier. The header of every output states this. Controls (`#guard_msgs`) on counter, mf, FIFO and a `Sys` with an `a < b` pair:

```
conflict table of `counter` (Sys, compatible; 2 rule(s); schedule order: up, down)
  ...(4 header lines)...
up, down: conflict
down, up: conflict

conflict table of `mf` (Sys, compatible; 2 rule(s); schedule order: incA, incB)
incA, incB: conflict-free
incB, incA: conflict-free

conflict table of `fifo` (SysP, port check; 2 rule(s); schedule order: deq, enq)
deq, enq: deq < enq
enq, deq: conflict

conflict table of `ord` (Sys, compatible; 2 rule(s); schedule order: p, q)      -- p: y <~ x ; q: x <~ 1
p, q: p < q
q, p: conflict
```

(GCD: all six ordered pairs conflict; fwd and ow: `a, b: a < b`, `b, a: conflict`; printed during development, not under `#guard_msgs`.)

## Lint (design §5.2, limited)

Only a guard that is the literal `false` (or `0#1`), also after `let` alias resolution, gives a warning at the rule name: `rules do: rule `b` never fires: its guard is the literal `false``. Controls: `lint1` (`when false`), `lint2` (`let f := false`) warn; `lint3` (`go &&& false`, `go &&& ~~~go`) does not (silence means nothing). The §5.2 counterexample (`cex`: `a: x <~ 1`, `b: x <~ 2; y <~ 1`, `c: y <~ 2`, guards true) is NOT reported, and the simulation claim is checked by `decide`: two rules fire per cycle, after one cycle `x = 1`, `y = 2` (`cex_fired`, `cex_x`, `cex_y`).

## Examples and the generated theorems

`Sparkle/Gaa/RulesDoExamples.lean`: counter, GCD, mf, fwd, ow, FIFO.

- `counter.sys = counterSys`, `gcdR.sys = gcdSys`, `mf.sys = mfSys`, `fwd.sys = fwdSys`, `ow.sys = owSys`: all by `rfl`. The circuits too: `counter = counterSig`, … `ow = owSig` by `rfl`.
- FIFO (depth 4, 32 bit, `head`, `count`, `d0..d3`; `deq` at port 0, `enq` at port 1; output `first ++ enqOk ++ deqOk`): `fifo.sys = fifoRef` where `fifoRef := ⟨Fifo.init, Fifo.fifoSched, cat (cat firstE enqOkE) deqOkE⟩` is the existing `Fifo.lean` data (I composed the 34-bit output; `Fifo.lean` has no `SysP`). `sched` and `out` by `rfl`; the initial state is a `match` there, so `fifo.init = Fifo.init` is proved by `funext` and a case split on the six registers, not `rfl` (that theorem uses `propext, Quot.sound`).
- `#gaa_assert_axioms` on `*_sys`, `*_circuit`, `X.eq_toSignal`, `X.T4` of all six: passes (30 `ok, axioms` lines in the final build; the allowlist `propext, Classical.choice, Quot.sound`).
- U1 / JIT for the `rules do` versions are not re-run: counter, GCD, mf, fwd, ow circuits are `rfl`-equal to the `gaa_circuit(P)` ones that already have them; the FIFO has no U1 or JIT here.

## Line counts (counter and GCD)

Counting non-blank lines of the whole definition, lines ≤ 100 characters (the hand signature of GCD is wrapped), and non-whitespace characters. Hand versions are in `Tests/Gaa/RulesDoLines.lean`; they are checked against the generated circuits on 300-cycle pseudo-random traces (`#guard`), and a hand counter with the priority swapped is shown to differ (the check has power).

| design | `rules do` lines | hand `circuit do` lines | `rules do` chars | hand chars |
|---|---|---|---|---|
| counter | 6 | 5 | 124 | 169 |
| GCD | 8 | 12 | 201 | 403 |

**The claim "no longer than" holds for GCD (8 vs 12) and FAILS for the counter by one line (6 vs 5).** The shortest hand counter is one `Signal.mux` chain (`cnt <~ Signal.mux inc (cnt + 1#8) (Signal.mux dec (cnt - 1#8) cnt)`); `rules do` needs the header, one `reg`, two rules, `schedule` and `return`. In characters the `rules do` counter is shorter (124 vs 169). The GCD hand version needs two extra lines to coerce the registers (`Reg` to `Signal`) before the comparisons.

## 20-rule example (`Tests/Gaa/RulesDo20.lean`)

Design: 5 channels, 4 rules each (`ld`, `inc`, `dec`, `clr`), 5 registers of 8 bit, inputs `go`, `sel`, `op`, `d`; 5 shared `let`s; output `c0 ++ … ++ c4`.

**Threshold, written and committed (6c2865d7) before any measurement:** elaboration of the module (`rules do`, the `gaa_circuit` part, the generated `eq_toSignal` and `T4`, the axiom check), dependencies built, `lean` on the file alone, default options (no raised heartbeats or recursion depth), on this Pod = what `kjob -c 8` gives (8 CPUs, 24 GiB limit, node hayabusa, Lean 4.36.0): **under 120 s wall and under 8 GiB peak RSS** (`time -v`). Reason: the 2-3 rule modules take seconds; the generator is quadratic in the rule count (190 `compatible` pairs against 3); 8 GiB is half of the smallest CI runner. U1 is not required and not run for this example (the 3-rule GCD alone took 7 min 47 s, gen-report).

Result, in order:

1. **First run: FAILED the threshold.** `kjob lake build Tests.Gaa.RulesDo20` (exit 1, 31.2 s wall, peak 1.65 GB): `(deterministic) timeout at whnf, maximum number of heartbeats (200000)` in the `eq_toSignal := rfl` proof, then `unknown constant eq_toSignal`.
2. **Scaling of that proof** (same design with 1-4 channels, heartbeats off, `profiler`): 4 rules 0.33 s, 8 rules 1.8 s, 12 rules 16 s, 16 rules 315 s (elaborator `isDefEq` of the `rfl`; each added channel multiplies it by 9-20). Peak RSS stayed 1.6 GB, so the limit is time, not memory.
3. **Fix** (in my files only): `emitCircuit` in `RulesDo.lean` emits the same `def`, the same two theorem statements and the same `T4` proof, but `eq_toSignal` is added with `addDecl` as `Eq.refl lhs`, so only the kernel checks the equality (no elaborator `isDefEq`). The kernel is not the bottleneck: 16 rules now elaborate in 1.0 s. The generator (`GenCmd`, `GenPCmd`) still uses the `rfl` and has the same blow-up from about 12 rules; I did not edit it (unit A's files, another worker is adding FIFO circuit files). Recommendation: make the same change there, then `emitCircuit` can call it.
4. **Second run: PASSED.** `/run/current-system/sw/bin/time -v lean Tests/Gaa/RulesDo20.lean` (two runs): **2.70 s and 2.62 s wall, 1,671,876 and 1,683,260 kB peak RSS**; `import Sparkle.Gaa.RulesDo` alone: 0.57 s, 1,569,012 kB. Through `kjob lake build Tests.Gaa.RulesDo20`: exit 0, 23.34 s wall including lake and copy overhead, 1,689,884 kB, module "Built (2.7s)". Both generated theorems pass `#gaa_assert_axioms` (`propext, Classical.choice, Quot.sound`).

So: against the threshold as written, the first measurement failed and the passing result needs the proof-emission change in item 3.

## Commands (exit code, count line)

| command | exit | count / note |
|---|---|---|
| `kjob lake build Sparkle.Gaa.RulesDo` (several, during development) | 0 | last: no messages |
| `kjob lake build Sparkle.Gaa.RulesDoExamples` | 0 | "Build completed successfully (253 jobs)." |
| `kjob lake build Tests.Gaa.RulesDoRefusals` | 0 | 29 `#guard_msgs` refusal controls |
| `kjob lake build Tests.Gaa.RulesDoControls` | 0 | 8 `#guard_msgs` (3 lint warnings/silences, 4 conflict tables + `cex`, …) plus `rfl`/`decide` theorems |
| `kjob lake build Tests.Gaa.RulesDoLines` | 0 | 5 `#guard` |
| `kjob lake build Tests.Gaa.RulesDo20` (first, before the fix) | 1 | heartbeat timeout, 31.2 s |
| `kjob lake build Tests.Gaa.RulesDoScale{1..4}` (temporary, files removed) | 0 | 0.33 s / 1.8 s / 16 s / 315 s (before the fix); 0.64 s / 1.03 s for 12 / 16 rules after |
| `time -v kjob lake build Tests.Gaa.RulesDo20` (after the fix) | 0 | 23.34 s, 1,689,884 kB |
| `time -v lean Tests/Gaa/RulesDo20.lean` ×2 | 0, 0 | 2.70 s / 2.62 s; 1,671,876 / 1,683,260 kB |
| **final:** `kjob lake build Sparkle.Gaa.RulesDo Sparkle.Gaa.RulesDoConflicts Sparkle.Gaa.RulesDoExamples Tests.Gaa.RulesDoRefusals Tests.Gaa.RulesDoControls Tests.Gaa.RulesDoLines Tests.Gaa.RulesDo20` | 0 | "Build completed successfully (263 jobs).", 30 `ok, axioms` lines, 24.24 s |

The existing GAA CI step (VED/JIT modules) was not re-run; none of its files was edited.

## Not done

- `let` is substituted, not shared in the circuit (needs a core `let`); the repeated subterms are repeated in the emitted `circuit do`.
- `rules` needs `open Sparkle.Gaa.RulesDo` (scoped keyword); not a term-level `rules do`.
- Only the first error of a `rules` command is reported.
- The counter line-count claim fails by one line (above); GCD holds.
- `let y := x` is accepted as an alias (see Aliasing); refusing it was not done.
- The lint is the literal-`false` case only; no guard analysis, no unused-register or never-written-register report.
- The FIFO `SysP` and its 34-bit output are my composition; there is no U1/JIT/VED run of any `rules do` design here, and none for the 20-rule example (not required).
- The generator's own `eq_toSignal := rfl` blow-up (from about 12 rules) is not fixed in `gaa_circuit`/`gaa_circuitP`; `rules do` avoids it with its own emission.
- Methods (unit E) and the `extern` escape hatch: not part of B.

# Round 2

Branch `kjob/gaa-syntax2` (from `feat/gaa-core` 381a559f). No `sorry`, no `native_decide`, no new axiom; `Elab.lean` not edited; every generated theorem is under `#gaa_assert_axioms` (allowlist `propext, Classical.choice, Quot.sound`). The commands `gaa_circuit` / `gaa_circuitP` have the interface and the generated names and statements of round 1. Files: `GenCmd.lean`, `GenPCmd.lean` (generator, by the brief), `RulesDo.lean`, `RulesDoConflicts.lean`, `RulesDoExamples.lean`; new tests `Tests/Gaa/{GenCircuit20,RulesDoShare,RulesDoShareVed,GenStatements}.lean`; changed tests `RulesDo{Refusals,Controls,Lines}.lean`; lakefile roots; the two CI steps.

## 1. `eq_toSignal` in the generator

`GenCmd.lean` has one function `emitCircuitDecls cmd isP f xs sysStx genBody` that emits `def f`, `f.eq_toSignal` and `f.T4`. `f.eq_toSignal` is added with `addDecl` as `Eq.refl (f xs)` (the type is elaborated from the same text as before; the kernel checks that the circuit text is the unfolding of `toSignal`; the elaborator's `isDefEq` is never run on it). `gaa_circuit` and `gaa_circuitP` call it with `genSys` / `genSysP`; `rules do` (`emitCircuit`) calls it too, its own copy is gone.

- **Statements unchanged.** `Tests/Gaa/GenStatements.lean`: for counter, GCD, pair, mf (`gaa_circuit`), fwd, ow (`gaa_circuitP`) and the `rules do` counter, gcdR, mf, fwd, ow, an `example : <statement written out by hand> := @X.eq_toSignal` and the same for `X.T4`. The statements are the ones the old `theorem … := rfl` text had (`∀ binders, f xs = Sys.toSignal sys (InsT.get _ (x, …, ()))`, `Sys.T4 sys (InsT.get _ …) (f xs)`; `SysP.*` for the ported). 22 `example`s elaborate; a changed name or type would be an error. `#check` output (from the build log):
  `counterSig.eq_toSignal : ∀ (inc dec : Signal defaultDomain Bool), counterSig inc dec = counterSys.toSignal (InsT.get Examples.counterΔ (inc, dec, ()))`,
  `counterSig.T4 : ∀ (inc dec …), counterSys.T4 (InsT.get Examples.counterΔ (inc, dec, ())) (counterSig inc dec)`, likewise `gcdSig.eq_toSignal`, `pairSig.T4`, `mfSig.eq_toSignal`, `fwdSig.eq_toSignal`, `owSig.T4`.
- **Every existing example re-run** (builds below): counter, GCD, pair, mf (GenVed*, `#verify_elab_deep` PROVEN and `ved_u1` for each), fwd, ow (GenVedP*), the `rules do` counter, GCD, mf, fwd, ow, FIFO, the 20-rule `rules do`, `GenCmdTest`, `GenPAxioms` and the `#gaa_assert_axioms` lines; the two JIT executables compare every circuit against the cycle iterate (`ALL PASS`).
- **20-rule `gaa_circuit` example** (`Tests/Gaa/GenCircuit20.lean`, same design as `RulesDo20`: 5 channels × `ld/inc/dec/clr`, 5 registers, inputs `go sel op d`, `E` terms by hand). **Threshold written in the file header and committed (b81c0bc9) before the first build**: elaboration of the module, `lean` alone, default options, this Pod (`kjob -c 8`: 8 CPUs, 24 GiB, Lean 4.36.0): **under 120 s and under 8 GiB peak RSS**. Result: **PASSED on the first build.** `time -v kjob lake build Tests.Gaa.GenCircuit20`: exit 0, 24.14 s wall including lake and the Pod copy, 1,681,648 kB, module "Built (2.5s)"; `time -v lean Tests/Gaa/GenCircuit20.lean` (two runs): **2.51 s / 2.42 s, 1,670,820 / 1,674,372 kB**; at HEAD: 2.41 / 2.38 s, 1,676,796 kB. `gen20.eq_toSignal` and `gen20.T4` pass `#gaa_assert_axioms`. Not re-measured with the round 1 generator (known from round 1: 12 rules 21 s, 16 rules 315 s, so 20 rules is far over the threshold there).
- `RulesDo20` (now with sharing and the shared emission): 2.00 / 1.97 s, 1,666,508 / 1,666,316 kB (round 1: 2.70 / 2.62 s).

## 2. `let` sharing in the circuit

`rules do` emits a subterm that occurs twice in the circuit text as one `let gaa_s{n} := (… : Signal …)` of the generated `circuit do`; the core `Sys`/`SysP` value stays a tree (`sh_sys : shOn.sys = shOff.sys := rfl`). Implementation: `genE` / `genB` / `genSys` / `genSysP` take an optional `Share` (default none, so `gaa_circuit` and `gaa_circuitP` text is unchanged): a counting run counts the occurrences of each non-leaf subterm (structural equality; the children of a repeated node are not visited again), then the emitting run hoists the `let`s in dependency order in front of the statement that needs them. In a `SysP`, a subterm with a port-1 read is shared only inside its own rule (the read is a per-rule view); other subterms are shared across rules. Option `set_option gaa.shareLets false` (default true) gives the unshared text, for comparison.

- **The `rfl` link holds.** `X.eq_toSignal` of every shared circuit is an `Eq.refl` the kernel accepted (a `let` is zeta-reduced there); `sh_circuit : shOn = shOff := rfl` and `shp_circuit` too; all under `#gaa_assert_axioms`.
- **Operator counts (`Tests/Gaa/RulesDoShare.lean`, `#gaa_count`).** Before = `shareLets false`, after = default. The shared value `t := a * b` is used in two writes of one rule and in a guard:

  | what | before | after |
  |---|---|---|
  | `*` in the returned IR module (`synthesizeCombinational`) and in the `#synthesizeVerilog` text, `Sys` | 1 | 1 |
  | same, `SysP` (`u := r@1 * a`, used twice) | 1 | 1 |
  | `<<` in the returned IR, `Sys` (`t := (a <<< b) ^^^ (~~~a)`) | 1 | 1 |
  | `HMul.hMul` applications in the Lean definition of the circuit, `Sys` | 5 | 3 |
  | same, `SysP` | 6 | 3 |
  | `HShiftLeft.hShiftLeft` applications in the definition | 5 | 3 |

  **So the IR does not show a difference: the synthesizer already merges equal subterms, the value is computed once in the IR before and after the change.** What the `let` changes is the generated circuit text: 5 → 3 and 6 → 3. The floor 3 is the number of statements (two register updates and the output): `circuit do` wraps every top-level `let` around each `<~` and the `return`, so a shared value is copied once per statement, an unshared one once per use per statement. Module size (raw returned module, wires / statements) is mixed: `*` example 34 / 32 → 36 / 34 (two more, alias wires), `<<` example 43 / 41 → 41 / 39, a three-operator example 57 / 55 → 53 / 51; the optimized Verilog is the same structure (`_tmp_op_a_6` is one wire in both).
- **U1 on shared lets** (`Tests/Gaa/RulesDoShareVed.lean`): `#verify_elab_deep` PROVEN and `#ved_u1_deep` for a `Sys` (`t := r + s` used twice) and a `SysP` (`u := r@1 + s@0` used twice, a port-1 view), each with sharing on and off, `l_endpoint` / `lp_endpoint` (T4 ∧ U1Stmt) under `#gaa_assert_axioms`; and U1 on the `rules do` counter, mf, fwd, ow. **A `let` does not break the VED route.** Limit found: when the shared value uses a 4-bit *input vector* (`a * b`, or `a ^^^ b`) U1 is refused (`simp` maximum recursion depth, `omega` could not prove the goal), with sharing on and off alike (`lOff` too), so it is a limit of the U1 closers on input vectors, not caused by the `let`; those variants are not in the committed file (the deep trace itself was PROVEN for all of them).

## 3. Optional `schedule`

`schedule` may be omitted: the schedule is then the order of the `rule` items (complete and duplicate-free by construction). When given, all round 1 checks apply (`sc1`–`sc4` unchanged); the round 1 control `sc5` (missing schedule is an error) is removed. Documented in the grammar (above and the header of `RulesDo.lean`) and in the header of `#gaa_conflicts` (new line: `schedule order: the `schedule [...]` item, or the order of the `rule` items when `schedule` is omitted`; the four `#guard_msgs` tables and two new ones are updated). Controls (`RulesDoControls.lean`): `om1` (omitted) = `om2` (explicit, same order): `om1.sys = om2.sys`, `om1 = om2` by `rfl`, `ruleNames = ["p","q"]`; `om3` (explicit `[q, p]`): `ruleNames = ["q","p"]`, differs; conflict tables of `om1`, `om3`; `omUp` (omitted) vs `omDown` (explicit `[down, up]`): with both inputs high `up` wins in the first (`cnt = 1`), `down` in the second (`cnt = 255`), both by `decide`. The counter and GCD examples in `RulesDoExamples` now omit the schedule (`counter_sys`, `gcdR_sys`, circuits equal to the existing ones by `rfl` still hold); mf, fwd, ow, FIFO keep the explicit one.

**Line counts** (measured on the source text by `#gaa_lines` in `RulesDoLines.lean`, `#guard_msgs`; non-blank lines of the definition, longest line, non-whitespace characters):

| design | `rules do` lines | hand lines | `rules do` chars | hand chars | round 1 (`rules do` lines / chars) |
|---|---|---|---|---|---|
| counter | 5 | 5 | 107 | 169 | 6 / 124 |
| GCD | 7 | 12 | 177 | 403 | 8 / 201 |

Counter: **equal to the hand version (5 vs 5), not shorter; it is no longer longer.** GCD: 7 vs 12. The hand versions are the same (checked against the generated circuits on 300-cycle traces, round 1).

## Commands (exit code, count line)

| command | exit | count / note |
|---|---|---|
| `kjob lake build Sparkle.Gaa.GenPCmd` (after the generator change) | 0 | "Build completed successfully (239 jobs)." (one first attempt: 1 error, a nested `←`, fixed) |
| `kjob lake build Sparkle.Gaa.RulesDo Sparkle.Gaa.RulesDoConflicts Sparkle.Gaa.RulesDoExamples` | 0 | "(255 jobs)."; 23 `ok, axioms` lines |
| `kjob lake build Sparkle.Gaa.Gen Sparkle.Gaa.GenCmd Sparkle.Gaa.Examples Sparkle.Gaa.GenExamples Sparkle.Gaa.GenP Sparkle.Gaa.GenPCmd Sparkle.Gaa.GenPExamples Tests.Gaa.GenCmdTest Tests.Gaa.GenPAxioms Tests.Gaa.RulesDoRefusals Tests.Gaa.RulesDoControls Tests.Gaa.RulesDoLines Tests.Gaa.RulesDo20` | 0 | "(267 jobs)." |
| `kjob lake build Tests.Gaa.GenVedCounter Tests.Gaa.GenVedGcd Tests.Gaa.GenVedMf Tests.Gaa.GenVedPair Tests.Gaa.GenVedPFwd Tests.Gaa.GenVedPOw Tests.Gaa.GenPJitTest Tests.Gaa.GenJitTest` | 0 | "(377 jobs)."; 6 `#verify_elab_deep` PROVEN, 22 `ok, axioms` |
| `kjob lake exe gaa-gen-jit-test`, `kjob lake exe gaa-genp-jit-test` | 0, 0 | "ALL PASS" both |
| `time -v kjob lake build Tests.Gaa.GenCircuit20` (first build of the file) | 0 | 24.14 s, 1,681,648 kB; 2 `ok, axioms` |
| `time -v lean Tests/Gaa/GenCircuit20.lean` ×2; `RulesDo20` ×2 | 0 ×4 | 2.51 / 2.42 s; 2.00 / 1.97 s (above) |
| `kjob lake build Tests.Gaa.RulesDoShare` | 0 (after fixing the expected counts: the first run had `3`/`2` guesses for the IR counts, which were wrong, see 2) | counts above |
| `kjob lake build Tests.Gaa.GenStatements Tests.Gaa.RulesDoControls Tests.Gaa.RulesDoLines Tests.Gaa.RulesDoRefusals` | 0 (after replacing `String.trim` in `#gaa_lines`) | 22 statement `example`s, controls, 4 line counts, 28 refusals |
| `kjob lake build Tests.Gaa.RulesDoShareVed` | 1, 1, then 0 | first two: U1 REFUSED with an input-vector `let` (on and off, see 2); final (register-based `let`): "(367 jobs)." |
| **final:** the two GAA CI steps in one command: `kjob lake build` of all 31 modules of the rule-core/generator step and `Sparkle.Gaa.RulesDo Sparkle.Gaa.RulesDoConflicts Sparkle.Gaa.RulesDoExamples Tests.Gaa.RulesDoRefusals Tests.Gaa.RulesDoControls Tests.Gaa.RulesDoLines Tests.Gaa.RulesDo20 Tests.Gaa.GenCircuit20 Tests.Gaa.RulesDoShare Tests.Gaa.GenStatements Tests.Gaa.RulesDoShareVed` | 0 | "Build completed successfully (419 jobs).", 108 `ok, axioms` lines, 14 PROVEN, 0 REFUSED (19.9 s: the modules were cached from the runs above) |

CI: the step "Build GAA rules do surface syntax …" now builds also `Tests.Gaa.GenCircuit20 Tests.Gaa.RulesDoShare Tests.Gaa.GenStatements Tests.Gaa.RulesDoShareVed` (lakefile: `Tests.Gaa.RulesDo` gets three roots, new lib `Tests.Gaa.RulesDoShareVed`). The generator CI step is unchanged (its module list did not change).

## Not done / limits

- **The IR does not get smaller from the sharing** (operator counts 1 → 1): the synthesizer merges equal subterms itself. The effect is on the circuit text and the Lean term (5 → 3, 6 → 3), bounded below by the number of statements because `circuit do` copies every `let` into each statement.
- **Sharing is by structural equality of the core subterm, not by the user's `let` as such**: a subterm written twice by hand without a `let` is shared too, and a `let` used once is not a `let` in the circuit. In a `SysP` a subterm with a port-1 read is shared only within one rule. Only `rules do` shares; `gaa_circuit` / `gaa_circuitP` called directly emit the tree as before (their circuit text is unchanged, so the other workers' circuits are unchanged).
- **U1 with an input-vector `let`** is refused with and without the sharing (the closers' limit above); not investigated further. GCD U1 was not re-run for the `rules do` GCD (8 min, no `let`; its circuit is `rfl`-equal to the generated one).
- The old generator was not re-measured at 20 rules (round 1: 315 s at 16 rules).
- Not changed from round 1: `rules` needs `open Sparkle.Gaa.RulesDo`; only the first error is reported; `let y := x` accepted; lint is the literal-`false` case only; methods and `extern` not part of B.
