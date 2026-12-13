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
  schedule [up, dn]                              -- exactly once, complete, no duplicate, no unknown
  return <expr>                                  -- exactly once
expr ::= n#w | numeral (width from context) | true | false | name | r@0 | r@1
       | a + b | a - b | a * b | a &&& b | a ||| b | a ^^^ b | a <<< b | a >>> b | ~~~a | -a
       | a == b | a != b | a ≠ b | a < b | a ≤ b | a > b | a ≥ b | a <ₛ b | a ≤ₛ b | a >ₛ b | a ≥ₛ b
       | a ++ b | a[hi : lo] | mux c a b | if c then a else b | (e)
```

`!=`, `>`, `≥` are sugar (`not (eq)`, swapped `lt`/`le`); everything else is one core constructor.

Choices and why:

- **Inputs come from the binder list**, not `input x : T` items. The binders are exactly the parameters of the generated `def NAME`, types and names are in one place, the order of `Δ` is the order written, and it saves one line per input (relevant to the line-count claim). Cost: none found.
- **`let` is substituted.** The core has no `let` (`Rule`/`Sys` hold `E` trees), so a shared value is copied into the `E` term at each use. The emitted circuit then contains the expression at each use (`circuit do` has no sharing of those subterms either: `genE` prints the tree). Test: `al_subst` in `RulesDoControls.lean`: `let y := x; let t := y + d; r <~ t + t` is `add (add x d) (add x d)`. Sharing in the circuit would need a core `let`; not done.
- **Keywords.** `reg`, `rule`, `when`, `schedule` are non-reserved (`&"…"`, item category `behavior := both`). The leading command keyword `rules` cannot be non-reserved: a non-reserved leading identifier of the `command` category does not parse ("unexpected identifier; expected command", tried first). It is therefore a `scoped` keyword: `open Sparkle.Gaa.RulesDo` turns it on, files that do not open the namespace can still use `rules` as an identifier. The signed compares `<ₛ ≤ₛ >ₛ ≥ₛ` are scoped too.
- **Hold port.** `if c then r <~@p a` without else emits `mux c a r@p`: the hold is read at the port of the write (as the FIFO's `dslot` does), control `br4`. With `<~` it is `r@0`.
- **Reads are cycle-start** (the core's atomic right-hand sides): `r <~ a; s <~ r` reads the old `r` in both.
- **Double write** is per path: `if c then r <~ 1 else r <~ 2` is fine, a write before an `if` that writes again is refused (`dw2`).
- **Aliasing.** The brief says "shadowing or aliasing of register/input names by `let`". I read it as: a `let` that reuses a register, input or earlier `let` name is refused. `let y := x` (a new name for a register) stays accepted, as in design §3.3 ("alias (positive)"); the read set keeps `x` (`al_read`). If the intent was to refuse `let y := x` itself, that is one more check; it is not done.
- **Mode:** no port-1 read or write in any rule → `Sys` through the `gaa_circuit` recipe; any → `SysP` through `gaa_circuitP` (`modeSys`, `modeSysP`, `modeSysP2` in the controls: the port-1 use in a write only is enough).
- **Name hygiene** for inputs (they become binders of the `circuit do` text): an input named like the system, `gaa_*`, `_cdo*`, `Signal`, `BitVec`, `Bool`, `Sparkle` is refused.

## Refusals (29 controls, each `#guard_msgs` on the exact message; every message carries the source position)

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
| `sc5` | no schedule | `rules do: missing `schedule [...]`` |
| `lt1` | let shadows a register | `rules do: `let r` shadows the register `r`` |
| `lt2` | let shadows an input (rule-local) | `rules do: `let d` shadows the input `d`` |
| `lt3` | let rebinds a let | `rules do: `let t` rebinds the let `t`` |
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
2. **Scaling of that proof** (same design with 1-4 channels, heartbeats off, `profiler`): 4 rules 0.33 s, 8 rules 1.8 s, 12 rules 16 s, 16 rules 315 s (elaborator `isDefEq` of the `rfl`; each added channel multiplies it by 10-20). Peak RSS stayed 1.6 GB, so the limit is time, not memory.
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
