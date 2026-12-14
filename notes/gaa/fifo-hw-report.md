# GAA pipeline FIFO as a circuit: transfer, baselines, measurements (unit D, FIFO part; unit C transfer)

Branch `kjob/gaa-fifohw`, base `b5ccd895` (feat/gaa-core). Report commit: the commit that adds this file (see `git log b5ccd895..HEAD`).
No `sorry`, no `native_decide`, no `bv_decide` in the new files (grepped, rc 1). `Sparkle/Compiler/Elab.lean` and the
`RulesDo*` files are untouched. No `Tests.Ved.*` was built.

> **Current status (feat/gaa-core 1dcf70d9):** the FIFO returned-IR U1 is now closed. `Tests/Gaa/GenVedFifo.lean` has
> `#ved_u1_deep fifoSig` and `fifo_endpoint : T4 ∧ U1Stmt`, asserted and run in the GAA CI step; the FIFO trace theorem is
> `Tests/Gaa/GenVedFifoTrace.lean`. How it was closed: `notes/gaa/u1-fanout-report.md`, rounds 1 and 2. The "not closed"
> rows below are the state when this report was written and are kept as the record of the measured causes.

## Summary

| item | status |
|---|---|
| FIFO circuit `fifoSig` by `gaa_circuitP`, synth | done (`#sim`, `#writeVerilogDesign`, cost model and yosys all read the synthesised IR) |
| general T4P for it (`fifoSig.T4`, `fifoSig.eq_toSignal`) | done, asserted |
| returned-IR U1 (`#verify_elab_deep` + `#ved_u1_deep`) | **not closed. Blocker with measured causes (below)**; nothing downgraded to a JIT substitute |
| Signal transfer FIFO (5 theorems) and GCD (3 theorems) | done, one application each, asserted |
| baselines (i) SyncFIFO as is, (ii) hand-written `circuit do` FIFO | done; JIT co-simulation G = H on 4000 random cycles, 0 mismatches |
| measurements (a), (b), (c), (d) | done, table below, every claim with a control |
| JIT test exe in CI, lakefile libs | done (`gaa-fifohw-jit-test`); CI run itself not executed here |

## 1. FIFO circuit

`Sparkle/Gaa/FifoCircuit.lean`:

```lean
def outE : E Γ Δ 34 := E.cat enqOkE (E.cat deqOkE firstE)       -- bit 33 enq_ok, bit 32 deq_ok, bits 31..0 first
def fifoSys : SysP Γ Δ 34 := ⟨init, fifoSched, outE⟩
gaa_circuitP fifoSig (enqValid enqData deqReady) := fifoSys
def enqOk0E : E Γ Δ 1 := .and enqOkE (.not deqOkE)               -- the all-port-0 schedule: enq only if deq did not fire
def outE0 : E Γ Δ 34 := E.cat enqOk0E (E.cat deqOkE firstE)
def fifoSys0 : SysP Γ Δ 34 := ⟨init, fifoSched0, outE0⟩
gaa_circuitP fifoSig0 (enqValid enqData deqReady) := fifoSys0
```

The output is evaluated on the cycle-start state and the same cycle's input (the frozen observation). 133 register bits
(`head` 2, `count` 3, `d0..d3` 4 × 32).

### U1: not closed

Command `kjob lake build Tests.Gaa.GenVedFifo` (test file kept as `notes/gaa/fifo-u1-probes/GenVedFifo.lean.txt`):
exit 1 after 3 m 39 s; `#verify_elab_deep fifoSig` fails in the generated `fifoSig_deep_trace` (`maximum number of
heartbeats (1600000)`, the budget written by the generator into the theorem), `#ved_u1_deep` is then refused
(`simp failed: maximum number of steps exceeded`), `fifoSig.ved_u1` does not exist. The task expected U1; it does not close. I did not
raise budgets and did not substitute JIT. What I did instead: isolate the cause by probes. All probe modules and the scripts
that wrote them are in `notes/gaa/fifo-u1-probes/`; times are `kjob lake build` wall times including about 35 s of
dependency replay. Shape = emitted `circuit do` text of `gaa_circuitP`.

**Stage 1, `#verify_elab_deep` trace theorem (default, inlined route, 1.6 M heartbeats written by the generator):**

| probe | design | result |
|---|---|---|
| `fifoSig` | depth 4, 32 bit, 6 registers | FAIL 3 m 39 s |
| `fifoSig`, per-register `let` pruning in the emitted text (one experiment, reverted) | same | FAIL 3 m 05 s (no change) |
| ScratchA / ScratchB / ScratchC | depth 2 × 8 bit / depth 4 × 8 bit / depth 2 × 32 bit (same rules) | FAIL 7 m 52 s / 4 m 05 s / 7 m 51 s (width and depth do not matter) |
| ProbeA..E | depth 2, 4 registers; slot = head only / data written plain / no deq rule / output = count / all three | all FAIL (6 m 23 s .. 7 m 23 s) |
| WideFlag | `fifoSig` shape, the two flags as 4-bit ports (no Bool input) | FAIL 3 m 31 s |
| RA | 2 registers (`count`, `d0`), deq/enq with the port-1 view of `count` | trace PROVEN |
| RB | 3 registers (`count`, `d0`, `d1`), same rules | trace FAIL |
| RC | 3 registers (`head`, `count`, `d0`), same rules | trace PROVEN |
| RBShare | RB with `set_option sparkle.deepShare true` (cone-sharing route) | trace PROVEN, 29 s |
| FifoShare, ShareA, ShareB | full / depth 2 × 8 / depth 4 × 8 FIFO with `sparkle.deepShare true` | FAIL (`step case closers exhausted` / `output closers exhausted`) |

**Stage 2, `#ved_u1_deep` (multi-register loop route, 20000 recursion depth, 8 M heartbeats by default):**

| probe | design | trace | U1 |
|---|---|---|---|
| QR1, QR2, QR2R2 | k = 1, 2 registers (one rule; two rules for QR2R2), `r_i := r_i + d`, written when an input `en` (Bool) holds | PROVEN | **OK** 40 s / 40 s / 50 s |
| QR3, QR4, QR6 | k = 3, 4, 6 registers, same | PROVEN | FAIL: max recursion depth (1 m 17 s) / 8 M heartbeats (6 m 35 s) / 8 M (7 m 26 s) |
| HPlain3 | hand-written `circuit do`, 3 registers `h_i <~ r_i + d`, no enable | PROVEN | **OK** 39 s |
| HMux3, HIf3 | hand-written, 3 registers, enable `en` (Bool input) as `Signal.mux` / `if en then` | PROVEN | FAIL: max recursion depth (1 m 00 s / 1 m 01 s) |
| HMux4 | same, 4 registers | PROVEN | FAIL 8 M heartbeats (6 m 34 s) |
| HMask3, HMask4, HMask6 | enable as a mask select `(m & (r+d)) | (~m & r)`, `m = mux en 15 0` | PROVEN | FAIL (1 m 08 s rec. depth; 6 m 27 s; 7 m 56 s, 8 M) |
| **HDcmp3** | 3 registers, enable = `d == 3` (a comparison of a BitVec input) | PROVEN | **OK** 1 m 31 s |
| **HRcmp3** | 3 registers, enable = `r0 == 3` (a comparison of a register) | PROVEN | **OK** 1 m 02 s |
| HBv3 | enable is a `BitVec 1` input port | PROVEN | refused 23 s (`ShapeStmt` false: the contract requires a Bool port) |
| RA, RC | the 2-/3-register FIFO fragments above | PROVEN | FAIL 8 M heartbeats (5 m 52 s / 5 m 55 s) |

Measured cause, in two parts, both independent of the generated emission (stage 2 is reproduced with hand-written circuits):

1. **U1, multi-register route:** a **Bool-typed input port used as a shared enable of three or more registers** does not close within
   20000 recursion depth / 8 M heartbeats (k = 3: recursion depth; k ≥ 4: heartbeats). The same shape with the enable derived from a
   comparison (BitVec input or register) passes at k = 3, and k = 3 without any enable passes. The mux form is not the cause (mask select
   fails too). A `BitVec 1` port is refused by the contract (`ShapeStmt`). The FIFO has two Bool inputs (`enqValid`, `deqReady`) feeding
   all 6 registers. RA (2 registers, two Bool inputs) is at the same limit (8 M, 5 m 52 s). `fifoSig` is therefore outside what the
   existing U1 script closes, and no emitted-shape change I tried helps: per-register `let` pruning (no change), mask select (no
   change), flags as 4-bit ports (does not reach stage 2, see below).
2. **Trace theorem of `#verify_elab_deep`:** the inlined route fails with 1.6 M heartbeats for every probe with more than two registers written
   under port-1 views (RB, WideFlag, ProbeA..E, all depths and widths). The cone-sharing route proves RB in 29 s but fails on the FIFO shapes, and
   `#ved_u1_deep` reads `_deep` facts, not the `_sdeep` facts of that route.

What would unblock it (not done; outside the files I may edit for this task): in `Tools/VedU1*` a Bool-input case split that does not
multiply with the register count, and a U1 entry for the cone-sharing route. The generator's emitted shape cannot remove the Bool fan-out
(the contract fixes 1-bit inputs to Bool ports and the FIFO semantics need `enqValid` and `deqReady` in every register's next value).
The T4P statement for the generated circuit is not affected (asserted below); only the returned-IR link is missing.

## 2. Transfer to the Signal

`Sparkle/Gaa/FifoSignal.lean` (`ins a b c := InsT.get _ (a, (b, (c, ())))`, `regs x := fifoSys.state x`, the register tuple of the generated loop):

```lean
theorem isTrace : Fifo.IsTrace (regs (ins a b c)) (inp (ins a b c)) :=
  ⟨(fifoSig.T4 a b c).1, (fifoSig.T4 a b c).2.1⟩

theorem events_fired (t : Nat) :
    (outEnq ((fifoSig a b c).val t) = 1#1 ↔
      enqRule ∈ firedP fifoSched (regs (ins a b c) t) (inp (ins a b c) t)) ∧
    (outDeq ((fifoSig a b c).val t) = 1#1 ↔
      deqRule ∈ firedP fifoSched (regs (ins a b c) t) (inp (ins a b c) t))

theorem queue_step (t : Nat) :
    queue (regs (ins a b c) (t + 1)) =
      (if outDeq ((fifoSig a b c).val t) = 1#1 then (queue (regs (ins a b c) t)).tail
        else queue (regs (ins a b c) t)) ++
      (if outEnq ((fifoSig a b c).val t) = 1#1 then [b.val t] else [])

theorem first_head (t : Nat) (hd : outDeq ((fifoSig a b c).val t) = 1#1) :
    (queue (regs (ins a b c) t)).head? = some (outFirst ((fifoSig a b c).val t))

theorem conservation (t : Nat) :
    acceptedS a b c t = dequeuedS a b c t ++ queue (regs (ins a b c) t)

theorem length_le (t : Nat) : (queue (regs (ins a b c) t)).length ≤ 4
```

`acceptedS` is the list of `b.val u` over `u < t` with the `enq_ok` bit of `fifoSig` high; `dequeuedS` the `first` bits at `deq_ok`. The inputs `a b c`
are Signals (`a c : SigIn 1` = Bool signals, `b : SigIn 32`). The output bits are read back by `outEnq/outDeq/outFirst`
(`extractLsb'` 33/32/0); the lemmas `out_enq/out_deq/out_first` connect them to `enqOkE/deqOkE/firstE` evaluated on the register trace.

The all-port-0 circuit (`fifoSig0`) has its own events, which are its actual firings (control for the throughput row Z):

```lean
theorem firedP0_eq (s : St Γ) (x : In Δ) : firedP fifoSched0 s x =
  (if deqOk s x then [deqRule0] else []) ++ (if enqOk0 s x then [enqRule0] else [])
theorem events_fired0 (t : Nat) :
    (outEnq ((fifoSig0 a b c).val t) = 1#1 ↔ enqRule0 ∈ firedP fifoSched0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t)) ∧
    (outDeq ((fifoSig0 a b c).val t) = 1#1 ↔ deqRule0 ∈ firedP fifoSched0 (fifoSys0.state (ins a b c) t) (inAt (ins a b c) t))
```

`Sparkle/Gaa/GcdSignal.lean` (`ins load ia ib := InsT.get _ (load, (ia, (ib, ())))`, `st := gcdSys.state (ins load ia ib)`, `load.val`:=`(SigIn.toSig 1 load).val`):

```lean
theorem isTrace : IsTrace gcdSched (inAt (ins load ia ib)) (gcdSys.state (ins load ia ib)) := (gcdSig.T4 load ia ib).2.1

theorem gcd_kept (t0 : Nat) (hload : (SigIn.toSig 1 load).val t0 = 1#1) (t : Nat) (ht : t0 < t)
    (hlow : ∀ u, t0 < u → u < t → (SigIn.toSig 1 load).val u ≠ 1#1) :
    Nat.gcd (regA (st load ia ib t)) (regB (st load ia ib t)) = Nat.gcd (ia.val t0).toNat (ib.val t0).toNat

theorem gcd_correct (t0 …) (t …) (hlow …)
    (hA : gcdSubA.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false)
    (hB : gcdSubB.guardV (st load ia ib t) (inAt (ins load ia ib) t) = false) :
    (regA (st load ia ib t) = 0 ∨ regB (st load ia ib t) = 0) ∧
      regA (st load ia ib t) + regB (st load ia ib t) = Nat.gcd (ia.val t0).toNat (ib.val t0).toNat

theorem gcd_latency (t0 : Nat) (hload : (SigIn.toSig 1 load).val t0 = 1#1)
    (hlow : ∀ u, t0 < u → u < t0 + 1 + ((ia.val t0).toNat + (ib.val t0).toNat) → (SigIn.toSig 1 load).val u ≠ 1#1) :
    ∃ t, t0 < t ∧ t ≤ t0 + 1 + ((ia.val t0).toNat + (ib.val t0).toNat) ∧ gcdSubA.guardV … = false ∧ gcdSubB.guardV … = false ∧
      (regA (st load ia ib t) = 0 ∨ regB (st load ia ib t) = 0) ∧
      regA (st load ia ib t) + regB (st load ia ib t) = Nat.gcd (ia.val t0).toNat (ib.val t0).toNat
```

Each is one application of the stage (a) / FIFO theorem to `isTrace` (`gcd_kept := Examples.gcd_kept _ _ (isTrace load ia ib) t0 hload t ht hlow`).
Scope: the GCD statements are about the GCD registers `st`, as in `Invariants.lean`; the claim that the Signal `gcdSig` is exactly this trace is `gcdSig.T4` (stage (a) T4).
Reset in the middle of a run is not modelled (as frozen).

### Assert output

`kjob lake build Tests.Gaa.SignalTransferTest Tests.Gaa.FifoTest Tests.Gaa.InvTest Tests.Gaa.FifoHwCost` exit 0, `Build completed successfully (272 jobs).` (36 assert lines; full text in `notes/gaa/fifo-hw-results.txt`). The `#print axioms` lines of `FifoTest` and `InvTest` are replaced by `#gaa_assert_axioms`.

```
FifoSignal.isTrace, out_val, events_fired, queue_step, first_head, conservation, length_le, events_fired0: ok, axioms: [propext, Classical.choice, Quot.sound]
FifoSignal.firedP0_eq: ok, axioms: [propext, Quot.sound]
GcdSignal.isTrace, gcd_kept, gcd_correct, gcd_latency: ok, axioms: [propext, Classical.choice, Quot.sound]
FifoCircuit.fifoSig.eq_toSignal, fifoSig.T4, fifoSig0.eq_toSignal, fifoSig0.T4: ok, axioms: [propext, Classical.choice, Quot.sound]
Fifo.isTrace_trace ok [propext, Quot.sound]; IsTrace.events_fired [propext, Quot.sound]; IsTrace.queue_step [propext, Classical.choice, Quot.sound];
IsTrace.first_head [propext, Quot.sound]; IsTrace.conservation [propext, Classical.choice, Quot.sound]; IsTrace.length_le, full_both, empty_no_deq, fifo_inv_cycle, sched0_at_most_one [propext, Quot.sound]
Examples.gcd_kept / gcd_correct / gcd_step_decreases / gcd_latency ok [propext, Classical.choice, Quot.sound]; trace_inv, trace_inv_interval, T3_sub [propext, Quot.sound]
```

## 3. Baselines

(i) `Sparkle/Library/Queue/SyncFIFO.lean` as is, through the monomorphic wrapper `syncTop` (`Tests/Gaa/FifoHwJit.lean`). It refuses enq when full even with a deq: own column.
(ii) `Sparkle/Gaa/FifoHand.lean` `handFifo`: a hand-written `circuit do` register FIFO, same depth 4, 32-bit data, same registers (`head`, `count`, `d0..d3`), initial state, 34-bit output and
pipeline boundary behaviour. It shares `deqOk`/`enqOk` and the post-dequeue head and count instead of the rule list / flag chain / bypass mux.

JIT co-simulation (`Tests/Gaa/FifoHwJit.lean`, exe `gaa-fifohw-jit-test`), 4000 random cycles in 40-cycle segments (modes enq/deq probability 7/1, 1/7, 4/4, 8/8 eighths):

```
G vs H: 0 mismatching cycles of 4000 (all 34 output bits); G vs spec (cycleP trace): 0; Z vs spec: 0
S vs list-queue model: 0 mismatching cycles
coverage (from the spec trace): count 0 in 951 cycles, count 4 in 1653, full + deq + enq both accepted in 638, enq refused by a full FIFO in 784
control: G and Z outputs differ in 3350 cycles (Z never has enq and deq together: 0 cycles with both)
control: G and S enqueue acceptance differs in 227 cycles; the first one (before the occupancies diverge) is at count 4 with a dequeue: true
```

## 4. Measurements

Conditions were written and committed before any run: `notes/gaa/fifo-hw-conditions.md` (commits `2641d9e7`, `5810103c`; the full-start run (a') was added there before the first run).
G = `fifoSig`, H = `handFifo`, S = SyncFIFO, Z = `fifoSig0`. Events are counted from the circuit outputs (G, H, Z: `enq_ok`/`deq_ok` bits; S: `enqValid ∧ enqReady`, `deqReady ∧ deqValid`); data order is
checked for every run (dequeued values = prefix of accepted enqueue data, occupancy 0..4); all passed.

| run | G | H | S | Z |
|---|---|---|---|---|
| (a) sustained (1,1) every cycle; 1000 cycles, warm-up 8, window 992: accepted enq / transfers | 992 / 992 | 992 / 992 | 992 / 992 | 496 / 496 |
| (a') full start (4 × (1,0), then 1000 × (1,1)); warm-up 12, window 992 | 992 / 992 | 992 / 992 | 992 / 992 | 496 / 496 |
| (b) empty: cycle 0 (1,1), then 63 × (0,1): enq / deq accepted | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |
| (b) full: 16 × (1,0), (1,1), 8 × (0,1): enq / deq accepted; cycle 16 enq, deq | 5 / 5; yes, yes | 5 / 5; yes, yes | 4 / 4; no, yes | 4 / 4; no, yes |
| (b) back-pressure: 400 cycles enq always, deq on `t mod 4 = 0`: enq / deq accepted | 103 / 99 | 103 / 99 | 103 / 99 | 103 / 99 |
| (c) area, repo cost model, raw IR (default model; `regCost = 1` per bit in brackets) | 422 (555) | 273 (406) | 226 (233) | 423 (556) |
| (c) area after `IR.Optimize.optimizeModule` | 519 (652) | 362 (495) | 244 (251) | 523 (656) |
| (c) register bits / memory cell bits | 133 / 0 | 133 / 0 | 7 / 128 | 133 / 0 |
| (c) yosys 0.71 `synth -flatten`: cells (flip-flops) | 274 (133) | 268 (133) | 258 (135, 128 of them the flattened memory) | 264 (133) |
| (c) yosys `synth -lut 4`: `$lut` cells | 112 | 113 | 114 | 109 |
| (d) depth, repo cost model, raw (optimized) | 10 (13) | 8 (12) | 7 (10) | 6 (10) |
| (d) yosys gate-level longest path (`ltp -noff`, after `synth`) / LUT4 levels | 11 / 3 | 12 / 3 | 6 / 3 | 8 / 3 |

Reading of the table, each with its control:

- **Throughput of the port-1 ported FIFO (G) vs the all-port-0 version (Z): 992 vs 496 transfers in the same 992-cycle window, same stimulus.** The control is Z, the same rules with every port at 0 (`events_fired0`: the Z event bits are the actual
  firings; `sched0_at_most_one`). The half rate is the property of the all-port-0 encoding only (both rules write `count`); S and H also reach 992.
- **G equals the hand-written H** (0 mismatching cycles of 4000, full / empty / back-pressure covered, plus the spec trace): the generated circuit has the function of a hand baseline, not just of the spec.
- **S vs G: the specification difference is visible exactly at full + deq + enq** (cycle 16 of the full run, 227 cycles in the random run, the first at count 4 with a dequeue), where S refuses the enq and G accepts it.
  **No throughput difference was measured between G and S in the sustained, full-start or back-pressure runs**: the transfer count is bounded by the consumer in these runs; S accepts the enq one cycle later. So the table gives no
  evidence of a throughput gain over SyncFIFO, only of the acceptance difference at the full cycle and of the 2× over the all-port-0 encoding.
- **Area, cost model:** the generated G is 422 against 273 for H (raw): the generated text writes the held value explicitly in the rule (`mux slot==k enqData d_k`) and then commits it through a second mux per data register (25 `mux` nodes against 12: 371 against
  234 mux area). The control for the bypass chain is Z: G 422 vs Z 423 raw, 519 vs 523 optimized, so **the port-1 bypass chain (G over Z) costs no area in this model**, while it adds **depth** (10 vs 6 raw, 13 vs 10 optimized; yosys gate path 11 vs 8; both 3 LUT4 levels).
  After yosys optimisation the four are within 274..258 cells (G 274, H 268, Z 264, S 258) and 109..114 LUT4: the explicit double mux of G disappears. The area difference G − H seen in the cost model is a property of the
  emitted shape, not of the rule semantics, and is not visible after yosys.
- **S** is not area-comparable on the cost-model rows: it keeps the data in a memory primitive (128 cell bits, `memCost`); after yosys the memory is flattened to 128 flip-flops, which is why its cells and LUT counts are close to the register FIFOs.

What the area and path numbers are: the repo cost model (`Sparkle/Verification/Cost.lean`, called by `#gaa_cost` in `Tests/Gaa/FifoHwCost.lean` through `synthesizeCombinational`) counts for each IR operator node coefficient × input bit width
(add/sub/eq/compare/and/or/xor/not) or output width (mux); concat, slice and constants are free; each syntactic occurrence is counted (no sharing); a register costs `regCost` per stored bit (0 in the default model), a memory
`memCost` per cell bit. Depth is the longest operator chain, one unit per operator, between registers/inputs and a register input/output. It is not a LUT or Fmax estimate. The yosys rows come from a separate flow
(`nix shell nixpkgs#yosys -c`, version 0.71, generic `synth -flatten` and `synth -flatten -lut 4`; script `notes/gaa/fifo-hw-yosys.sh`, Verilog from `#writeVerilogDesign` of the four definitions); `nix-shell -p yosys` itself failed in the Pod
(`file 'nixpkgs' was not found in the Nix search path`; no `NIX_PATH`), the flake form worked. yosys numbers are generic-gate and LUT4 counts of the flattened design, not place-and-route results. The per-operator breakdown of the cost model is in `notes/gaa/fifo-hw-results.txt`.

## 5. Commands (exit code, count line)

| command | exit | result |
|---|---|---|
| `kjob lake build Sparkle.Gaa.FifoCircuit` | 0 | `Build completed successfully (243 jobs).` |
| `kjob lake build Tests.Gaa.GenVedFifo` (U1 attempt, twice: original and pruned-shape generator) | 1 | `#verify_elab_deep` heartbeat timeout, `VED U1 REFUSED`; 3 m 39 s / 3 m 05 s |
| `kjob lake build Sparkle.Gaa.FifoSignal` / `Sparkle.Gaa.GcdSignal` | 0 | `Build completed successfully (247 jobs)` / `(241 jobs)` |
| `kjob lake build Sparkle.Gaa.FifoHand` | 0 | `Build completed successfully (219 jobs).` (`#synthesizeVerilog handFifo` ok) |
| `kjob lake build Tests.Gaa.SignalTransferTest Tests.Gaa.FifoTest Tests.Gaa.InvTest Tests.Gaa.FifoHwCost` | 0 | `Build completed successfully (272 jobs).` |
| `kjob lake exe gaa-fifohw-jit-test` | 0 | `ALL PASS` |
| `kjob lake exe gaa-gen-jit-test` / `gaa-genp-jit-test` (old exes, rerun) | 0 / 0 | `ALL PASS` / `ALL PASS` |
| CI list (the GAA build step of `.github/workflows/build.yml`, 38 modules incl. the new ones) | 0 | `Build completed successfully (416 jobs).` |
| probe builds `Tests.Gaa.{ProbeA..E, ScratchA..C, QR*, R*, H*, WideFlag, *Share}` | see section 1 | per-row result |
| `nix-shell -p yosys` / `kjob dev -- which yosys` | failed | no `NIX_PATH` / no `flake.nix` in the project |
| `nix shell nixpkgs#yosys -c sh notes/gaa/fifo-hw-yosys.sh …` (4 designs) | 0 | numbers in the table |

CI wiring: `lakefile.lean` (new modules in lib `Sparkle.Gaa.Gen`, test in `Tests.Gaa.CoreTest`, lib `Tests.Gaa.FifoHwJit` with exe `gaa-fifohw-jit-test`) and `.github/workflows/build.yml` (modules added to the GAA build step; new step `lake exe gaa-fifohw-jit-test`). The CI run itself was not executed here. `Tests.Gaa.GenVedFifo` is not in the lakefile or CI (it fails).

## 6. Not done

- Returned-IR U1 for the FIFO (blocker, section 1). The step needs a change in `Tools/VedU1*` (Bool-input handling in the multi-register route) or a U1 entry for the cone-sharing route.
- Throughput gain over SyncFIFO: none measured under the frozen conditions (see section 4); a run where the producer is stalled by SyncFIFO's refusal at full and the consumer rate is higher than 3/4 was not added after seeing the results.
- yosys numbers use unpinned `nixpkgs#yosys` (0.71); not a pinned project tool.
- Reset in the middle of a run; depth-generic statements (the FIFO is depth 4; `Fifo.lean` is not generic in the depth).
- No place-and-route and no timing: the depth numbers are cost-model units and yosys gate levels.
- The CI run of the new step.
