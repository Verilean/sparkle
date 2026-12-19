# FIFO hardware comparison: conditions (written before any measurement run)

Frozen designs (all depth 4, 32-bit data; same initial state: empty, registers zero):

| tag | design | spec |
|---|---|---|
| G | `fifoSig` (`gaa_circuitP`, ported pipeline FIFO) | pipeline FIFO: deq before enq; full + deq + enq accepted; empty + enq + deq: deq refused |
| H | `handFifo` (hand-written `circuit do`) | same function as G |
| S | `syncFIFO` (`Sparkle/Library/Queue/SyncFIFO.lean`, as is, `memoryComboRead`) | enq refused when full even with a simultaneous deq |
| Z | `fifoSig0` (`gaa_circuitP` of `fifoSched0`, every port at 0) | enq and deq never in one cycle (`sched0_at_most_one`) |

Events (counted from the circuit outputs, not from a model):
- G, H, Z: `enq_ok`, `deq_ok` are output bits (bit 33, bit 32), `first` is bits 31..0; at cycle `t` they are on
  the cycle-start state and the input of `t`. An enqueue is accepted at `t` iff `enq_ok`; its data is the input
  `enqData` of `t`. A dequeue is accepted iff `deq_ok`; its value is `first`. For Z the `enq_ok` bit is
  `enqOk ∧ ¬deqOk` and the theorem `events_fired0` ties both bits to `firedP fifoSched0`.
- S: outputs `(enqReady, deqValid, deqData)`; enqueue accepted iff `enqValid ∧ enqReady`, dequeue accepted iff
  `deqReady ∧ deqValid`, value `deqData`.
- Data check: the values of the accepted dequeues, in order, are a prefix of the accepted enqueue data, in order
  (and occupancy `accepted − dequeued` stays in 0..4). Enqueue data are distinct: `d(t) = ((t+1) * 2654435761) mod 2^32`.

Throughput run (a): `enqValid = 1`, `deqReady = 1` in every cycle, 1000 cycles, warm-up 8 cycles; counted
window = cycles 8..999 (992 cycles). Reported: accepted enqueues, accepted dequeues ("transfers"), per window,
and transfers/cycle. The data check runs over all 1000 cycles.

Throughput run (a'), full start: 4 cycles `(1,0)` (fills the FIFO), then 1000 cycles `(1,1)`; warm-up 8 of
those cycles; window = the remaining 992. Same counts and data check. (Added to the frozen conditions before the
first run; it asks whether the full + deq + enq cycle matters in the sustained case.)

Separate runs (b), each from the reset state, offered input `(enqValid, deqReady)` per cycle:
- empty: cycle 0 `(1,1)`, then 63 cycles `(0,1)`. Expect one enqueue, one dequeue (cycle 1, value of cycle 0 data);
  no dequeue in cycle 0 for any design.
- full: 16 cycles `(1,0)`, then 1 cycle `(1,1)`, then 8 cycles `(0,1)`. Expect 4 accepted enqueues in the first 16
  cycles, 12 refused; in cycle 16 G, H, Z: Z enq refused and deq accepted (not both), G/H both accepted, S enq
  refused and deq accepted; then drain.
- back-pressure: 400 cycles, enqValid = 1, deqReady = 1 only when `t mod 4 = 0`. Expect transfers = 100 minus
  the warm-up effect, enqueue acceptance 1 of 4 after the queue fills.

Cycle-by-cycle equivalence G vs H: 4000 cycles of pseudo-random stimulus in segments of 40 cycles; per segment a
mode from `(enq prob, deq prob) ∈ {(7/8, 1/8), (1/8, 7/8), (1/2, 1/2), (1, 1)}` (LCG). All 34 output bits compared
every cycle. Coverage counted from the spec trace of the same stimulus (`Fifo.traceR`): cycles with count 0, with
count 4, cycles with enq and deq both accepted at count 4, cycles where enq is refused by a full FIFO.
Also G and Z against their spec traces (`cycleP`), and S against a list-queue model, on the same stimulus.

Area (c): `Sparkle.Verification.Cost` (`CostModel.default`: add/sub/cmp/bit/mux per bit, `regCost = 0`, memory 1 per
cell bit), computed on the synthesised IR (`synthesizeCombinational`). Also with `regCost = 1` per stored bit.
This is the repo cost model, not LUTs. yosys cell counts if `nix-shell -p yosys` works in the Pod.

Combinational path (d): `moduleDepth` of the same cost model (one unit per operator level), reported separately.

Controls: G vs H (same function, structure differs: cost of the generator's flag chain and bypass chain),
G vs Z (what the port-1 bypass chain costs and buys), S vs the rest (specification difference), each with the
same stimulus.
