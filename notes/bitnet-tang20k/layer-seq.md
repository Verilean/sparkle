# BitNet layer sequencer (Sparkle, simulation)

Status: implemented in Sparkle and simulated with the JIT; **no synthesis, no timing, no board, no SDRAM binding**.
Source: `IP/BitNet/Seq/{Config,LayerSeq}.lean`, `IP/BitNet/BitLinear/HeadLinear.lean`.
Test: `Tests/BitNet/LayerSeqTest.lean` (`lake exe layer-seq-test`, CI group `bitnet`).
Golden: `Tests/BitNet/golden/layer_seq/` (seeded synthetic, produced by `notes/bitnet-tang20k/layerseq/gen_golden.py` through `fxref.py`).

Labels: **[sim]** = measured in the JIT simulation; **[est]** = arithmetic estimate, not simulated.

## What it does

One module, `layerSeq cfg`, runs the whole transformer for one token per `startTok` pulse, in the order of
`fixedpoint/fxref.py::FX.step`:

embedding row -> per layer { RMSNorm -> quantise -> Q/K/V (TiledLinear) -> RoPE (q,k) -> quantise q -> append K,V to the cache ->
attention (q.k, softmax, weighted V) -> sub-norm -> O projection -> residual -> RMSNorm -> up projection -> squared ReLU ->
sub-norm -> down projection -> residual } -> final RMSNorm -> output head -> argmax.

Prompt tokens are given at `tokIn`; during generation `selfFeed` feeds back the previous argmax. The KV cache grows by one
position per token. A pc-indexed op ROM (29 ops, `mkOps`) is looped once per layer (pc 2..25) and then run for the final
ops (26..28). Activation buffers (X, Y, BUF, per-bank XQ, Q/K/V caches) are `Signal.memory` blocks.

Units reused unchanged: `tiledLinear`, `rmsNormUnit`, `recipUnit`, `ropeUnit`, `softmaxPVUnit`, `reluSqUnit`.
New: `headLinear` (the head matvec takes the 18-bit normalised activation and a 27-bit accumulator in fxref, which the int8
`tiledLinear` cannot do).

## Weight port (abstract)

Outputs `reqValid, reqBase(24), reqLen(24)`; input `reqAck` (arrives one cycle after the request is visible); then a stream of
32-bit words with `wValid` (testbench) / `wReady` (sequencer). Matvec and head streams start with a header word `M | k<<16`.
Layout of the word image (`SeqCfg`): global (embedding scale, final norm), embedding, then `L` layer blocks (attention norm, Q, K, V,
sub-norm, O, FFN norm, up, FFN sub-norm, down). Later this is meant to be bound to the SDRAM stream reader and the placement
table; in the test it is an in-memory model that acks one cycle after the request and then streams one word per cycle, or with
waits. The sequencer never starts a request before the previous stream has been fully consumed (checked as a protocol violation).

## Test configuration (synthetic, seeded)

D=80, NH=2 (HD=40), FFN=160, V=64, L=2, MAXPOS=16; same fixed-point formats as the real configuration. Weights and norm scales are
generated from a seed (7) by the script; they are not model weights. Scenario: prompt [5,17,33] then greedy generation, 8 steps,
tokens out [17,58,38,58,59,16,59,35] (generated [38,58,59,16,59,35]).

## Results [sim]

| check | result |
|---|---|
| compiled layout / tags equal golden meta | pass |
| 8 steps, 608 trace segments (every intermediate vector of every layer, per token: tag, count, hash; layer outputs, logits and tokens in full) | bit-exact |
| generated token sequence vs fxref | equal |
| weight words consumed | 60952 = 8 x 7619 (every request fully streamed) |
| 50% duty weight stream, 3 tokens | bit-exact |
| domain validation (0 steps, > MAXPOS, empty prompt, token >= V, token > 16 bit, bad hook, short weight image) | all rejected |
| meta-controls on the acceptance predicate (wrong value, wrong digest, wrong count, wrong/missing/extra token, missing/duplicated/reordered segment, timeout, not done, protocol violation, missing/extra weight word, empty record) | all rejected |
| hardware negative controls (skip attention residual, skip FFN residual, suppressed KV append, layer 1 served layer 0 weights, weight stream shifted by one word) | all detected, at the first affected segment |

The acceptance predicate `accepts` is one pure function over the run record (completion, timeout, protocol violations, weight
word count, trace segments, tokens). The residual and KV faults use a test-only `dbgFault` input of the module (not used in
normal operation).

## Cycles [sim], small config, one weight word per cycle

Cycles from the start pulse to the token valid: 13449, 13785, 14121, 14457, 14793, 15129, 15465, 15801 for contexts of 1..8
positions, i.e. 336 cycles more per extra cached position (attention is serial, one element per cycle for q.k and for the weighted V,
two layers). With a 50% duty weight stream: 21085, 21419, 21723 for the first 3 tokens.

Per layer at context 1 (op entry cycles from the test output): attention norm + quantise ~180, Q/K/V ~ 1000 (including 3 x 80/160-word
streams), RoPE ~ 250, attention ~ 600, O + residual ~ 850, FFN norm + up + ReLU^2 ~ 1600, down + residual ~ 800; about 6400 cycles per
layer. The final norm and head with argmax take ~ 1000 cycles. The words streamed per token are 7619, so roughly 5800 of the 13449
cycles are not weight streaming (norms, quantisation, RoPE, attention, drain between ops).

## Extrapolation to the real configuration [est — arithmetic, not simulated]

Real shape: D=320, NH=8, FFN=1280, V=4096, L=8.

- Weight stream, 2-bit ternary rows at 16 values per word: per layer (4 x D x D/16 for Q/K/V/O + 3 x D x FFN/16 ... as laid out) — the matvec
  stream alone is **614 400 words** for the layers plus **81 920 words** for the head per token, i.e. ~696 000 cycles at one word per cycle.
- Non-streaming overhead scales with the serial per-element work: from 5800 cycles at L x D = 160, scaling by L x D (x16) gives ~93 000
  cycles, the FFN-width work somewhat more, so ~0.1-0.2 M cycles, plus attention at 336/2 = 168 cycles per cached position per layer
  at D=80 -> about 4x per layer at D=320 (~ 0.7 k per position per layer, x8 layers).
- Total **~0.8-0.9 M cycles per token at context 1** (est), growing by ~6 k cycles per cached position (est). At 100 MHz this is of the order
  of 8-9 ms per token before SDRAM bandwidth limits; the real rate is set by the weight stream (bandwidth), which this note does not measure.
- Not an estimate of area or timing.

## Not covered

- SDRAM stream reader and placement-table binding (the port is abstract; the test memory model is ideal). **Now done in `generate.md`** (weight binding, table addresses, SDRAM path; the real configuration was simulated there: 850 483 cycles for the first token).
- Synthesis, timing closure, resource use; board execution.
- KV cache and BSRAM capacity at the real configuration (cache memories here are 16-bit-addressed; the real KV cache needs
  L x 2 x MAXPOS x D bytes, which does not fit the on-chip RAM at long context); the 16-bit address limit and the 256-position RoPE
  table are limits of this implementation.
- The real configuration was not simulated; only the synthetic small configuration.
- The `dbgFault` test hook is present in the module interface.
