# KV cache through the SDRAM (simulation)

Issue sparkle-bitnet-generate, branch bitnet/kv-sdram.  Labels: **[sim]** measured in a simulation run (JIT of the generated hardware against the
Lean SDRAM model that flags timing violations), **[est]** arithmetic, **[assumed]** parameter without primary source.  No synthesis, no timing, no board.

## 1. Write path (controller)

`SdramParams.wFifo := true` puts a 16-word write FIFO (two bursts) in front of the data pins.  The source pushes with `wValid`/`wReady`
(`wReady` = space); a WRITE burst is issued only when a whole burst is already in the FIFO, so the source may stall at any time and the pins never
underrun (back-pressure).  The model's rules are respected by the controller's existing counters (write-to-precharge `burstLen + tWR - 2`, refresh
preempts).  Test `bitnet-sdram-write-test` [sim]: write-then-read-back, back-pressure patterns, no WRITE before the burst is complete, meta-controls
on the acceptance predicate, negative controls: legacy controller with a stalling source corrupts data (detected); a model with `tWR+1` flags the
write-to-precharge spacing (6 violations, run rejected).

## 2. Arbitration (`KvPort.lean`)

One SDRAM controller, two clients: the weight binding and the sequencer's KV port.  Policy: one owner at a time, **non-preemptive** (an owner keeps
the controller until its transaction is complete: request taken and the controller `done`, read FIFO drained).  The KV port is granted only when the
weight binding is idle and no weight request waits (weights first).  The op program never has both outstanding (KV transfers run inside the attention
op), so the arbiter is a guard: status bit 1 records a KV request that had to wait (expected 0), bit 0 an address/length outside the controller's range.
Both are 0 in every accepted run.  Refresh is handled inside the controller and preempts either owner between bursts.

## 3. Layout (one source of truth: `memmap.py`, `Placement/Table*.lean`)

Per layer a K and a V array `[head][position]` of 64-byte rows (burst aligned): 40 int8 values, a 32-bit scale word (int16 absmax), zero padding.
One head's prefix 0..t-1 is **one contiguous read** of `t * 64` bytes; an append is one 64-byte burst write per (layer, head, K/V).  The sequencer reads
addresses from the table constants (`SeqCfg.placed`), `test_synth.py` and `bitnet-memmap-test` fail if the committed tables differ from the generator.
Capacity: 8 layers x 2 x 8 heads x 256 x 64 B = 2 097 152 B [est] for the real model at 256 positions (the table's end including KV is 4 976 160 B).

## 4. Sequencer

With `kvExt`, K/V rows are written through the port at append and read per head before attention.  On chip stays only the **head being attended**
(K and V prefix packed 4 int8 per word, plus the absmax per position) and the new-token staging; the placement table's BSRAM account at 256 positions
is 42 of 46 blocks [est, `bitnet-memmap-test` prints `BSRAM 42/46`].  The old per-layer internal KV memories are unused in this mode.
Overflow: position `MAXPOS` sets status bit 0 of the KV port and writes nothing outside the arrays (tested).

## 5. Tests (CI group `bitnet`)

`bitnet-sdram-write-test` (27 s locally), `bitnet-kv-test` (about 75 s locally) [sim].  `bitnet-kv-test`: the synthetic configuration (D 80, 2 heads, 2 layers,
seeded golden `layer_seq_long`) with MAXPOS 48, longer than the old internal limit of 16; 45 steps: every trace segment (layer outputs, logits, tokens)
bit-exact vs fxref, 0 SDRAM violations, exact KV request / word counts.  Meta-controls on the acceptance predicate (one flipped bit, extra word, a
violation, timeout, binding violation, status bits).  Negative controls, each detected: stale KV scale word (changed after token 4), K row written one row
too far, V write dropped, all writes suppressed over a stale memory, overflow at position 48 flagged.  The tWR+1 spacing control lives in the write test:
on the KV path the precharge follows a row long after tWR, so a tWR+1 model gives 0 violations there (printed as information).
The old tests still pass (layer-seq-test, bitnet-generate-test, sdram-test, bitnet-memmap-test).

## 6. Real model, local evidence (not CI, nothing committed besides the code)  [sim]

`bitnet-generate-real` (JIT build about 4 min once), reference `real_golden.py` (fxref), prompt ids [438,453,259,404], 40 steps (4 prompt + 36 generated),
context 1..40, KV in SDRAM (`realKvCfg`, 256 positions).  Result: all 40 tokens equal fxref, 400/400 trace segments equal, every step's logits sha256 equals
fxref's; sha256 of the concatenated 40 x 4096 int64 LE logits `4c96f3275fb1ebcb393db0a8973d2d260af9097d2535562a0e9f8324f1a99253`; 0 SDRAM violations,
0 binding violations, KV and arbiter status 0.  Wall time 331 s (including the JIT build) for 40.2 M cycles.

Cycles per token [sim]: context 1: 858 072; 8: 902 849 / 912 008 (sample 7-8); 16: 970 920 (token 15 -> 978 495); 40: 1 152 556.  Slope about 7.5 k cycles per
position (previous internal-cache build: 5.4 k per position, 850 k at context 1).  KV traffic over the 40 tokens [sim]: 128 write requests per token
(8 layers x 8 heads x K/V, 64 B each: 8 192 B per token), 1 679 360 words read in total = sum over t of t x 128 x 16 words (at t = 40: 327 680 B).
[est] at 256 positions: 2 097 152 B read and 8 192 B written per token (the earlier estimate of 1 376 256 / 5 632 used the former token-major layout and byte counts without row padding);
cycles per token at 256 [est, linear extrapolation of the slope] about 0.86 M + 255 x 7.5 k = 2.8 M, i.e. 28 ms at the assumed 100 MHz (a bandwidth argument gives a lower bound
of 2.1 MB / 400 MB/s = 5 ms for the KV reads, the rest is the per-row request overhead).  Not measured beyond 40 positions.
