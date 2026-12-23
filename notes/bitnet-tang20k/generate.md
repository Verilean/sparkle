# BitNet generation through the SDRAM path (simulation) and the PC host

Issue sparkle-bitnet-generate.  Integrates three earlier results: the layer sequencer (`layer-seq.md`), the generated placement table
(`memmap.md`) and the SDRAM controller + stream reader with its behavioural model (`sdram.md`).  Everything here is **simulation**
(JIT of the generated hardware against a Lean behavioural SDRAM model).  No synthesis, no place and route, no timing, no board.

Labels: **[sim]** = measured in a simulation run here; **[est]** = arithmetic from measured or assumed numbers, not simulated;
**[assumed]** = a parameter with no primary source (SDRAM timings and clock: see `sdram.md`).

## What runs end to end

```
host (python3 -I pc_host.py)           simulation of the hardware top (`genTop`)                     model
 tokenizer.json (pinned, BPE 4096)       layerSeq  --req(base,len,hdr)-->  weightBind  --req(addr,len)-->  sdramTop  <-pins->  SDRAM model
 ids --SLIP+CRC frame (stdin)--------->  (whole transformer,  <--words--     (alignment,    <--stream---   (init, refresh,        (checks 18
 ids <--SLIP+CRC frame (stdout)--------   argmax, token loop)                  header inject)               open page, FIFO)        rules)
 detokenize, print
```

* `IP/BitNet/Seq/GenTop.lean` — `genTop cfg params`: the three hardware pieces in one Signal loop, plus the SDRAM data pins.
* `IP/BitNet/Seq/WeightBind.lean` — the binding (new).  `IP/BitNet/Seq/Placed.lean` — configurations whose addresses come from the generated
  tables.  `IP/BitNet/Seq/{Config,LayerSeq}.lean` — extended (below); behaviour with the old abstract layout is unchanged (`layer-seq-test` passes, cycle counts identical).
* `Tests/BitNet/GenDriver.lean` (bench: model, trace tap, acceptance helpers, frame layer), `GenerateTest.lean` (CI), `GenerateReal.lean` (local).
* `notes/bitnet-tang20k/generate/`: `gen_sdram_fixture.py` (synthetic image), `pc_host.py` (host), `real_golden.py` (local fxref reference of the real model).

## 1. Binding of the weight port to the SDRAM controller

**Single source of addresses.**  `memmap.py` stays the only place that decides addresses.  It now also emits the table of the small synthetic
configuration (`python3 -I memmap.py lean --cfg small --ns TableSmall > IP/BitNet/Placement/TableSmall.lean`; `test_synth.py` fails if either
committed table differs from the generator's output).  `SeqCfg.placed : Option Placed` carries layer-0 word addresses (byte address / 4) and the
layer stride read from the table constants; `mkOps` takes every request base from it.  The contiguous layout of `Config.lean` is still used when
`placed = none` (the old test) and for nothing else.  Test: every address the sequencer uses, for every layer, equals the table entry found **by name**
(`blocks.L.q.weight` ...), and the table is uniform in the layers (one stride for every tensor and the scale records).

**Format differences handled explicitly** (the sequencer expects a header word `M | k<<16` in front of every matrix and a 19-bit norm word; the placement stores
scale records separately and norm weights as int32):

| difference | handling |
|---|---|
| matrix header word is in the scale record `blocks.L.scales` (6 words), not in front of the matrix | `Op.hasHdr/hdr`; the sequencer outputs `reqHasHdr, reqHdr`; the binding first reads the record word, forwards only it, then streams the matrix words (`reqLen - 1`) |
| norm weights are int32 words (value < 2^19) | the sequencer masks to 19 bits as before; identical for the stored non-negative values (checked: image decodes to the golden stream) |
| the stream reader needs BL = 8-word aligned address and length | the binding widens every read to the enclosing 8-word span and pops and drops the words before and after; the placement pads every tensor to a 32-byte burst, so the widened read never leaves the allocation |
| embedding row (`tok * D/16` words) and the 2-word global record are not aligned | same widening (in the real configuration an embedding row is 20 words at `tok * 20`) |
| sequencer address 24 bit, controller 21 bit (words) | status bit 1 of the binding flags any address or span that does not fit; the real table ends at 1.06 M words (< 2 M) |

Placement check of the alignment: all tensor, scale-record and stride addresses of the small and the real table are multiples of 8 words (the generator aligns
to 32 bytes); only the embedding rows and the global record need the widening.  [sim] the widening costs 784 of 61 736 words read for 8 tokens of the small
configuration (1.3 %) and 2 422 of 5 004 832 for 7 tokens of the real one (0.05 %).

**One request at a time.**  The binding finishes a request (including dropped tail words) before taking the next; the sequencer holds its request
until acknowledged, so a request arriving while the previous tail is drained is simply taken later (not an error).  Cost: [sim] about 36 SDRAM requests
per token (24 sequencer requests + 12 header reads) in the small configuration; request set-up is not overlapped with the previous stream.

**KV cache: stays internal for now (decision).**  The sequencer keeps K/V and their absmax in its own memories (16-bit addressed: `L * MAXPOS * D < 65536`).
Reason: the KV path needs a write port to the controller (the controller has one, untested with the sequencer), a read pattern per head and
position (attention reads K prefix and V prefix per head, serial today), and the attention/softmax timing is built on one-cycle on-chip reads.  Moving it is a
separate step with its own acceptance test.  **It must happen for any real context**: [est, memmap.md] BSRAM has room for about 6 tokens
of KV (16 free blocks), the placement already reserves `kv.L.{K,Ka,V,Va}` in SDRAM (1.31 MiB at 256 positions), and the SDRAM traffic of the KV at 256 positions is
1 376 256 bytes read + 5 632 written per token ([est], arithmetic from the table).  The real-configuration runs below use 16 positions of internal cache: that is a
simulation convenience (the JIT has no block limit), **not a configuration that fits the device**.

## 2. Test (CI group `bitnet`): `lake exe bitnet-generate-test`  [sim]

Seeded synthetic small configuration (D 80, 2 heads, 2 layers, FFN 160, vocab 64; the data of `layer-seq-test`, seed 7), SDRAM image packed by the placement packer
(`Tests/BitNet/golden/layer_seq_sdram/image.txt`, 31 776 bytes, sha256 `1814b17915e0322eaa4cbf6bda39cd2652352b1b0f43eb7386a913c6ecff2c9a`, synthetic), loaded into the model memory.

| check | result |
|---|---|
| sequencer addresses = table entries by name (all layers); table uniform; 8-word alignment | pass |
| image read through the table = the sequencer's golden word stream (every tensor, header words, norms masked) | pass, 0 differences |
| prompt [5,17,33] + greedy generation, 8 tokens: all 608 trace segments (every intermediate vector of every layer, per-token logits and tokens) | bit-exact vs fxref |
| generated sequence | [38,58,59,16,59,35] = fxref |
| SDRAM protocol violations (model: 18 rule classes incl. tRCD tRP tRC tRAS tWR tMRD tRFC readTrunc rowClosed refreshMissed initOrder) | 0 |
| weight words consumed | 60 952 = 8 x 7 619 |
| refresh | 175 after power-up in 123 487 cycles, largest gap 711 (limit 780), 90 of them between two read bursts |
| acceptance predicate `accepts` | 20 meta-controls rejected (wrong value/digest/count/token, missing/extra token or segment, reorder, timeout, not done, binding violation x2, one SDRAM violation, word missing/extra, no refresh, gap too large, no refresh between reads, empty record) |
| negative controls (2 tokens each) | wrong base address (layer-1 q requested, table address holds k): detected at the first layer-1 matrix; stale image bytes (one byte of layer-1 down, one of layer-0 up): detected; refresh starvation (controller interval 3000, device limit 780): `refreshMissed` at cycle 20 849 |

Cycles per token [sim]:

| token (context) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| SDRAM path | 14248 | 14615 | 14926 | 15204 | 15611 | 15939 | 16275 | 16639 |
| in-memory port (`layer-seq-test`, one word per cycle) | 13449 | 13785 | 14121 | 14457 | 14793 | 15129 | 15465 | 15801 |

The SDRAM path costs 747 to 838 cycles more per token (5.5 % to 5.9 %): request set-up and the row changes of the controller, header reads, tail drain.  SDRAM init takes
20 077 cycles once (the assumed 200 us wait).  Wall time of the test: the JIT C compile of one design takes about 170 s (two designs: normal and starved controller), the
simulation of all runs a few seconds.

## 3. Real model, local evidence (not CI, nothing committed except the code)  [sim]

* Image: `memmap.py pack` on the pinned `model_packed.bin`: 2 879 008 bytes, sha256 `1b0d2acc43ca917e5ec07e7926798325abdf16def7d804b7cfa74235f2d4cf4b` (read-back equals fxref, 0 mismatches).
* Reference: `real_golden.py` = `fxref.FX.step` on the same model, same input ids.
* Run: `bitnet-generate-real IMAGE GOLDEN`: the real configuration (D 320, 8 heads, 8 layers, FFN 1280, vocab 4096) through sequencer, binding, SDRAM controller and model;
  compared per step: the output of each of the 8 layers, the 4096 logits and the token, value by value; zero SDRAM violations required.

| run | prompt ids | steps | result |
|---|---|---|---|
| first token | [1] | 1 | token 199; logits sha256 (int64 LE) `c8dccc6b9dc4ebfcd39426db85bcfdf604880ba8c392fd639a991526f77a2190` equals fxref's; 850 483 cycles |
| text | [438,453,259,404] ("Once upon a time") | 7 (4 prompt + 3 generated) | tokens [453,259,404,12,408,282,259] = fxref; every step's logits sha256 equals fxref's (list below) |
| all KV positions of this build | same prompt | 16 (4 prompt + 12 generated) | all 16 tokens = fxref, all 160 trace segments (layer outputs, logits, tokens) equal, every step's logits sha256 equals fxref's; sha256 of the concatenated 16 x 4096 int64 logits `fec89a2daa7bc344950f147c4cb2f5c17cd2a08f9b6b12daf0b83a52140fd918`; 14 273 184 cycles in total |

Logits sha256 per step of the 7-step run (both sides): `1b6968cc...aabb0`, `180af41f...99fa`, `abe07b8b...98a4`, `0367db50...2858`, `2d2f7e59...9b61`, `3812f2d2...2041`, `795834b7...cd26`
(full values in the report).  Decoded with the pinned tokenizer the 7 steps give "Once upon a time, there was a", the 16 steps "Once upon a time, there was a little girl named Lily. She loved to play".

Cycles per token [sim] (context 1..16): 850 479, 855 900, 861 257, 866 622, 871 845, 877 202, 882 921, 888 004, 893 428, 898 986, 904 347, 909 649, 915 014, 920 397, 925 883, 931 119 (about +5.4 k per cached position).  Weight words per token 714 630.
SDRAM statistics for the 7 steps: 6 086 330 cycles, ACT 27 581, PRE 27 581, REF 8 607 (8 599 after power-up, 7 414 of them between read bursts, largest gap 711), RD bursts 625 604
(5 004 832 words read, 5 002 410 consumed), 588 sequencer requests, 0 SDRAM violations, 0 binding violations.  For the 16 steps: ACT 63 067, REF 20 216 (16 958 between read bursts, largest gap 711),
1 429 952 read bursts, 1 344 requests, 11 434 080 words consumed, 0 violations.

Against the earlier estimate (`layer-seq.md`: 0.8-0.9 M cycles per token at context 1, +6 k per position): measured 0.85 M and +5.4 k, i.e. the estimate was right; the stream is 714 630 words
of the 850 k cycles (84 %), the other 136 k cycles are norms, quantisation, RoPE, attention and drains.  [est] At the assumed 100 MHz that is 8.5 ms per token (about 117 tokens/s); the clock
is not known and nothing is placed or timed, so this is arithmetic only.

Run cost: the JIT C compile of the real design takes about 4 minutes (once per build directory); the simulation runs at about 40 k cycles per second including the Lean SDRAM model
(14.3 M cycles in 6.5 minutes).  So tens of tokens are practical; the stop at 16 is the sequencer's 16-bit KV cache address (`L * MAXPOS * D < 65536`: at most 25 positions), not run time.

## 4. PC host

`pc_host.py` (python3 -I; the pinned tokenizer needs the `tokenizers` package): tokenize, send, receive, detokenize, print.  **No model arithmetic on the PC.**
Link: SLIP framing of `IP/Net/SLIP.lean` (END C0, ESC DB, escapes DC / DD) around `type | seq | len16 | payload | crc32` (CRC-32 as `IP/Net/CRC32.lean`); PROMPT = max_new + u16 ids, GENERATED = u16 ids.
The simulation stand-in for the UART is the driver's stdin/stdout (`bitnet-generate-test --serve`, `bitnet-generate-real --serve`).  Self test (`pc_host.py --selftest`): ids
whose bytes equal END / ESC, 200 random payloads, flipped byte, bad escape, truncated frame all handled/rejected.  The frame layer is reimplemented in Lean in `GenDriver.lean` (for the driver side).
SLIP/UART modules for the board side exist in `IP/Net` (bit-level UART and SLIP deframer); they have not been connected to the sequencer top.

PC loop results [sim] (host process -> simulation driver -> host, frames over stdin/stdout):
* small synthetic configuration: ids [5,17,33], max_new 6 -> generated ids [38,58,59,16,59,35] = fxref (the driver's JIT compile 175 s, the run 4 s).
* real model: `pc_host.py --tok tokenizer.json --prompt "Once upon a time" --max-new 13` -> prompt ids [438,453,259,404], generated ids [12,408,282,259,406,454,505,360,14,313,509,266,362]
  (= the fxref tokens of the 16-step run above), printed text: `Once upon a time, there was a little girl named Lily. She loved to play`.  The PC did the tokenizer and the printing only.
The drivers print their diagnostics on stderr; stdout carries only the response frame.

## 5. Not done / remaining steps to a board top

Not done here: the KV cache through SDRAM; any synthesis, resource count or timing of `genTop` (the sequencer was never synthesised: its BSRAM use is the block model of `memmap.md`, not a
fit); a real clock and SDRAM pin timing (all SDRAM timings are assumed); overlap of requests (the next request could be issued while the previous tail drains: a few percent of the 6 %);
the RoPE rows from SDRAM (the sequencer still uses its internal ROM; the table's `rope` region is unused); a context longer than 16 positions in the sequencer (16-bit cache addresses,
internal memories); a sampling mode other than greedy.

Remaining steps, in order:
1. KV cache through the SDRAM controller (write path + per-head sequential reads), with its own acceptance test against fxref; then contexts up to 256.
2. Board top: UART (bit level) + SLIP deframer/framer of `IP/Net` in front of `genTop`, the frame protocol above implemented in hardware (PROMPT in, token ids out); reset sequencing and PLL LOCK gating of the SDRAM
   init wait; I/O boundary checks (SDRAM pin directions and tristate DQ, clock phase / delay, 3.3 V banks, UART pins, reset); the I/O checks of the existing board flows.
3. Synthesis and place and route of the full top: LUT / BSRAM / DSP fit (the sequencer, tiled-linear, nonlinear units, FIFO, controller) and timing at the chosen SDRAM clock; revise the SDRAM parameters with
   the datasheet of the actual die (all are assumed here).
4. **User confirmation of the target and the programming action before anything is written to a board.**  No board was touched.
