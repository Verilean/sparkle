# Small ternary LM on Tang Nano 20K: feasibility notes

Status: **partial**. Items (1b) text reproduction and the checkpoint-derived part of (2) were
**not done**: the weight files are served from a CDN host that does not resolve in the
sandbox (`Could not resolve host`), so no `.pt`/`.bin` was downloaded or hashed by us.
Everything below marked *code* or *card* comes from reading the pinned code/card and
counting; it must be re-checked against the real tensors once the files are available.
Estimates are marked **(est.)**.

## Provenance of the candidate

The candidate model repository and candidate code repository are an **individual's
under-trained TinyStories derivative, not an official release**. Validation loss 2.31
(ppl 10.1) on held-out TinyStories only; no standard benchmarks (card, own words).

| item | pin | how obtained |
|---|---|---|
| candidate model repository | revision `5807fbdabc6d71f19eb5b89e4abed191ef5ae0fd` | hub API |
| candidate code repository | commit `7ba1af7154c2aed780da445b241ef56a244173a6` | hosting API; archive sha256 `9024b005...a1c` (`9024b0054c74681a188a3a9309ebf8367bb27e0efb65cb1fad17f512db707a06`) |
| tokenizer + data (a separate dataset repository named in the card) | revision `0f68e203b2fc57b364c098259712aee33ac4e716` | hub API |

Model repository files (size; sha256 = LFS oid from the hub tree API at that revision, *not
recomputed by us*, except where marked "local"):

| file | bytes | sha256 |
|---|---|---|
| model_packed.bin | 2,313,205 | 48083ec5aac44ff28dbc50525802ce90740b3bc42eafd7e792e3609fae2075da |
| qat_ternary_embed.pt | 44,668,509 | 8634196b031278e3de52b2e715ae2cc00af62b3338e1247d1d724f6e65eefc9a |
| qat_ternary.pt | 44,669,133 | f683b12464ffbe7c605793ec017917c0da1c3e027bb4b4d0d3aa5884e555c283 |
| rung7_fp32.pt | 44,667,637 | ca58cb74f7af51596f68427c948d71db4bc562b2a4a5d7725d42ec7e28776661 |
| fp16_d128.pt | 8,447,517 | 1e5fc9a30005c361dc40423eb85ecfd31667239ed3f5d8db1e9ee96b751456c5 |
| kernel.wasm / kernel_relaxed.wasm | 22,834 / 23,403 | b31432ef...e389 / 2c540e93...d815 |
| README.md (local) | 12,583 | d25f918aade4b7c549d2db578962e42a2712655b8f8ca4bab08f9e772299c5f0 |
| reference.json (local) | 84,158 | c92f92e44f04ea14dd91724ad26b9e425c21e9985ffac0ab1643ea1d6f8f19f4 |
| results.json (local) | 3,124 | 92bf7631bd1ec995e32801b152dcce174f419fd1d06cfdc78738c41fb0f79a1c |

The card says the deliverable is `model_packed.bin`; the FPGA-relevant checkpoint is that
file (tensors for the ternary-embedding arm). The other `.pt` files are training arms.

Tokenizer (local): `tokenizer.json` 265,227 B, sha256
`206f130b01e5fc396bd8183d4112b1af29bc4fad487b9660aaad960c2d8c9373`; type byte-level BPE,
vocab 4096, `tokenizers` JSON format version "1.0", trained on the TinyStories text by the
candidate author (not a standard tokenizer). `meta.json` sha256 `bcb550af...dc08`
(`bcb550af72419d7439f5748517bc6d6558300222ed173d673884cd7279fa08dc`): vocab 4096, sep_id 0.
Library version of `tokenizers` used by the author is not recorded (code requires `>=0.20`).

Code files read (local sha256): `bitllm/model.py` 7fd6c7c7...a1 (`7fd6c7c72576e98b6db65ae7d39b6df817b7979876b0967c6a7787ba555ad04f`),
`bitllm/quant.py` e71fcf25...3820, `bitllm/pack.py` 381ef686...e551, `bitllm/sample.py` ac7f7184...5e72,
`wasm/kernel.c` 34a18e4f...e2, `LICENSE` 56f142ca...be39. (Full digests in the report-dir summary.)

### Licenses
- Model card front matter: `license: mit`. The model repository has **no separate license
  file** in its file list (only the card field).
- Code repository: `LICENSE` is the standard MIT text ("Permission is hereby granted, free
  of charge, ...") with the individual's copyright line.
- Tokenizer / dataset repository: **no license stated** (no README, no card; file list is
  `.gitattributes, meta.json, tokenizer.json, train*.bin, val.bin`). The card names the
  original TinyStories dataset only as a citation; its license is **not stated in the
  candidate materials** and was not checked here. Treat tokenizer and training-data license
  as **unknown / missing** until verified.

### Inference code (read, not run)
`bitllm/model.py`, `quant.py`, `pack.py` read in full. No network, subprocess or exec in the
model/quant/pack path (`data.py` downloads data; not needed). `sample.py` uses
`torch.load(..., weights_only=False)` — **unsafe for untrusted pickles; do not use it**.
The packed loader `load_packed` parses a JSON header + raw blobs (no pickle).
**The public loader expands packed ternary to float32 (`states * scale`)** and runs a float
`F.linear`; we will not use that on the FPGA, fine for a PC reference.

## (2) Tensors and forward pass

Config (*card + results.json*): vocab 4096, d 320, 8 layers, 8 heads (head dim 40), FFN
1280 (mult 4), trained context 256, W1.58A8, tied ternary embedding/head.

Tensor inventory **derived from `model.py`/`pack.py`** (not yet listed from the checkpoint):

| tensor | shape | count | kind in packed file |
|---|---|---|---|
| embed.weight (tied head) | 4096x320 | 1,310,720 | ternary, per-tensor fp32 scale (embed_mode ternary) |
| blocks.i.{q,k,v,o}.weight | 320x320 | 102,400 each | ternary, per-tensor fp32 scale |
| blocks.i.up.weight | 1280x320 | 409,600 | ternary, per-tensor fp32 scale |
| blocks.i.down.weight | 320x1280 | 409,600 | ternary, per-tensor fp32 scale |
| blocks.i.{attn_norm,subln,ffn_norm}.weight | 320 | 320 each | fp32 |
| blocks.i.ffn_subln.weight | 1280 | 1,280 | fp32 |
| final_norm.weight | 320 | 320 | fp32 |

Totals (arithmetic, matches the card): ternary 9,830,400 body + 1,310,720 embed =
**11,141,120**; fp32 norms 8x2,240+320 = **18,240**; total 11,159,360. 49 ternary tensors
(48 body + embed), so 49 fp32 scales. No biases, no positional table (RoPE, base 10000,
computed). Scale is **per tensor** `g = mean(|W|)`, states = round(clamp(W/g,-1,1)).

Packing as stored (*pack.py*): base-3, 5 weights/byte (1.6 bit/weight), per-tensor
ceil(n/5) bytes (all tensor sizes divide by 5, so no padding): 2,228,224 B for all ternary
weights. A **2-bit** packing (4/byte) takes **2,785,280 B** (body 2,457,600 + embed
327,680). Base-3 decode needs div/mod-3 or a 243-entry LUT per byte; 2-bit is simpler in
hardware and is what the budget below assumes. A 1.6-bit format would save 557,056 B.

Forward pass (*code*), per token, with precision in the reference (fp32 on PC):
1. Embedding lookup: ternary row x scale -> fp32 vector (320).
2. Per block: RMSNorm (fp32, eps 1e-6, learned weight) -> A8 fake-quant (per-token absmax,
   round-half-even, dequantized to float) -> q,k,v ternary matvec (fp32 accumulate,
   scale) -> RoPE on q,k (fp32, half-split rotation) -> causal attention with fp32 softmax,
   scale 1/sqrt(40), **q,k,v and scores not quantized** -> SubLN RMSNorm -> A8 -> o ->
   residual add (fp32).
3. FFN: RMSNorm -> A8 -> up -> **ReLU squared** -> SubLN RMSNorm (1280) -> A8 -> down ->
   residual add.
4. final RMSNorm -> head = embedding table (ternary x scale) on **unquantized fp32**
   activations (no A8 on the head) -> 4096 logits.
5. Sampling in the reference: temperature, top-k, multinomial (PC side is fine).

Because ternary x int8 products are exact integers, the A8 path can be done with integer
accumulators and one dequantize multiply (activation scale x weight scale) per output; the
reference's float emulation should match up to fp32 rounding (to be verified per layer).

## (3) Memory table, context 128 (8 MiB = 8,388,608 B)

Corrections to the rough figures: 2-bit weights are **2,785,280 B** (the ~2.86 MB figure
equals this plus the 72,960 B fp32 norms in decimal MB: confirmed). FP32 KV128 is
8 layers x 128 x 640 x 4 = **2,621,440 B** (2.5 MiB, "2.62 MB": confirmed).

| region | assumed format | bytes |
|---|---|---|
| ternary weights (body+embed/head) | 2-bit packed | 2,785,280 |
| 49 weight scales | fp32 | 196 |
| norm weights (18,240) | fp32 (alt. fp16: 36,480) | 72,960 |
| RoPE cos/sin, 128 pos x 20 pairs | fp32 (alt.: compute/CORDIC) | 20,480 |
| KV cache | **A: fp32** / **B: int8 + fp32 scale per token per head** | A 2,621,440 / B 655,360 + 65,536 = 720,896 |
| activations/scratch (x, q/k/v, ffn 1280, scores 8x128, logits 4096, int8 copies) | fp32 | ~40,000 -> reserve 65,536 (may live in BRAM instead) |
| control/program, tables (est.) | | reserve 65,536 |
| tokenizer tables | **stay on the PC** (PC does tokenize/detokenize) | 0 |

Total **A (fp32 KV)** = 5,631,428 B = 5.37 MiB, margin 2,757,180 B (2.63 MiB).
Total **B (int8 KV)** = 3,730,884 B = 3.56 MiB, margin 4,657,724 B (4.44 MiB).
(Calculation: weights+scales+norms+rope+scratch+control+KV.) The trained context is 256;
at 256 fp32 KV doubles to 5.0 MiB and total ~8.0+ MiB: **does not fit with fp32 KV**,
int8 KV fits. Whether SDRAM can be used in full and whether activations fit in BRAM were
not checked (est.). Everything above is a **budget**, not a verified layout.

## (4) Per-token time (estimates)

SDRAM facts: the board's embedded SDRAM is 64 Mbit SDR, 32-bit wide (board vendor's
comparison table and a press article, found by web search). **The clock is not stated in
what we found**; assumption (est.): 100 MHz -> 400 MB/s peak, 60% achievable (row
activations/refresh, sequential streaming of weights) -> **240 MB/s**; pessimistic 64 MHz
and 50% -> 128 MB/s. Datasheet clock limit must be confirmed.

Bytes read per token: weights 2,785,280 (all matrices incl. head; embedding lookup adds
80 B). KV read at position t = t x 640 values x 8 layers: at t=128, int8 655,360 B,
fp32 2,621,440 B (average over a 128-token run is half). Writes: 5,120 values (int8: 5 KB).

| case | bytes/token | 240 MB/s | 128 MB/s |
|---|---|---|---|
| int8 KV, t=128 | 3,440,640 | 14.3 ms | 26.9 ms |
| fp32 KV, t=128 | 5,406,720 | 22.5 ms | 42.2 ms |
| weights only (t~0) | 2,785,280 | 11.6 ms | 21.8 ms |

Ternary add/sub count per token = 11,141,120 (body 9,830,400 + head 1,310,720). With L
lanes at f MHz: 100 MHz, L=16 -> 7.0 ms, L=64 -> 1.7 ms, L=4 -> 27.9 ms. A 32-bit bus
delivers 16 two-bit weights per cycle, so ~16 lanes saturate the bus at peak; **bandwidth-
bound for L>=~10** (est.); the existing 64x64 matvec is a building block, a tiled version
streaming 2-bit weights is needed.

Non-ternary ops per token (*count from code*): attention q.k and p.v multiplies
2 x t x 320 x 8 = 655,360 at t=128 (real multiplies, int8 x int8 or fp); softmax 8 heads x
t x 8 layers = 8,192 exp (+ divisions); RMSNorm 33 instances, 18,240 element multiplies x2
+ 33 reciprocal-sqrt; RoPE 10,240 multiplies; squared ReLU 10,240 multiplies; A8
quant 48 per token (23,040 element mult+round, 48 divides); residual adds 2x320x8.
Total ~0.75M multiplies: small next to 11.1M adds, but needs a few multipliers (DSP) plus
exp, rsqrt, reciprocal units. Head output is 4096 logits: sending them over UART is the
cost problem (fp32 16 KB ~ 1.4 s at 115200 baud); do top-k/argmax on the FPGA and return
k candidates, or FPGA-side sampling.

**Split (proposed):** PC: text input, tokenization (BPE), detokenization, display, (optional)
sampling from returned top-k. FPGA: embedding, all 8 layers, KV cache, final norm, head
logits, top-k. Expected (est.): ~25-70 tokens/s (128-240 MB/s effective bandwidth, int8 KV, t=128);
**an order-of-magnitude figure, not measured**.

## Risks / open items
- Weights not downloaded -> tensor list, ternary value histogram, scale values and the
  PC reproduction (commands, seed, sampling settings, text) are **not done**.
- int8 KV, fp32 norms, activations math and SDRAM clock are assumptions; quality impact of
  int8 KV/attention fixed-point must be measured against the float reference.
- Tokenizer and training-data licenses are unknown.
