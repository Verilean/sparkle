# Small ternary LM on Tang Nano 20K: feasibility notes

Status: **PC reproduction, checkpoint tensor inventory and integer-path reference experiment
done**; primary numbers are from a rerun on the host (torch 2.11.0), see
`evidence/README.md` (scripts, logs, exact commands, input pins). An earlier pod run used
torch 2.5.1; differences are stated where they exist. SDRAM clock still an **assumption**
(no primary source offline). Tags: **(measured)** = run on the real files in this study, **(derived)** =
arithmetic from measured/code facts, **(est.)** = assumption or estimate.
The weight files were hashed locally in the second pass: `model_packed.bin` and
`qat_ternary_embed.pt` match the hashes in the table below (**measured**).

## Provenance of the candidate

The candidate model repository and candidate code repository are an **individual's
under-trained TinyStories derivative, not an official release**. Validation loss 2.31
(ppl 10.1) on held-out TinyStories only; no standard benchmarks (card, own words).

| item | pin | how obtained |
|---|---|---|
| candidate model repository (URL recorded in Issue sparkle-bitnet-feasibility) | revision `5807fbdabc6d71f19eb5b89e4abed191ef5ae0fd` | hub API |
| candidate code repository (URL in the Issue) | commit `7ba1af7154c2aed780da445b241ef56a244173a6` | hosting API; archive sha256 `9024b005...a1c` (`9024b0054c74681a188a3a9309ebf8367bb27e0efb65cb1fad17f512db707a06`) |
| tokenizer + data (a separate dataset repository named in the card; URL in the Issue) | revision `0f68e203b2fc57b364c098259712aee33ac4e716` | hub API |

Model repository files (size; sha256 = LFS oid from the hub tree API at that revision; recomputed locally for
`model_packed.bin` and `qat_ternary_embed.pt`, marked "local" where recomputed):

| file | bytes | sha256 |
|---|---|---|
| model_packed.bin (local) | 2,313,205 | 48083ec5aac44ff28dbc50525802ce90740b3bc42eafd7e792e3609fae2075da |
| qat_ternary_embed.pt (local) | 44,668,509 | 8634196b031278e3de52b2e715ae2cc00af62b3338e1247d1d724f6e65eefc9a |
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
`wasm/kernel.c` 34a18e4f...e2, `LICENSE` 56f142ca...be39. Source URLs are recorded only in
the internal Issue sparkle-bitnet-feasibility. **The public retrieval path is not complete**:
the pins above and `evidence/README.md` verify files once obtained, but an outside reader
cannot yet locate the repositories from this repository alone. Whether the URLs may be
published is an open decision; publishing them (or an equivalent public source list) is a
required condition before this note is used as reproducible public evidence.

### Licenses
- Model card front matter: `license: mit`. The model repository has **no separate license
  file** in its file list (only the card field).
- Code repository: `LICENSE` is the standard MIT text ("Permission is hereby granted, free
  of charge, ...") with the individual's copyright line.
- Tokenizer / dataset repository: **no license stated** (no README, no card; file list is
  `.gitattributes, meta.json, tokenizer.json, train*.bin, val.bin`). The card names the
  original TinyStories dataset only as a citation; its license is **not stated in the
  candidate materials** and was not checked here. Treat tokenizer and training-data license
  as **unknown / missing** until verified. The MIT of the model card field and of the code
  repository does **not** cover the tokenizer or the data; redistributing the tokenizer
  (e.g. in a bitstream or a repository) or training data needs a separate license resolution.

### Inference code (read in full; run only for the PC reproduction below)
`bitllm/model.py`, `quant.py`, `pack.py` read in full. No network, subprocess or exec in the
model/quant/pack path (`data.py` downloads data; not needed). `sample.py` uses
`torch.load(..., weights_only=False)` — **unsafe for untrusted pickles; do not use it**.
The packed loader `load_packed` parses a JSON header + raw blobs (no pickle).
**The public loader expands packed ternary to float32 (`states * scale`)** and runs a float
`F.linear`; we will not use that on the FPGA, fine for a PC reference.

## (2) Tensors and forward pass

Config (*card + results.json*): vocab 4096, d 320, 8 layers, 8 heads (head dim 40), FFN
1280 (mult 4), trained context 256, W1.58A8, tied ternary embedding/head.

Tensor inventory **derived from `model.py`/`pack.py`** (confirmed against the checkpoint, see (2) Checkpoint inventory):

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
accumulators and one dequantize multiply (activation scale x weight scale) per output;
**verified** in (2b) against the float reference up to fp32 rounding and rounding flips.

## (1b) PC reproduction (measured)

Primary run: host, **Python 3.13.17, torch 2.11.0, tokenizers 0.22.2, numpy 2.4.4** (CPU).
The earlier pod run used Python 3.11.11, torch 2.5.1, tokenizers 0.20.3, numpy 1.26.4; the
quoted sampled/greedy texts are identical in both runs where compared (greedy text) and the
reference numbers differ only at the 1e-6 level (pod 2.4e-6, host 5.7e-6 max abs).
Driver `evidence/repro.py` (log `evidence/repro.txt`) loads `model_packed.bin` with the candidate
`load_packed_model` (JSON header + raw blobs, no pickle; `.pt` only ever loaded with
`weights_only=True`) and calls the candidate `LM.generate`. Command:
`python -I repro.py $INPUT_DIR $CODE_DIR` (CODE_DIR = extracted archive at commit 7ba1af71);
prompt token IDs, input pins and cropping semantics are in `evidence/README.md`.

- **reference.json** (8-token prompt "Once upon a time there was a little", argmax per
  position, last-position logits): argmax per position **8/8 agree**; last-position
  logits max abs diff 5.7e-6 on the host (relative to max |logit| 11.1: 5.2e-7; pod 2.4e-6), top-1 and top-10 sets
  identical. The packed file reproduces the author's reference.
- Sampled, `torch.manual_seed(1337)`, temperature 0.8, top-k 100, 128 new tokens, prompt
  "Once upon a time": "Once upon a time, there was a little girl who wanted to learn what
  was going to do. She had never been so scared. Suddenly, she saw a big, mean boy. The man
  was worried. He wanted a place to be a bird, so he ran towards them. ..." (fluent
  sentences, weak coherence across sentences, as expected for ppl 10).
  Prompt "One day, a little girl named Lily found a": "... found a small box in the woods.
  She was so excited to go inside to wash her paper. She put on her original blue dress ..."
- Greedy (temperature 1e-5, top-k 1), 128 tokens, run twice: **identical** (deterministic).
  "Once upon a time, there was a little girl named Lily. She loved to play with her toys
  and run around outside. One day, she saw a big, red ball in the park. She wanted to play
  with it, but her mom said it was too expensive. ..." and it falls into repetition ("She
  tried to fix it, but it was too hard." repeated). Full texts in `repro.txt`.
- CPU time for the four 128-token runs plus loads: 6.9 s wall (not a hardware figure).

## (2) Checkpoint inventory (measured)

`evidence/tensors_check.py` (log `tensors_check.txt`) lists every tensor of the packed file and compares with the `.pt`
(`weights_only=True`). The header (12,009 B JSON) says: format_version 2, full_dtype
fp32, tied_head true, config = vocab 4096, d 320, 8 layers, 8 heads, mult 4,
weight_mode ternary, embed_mode ternary, act_bits 8; counts ternary 11,141,120, fp32
18,240. File = 8 magic + 4 length + 12,009 header + 2,301,184 blob = 2,313,205 B (blob =
2,228,224 ternary base-3 + 72,960 fp32).
- **82 tensors**: 49 ternary (embed.weight 4096x320; per block q,k,v,o 320x320, up
  1280x320, down 320x1280) + 33 fp32 (per block attn_norm, subln, ffn_norm 320, ffn_subln
  1280; final_norm 320). `head.weight` exists only in the `.pt` (tied; `torch.equal` with
  `embed.weight` is true) and is not stored in the packed file. All `.pt` tensors are
  float32 (training master weights, not ternarised). **The code-derived inventory above is
  confirmed in names, shapes and counts**; nothing differs.
- Element totals: ternary 11,141,120, fp32 18,240, total 11,159,360 (matches).
- Ternary value counts over all 49 tensors: -1: 3,593,710, 0: 3,863,173, +1: 3,684,237
  (zero fraction 0.3467). Per-tensor counts are in `tensors_check.txt`; every body matrix
  has zero fraction 0.31-0.37 and a roughly symmetric -1/+1 split; embed: -1 329,902,
  0 625,305, +1 355,513 (zero 0.477, the most sparse tensor).
- Scales (fp32, per tensor): embed 0.074748; body 0.0160-0.0353 (q 0.0314 at block 0 up to
  0.0353 at block 7; v 0.0220-0.0240; o 0.0161-0.0325; up 0.0226-0.0295; down
  0.0169-0.0279). All 49 listed in `tensors_check.txt`.
- **Packed file and `.pt` agree**: recomputing `g = mean|W|` and the states from the `.pt`
  master weights gives file scales within 7.5e-9 (1 ulp) for all 49 tensors; states
  identical for 48/49 tensors and for embed. **One deviation**: in `blocks.1.down.weight`
  a single weight (row 77, col 748) has `W/g = -0.50000006`, i.e. just beyond the -0.5 rounding
  boundary (a near-boundary case, not exactly on it), and is 0 in the packed file but -1 on recomputation from the `.pt` (1 of
  409,600 weights; `evidence/mismatch.txt`; the same in float64). The packed file is the reference used everywhere below. The 33 fp32 norm
  tensors are bit-identical to the `.pt` (max abs diff 0). (The `.pt` note field says "41
  RMSNorm vectors" in fp16; the file has 8x4+1 = 33 norm tensors, stored fp32; 41 is
  a discrepancy in the author's wording, not investigated.)
- Differences from the code-derived expectations: none in shapes/dtypes. Worth knowing:
  the embedding is much sparser (47.7% zeros) than the body; scales differ per layer by
  2x, so each of the 49 scales must be kept.

## (2b) Integer-path reference experiment (measured; reference only, not hardware)

`evidence/intpath.py`: independent numpy forward (own packed-file parser, no candidate code
in the numpy path). Activations to every BitLinear: per-token absmax int8
(`round(x*127/s)`, half-even), ternary x int8 products accumulated in **int32**, **one fp32
multiply per output element** of a matrix (`s/127 * w_scale`, i.e. one scalar dequantize
per element of the output vector) to dequantize; RMSNorm, RoPE, softmax, attention,
ReLU^2, residuals fp32; head on unquantized fp32 activations as in the code. Compared with
the torch reference (candidate code on the packed file), 3 prompts, 128 greedy tokens each.
**Host run, torch 2.11.0 / numpy 2.4.4** (`evidence/intpath.txt`); TF = teacher-forced on the
torch greedy sequence, FR = free-running numpy greedy (definitions in `evidence/README.md`):

| variant | block-L7 rel L2 | final logits max abs / rel L2 (max logit ~17) | TF top-1 | FR identical prefix (of 128) |
|---|---|---|---|---|
| int8 act x ternary, fp32 KV | 6.8e-3 .. 8.5e-3 | 0.084 .. 0.093 / 4.1e-3 .. 5.4e-3 | **383/384** (128, 127, 128) | 128, 107, 128 |
| + int8 KV (per token per head scale, k after RoPE and v) | 1.04e-2 .. 1.07e-2 | 0.104 .. 0.148 / 6.1e-3 .. 6.7e-3 | 382/384 (127, 127, 128) | 19, 60, 128 |

Separate experiments, same prompts, same scripts, context = prompt + 128 generated tokens,
fp32 KV appended per token (no cropping below the 256 trained context), greedy argmax:

| run | machine | torch / numpy | TF top-1 (p1, p2, p3) | FR identical prefix | evidence |
|---|---|---|---|---|---|
| A | job pod (earlier) | 2.5.1 / 1.26.4 | 128, **128**, 128 = 384/384 | 128, 107, 128 | earlier pod log, not committed; numbers quoted from it |
| B | host | 2.5.1 / 1.26.4 (same nix store path as A) | 128, **127**, 128 = 383/384 | 128, 107, 128 | `evidence/intpath_torch2.5.1_host.txt` |
| C | host | 2.11.0 / 2.4.4 | 128, **127**, 128 = 383/384 | 128, 107, 128 | `evidence/intpath.txt` |

On one history (prompt 2, generated index 107, the 107 earlier tokens identical in every run;
raw IDs in `evidence/tiecheck_torch2.5.1.txt` and `evidence/tiecheck_torch2.11.txt`):

| run | torch incremental top-2 | torch full-forward top-2 | numpy TF top-2 | numpy FR top-2 |
|---|---|---|---|---|
| B (2.5.1) | 263: 11.25746, 304: 11.25335 | same | 304: 11.28393, 263: 11.25120 | same as TF |
| C (2.11) | 263: 11.25746, 304: 11.25335 | same | 304: 11.26034, 263: 11.23642 | same as TF |

In B and C the teacher-forced miss and the free-running split are the same event: a 0.004 torch
near-tie that the integer path resolves the other way. Run A's 128/128 for prompt 2 together
with its free-running split at 107 is **not explained**: B reproduces A's versions on the same
inputs and gives 127/128. The remaining differences between A and B are the machine (CPU, so
possibly different fp32 kernel paths at a 0.004 tie) and the run environment; this was not
bisected. A is kept only as a historical figure.

**Explanation of the one fp32-KV miss and the free-running split (runs B and C)**
(`tfcheck.txt`, `divcheck.txt`, `tiecheck_*.txt`): (a) torch full-forward argmax equals the
incremental greedy sequence at every generated index of all 3 prompts, so the torch
reference is self-consistent. (b) At index 107 of prompt 2 the torch top-2 gap is **0.0041**,
the smallest of all generated positions (others >= 0.030), while the numpy integer-path
logit error reaches ~0.1. (c) numpy teacher-forced and free-running logits on the same
history are **identical** (max diff 0.0), so there is no cache or execution-order difference
inside the numpy path. So the
claim is **not** "faithful everywhere": the integer path (with fp32 KV) agrees on the argmax
at 383/384 generated positions (one prompt-2 near-tie), and any position whose torch
top-2 gap is below roughly the logit error (~0.1) can flip. Greedy text can then diverge
(free-running 107/128 on prompt 2; the continuation after the flip remained fluent).
**int8 KV adds ~1% relative noise** (rel L2 6e-3 vs 4-5e-3 of the logits): TF top-1 382/384,
but free-running greedy text diverges early on 2 of 3 prompts (19 and 60 tokens; the
continuations stay fluent, e.g. "too hard" vs "too high"). Whether this matters for the
product goal is a judgment call; no loss/ppl was measured. A quality measurement on held
data (ppl with int8 KV) remains to be done.
Measured int32 accumulator extremes (3 prompts x 128 tokens, so not a bound): q 15,936,
k 15,866, v 17,284, o 5,744, up 9,807 (int8-KV run; 9,058 with fp32 KV), down 4,440 -> all fit in **int16 in practice**; the
worst case is 127 x 1280 = 162,560 (19 bits, **derived**), so hardware should use >= 19-bit
accumulators unless the observed range is separately justified.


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
at 256 the fp32 KV doubles to 5,242,880 B and RoPE to 40,960 B, giving a total of
**8,273,348 B** against 8,388,608 B: a margin of only **115,260 B** with the current
scratch/control reservations (65,536 B each). That is **marginal and unverified**, not
"does not fit": a larger scratch/control size or a real layout could push it over, or
it may fit; int8 KV fits comfortably. Context 128 remains the recommendation. Whether SDRAM can be used in full and whether activations fit in BRAM were
not checked (est.). Everything above is a **budget**, not a verified layout.

## (4) Per-token time: SDRAM bandwidth ceilings only (estimates)

The times and tokens/s in this section are **SDRAM transfer-bandwidth ceilings**, not token
latency. Not modelled: compute for the fp32 head (1.31M terms on unquantized fp32
activations, which an int8 x ternary lane array does not cover), nonlinear ops
(softmax/exp, rsqrt, reciprocal), scale/norm reads, KV writes, scratch traffic, and how
much of this overlaps with weight streaming. **Total tokens/s is therefore unknown.**

SDRAM facts: the board's embedded SDRAM is 64 Mbit SDR, 32-bit wide (board vendor's
comparison table and a press article, found by web search). **The clock is not stated in
what we found, and no primary source (datasheet/schematic) was reachable offline in the second pass either**; assumption (est.): 100 MHz -> 400 MB/s peak, 60% achievable (row
activations/refresh, sequential streaming of weights) -> **240 MB/s**; pessimistic 64 MHz
and 50% -> 128 MB/s. Datasheet clock limit must be confirmed.

Bytes read per token: weights 2,785,280 (all matrices incl. head; embedding lookup adds
80 B). KV read at position t = t x 640 values x 8 layers: at t=128, int8 655,360 B,
fp32 2,621,440 B (average over a 128-token run is half). Writes: 5,120 values (int8: 5 KB).

| case | bytes/token | 240 MB/s (ceiling) | 128 MB/s (ceiling) |
|---|---|---|---|
| int8 KV, t=128 | 3,440,640 | 14.3 ms | 26.9 ms |
| fp32 KV, t=128 | 5,406,720 | 22.5 ms | 42.2 ms |
| weights only (t~0) | 2,785,280 | 11.6 ms | 21.8 ms |

Ternary add/sub count per token = 11,141,120 (body 9,830,400 + head 1,310,720; the head's
1.31M terms act on fp32 activations, so they are fp32 adds/sign-selects, not int8 lane
operations, and need their own throughput assumption). With L lanes at f MHz (body-style
lanes only; head and nonlinear compute not included): body 9,830,400 terms at 100 MHz: L=16 -> 6.144 ms, L=64 -> 1.536 ms, L=4 -> 24.576 ms. A 32-bit bus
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

**Split (proposed, default):** PC: text input, tokenization (BPE), detokenization and
display only. FPGA: embedding, all 8 layers, KV cache, final norm, head logits and
**argmax (greedy)**, returning one token ID per step. *Optional later mode, separate from
this scope:* the FPGA returns top-k candidates and the PC samples; this exceeds the
PC input/tokenize/display scope and is not part of the baseline.

**Initial baseline: fp32 KV** (it fits at context 128, 5.37 MiB, and is the fidelity
reference). int8 KV is an **optional, quality-changing optimisation** (see 2b).
Bandwidth ceilings from the table (t=128, 128-240 MB/s effective, **bandwidth only, compute
excluded**): fp32 KV approx **24-44 tok/s**; int8 KV approx **37-70 tok/s**. Real token/s is
unknown until compute and overlap are specified or measured.

## Risks / open items
- Memory table (3) and bandwidth ceilings (4): **no number changed** after the checkpoint
  inventory (byte counts and op counts confirmed by the real tensor shapes); they remain
  budget/ceiling, not a verified layout or measured speed. Compute (fp32 head, nonlinear
  ops) and overlap are not modelled; token/s is unknown.
- SDRAM clock/bandwidth is still an **assumption** (100 MHz, 60% -> 240 MB/s; pessimistic
  128 MB/s): needs the board's SDRAM datasheet/schematic or a measured streaming test.
- int8 KV costs ~1% relative logit noise and early greedy divergence; quality (ppl) with
  int8 KV, fixed-point softmax/exp/rsqrt and fp16 norms is not measured.
- The primary numbers are the host rerun (torch 2.11.0 / tokenizers 0.22.2 / numpy 2.4.4); the
  earlier pod run (torch 2.5.1) differs only as stated in 1b/2b (notably fp32-KV TF 384/384
  vs 383/384 at a 0.004 near-tie, not reproduced on the host with the same versions). Scripts, logs and pins: `evidence/`.
- The integer path agrees on argmax except at near-ties (logit error ~0.1); outputs are not
  bit-faithful to the float reference.
- Tokenizer and training-data licenses are unknown and redistribution needs separate resolution (model/code MIT does not cover them). Model is an individual's
  under-trained TinyStories derivative (ppl 10.1), generation is repetitive under greedy.
