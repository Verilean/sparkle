# Evidence for feasibility.md (scripts and logs)

Primary numbers are the **host run** (Python 3.13.17, torch 2.11.0, tokenizers 0.22.2,
numpy 2.4.4, CPU, python env built from nixpkgs). An earlier run in a job pod used torch
2.5.1 / tokenizers 0.20.3 / numpy 1.26.4; where it differs this is stated in feasibility.md.
Model, code and tokenizer repository names and URLs are recorded in Issue
sparkle-bitnet-feasibility (not repeated here); the revision/commit/sha256 pins are below
and in feasibility.md. One log line (`tensors_check.txt` line 4, `meta` dict) had the dataset
repository identifier replaced by `<dataset-repository>`; nothing else was edited.

## Input files (download by revision, then check sha256)

Layout used by the scripts (`$I` = input dir, `$CODE` = extracted code archive):

| path | pin | sha256 |
|---|---|---|
| `$I/model_packed.bin` | model repository, revision `5807fbdabc6d71f19eb5b89e4abed191ef5ae0fd` | `48083ec5aac44ff28dbc50525802ce90740b3bc42eafd7e792e3609fae2075da` |
| `$I/qat_ternary_embed.pt` | same revision | `8634196b031278e3de52b2e715ae2cc00af62b3338e1247d1d724f6e65eefc9a` |
| `$I/dl/model/reference.json` | same revision | `c92f92e44f04ea14dd91724ad26b9e425c21e9985ffac0ab1643ea1d6f8f19f4` |
| `$I/dl/model/README.md`, `results.json` | same revision | `d25f918a...c5f0`, `92bf7631...9a1c` (full in feasibility.md) |
| `$I/dl/tok/tokenizer.json` | tokenizer/data repository, revision `0f68e203b2fc57b364c098259712aee33ac4e716` | `206f130b01e5fc396bd8183d4112b1af29bc4fad487b9660aaad960c2d8c9373` |
| `$I/dl/tok/meta.json` | same revision | `bcb550af72419d7439f5748517bc6d6558300222ed173d673884cd7279fa08dc` |
| `$CODE` = archive of code repository, commit `7ba1af7154c2aed780da445b241ef56a244173a6` | | archive `9024b0054c74681a188a3a9309ebf8367bb27e0efb65cb1fad17f512db707a06` |

How: fetch each file at the pinned revision/commit (hub download by revision for model and
tokenizer; source archive for the code commit), place them as above, run `sha256sum` and
compare. The repository locations are currently recorded only in the internal Issue
sparkle-bitnet-feasibility; a public retrieval path is not yet provided (open decision, see
feasibility.md). The scripts' own sha256 are in
`SHA256SUMS` here. Files are not committed (44 MB checkpoint).

Logs are committed as `.txt` (the repository ignores `*.log`).
`tiecheck.py` writes `tiecheck_torch2.5.1.txt` / `tiecheck_torch2.11.txt`: raw prompt and generated token IDs, torch
incremental / full-forward and numpy teacher-forced / free-running argmax, and the top-3 logits at every disagreement.
`intpath_torch2.5.1_host.txt` is `intpath.py` rerun on the host with torch 2.5.1 / numpy 1.26.4 (nixos-24.11 packages).

## Commands (run from this directory)

```
PY=python3      # python with the versions above (torch 2.11 / numpy 2.4.4, or torch 2.5.1 / numpy 1.26.4)
I=/path/to/inputs CODE=/path/to/code
"$PY" -I repro.py          "$I" "$CODE" > repro.txt
"$PY" -I tensors_check.py  "$I" "$CODE" > tensors_check.txt
"$PY" -I intpath.py        "$I" "$CODE" > intpath.txt      # 3 prompts x 2 variants
"$PY" -I tfcheck.py        "$I" "$CODE" > tfcheck.txt
"$PY" -I divcheck.py       "$I" "$CODE" > divcheck.txt
"$PY" -I mismatch.py       "$I" "$CODE" > mismatch.txt
# tie check, once per environment:
PY211=/path/to/python-torch2.11  PY251=/path/to/python-torch2.5.1
"$PY211" -I tiecheck.py "$I" "$CODE" > tiecheck_torch2.11.txt
"$PY251" -I tiecheck.py "$I" "$CODE" > tiecheck_torch2.5.1.txt
"$PY251" -I intpath.py  "$I" "$CODE" > intpath_torch2.5.1_host.txt
```
(`repro.py` sets 4 torch threads; the log header says 6 available.) Dependencies: torch,
tokenizers, numpy only.

## Prompts and token IDs (tokenizer above, no special tokens added)

| prompt | ids | len |
|---|---|---|
| `Once upon a time` | 438 453 259 404 | 4 |
| `One day, a little girl named Lily found a` | 427 358 12 259 406 454 505 360 601 259 | 10 |
| `The big dog and the small cat were` | 378 412 625 265 263 798 701 434 | 8 |

reference.json prompt (8 tokens, decoded "Once upon a time there was a little") is read from
the file. Generated token IDs are printed in `repro.txt` (first 20) and recomputable.

## Context / cropping semantics

- `LM.generate` crops the input to the last `maxT=256` tokens per step (`idx[:, -maxT:]`) and
  recomputes the full forward each step (no KV cache in the reference); RoPE positions
  restart at 0 in every call. All runs here have prompt + 128 new tokens <= 138 < 256, so
  **no cropping ever happens**; the context is simply the whole sequence from position 0.
- `tfcheck.py`, `divcheck.py`, `intpath.py` build the torch greedy sequence with the same
  uncropped full-forward loop (argmax of the last position), 128 new tokens.
- `intpath.py` numpy path: incremental, one token per step with an explicit KV list,
  positions 0..len-1. **Teacher-forced (TF)** = feed the torch greedy sequence (prompt +
  128 tokens) token by token and compare numpy argmax at every generated position with the
  torch full-forward argmax on the same sequence (128 positions per prompt; positions from
  the last prompt token on). **Free-running (FR)** = numpy feeds its own argmax back.
- Sampled runs (`repro.py`): `torch.manual_seed(1337)`, temperature 0.8, top-k 100;
  greedy: temperature 1e-5, top-k 1.

## Results (host run, torch 2.11.0)

- `repro.txt`: reference.json argmax per position 8/8; last logits max|diff| 5.7e-6
  (rel 5.2e-7); greedy runs deterministic.
- `tfcheck.txt`: torch full-forward argmax equals incremental greedy at every generated
  index for all 3 prompts (no disagreement). Smallest top-1/top-2 logit gap during greedy:
  0.0407 (idx 19), **0.0041 (idx 107, prompt 2)**, 0.0301 (idx 12).
- `divcheck.txt` (prompt 2): numpy FR first differs from torch at generated index 107. There
  torch top-2 logits are 11.2533 / 11.2575 (gap 0.0041) while the numpy integer path has
  11.2364 / 11.2603 with the **other** token on top (304 vs 263). numpy TF and FR logits on
  the same history are identical (max diff 0.0), TF numpy top-1 agreement 127/128.
- `intpath.txt`, fp32 KV: TF top-1 128/128, 127/128, 128/128 = **383/384** (prompt 2 miss is
  the same index 107); FR identical for 128, 107, 128 tokens. Final-logit max abs error
  0.084 / 0.093 / 0.091, rel L2 4.1e-3 .. 5.4e-3; block-7 rel L2 6.8e-3 .. 8.5e-3.
  int8 KV: TF 127, 127, 128 = **382/384**; FR identical for 19, 60, 128 tokens; logit max abs
  0.148 / 0.139 / 0.104, rel L2 6.1e-3 .. 6.7e-3; block-7 rel L2 1.04e-2 .. 1.07e-2.
  Accumulator maxima (|acc|, per variant): fp32 KV q 15936 k 15866 v 17284 o 5744 up 9058
  down 4432; int8 KV o 5724 up 9807 down 4440.
- `mismatch.txt`: the single weight (blocks.1.down.weight row 77 col 748) has
  W/g = -0.500000060, packed value 0, recomputed -1 (also in float64).
- Earlier pod run (torch 2.5.1): fp32-KV TF top-1 was 384/384 (cause not
  explained; it does not reproduce on the host with the same versions, where the same
  near-tie gives 383/384); the free-running split at 107 was the
  same. Other numbers were within the ranges quoted in feasibility.md.
