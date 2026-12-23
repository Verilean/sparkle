# Memory placement of the fixed-point BitNet model on Tang Nano 20K

Issue sparkle-bitnet-memmap. Tags: **(measured/simulated)** = a program was run here; **(est.)** = arithmetic on the table or an assumed
hardware figure. No hardware, no synthesis, no board. Formats are fxref `rec_cfg()` (`fixedpoint.md`), packed weights are the
TiledLinear format (`tiled-linear.md`), table sizes are those of `nonlinear.md`.

## Files
| file | role |
|---|---|
| `memmap/memmap.py` | generator (`table`, `summary`, `lean`, `pack`), mechanical checks, image packer + read-back. numpy only, `python3 -I` |
| `memmap/emit_lean.py`, `memmap/report.py` | Lean emitter, summary report |
| `memmap/placement_full.tsv` | generated placement table of the real config (124 SDRAM rows) |
| `memmap/test_synth.py` | seeded synthetic small-config image test + negative controls + "committed Lean table = generator output" |
| `IP/BitNet/Placement/Table.lean` | GENERATED Lean constants (says so in its header); the one source of truth stays `memmap.py` |
| `IP/BitNet/Placement/Check.lean` | hand-written acceptance predicate (capacity, alignment, disjoint, unique names, BSRAM budget) |
| `Tests/BitNet/MemMapTest.lean`, exe `bitnet-memmap-test` | `decide` theorems + runtime checks + negative controls; in CI group `bitnet` |

## Assumptions (parameters, NOT verified)
* SDRAM 8 MiB (feasibility.md). **Burst = 32 B (8 beats x 32 bit)** and **row = 1 KiB** are assumptions: every tensor starts on and is padded to a
  burst, so no burst straddles two tensors; the row check is implied by that as long as row % burst == 0.
* **BSRAM: 46 blocks x 18 Kbit for GW2AR-18** and the per-block aspect ratios (16Kx1 ... 512x36) are the vendor family figures as remembered; no
  primary source was reachable offline. Parameter `--bsram-blocks`. Memories <= 2048 bit are assumed to be distributed RAM (not counted).
* Bandwidths 240 / 128 MB/s are the feasibility.md assumptions (SDRAM clock unknown), not measured.

## Layout (real config: d 320, 8 heads, 8 layers, ffn 1280, vocab 4096, ctx 256)
SDRAM, in read order of one token (so the weight stream is one forward sweep): `global.scales` (EMBS, head dequant), `rope`
(256 rows, storage stride 80 B = 20 cos + 20 sin int16, already a multiple of the 16 B row alignment, so 20,480 B in total; one row read touches 3 bursts = 96 B transferred, because an 80 B row at a 16 B-aligned offset always spans three 32 B bursts), then per layer `scales` (6 x u32 `M | k<<16`), attn_norm, q, k, v, subln, o,
ffn_norm, up, ffn_subln, down; then final_norm and `embed.weight` (lookup of one row at the start, full scan as the head at the end);
then the KV region (runtime state, not in the image). Ternary tensors: 2 bit codes, 16 per 32-bit word, row n at word n*K/16 (K in {320, 1280});
padding bytes are 0x55 (code 01 = 0) and never consumed (the stream length is exactly N*K/16 words). Norm weights: int32 per element (fxref
`WM`, < 2^19; 32-bit words, 72,960 B total, same size as fp32). KV: per layer four arrays K / Ka / V / Va, token-major (K row = 320 int8, head-major;
Ka row = 8 x int16 absmax), so one layer's K or V prefix is one contiguous read.

| item | bytes |
|---|---|
| ternary (49 tensors, includes embed/head) | 2,785,280 |
| norm weights (33 vectors) | 72,960 |
| scale records (global + 8 layers, padded) | 288 |
| RoPE rows (256 positions) | 20,480 |
| **initialised image** | **2,879,008** |
| KV cache, int8 + int16 scales, ctx 256 (32 arrays) | 1,376,256 |
| SDRAM end / used | 4,255,264 / 50.7 % of 8,388,608 |

**Real model image (measured, packer run on the pinned `model_packed.bin`, nothing written to disk):** size 2,879,008 B,
sha256 `1b0d2acc43ca917e5ec07e7926798325abdf16def7d804b7cfa74235f2d4cf4b`, read-back of every tensor equals fxref's arrays (0 mismatches).
The 2,785,280 B ternary figure equals feasibility.md. The image and weights are not committed.

## Mechanical checks (all PASS for the real config and for the synthetic small config; `memmap.py summary`)
capacity; alignment (address and size multiples of the burst, padding < one burst); no overlap (sorted-adjacent and pairwise); no burst crosses a row;
unique names; every fxref tensor present exactly once (49 ternary incl. embed, 33 norms; plus 49 dequant (M,k), EMBS, HEADM, COS/SIN);
K % 16 == 0 and K domain {320, 1280}; initialised part is a prefix of the address space; BSRAM budget. Negative controls (synthetic test): overlap,
misalignment, beyond capacity, duplicate name, missing tensor, tensor listed twice, row-straddling address, BSRAM budget 1 block: each rejected.

## BSRAM (est., by block model; not synthesised)
Total **30 of 46 blocks**: architectural buffers 20 (x_res 1, xq 1, h 2, q/k/v 3, kq/vq/qq 3, attn_y 1, ffn_act 3, norm-weight ping-pong 5, weight FIFO 1),
buffers declared inside the existing units 10 (three RmsNorm instances 2048 x inW = 3+2+3, softmax S/E 1+1). Full list in `memmap.py summary`.
Logits are not stored (running argmax). The unit-internal buffers duplicate payload held elsewhere; 30 is an upper-bound style count, aliasing is not exploited.
**KV cache does not fit BSRAM beyond a few tokens**: 16 free blocks give at most 6 tokens by ideal bit packing (43,008 bit per token over 8 layers),
0 with one memory per array. KV with ctx 256 in BSRAM would need 702 blocks (per-array model; generator `--kv bsram` FAILs the budget check, as it should; since the review fixes the CLI then refuses to write any table/Lean/pack output, exits non-zero, and `summary` prints the failure and exits non-zero). So the
brief's "KV cache in BSRAM" is **not** achievable here; the KV cache lives in SDRAM (1.31 MiB at ctx 256), BSRAM holds only per-token working buffers.
RoPE as BSRAM ROM would cost 10 more blocks (`--rope bsram`, 40/46 total); placed in SDRAM it is 80 B stored per row, 96 B transferred (3 bursts) per token. The existing `ropeUnit` has an internal
mux ROM, so using the SDRAM rows needs an interface change (not done).

## Per-token SDRAM traffic and time (est.: arithmetic on the table, burst-rounded; bandwidth only, no compute, no refresh/row-miss model beyond the assumed %)
| cache length t | read B | write B | 240 MB/s | 128 MB/s |
|---|---|---|---|---|
| 1 | 2,864,352 | 5,632 | 11.96 ms (83.6 tok/s) | 22.42 ms (44.6 tok/s) |
| 128 | 3,546,848 | 5,632 | 14.80 ms (67.6 tok/s) | 27.75 ms (36.0 tok/s) |
| 256 | 4,234,976 | 5,632 | 17.67 ms (56.6 tok/s) | 33.13 ms (30.2 tok/s) |
Mean over t = 1..256: 3,555,296 B/token. Parts at t = 256: ternary 2,785,280, norms 72,960, scales 288, KV read 1,376,256, embed row 96, rope row 96. This
reproduces the feasibility.md figure at t = 128 within 3 % (3,546,848 vs 3,440,640 B: the difference is the norm weights, scales, rope and KV scales that
feasibility.md left out). These are ceilings, not token rates: compute, the fp32-free head, nonlinear units and overlap are not modelled.

## Context limits from the KV budget (est.)
SDRAM: after the 2,879,008 B image the KV arrays fit up to ctx 1024, but fxref MAXPOS, the RoPE table and the trained context are 256, so **256 is the limit
in practice; SDRAM capacity is not the constraint**. BSRAM: see above (6 tokens at best).

## Lean module
`IP/BitNet/Placement/Table.lean` defines `entries : List Entry` (name, addr, bytes, payload), `mems`, and constants the layer sequencer / stream reader can import:
`embed_weight_addr/_words`, `rope_addr`, `rope_rowBytes`, per-layer lists `layer_{scales,attn_norm,q,k,v,subln,o,ffn_norm,up,ffn_subln,down}_addr`, `layer_*_words`,
`kv_{K,Ka,V,Va}_addr`, row sizes. Regenerate with `python3 -I notes/bitnet-tang20k/memmap/memmap.py lean > IP/BitNet/Placement/Table.lean`;
`test_synth.py` fails if the committed file differs.

## Tests and results
* `python3 -I notes/bitnet-tang20k/memmap/test_synth.py` (seeded, synthetic d=64 / 2 layers / ffn 128): ALL PASS, incl. read-back, equality of the packer with
  the TiledLinear golden packer, determinism, corrupted-byte negative control, 8 negative controls of the checks. Synthetic image sha256 `a6a2f87f...433b`, 20,320 B (not committed).
* `kjob lake exe bitnet-memmap-test`: ALL PASS, 23 checks (5 `decide` theorems compile; runtime acceptance, size arithmetic, 11 negative/meta controls). **Simulated/run, not hardware.**

## Not done
(Stream reader / sequencer integration is done in `generate.md`; the generator also emits `IP/BitNet/Placement/TableSmall.lean` for the synthetic small configuration: `memmap.py lean --cfg small --ns TableSmall`, `memmap.py pack ... --out PATH` writes the byte image outside the tree.)
Stream reader / sequencer integration (see above); SDRAM controller timing; BSRAM synthesis (counts are a block model); verification of the 46-block figure, burst and row size
against a datasheet; sharing of RmsNorm buffers; KV write-back scheduling; interface change of `ropeUnit`; image for any config other than the two above.
