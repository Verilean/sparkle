# Bit-exact fixed-point reference for the BitNet candidate (numpy, integers only)

Scope: Issue sparkle-bitnet-fixedpoint. A reference model of the whole network as an FPGA would
compute it: every forward-path operation is integer arithmetic with stated widths, rounding and
saturation. No hardware is implemented. Inputs, pins and sha256 are those of
`evidence/README.md` (`model_packed.bin` sha256 `48083ec5...75da`, checked at the start of `run_all.sh`).
Code and logs: `fixedpoint/` (`SHA256SUMS` there). Tags: **(measured)** = run in this study,
**(derived)** = arithmetic from formats.

## What is compared with what (read first)

* **Float reference = the numpy fp32 forward of `evidence/intpath.py`** (per-token absmax int8
  activation quantisation x ternary weights, fp32 everything else, fp32 KV, no cache quantisation), copied into
  `fixedpoint/fref.py`. **torch is not available in this pod**, so no torch forward was run here.
  Sanity: float numpy vs `reference.json` last-position logits (8 tokens): max abs 1.4e-6 (`refjson.txt`).
* The teacher-forced (TF) sequence is prompt + the **torch greedy token IDs read from the committed log**
  `evidence/tiecheck_torch2.11.txt` (host run, torch 2.11). "TF vs float" = fixed-point argmax equals the numpy-fp32
  argmax at the same position; "TF vs torch ids" = fixed-point argmax equals the next torch greedy token. Free-running (FR)
  prefix = number of identical leading generated tokens (max 128) against (a) the numpy-fp32 free-running tokens,
  (b) the torch ids.
* The numpy fp32 reference itself differs from the torch ids on prompt 2 at generated index 55 (top-1/top-2 gap 0.0005)
  and 107 (gap 0.013) in this pod (numpy 2.4.4; the host evidence log shows only 107; the 0.0005 tie is
  summation-order dependent). Its TF agreement with torch ids is 382/384 and its FR prefix against torch is 128/55/128.
* Prompts, as in `evidence/README.md`: 3 prompts, 128 generated tokens; sequences are 132/138/136 positions long (prompt 4/10/8 tokens + 128 generated) (all contain the
  128-position context asked for; positions < 256, so no cropping). Positions 0.. are scored for per-layer / logit errors;
  top-1 counts are over the 128 generated positions per prompt (384 total).
* Floats appear **only offline**, to build constants: rsqrt/reciprocal/2^-x tables, cos/sin table, norm weights
  (x sqrt(D) x 2^WF), and the per-tensor dequant multipliers (ternary scale, 1/127, 2^F shifts -> 16-bit mantissa + shift).
  The int8 x ternary matmul is evaluated with float64 BLAS purely for speed; all values are integers < 2^53, so it is exact, and
  `verify_exact.txt` shows bit-identical logits against a pure int64 matmul (40 tokens, both configs).

## Network (from `bitllm/model.py`)

d=320, 8 layers, 8 heads (head dim 40), FFN 1280, vocab 4096, tied ternary embedding/head, RoPE base 10000, no biases.
Block: `x += o(subln(attn(q,k,v of attn_norm(x))))`; `x += down(ffn_subln(relu(up(ffn_norm(x)))^2))`; every BitLinear:
per-token absmax int8 quantisation of its input, ternary weights, one per-tensor scale. FFN activation is **squared ReLU**
(not SiLU). Head: `final_norm(x)` times the embedding table, unquantised activations. Attention: causal softmax(q.k/sqrt(40)) v.

## Number formats and operations (recommended setting `rec`; baseline `default` in brackets)

Value = integer x 2^-F. "reg" = signed register width used for saturation (clamp), chosen as observed max + 1 guard bit.
Rounding everywhere: **round half up** = `(x + 2^(n-1)) >> n` (arithmetic shift). Table lookups use linear interpolation
between adjacent entries unless noted. Torch rounds half-to-even in the int8 activation quantiser; the two differ only on exact ties.

| # | operation | inputs (width) | output (width) | arithmetic / constants | saturation |
|---|---|---|---|---|---|
| 0 | embedding | token id; ternary row t in {-1,0,1} | x: F=12 (default 16), reg 19 (24) | `x = t * round(s_emb * 2^FR)` | clamp to reg |
| 1 | RMSNorm (5 kinds, D=320 or 1280) | x, F_in (12; 12 for u2 and 12 for y), reg 19/19/16 | h: F=10 (14), reg 18 (22) | `ss = sum x^2 + eps_int` (eps_int = round(1e-6*D*2^(2F_in))); `n=bitlen(ss)-1`, `e=n&~1`; mantissa top bits index a rsqrt table over [1,4) (RS_T=4 -> 49 entries, RS_O=12 -> 13-bit entries, built offline as `2^RS_O/sqrt(m)`), linear interpolation on the remaining bits -> `r`; `z = rshr(x*r, RS_O+e/2-ZB)`, ZB=16 (|z|<=1); `h = rshr(z*wq, ZB+WF-FH)`, `wq = round(w*sqrt(D)*2^WF)`, WF=12 (19 bit) | h clamp to reg |
| 2 | BitLinear input quantiser | h (18) | xq int8 in [-127,127] | `a = max(|h|,1)`; reciprocal table over [1,2) (RC_T=4, RC_O=12, interp): `1/a ~ r*2^-(RC_O+n)`; `xq = clip(rshr(h*127*r, RC_O+n), +-127)`; (option `RC_EXACT`: `(2*h*127+a)//(2a)`) | clip +-127 |
| 3 | ternary matmul | xq int8 (8) x ternary | acc int, **17 bit signed for K=320, 19 bit for K=1280** (unified width table) | integer sum | none: the worst case fits (not the 14..16 bit observed) |
| 4 | dequant | acc, `a` (<=18), mantissa M (16 bit) + shift k (25..28) | q,k,v: F=10 (12), reg 15 (18); o,down: added to x (F=12); up: F=12 (14), reg 17 (20) | `out = rshr(acc*a*M, k)`, M,k = 16-bit mantissa of `scale * 2^(F_out-F_h) / 127`; computed as (acc*a) then (*M) | clamp to reg |
| 5 | RoPE | q,k (15) ; cos,sin table int 14 bit (CB=12) 256 pos x 20 | q,k (15) | `rshr(a1*c - a2*s, CB)`, `rshr(a2*c + a1*s, CB)` (first half against second, as the model); table = round(cos/sin(pos*10000^(-j/20))*2^CB) offline | clamp to reg |
| 6 | KV / q quantiser | q,k,v per token per head (15) | int8 + per-token-per-head scale `a` (integer = absmax, <=15 bit) | same recipe as op 2 per head (vector of 40) ; K,V stored int8 + `a`; q quantised to int8 for the dot product | clip +-127 |
| 7 | score | qq,kq int8, a_q, a_k | score F=8 (10), reg 15 (20) | `acc=sum_d qq*kq` (21 bit worst case, 19 observed); `g = rshr(a_q*a_k*CS, sh)`, `CS=round(2^34/(127*127*sqrt(40)))`, `sh` so that g has GB=16 extra bits; `score = rshr(acc*g, GB)` | clamp to reg |
| 8 | exp / softmax numerator | d = max - score >= 0 | e (<= 2^12, 13-bit unsigned) | `x2 = d*round(log2(e)*2^15)`; integer part n = x2>>(FS+15) is a shift, top EX_T=4 fraction bits index a `2^-f` table (17 entries, 13 bit, interp); `e = rshr(tbl, n)`, 0 if n > EX_O+1 | e<=2^EX_O by construction |
| 9 | softmax denominator + PV | e (13), a_v (15), vq int8 | attention out y: F=12, reg 16 | `Z = sum e`; `w = rshr(e*a_v, WS=12)`; `acc_pv = sum_t w*vq`; `1/Z` by reciprocal table (op 2 recipe, Z up to 22 bit); `y = rshr(rshr(acc_pv*r, RC_O)*CV, 20+n+FQ-WS-FY)`, `CV=round(2^20/127)` (division by 127 and by Z folded) | clamp to reg |
| 10 | residual add | x (19) + out (<=19) | x (19) | integer add | clamp to reg |
| 11 | squared ReLU | u (17) | u2: F=12 (14), reg 19 | `u = max(u,0)`; `u2 = rshr(u*u, 2*FU-FU2)` | clamp to reg |
| 12 | final head | final_norm(x) h (18) x ternary embedding (K=320) | logits: F=12, reg 19 | `acc` integer (**27 bit** worst case; 19 bit was only observed), `logit = rshr(acc*M, k)` (mantissa of the embedding scale) | clamp to reg |
| 13 | argmax | logits | token id | `np.argmax`, lowest index wins ties | - |

Table storage (recommended): rsqrt 49 x 13 bit, reciprocal 17 x 13 bit, 2^-f 17 x 13 bit, RoPE 256 x 20 x 2 x 14 bit (10 KiB; only
positions < context length are needed), norm weights 19 bit (per element), per-tensor dequant mantissa 16 bit + 5-bit shift (49 BitLinear/head scalars = 8 layers x 6 + head).
KV cache entry per token per layer: 2 x (320 x 8 bit + 8 heads x 15-bit scale).

## Accumulator / intermediate widths: ONE table for hardware

Signed bits, `fixedpoint/widths.txt` (**derived** for the theory column, **measured** for the observed column). Three different things, never mixed:

* **Theoretical worst case**: bound from the declared input registers (the full range of a w-bit register is -2^(w-1)..2^(w-1)-1, so the
  bound uses the magnitude 2^(w-1) of the **negative endpoint**, which `FX.rec` allows), the operand widths, 256 positions, the 16-bit dequant
  mantissa and the maximum number of non-zero ternary weights. Every row is a pure function of formats.
* **Observed (3 prompts)**: maximum over the 3 prompts, teacher-forced and free-running passes, recommended setting. Not a guarantee.
* **Implementation width**: what hardware should build. It is **>= the theoretical worst case for every exact (non-clamped) signal** (so
  no overflow is possible, whatever the data). Only the 8 *saturating registers* below deviate by design: they clamp at their stated width, and
  the clamp hit count in all `rec` runs is 0 (`main.jsonl`, `sat`), so the registers are 1 guard bit over the observed maximum but are not
  proven for other text.

Changes versus the earlier note: the implementation width of the ternary accumulators is 17 (K=320) / 19 (K=1280) and of the head dot 27, not the 14..16 / 19 bits
that were observed; `rope` adder 17, `w_e_av` 16 and `pv_cv` 44 bits are one bit above the earlier theory column because the negative endpoint is now included (all other
widths are unchanged).

| signal | meaning | theoretical worst case (bits) | observed, 3 prompts (bits) | **implementation width (bits)** |
|---|---|---|---|---|
| acc_k | ternary dot k | 17 | 15 | **17 (exact, no clamp)** |
| acc_v | ternary dot v | 17 | 16 | **17 (exact, no clamp)** |
| acc_o | ternary dot o | 17 | 14 | **17 (exact, no clamp)** |
| acc_up | ternary dot up | 17 | 15 | **17 (exact, no clamp)** |
| acc_down | ternary dot down (K=1280) | 19 | 14 | **19 (exact, no clamp)** |
| acc_head | head dot, h register x ternary (K=320) | 27 | 19 | **27 (exact, no clamp)** |
| ss_attn | sum x^2 (attn_norm, input = residual reg) | 46 | 38 | **46 (exact, no clamp)** |
| ss_ffn | sum x^2 (ffn_norm) | 46 | 38 | **46 (exact, no clamp)** |
| ss_final | sum x^2 (final_norm) | 46 | 39 | **46 (exact, no clamp)** |
| ss_subln | sum y^2 (subln, 320) | 40 | 33 | **40 (exact, no clamp)** |
| ss_ffn_subln | sum u2^2 (ffn_subln, 1280) | 48 | 35 | **48 (exact, no clamp)** |
| z_attn | normalised z = x / sqrt(sum x^2), magnitude of z | 18 | 16 | **18 (exact, no clamp)** |
| z_ffn_subln | idem 1280 | 18 | 17 | **18 (exact, no clamp)** |
| pa_q | acc*a (dequant stage A) | 34 | 26 | **34 (exact, no clamp)** |
| pa_down | acc*a, K=1280 | 36 | 26 | **36 (exact, no clamp)** |
| prod_q | acc*a*M (stage B, M<2^16) | 50 | 42 | **50 (exact, no clamp)** |
| prod_down | acc*a*M, K=1280 | 52 | 42 | **52 (exact, no clamp)** |
| prod_head | head acc*M | 43 | 35 | **43 (exact, no clamp)** |
| rope | a1*cos-a2*sin >> CB (output) | 17 | 14 | **17 (adder output before the clamp to the 15-bit q/k register)** |
| acc_score | q.k int dot (40 x 127 x 127) | 21 | 19 | **21 (exact, no clamp)** |
| g | a_q*a_k*CS >> sh (score multiplier) | 17 | 13 | **17 (exact, no clamp)** |
| acc_g | acc_score*g | 36 | 30 | **36 (exact, no clamp)** |
| score | score register | 15 | 14 | **15 (saturating register (clamp))** |
| exp_arg | d*log2e (Q FS+15) | 32 | 30 | **32 (exact, no clamp)** |
| e | exp table value (<=2^EX_O) | 14 | 14 | **14 (exact, no clamp)** |
| Z | sum e over <=256 keys | 22 | 20 | **22 (exact, no clamp)** |
| w_e_av | e*a_v >> WS | 16 | 13 | **16 (exact, no clamp)** |
| acc_pv | sum w*vq over <=256 keys | 30 | 25 | **30 (exact, no clamp)** |
| pv_r | acc_pv*r (reciprocal mantissa) | 42 | 37 | **42 (exact, no clamp)** |
| pv_cv | (acc_pv*r>>RC_O)*CV | 44 | 38 | **44 (exact, no clamp)** |
| attn_y | attention output register | 16 | 15 | **16 (saturating register (clamp))** |
| u2 | relu^2 register | 19 | 18 | **19 (saturating register (clamp))** |
| x | residual register | 19 | 18 | **19 (saturating register (clamp))** |
| logit | logit register | 19 | 18 | **19 (saturating register (clamp))** |

Saturating registers (clamp to -2^(w-1)..2^(w-1)-1; these are the same registers listed in the operation table; the exact rows above are not clamped):

| register | width (bits) | observed (3 prompts) | clamp hits |
|---|---|---|---|
| x residual | 19 | 18 | 0 |
| h norm output | 18 | 17 | 0 |
| q/k/v | 15 | 14 | 0 |
| up | 17 | 16 | 0 |
| u2 | 19 | 18 | 0 |
| y attn out | 16 | 15 | 0 |
| score | 15 | 14 | 0 |
| logit | 19 | 18 | 0 |

The tight bound with the real per-row number of non-zero ternary weights (q 305, k 294, v 313, o 250, up 304, down 978, head 294) is one bit
smaller only for `acc_o` (16) and `acc_down` (18); the implementation width keeps the data-independent 17 / 19. The widest datapath items are `sum x^2` (46 bit)
and the dequant product `acc*a*M` (50..52 bit; it can be split into two ~34/16-bit multiplies as in op 4). Everything fits int64.

**Endpoint control** (`widths.py`, end of `widths.txt`): the extreme inputs, including -2^(w-1), are pushed through the exact implementation formulas (`FX.rms`, `FX.blin` with
an input aligned to the sign pattern of the densest weight row, and the score/exp/PV formulas written out with extreme operands). All 39 lines say `ok`: results stay within
the stated bound, and several meet it exactly (`sum x^2` for x=-2^18, `acc_score`, `Z`, `acc_pv`, `pv_cv`); the data-dependent ones (ternary accumulators, dequant products) reach 76..95% of it (for example `acc_q` 38735 of 40640).

## Results (3 prompts x 128 tokens; `main.txt`, `summary.txt`, per-prompt data in `main.jsonl`) (measured)

| setting | block-7 rel L2 | block-3 rel L2 | logits max abs | logits rel L2 (3 prompts) | TF vs float | TF vs torch ids | FR prefix vs float | FR prefix vs torch ids |
|---|---|---|---|---|---|---|---|---|
| float reference itself (numpy fp32) | 0 | 0 | 0 | 0 | - | 382/384 | - | 128/55/128 |
| `default` (wide formats, F_res=16) | 1.08e-2 | 8.6e-3 | 0.148 | 5.9e-3 / 6.4e-3 / 6.9e-3 | 382/384 | 382/384 | 128/55/128 | 128/60/128 |
| **`rec` (recommended)** | 1.10e-2 | 8.8e-3 | 0.136 | 6.2e-3 / 6.2e-3 / 6.8e-3 | 381/384 | 383/384 | 128/55/128 | 128/103/128 |
| `hiprec` (22-bit tables, F_res=18, 40-bit regs) | 1.07e-2 | 8.6e-3 | 0.171 | 6.0e-3 / 6.1e-3 / 6.9e-3 | 381/384 | 383/384 | 128/55/128 | 128/103/128 |
| `rec` with exact integer division (no reciprocal table) | 1.10e-2 | 8.8e-3 | 0.143 | 6.3e-3 / 6.6e-3 / 7.0e-3 | 382/384 | 382/384 | 128/55/128 | 128/60/128 |

Per-layer block-output relative L2 against the float reference (all positions, rms over prompts), `rec`:
L0 0.0071, L1 0.0077, L2 0.0083, L3 0.0088, L4 0.0094, L5 0.0100, L6 0.0108, L7 0.0110 (`default` and `hiprec` within 0.0003 of these; table in `summary.txt`).
The error grows slowly and linearly with depth; it is **not** removed by wider tables (`hiprec` is equal). It is the
intrinsic cost of the int8 activation / int8 q / int8 KV rounding decisions (a rounding flip in one int8 value moves a downstream value by one
int8 step), the same level the earlier host run measured for the float path with int8 KV (`feasibility.md`: block-7 1.04e-2..1.07e-2, logits rel 6.1e-3..6.7e-3).

Top-1 disagreements are all near-ties of the float logits: the TF misses of `default`/`rec` have float top-1/top-2 gaps of
0.0005 (prompt 2, idx 55; the float reference itself disagrees with torch there), 0.015 (idx 60) and 0.022 (idx 103) / 0.013 (idx 107),
against a logit max-abs error of 0.12..0.15 (**so a tie within ~0.15 can flip; no non-tie flip occurred**). The FR split at 55 is the float
reference's own split against torch; `rec`'s FR agrees with torch ids for 103 tokens (prompt 2), 128 and 128 on the others.
The counts 381..383 of 384 differ between settings by tie noise, not by a trend; use the logit error, not TF counts, to rank settings.

## Sensitivity (`sweep_rec.txt`, one parameter varied around `rec`; `sweep_default.txt` around `default` with wide registers) (measured)

Logit rel L2 is the worst prompt; "sat" = saturation events (a register too narrow).

| varied | value | block-7 rel L2 | logits max abs | logit rel L2 | TF vs float | note |
|---|---|---|---|---|---|---|
| exp table output bits (EX_O) | 6 | 4.2e-2 | 0.730 | 2.6e-2 | 375/384 | too coarse |
| | 8 | 1.8e-2 | 0.271 | 1.1e-2 | 381/384 | FR prefix p2 = 12 |
| | 10 | 1.18e-2 | 0.146 | 7.2e-3 | 382/384 | knee |
| | **12** | 1.10e-2 | 0.136 | 6.8e-3 | 381/384 | chosen |
| | 16 | 1.09e-2 | 0.125 | 6.8e-3 | 382/384 | no gain |
| rsqrt table output bits (RS_O) | 6 | 2.1e-2 | 0.350 | 1.5e-2 | 381/384 | |
| | 8 | 1.2e-2 | 0.147 | 8.0e-3 | 382/384 | |
| | 10 | 1.11e-2 | 0.158 | 6.7e-3 | 381/384 | knee |
| | **12** | 1.10e-2 | 0.136 | 6.8e-3 | 381/384 | chosen |
| | 16 | 1.10e-2 | 0.125 | 6.9e-3 | 382/384 | no gain |
| q/k/v fraction bits (FQ) = activation scale | 4 | 4.5e-2 | 0.910 | 2.8e-2 | 378/384 | |
| | 6 | 1.8e-2 | 0.263 | 1.0e-2 | 381/384 | |
| | 8 | 1.19e-2 | 0.144 | 7.5e-3 | 381/384 | |
| | **10** | 1.10e-2 | 0.136 | 6.8e-3 | 381/384 | chosen |
| | 12 | 1.49e-2 | 0.307 | 8.8e-3 | 380/384 | reg 15 bit saturates (1787 events); with wide registers FQ=14 is flat at 1.08e-2 (`sweep_default.txt`) |
| KV cache bits (KVB) | 5 / 6 / 7 | 2.6e-2 / 1.6e-2 / 1.2e-2 | 0.389 / 0.206 / 0.174 | 1.6e-2 / 9.1e-3 / 7.6e-3 | 380 / 380 / 383 | model value 8 is used |
| | **8** / 10 | 1.10e-2 / 1.05e-2 | 0.136 / 0.139 | 6.8e-3 / 6.6e-3 | 381 / 383 | |

Flat (changes below the tie noise, `sweep_default.txt`/`sweep_rec.txt`): exp table index bits EX_T = 1..8 (even 1 bit with interpolation gives 7.1e-3),
exp without interpolation at 6-8 index bits, rsqrt index bits RS_T >= 3 (T=2: 7.3e-3, T=1: 1.0e-2), reciprocal table T >= 4, residual fraction F_res = 8..16 bits
(8 bits already gives 6.6e-3: the residual is ~ +-16, so 8 bits is 1/256 resolution but errors are dominated by int8), norm output fraction FH >= 8, score fraction
FS >= 6, q bits >= 7, CB (RoPE table) 10..16, ZB 14..20, WF 8..16, GB >= 12, WS 8..16. Too many fraction bits fail by **overflowing a register**, not by a method failure: in `sweep_rec.txt` FQ=12 (1787 saturation events),
FS=10 (116 events, no visible error change) and FS=12 (201,497 events, logit rel L2 0.40) with the recommended narrow registers; the same
parameters with wide registers (`sweep_default.txt`) stay at 1.07e-2 / 6.9e-3.

## Recommendation

Use `rec` (`fxref.rec_cfg()`): table index/output bits RS 4/12 (49 entries), reciprocal 4/12 (17), exp 4/12 (17), interpolation on;
fractions F_res=12, F_h=10, F_qkv=10, F_up/F_u2/F_y=12, F_score=8, F_logit=12; RoPE table 14-bit; K,V int8 with a 15-bit per-token-per-head
scale, q int8; registers: x 19, h 18, q/k/v 15, up 17, u2 19, y 16, score 15, logit 19 bit. Widths chosen by the knees: EX_O and RS_O have their knee at 10 bits (+2 margin),
FQ at 8 bits (+2), the remaining parameters are insensitive and set to the cheapest value that stayed flat with a margin.
Result vs the baseline float: block-7 rel L2 1.10e-2, logits max abs 0.136, rel L2 <= 6.8e-3, no saturation, TF 381/384 vs numpy fp32 (383/384 vs torch ids),
all disagreements near-ties (gap <= 0.022), FR identical for 128/128 tokens on 2 of 3 prompts and 55 on the third (the float reference itself splits from torch there at 55 against a 0.0005 gap).
A cheaper `exp`-only variant or a divider-based normaliser gives no measurable benefit (`rec_exactdiv`): the reciprocal table is enough, so no divider is needed.

## Not covered

* Hardware timing, pipelining, clock/area, multiplier sharing; DSP vs LUT mapping; the two-stage products of ops 4/7/9 are written
  with stated intermediate widths but not scheduled.
* Memory layout: tensor packing, KV-cache layout/addressing, table ROM placement, external-memory bandwidth (see `feasibility.md`).
* Contexts beyond 138 positions (RoPE table and `Z` widths are sized for 256 in the theory column only); other prompts or text distributions
  (observed maxima are from 3 prompts); sampling (temperature/top-k) -- argmax only.
* A torch forward in this pod (unavailable): the comparison is against numpy fp32 plus the torch greedy ids taken from the committed host log.
* Training-time effects: weights are the packed ternary values as stored; the one weight whose recomputed ternary differs from the packed value
  (`mismatch.txt`, row 77 col 748 of blocks.1.down) is used as packed.

## Reproduce

`fixedpoint/run_all.sh INPUT_DIR` (python3 + numpy only, ~6 min with 6 processes, < 1 GB; `set -euo pipefail`; it exits non-zero before computing if `model_packed.bin` is missing or its sha256 differs, or if the tie-check log differs from `evidence/SHA256SUMS`), then `widths.py INPUT_DIR > widths.txt`
(exits non-zero if any endpoint control fails), `verify_exact.py INPUT_DIR` (exits non-zero on any mismatch), `refjson.py INPUT_DIR`. The float-logit cache (`CACHE`, default a `/tmp` file) carries a fingerprint
(sha256 of the model, tie-check log, `fref.py`, `fxref.py`; numpy and python versions); on mismatch `evalfx.py` recomputes, or refuses with exit 2 when `FX_CACHE_STRICT=1`.
`fixedpoint/negctl.sh INPUT_DIR` (seconds; output `negctl.txt`) runs the negative controls: wrong/missing model hash, altered tie-check log, stale/legacy/foreign cache, perturbed `verify_exact`, each must be refused. Files: `fxref.py` (the model), `fref.py` (float reference, parser, torch-ID reader),
`evalfx.py` (metrics), `summarise.py`, `widths.py`; logs `main.txt`, `sweep_*.txt`, `summary.txt`, `widths.txt`, `refjson.txt`, `verify_exact.txt`
and the raw `*.jsonl`.
