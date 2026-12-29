# Board clock and SDRAM parameters at that clock (integration of #256 / #259 / fit / loader)

Labels: **[arith]** = arithmetic from the assumed values, **[sim]** = measured in simulation, **[pnr]** = nextpnr report, **[assumed]** = no primary source.
Nothing here was run on a board.

## 1. Why 40.5 MHz
`fit.md` [pnr]: the sequencer (real configuration, KV in the SDRAM) closes **50.8 MHz** after routing; the earlier board top asked for 99 MHz.  The schedule is not pipelined
further in this integration (a latency / schedule change), so the clock is lowered.  27 MHz x 3 / 2 = **40.5 MHz** [arith] leaves 20 % margin to 50.8 MHz and is an exact ratio
of the crystal (no fractional divider).  The UART bit divider follows the clock: 40.5 MHz / 115200 = 351.56, `BITDIV` = 351 (352 cycles per bit, 115,057 baud, -0.12 %) [arith].

## 2. rPLL parameters
`bitnet_top.v`: `FCLKIN` "27.0", `IDIV_SEL` 1, `FBDIV_SEL` 2, `ODIV_SEL` 16, `DYN_*` off, internal feedback.
Relations (in-repository anchor: the comment of `fpga/tangNano20k/sign_z_demo_top.v`, `fCLKOUT = 27 x (FBDIV_SEL+1)/(IDIV_SEL+1)`, 27 -> 13.5 MHz with VCO 864 MHz = 13.5 x ODIV 64; the previous BitNet top used 2 / 10 / 8 = 99 MHz, VCO 792 MHz):
`F_out = F_in x (FBDIV_SEL + 1) / (IDIV_SEL + 1)` = 27 x 3 / 2 = 40.5 MHz; `F_VCO = F_out x ODIV_SEL` = 648 MHz; `F_PFD = F_in / (IDIV_SEL + 1)` = 13.5 MHz.
Source of the limits: the pinned toolchain gives no datasheet; the Gowin GW2A family limits (PFD 3-500 MHz, VCO 500-1250 MHz) are **[assumed]** from memory of the
vendor documentation and were **not checked offline**: 13.5 MHz and 648 MHz are inside them.  The previous 99 MHz setting had VCO 792 MHz.  nextpnr 0.9 (himbaechel) accepts the
primitive with these parameters (it is a fixed-function cell; it does not compute the output frequency).  **Confirm on the board: LOCK goes high and the UART answers.**

## 3. SDRAM timings at 40.5 MHz (`IP/BitNet/SDRAM/Params.lean`: `defaultParams`, `boardParams` = with the write FIFO)
One cycle = 24.69 ns [arith].  The nanosecond values are the same **[assumed]** values as the 100 MHz profile (`sdram.md`); the cycle counts are ceil(ns / 24.69):

| field | ns (assumed) | 100 MHz profile | 40.5 MHz profile |
|---|---|---|---|
| tRCD | 30 | 3 | 2 |
| tRP | 30 | 3 | 2 |
| tRC | 90 | 9 | 4 |
| tRAS | 60 | 6 | 3 |
| tRFC | 90 | 9 | 4 |
| tWR, tMRD | 2 clocks | 2 | 2 |
| CL, BL | design | 3, 8 | 3, 8 |
| refInterval (controller target) | 7,000 | 700 | 283 |
| refMaxGap (model limit) | 7,800 | 780 | 315 |
| initWait | 200,000 | 20,000 | 8,100 |
| model data retention (`sdram_model.v`) | 60 ms | 6,000,000 | 2,430,000 |

Ratios of the assumed ns (30 / 90 / 60 ns ...) are conservative for a common 64 Mbit x32 SDR part; **the actual part's datasheet values are not known** (open item 2 of `board-top.md` 2.3 stands).
`params100MHz` is kept in `Params.lean` for cross-checks.  `sdram_model.v` and `tb_top.sv` carry the same numbers (the model's `TRCD`... parameters; `TRCD_M` default 2, the control uses 3).

## 4. Tests at the new parameters [sim]
`sdram-test` (all sections, incl. the negative controls and the 1 MiB stream: largest REF-to-REF gap 294 <= 315), `bitnet-sdram-write-test`, `bitnet-weightbind-test`, `layer-seq-test`,
`bitnet-generate-test`, `bitnet-kv-test` all pass at the 40.5 MHz profile (details in `integration.md`).  Two tests of `SdramTest.lean` had constants of the 100 MHz profile
and were made relative: the refresh-miss control (`refMaxGap := refInterval / 2` instead of 500) and the init-sequence count (periodic refreshes may follow the init sequence within the
observation window, they must be AUTO REFRESH only).

## 5. Time per generated token [sim cycles, arith division]
`bitnet-generate-real --synth 1 2` (real configuration with the KV cache in the SDRAM, **seeded synthetic image of the real size, no model weights**, 2 steps, prompt of one id):
token 0 **856,221** cycles, token 1 **863,646** cycles (init 8,136 cycles once; the second token reads one more KV position); 1,429,300 weight words for the two tokens; SDRAM violations 0, binding violations 0,
max refresh gap 294 <= 315.  At 40.5 MHz [arith]: **21.14 ms** (token 0) and **21.32 ms** (token 1) per token (856,221 / 863,646 cycles at 40.5 MHz), i.e. about 47 tokens/s; 16 generated tokens of a short prompt take well under a second
(+ the UART transfer).  The token time is set by the SDRAM weight stream (715 k words per token at the bus rate of the controller), not by the arithmetic.  The cycle count does not depend on the weight values.

## 6. Current design: 8 lanes, board top placed (integration.md 4.6, 4.7)
The board-top design is now the **8-lane** one (commit `dad8418e1`; the 16-lane numbers of section 5 are the earlier design, which does not place): the real configuration with a seeded synthetic image takes 1,522,334 / 1,529,779 cycles per token [sim] = **37.6 / 37.8 ms at 40.5 MHz [arith]** (about 26 tokens/s).  Values are unchanged (all value goldens pass).
Timing of the whole board top with nextpnr-himbaechel 0.11.1 [pnr]: **51.24 MHz after routing** (54.15 MHz after placement) at the 40.5 MHz target = +26 % margin on the clock domain `clk_div`; PASS.  This is nextpnr's estimate with the pinned-flow constraint file (no timing constraints on the UART / SDRAM pins); the pinned nextpnr 0.9 cannot place this design, so there is no Fmax from the pinned tool.  The PLL parameters of section 2 are still [assumed] and unconfirmed on a board.
Bit period of the UART stays 352 cycles at 40.5 MHz; the loader needs about 8.3 min of line time for the whole image with 8-word frames [arith].
