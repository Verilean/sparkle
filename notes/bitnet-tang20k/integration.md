# BitNet on Tang Nano 20K: integration branch (`bitnet/integration`, PR #260 description)

Labels: **[sim]** = simulation / test result, **[synth]** = pinned yosys 0.55 (`synth_gowin -nowidelut -nolutram`, DSP flow of `scripts/bitnet/synth_fit.sh`), **[pnr]** = nextpnr-himbaechel (0.9 pinned; 0.11.1 where stated),
**[arith]** = arithmetic from other numbers, **[assumed]** = no primary source.  **Nothing here was run on a board; a bitstream was produced only with the newer toolchain (section 4.7); nothing was flashed.**

## 0. Summary
* The pieces are on one branch: review fixes of #256, KV cache in the SDRAM (#259), the fit reduction, the UART model loader, the serial transport of `pc_host`.  All Lean tests and the whole-top RTL tests pass [sim].
* The board clock is **40.5 MHz** (rPLL 27 MHz x 3 / 2); SDRAM parameters re-derived (`clock.md`).
* **The board top is now placed and routed and a bitstream exists** (section 4.7): after a minimal host link (section 4.6: 8-word flip-flop frame buffer, one CRC network), 8 instead of 16 weight lanes (value-preserving; 1,522,334 / 1,529,779 cycles = **37.6 / 37.8 ms per token** at 40.5 MHz [sim, arith]), and a **newer place-and-route tool** (nextpnr-himbaechel 0.11.1 + apycula 0.35, a toolchain change, section 4.7): LUT4 + ALU 16,873 of 20,736 slots = 81 % (nextpnr), **Fmax 51.24 MHz after routing at the 40.5 MHz target** [pnr] (**3 of 12 seeds place: 1, 8, 10**, section 4.7), `bitnet.fs` 7,261,470 bytes, sha256 `3576286a4983fe06cfc2504b1223e3c7314adf95db4d51cfa34be399e21e7a8f`.
  The **pinned** nextpnr-himbaechel 0.9 still does not place any variant of the board top (16 lanes at 84 % and 82 %, 8 lanes at 79 %).  Nothing was run on a board; nothing was flashed.
* Not done: board run, SDRAM part parameters from a datasheet, the loader as a requester of the KV arbiter, a real-model comparison on this head (section 6).

## 1. Parts, source heads, approval status
Approval status is what the Issue `sparkle-bitnet-generate` (version 10) lists as dependencies; this job did not review anything.

| part | source | head merged | status known to this job |
|---|---|---|---|
| #256 generate: sequencer, SDRAM path, tests, `pc_host`, with #250 / #252 / #253 review fixes | `bitnet/integration` base | `4a9e3197b` (= #256 `e3759f64` + pc_host serial transport + `board-bringup.md` + kv-sdram `c8f1d1d6`) | layerseq and sdram dependencies `approved`, memmap `review` (Issue note); exact-head CI of #256 pending |
| #256 follow-up: one clean-run predicate `Run.clean` for tests and both `--serve` drivers, ERROR + exit 1 | `bitnet/generate` | `ffc11903d` | pushed to #256, CI pending (Issue note) |
| #259 KV cache in the SDRAM (arbiter, write FIFO) | `bitnet/kv-sdram` | `c8f1d1d6` (already in the base) | not stated |
| fit reduction (sized memories, RoPE rows from the SDRAM, exact-width multipliers, banked activations, DSP flow) | `bitnet/fit` | `66a2d2b4f` (on the old kv-sdram `4e59c2a7` and old top `a244a410`) | not stated |
| board top, UART / SLIP / CRC link, reset / LOCK, RTL bench, I/O boundary checks, UART model loader (LOAD / CHECK / READBACK, `pc_host --load`) | `bitnet/top` | `94bab5221` | not stated |

Commits of this branch after the base `4a9e3197b` (all on `bitnet/integration`; full SHAs are in the report):
1. `c23c59653` merge `bitnet/fit` `66a2d2b4f` (no textual conflicts) and `ae074905a` kv test drain baseline fix (the weight words of the placed configuration include the RoPE row load);
2. `e27c0f04a` merge `bitnet/top` `94bab5221`;
3. clock / board top on the KV-in-SDRAM generator and the 40.5 MHz SDRAM profile (the WIP of the previous agent, `d854f1af7`);
4. `0bebf598b` merge `bitnet/generate` `ffc11903d`;
5. fixes and measurements of this part (sections 3, 4);
6. the placement round of `sparkle-bitnet-generate` (sections 4.6, 4.7): `6f6421412` minimal host link, `dad8418e1` 8 weight lanes (cherry-pick of `5f61f3b79`), `f2986b4d4` / next commits `pnr_top.sh` overrides and packer environment, `nix-pnr011` second tool set (full SHAs in the report).

## 2. Conflicts and their resolution
* **bitnet/fit**: no textual conflict.  Semantic check: the review-fix generators (`legacyDone`, write FIFO, drain / domain checks, done condition) and the fit changes (sized memories, `ropeExt`, banked activations) are both in `GenTop` / `LayerSeq`; the KV test baseline counted the weight words of the unplaced configuration and was corrected (`ae074905a`).
* **bitnet/top** (`e27c0f04a`): `IP/BitNet/Seq/GenTop.lean` (both rewrote `genTop`: kept the integration body, added the loader mux in front of the controller request, `genTop` = `genTopL` with the loader tied off; the loader needs `ldWValid` because the KV build's controller has the write FIFO, which takes a word on valid && ready),
  `fpga/tangNano20k/bitnet_top.v` (457-bit generator bundle of the integration side + the loader wiring of the top side + `ld_wvalid`), `bitnet_link.v` (auto-merged; `ld_wvalid` added), `pc_host.py` (both sides added the same serial transport; the loader functions and `--load` added), `tb_top.sv` (loader preload logic + the 16384-word image of the fit side).
* **bitnet/generate** (this commit `0bebf598b`): `Tests/BitNet/GenerateReal.lean`: the acceptance predicate is `Run.clean` **and** KV status 0 and arbiter status 0 (both sides kept), `--synth` timing mode kept, `serve` uses `generateClean`.
  `notes/bitnet-tang20k/generate/pc_host.py`: the selftest keeps the loader model with its corrupt / drop / bad-frame cases **and** the ERROR-reply cases (`run_exchange`); serial `--port` transport, `--load` kept.

## 3. Changes made by the integration (beyond merging)
* **Clock and SDRAM profile** (`clock.md`): `defaultParams` / `boardParams` for 40.5 MHz (`IP/BitNet/SDRAM/Params.lean`), `params100MHz` kept; `bitnet_top.v` rPLL IDIV 1 / FBDIV 2 / ODIV 16, `BITDIV` 351, `DBN` 405,000; `sdram_model.v` and `tb_top.sv` follow; I/O boundary spec `dbn_target` 405,000.
* **Board top on the real KV-in-SDRAM generator** (`bitnetGenRealKv` with `boardParams`, write FIFO); it was already the default `GENTOP` of `bitnet_top.v` after the `bitnet/top` merge.
* **Link fixes** (`bitnet_link.v`):
  * the id and generated-token memories were indexed with `[3:0]` although the board builds them with `MAXPOS` = 256: only 16 positions were distinct (a prompt of more than 16 ids would alias).  Now indexed over all `MAXPOS` entries (`IW = $clog2(MAXPOS)`).
  * the 32-word LOAD / READBACK frame buffer was 1,024 flip-flops with 32:1 read multiplexers (about 2,900 LUT4 [synth]); then 16 `RAM16SDP4`; **now an 8-word shift register of flip-flops (section 4.6)**.
  * one CRC-32 byte network for the response instead of four (-240 LUT4 [synth]); **now one network for RX, response and the CHECK pass (section 4.6)**.
* **Tests adapted to the new profile**: `sdram-test` (refresh-miss control relative to `refInterval`; the init-sequence count tolerates periodic refreshes after the init sequence); the bench case "17 ids" is now `MAXP + 1` ids (it assumed a 16-entry buffer); the tRCD control of the bench uses 3 (the controller assumes 2); `full` mode uses the board bit period (`BITDIV` 351).
* `scripts/bitnet/pnr_top.sh`: synthesis + nextpnr + `gowin_pack` of the full board top with the pinned tools, output outside the source tree.

## 4. Fit and timing of the board top
Sections 4.1-4.5 describe the state before the placement round of `sparkle-bitnet-generate` (16 lanes, `RAM16SDP4` link, pinned tools only); 4.6 and 4.7 are the result of that round.
### 4.1 Synthesis [synth] (`bitnet_top.v` with `bitnetGenRealKv` + link + UART + reset + PLL, `-nolutram`, DSP flow; netlist of generator sha256 `0d439153f6b31ec76ea8e37286a8df9c20b2893598f94a9119cff07abc09c14b`, link sha256 `4e7db2fe03f2880e25baa4f5c945926a5e60b1452592ac22d9ffbfeea702fbbd`)
LUT4 11,960, ALU 5,546, FF 5,173, BSRAM 46 / 46, RAM16SDP4 16, MULT18X18 47 / 48.  nextpnr's packing report: LUT4 12,024 (57 %), ALU 6,058 (38 %: it adds filler cells to the carry chains), DFF 5,173 (33 %), BSRAM 46 (100 %), MULT18X18 47 (98 %), IOB 33 + SDRAM ports.
LUT4 + ALU = 18,082 of 20,736 LUT slots = **87 %** (nextpnr's counts), 17,506 = **84 %** with yosys' counts (used below for the experiments, which were only synthesised).  With the 1,024-flip-flop frame buffer it was 21,028 (101 %): `nextpnr` stopped at once ("Unable to find legal placement", ALU stage).

### 4.2 Place and route [pnr]
* **Sequencer alone** (`scripts/bitnet/fit_top.v` + `fit.cst`, the generator of this branch, 40.5 MHz target): LUT4 10,227 (49 %), ALU 5,352 (34 %), DFF 4,666 (30 %), BSRAM 44, MULT18X18 47; slots 75 % (nextpnr's counts; 73 % with yosys' 15,162).  **Placed and routed in 15 min: Fmax 60.16 MHz after placement, 54.99 MHz after routing (PASS at 40.5 MHz, +36 %)**; critical path from `idx1` (the interpolation unit, as in `fit.md`).
* **Full board top** (`pnr_top.sh`, 40.5 MHz target, seeds 1-3, several placer settings: `--placer-heap-beta` 0.5 / 0.7 / 0.98, `--no-tmdriv`, timing weight 0): nextpnr-himbaechel 0.9 **does not finish placement**: the HeAP legaliser stops making progress in iteration 1 (cells are legalised hundreds of times over; runs stopped by me after 20-45 CPU minutes each).  No `Max frequency` line, no routed result, no bitstream.
  The behaviour is not specific to the loader or the I/O:
  * the generator + the **pre-loader link** of `a244a410` (894 LUT4 + 313 ALU) + UART + reset + PLL + pins: 11,142 + 5,319 = 79 % of the slots (yosys counts), same hang; also with a plain reset circuit or without the PLL;
  * the same without the pins, the PLL and the UART (`fit_top` wrapper with the old link): 79 %, same hang;
  * with `ids` / `gtok` as registers (BSRAM 44 instead of 46): same hang;
  * the sequencer alone at 73 % (yosys counts): places.
  The threshold of this nextpnr / chip database for this design is therefore between 73 % and 79 % of the LUT slots (yosys counts) [from these runs only; not a general statement].
### 4.3 What would be needed
About 1,500-2,500 LUT slots less than the board top has now (to get from 84 % to about 73-75 % of the slots); the link alone is 1,610 LUT4 + 517 ALU, so the sequencer would have to shrink by 1,000 or more even if the link were halved.
The cone attribution (`scripts/bitnet/cone_attrib.py`) puts the largest parts in the accumulator (`acc` 2,348 cells), two anonymous temporaries (3,200) and the activation data path.  Candidates, **none tried** (each changes the generated data path and needs the cycle-exact golden tests re-run):
(a) narrower 64-bit rounding / accumulate stages (blocked by the C backend's arithmetic shift for widths other than 8 / 16 / 32 / 64, `fit.md` 2.3); (b) 8 instead of 16 weight lanes (**tried in 4.5**: 8 lanes saves about 740 slots and gives 37.6 ms per token [sim]; not enough);
(c) LUT RAM for the K / V staging buffers (**tried in 4.5**: no gain in slots, `RAM16SDP4` still not legalised); (d) pipelining the nonlinear units (a schedule change, excluded in this task).
Shrinking the link further (the 329-cell CRC-32 of the CHECK stream, the 32-bit address arithmetic) can give a few hundred slots at most.

### 4.4 Timing at the chosen clock
The sequencer alone meets 40.5 MHz with +36 % margin [pnr]; the board top could not be routed, so there is **no Fmax of the board top**.  No timing constraint exists for the SDRAM pins or for the UART pins (as before).

### 4.5 Attempts to get the board top placed (second round; all with the pinned nextpnr-himbaechel 0.9, `--freq 40.5`, each run limited to 3,600 s by `timeout`; wall times from the run logs)
Result: **no placed and routed board top, no bitstream, no Fmax.**  Every attempt below failed or hit the limit.  Counts are yosys counts (`synth_fit.sh`, `-nolutram`, DSP flow) unless marked [pnr].
Reproduction of the baseline: the generator netlist rebuilt on this head has the recorded sha256 `0d439153...` and the recorded counts (LUT4 11,960, ALU 5,546, FF 5,173, BSRAM 46, RAM16SDP4 16, MULT18X18 47) [synth].

**Step 1, placer options, 16 lanes (design unchanged)**

| run | options | wall | result |
|---|---|---|---|
| sa | `--placer sa --seed 1` | 3,600 s (limit) | stuck in "initial placement" at 15,500 / 23,556 cells, no progress |
| sa2 | `--placer sa --seed 2 --starttemp 1` | 3,600 s (limit) | same |
| heap-to0 | `--placer-heap-cell-placement-timeout 0` (no timeout) | 3,600 s (limit) | HeAP iteration 1, LUT4 type: legalised wirelength 640,857 against 310,653 after spreading (about 2x), then no output |
| heap-to100 | `--placer-heap-cell-placement-timeout 100` | 3,600 s (limit) | identical log to heap-to0 |
| heap-a03 | `--placer-heap-alpha 0.3 --placer-heap-beta 0.6` | 2,164 s | `ERROR: Unable to find legal placement for all cells, design is probably at utilisation limit` |
The earlier round (integration.md 4.2) had already tried seeds 1-3, beta 0.5 / 0.7 / 0.98, `--no-tmdriv`, timing weight 0.

**Step 2, fewer weight lanes** (commit `5f61f3b79`, reverted by `ebc43e4e5`; the arithmetic is unchanged: the engines take 8 of the 16 activation bank lanes per cycle, the bank read address is `2*row + half`, the registered half selects the bank group)
Tests on that commit, all PASS: `layer-seq-test`, `bitnet-generate-test`, `bitnet-kv-test` (value goldens unchanged; only the printed in-memory cycle list of the small configuration would differ), `bitnet-generate-real --synth 1 2` (real configuration, seeded synthetic image: done, 0 SDRAM violations, 0 binding violations, weight words 1,429,300 = expected; **1,522,334 / 1,529,779 cycles per token [sim]**, was 856,221 / 863,646), whole-top RTL `run_top.sh` short (114 checks, 0 errors), controls (all detected), load (555 checks, 0 errors), full (11 checks, 0 errors).
8 lanes: **37.6 ms per token at 40.5 MHz [arith from the simulated cycles]**.  Synthesis: LUT4 11,434 + ALU 5,329 = 16,763 slots (80.8 %), was 17,506 (84 %): the lanes were only about 740 slots.  A parametrised version (any lane count that divides 16, a constant `engLanes`) was used only to synthesise 4 and 2 lanes [synth only; its patch is not committed, the tests above were not run on it]: 4 lanes LUT4 10,911 + ALU 5,205 = 16,116 (77.7 %), 2 lanes 10,836 + 5,157 = 15,993 (77.1 %).  Cycles per token for 4 / 2 lanes were not simulated (the head and the matrix-vector ops are weight-stream bound at 16 lanes; at 4 lanes roughly 4x the arithmetic cycles of those ops [estimate]).
Placement attempts of these netlists (`--seed 1`, defaults unless stated):

| design | run | wall | result |
|---|---|---|---|
| 8 lanes | heap default | stopped at about 50 min (below the limit, killed by me) | HeAP iteration 1, LUT4 type, legalised wirelength 635,610 against 315,517 spread, no progress (as at 16 lanes) |
| 4 lanes | heap default | 83 s | **iteration 1 completes** (LUT4 and DFF types), then `Unable to find legal placement for cell 'u_link.lanecell[7].m1' of type 'RAM16SDP4'` after 61,322,276 attempts |
| 2 lanes | heap default | 83 s | the same error, same cell |
| 4 / 2 lanes | heap `--placer-heap-cell-placement-timeout 0` | 3,600 s (limit) | stuck after the DFF type of iteration 1 (a retry of the same RAM16SDP4 cell) |
| 4 / 2 lanes | `--placer sa` | 3,600 s (limit) | stuck in initial placement at 16,000 / 22,083 and 17,500 / 21,943 cells |

**Step 3, LUT RAM and the link**
* LUT RAM for the sequencer's small memories (synthesis without `-nolutram`, 8 lanes): LUT4 10,499, FF 3,793 (was 5,142), BSRAM 35, RAM16SDP4 196 [synth].  nextpnr counts a RAM16SDP4 as 4 LUT4 (LUT4 11,283 [pnr], 784 = 196 x 4 more than yosys): the slot count does **not** go down (17,101 against 17,322 [pnr, 8 lanes, `-nolutram`]).  Placement: `Unable to find legal placement for cell 'u_gen._tmp_s_36261.0.8' of type 'RAM16SDP4'` after 73 s, the failure of `fit.md` 2.5 at the smaller design.
* Findings on the legaliser (4 lanes): the RAM16SDP4 cells of the host link's 32-word frame buffer (16 cells, explicit in `bitnet_link.v`) are what stops it: with only 4 of them (experiment, link not functional) the same error appears on the last one (79 s).  With **no** RAM16SDP4 in the link (experiment, link not functional, 4 lanes, slots 15,997 = 77.1 %) HeAP gets through DFF legalisation and fails in iteration 2 at an ALU carry chain (`Unable to find legal placement for cell ...ALU...HEAD_ALULC`, 414 s); the same at 2 lanes (397 s, 15,867 slots = 76.5 %).  So two limits were seen: the RAM16SDP4 legalisation (needs the frame buffer changed) and the ALU chain legalisation (needs fewer / shorter carry chains), both at about 77 % of the slots by yosys counts.  A cell location constraint (`INS_LOC`) did not move a RAM16SDP4 in a one-cell test (the pinned nextpnr ignored it, 0 cells placed from constraints); no other way to pre-place them was found.
* The link reductions of 4.3 (CRC-32 network, 32-bit address arithmetic) were **not** done: even with all RAM cells removed the design fails at 77 %, so a few hundred slots would not decide it.
* `-nowidelut` removed: LUT4 13,038 (worse), `-noabc9`: 13,388 + 6,093 (worse), `-nodffe`: 14,277 (worse) [synth, 8 lanes]; abc9 and `-nowidelut` of `synth_fit.sh` stay.

**What would be needed (estimates)**: the ALU carry-chain count (about 5,200 ALU cells = 25 % of the slots: the 64-bit rounding / accumulate stages of two engines, the 32-bit address arithmetic, counters) has to come down together with the frame buffer without RAM16SDP4 (e.g. 8 instead of 32 words, in flip-flops: about +400 slots [estimate]); I did not find a combination of the allowed measures that reaches the 73 % that is known to place.  Next candidates (not tried): one shared 64-bit round / clamp stage for the tiled and the head engine (a sequencing change), a smaller loader frame (protocol change, `pc_host.py`), a different place-and-route tool version.

### 4.6 Smaller design (this round; yosys 0.55 counts, `synth_fit.sh`, `-nolutram`, DSP flow, `bitnet_top` with `bitnetGenRealKv`)
**Step 1, the host link** (`bitnet_link.v`, commit `6f6421412`):
* no `RAM16SDP4`.  First version: 256 flip-flops with write enables and 8:1 word / 32:1 byte read multiplexers: the link got *bigger* (2,082 LUT4 + 463 ALU against 1,572 + 531 + 16 RAM16SDP4; ablation: the word multiplexer 212, the byte multiplexer 196, the SDRAM-word write 362 LUT4).  Final version: the buffer is a **word-wide shift register** (a word enters at the top, word 0 is always at `[31:0]`): LOAD data bytes collect in a 24-bit staging word and enter as a word with the 4th byte; the words read back from the SDRAM enter one per cycle; the burst being written, the READBACK response bytes and the CHECK CRC pass read word 0 (a 4:1 byte multiplexer) and shift it out.  Only the top word needs a multiplexer.
* **one CRC-32 byte network** for the RX frame check, the response CRC and the CHECK pass (the RX and the response CRC share the register `crc`: RX is ignored while a request is served; `lcrc` holds the CHECK result).  The 4-byte `crc32w` network of the CHECK stream is gone: CHECK reads the range in bursts of 8 words (the loader re-requests per burst; ~0.9 % of the SDRAM time is irrelevant against the UART) and feeds the 32 bytes of each burst through the network one byte per cycle.
* narrow address arithmetic: `laddr` 21 bit and `lnw` 22 bit with "upper byte non-zero" flags instead of 32-bit registers, a 23-bit range add, `ld_len` constant 8, the burst address = `laddr + lcnt` on bits [20:3].
* **protocol change** (documented in the header of `bitnet_link.v`, `pc_host.py`, `board-top.md` 3): LOAD frames carry **exactly 8 words**, READBACK is exactly 8 words, CHECK is unchanged (n a multiple of 8).  `pc_host.py --load` sends 8-word frames (`block=8`) and reads back 8 words; its selftest model and `make_vectors.py` cases follow (new rejection cases: LOAD / READBACK of 16 words, LOAD at 2^21; a LOAD at 2^21 - 8 is accepted).  Cost on the wire [arith]: a 8-word frame is 46 bytes (+ escapes) for 32 data bytes against 140 for 128, so the 2,879,008-byte image needs 89,969 LOAD frames: 4.14 MB x 10 bit / 115,057 = **360 s** of request line time + 89,969 x 18-byte responses (1.56 ms each) = 140 s, about **8.3 min line time** (was ~4.5 min), plus the host's latency per exchange (USB-serial latency timer, [assumed] a few ms: 90 k x 4 ms = 6 min).  Loading is a one-off step.
* Link alone [synth, default parameters of the module]: **1,318 LUT4 + 474 ALU + 710 FF** (was 1,572 + 531 + 472 FF + 16 RAM16SDP4 = 4 LUT4 each in nextpnr's count: about 2,170 slots; now 1,792).  Whole top (16 lanes): LUT4 11,637, ALU 5,441, FF 5,409, BSRAM 46, RAM16SDP4 0, MULT18X18 47 = **17,078 slots (82.4 %)**, was 17,506 (84.4 %).
* Tests on this change [sim] (generator netlist of the 16-lane head, then repeated with the 8-lane netlist, section 5): `pc_host.py --selftest` ALL PASS; whole-top RTL short 120 checks / load 2,163 checks (all LOAD frames of 8 words into an empty SDRAM model, CHECKSUM of the whole image, READBACK, generation) / controls (all detected, incl. corrupted / missing loader data) / full 31 + 11 checks, all 0 errors.

**Step 2, 8 lanes** (`dad8418e1` = cherry-pick of `5f61f3b79`, values unchanged): whole top **LUT4 11,165 + ALU 5,223 = 16,388 slots (79.0 %)** [synth]; nextpnr counts LUT4 11,165 + ALU 5,708 = 16,873 (81 %), DFF 5,378, BSRAM 46, MULT18X18 47.  The shared round / clamp stage of 4.3 was **not** done (it is a sequencing change; not needed once the board top placed).

### 4.7 Place and route result and the toolchain change
**Tools** (no network in this job; I used what the build machine's store already held; the newest releases I could not fetch):
| tool | version | store path |
|---|---|---|
| yosys (synthesis, unchanged) | 0.55 (pinned) | `/nix/store/r7rnx2kqjmb0c9jkrgdym83ndhs159va-yosys-0.55` |
| nextpnr-himbaechel (new) | **0.11.1** | `/nix/store/w1m6981cx7b5qc2c4byz8293izvba9i3-nextpnr-0.11.1` |
| apycula / gowin_pack (new) | **0.35** (python 3.14) | `/nix/store/msk547k7w3yz8g30wv6hgyc2168r6j5a-python3.14-apycula-0.35` |
| pinned for comparison | nextpnr 0.9, apycula 0.28 | `/nix/store/s1jkwvgqls3inb5hzskp65h8rkzap05i-nextpnr-0.9`, `/nix/store/b4lhibs1ysc1x6wpr5rw80fs5sbxlxm3-python3.13-apycula-0.28` |
| also in the store, tried for synthesis | yosys 0.71, 0.72 | `/nix/store/xngv22p0rslhvxkqq96cpcn4fv6ayfaz-yosys-0.71`, `/nix/store/1w7g8lkswsi3x70ns57fx84ji08q60jx-yosys-0.72` |
Seed 1 and `--freq 40.5` unless stated; each run capped by `timeout 3600`.

**Step 0 (the unchanged 84 % netlist, 16 lanes, old link, generator sha256 `0d439153...`)** with nextpnr 0.11.1: seed 1 `ERROR: Unable to find legal placement for all cells` within 1.5 min; seed 2 after about 2.5 min; `--placer-heap-cell-placement-timeout 0` after about 1.5 min; `--placer-heap-alpha 0.3 --placer-heap-beta 0.6` after about 9 min (times from log file stamps); `--placer sa`: **segfault** (exit 139) in "initial placement"; the same netlist synthesised with yosys 0.71 (nextpnr counts LUT4 17,583 = 84 %, ALU 5,804): the same error after about 2.5 min.  yosys 0.72 **aborts** on this design (`Assert cell->hasPort(ID::Y) failed in kernel/consteval.h`, also with `-nofsm`): no netlist.  Result: **the newer nextpnr alone does not place the 84 % design.**

**Placed and routed: 8 lanes + minimal link** (netlist: generator sha256 `32c2c9ff47e83e6f471e9651774e401c7849477131039ad8156d0095796119fb`, `bitnet_link.v` sha256 `7533219ffa44661003d82346fe2a5e529cb6281470a0dff6586d4b451cba2c3c`, `bitnet_top.v` `acdee15fbbd7d097f18b6032ff2932492988cb37edb7ff9892a00ce65fcf8147`, `bitnet.cst` `5b3164a3a2086f6df4dd7cbfd65530e8ddc920236a08d76c6342bd665580f88b`; head `dad8418e1`) with nextpnr 0.11.1: HeAP finishes, SA refinement, routing of 71,685 arcs; about 4 min wall (log stamps).  **Max frequency 54.15 MHz after placement, 51.24 MHz after routing (PASS at 40.50 MHz, +26 %)** [pnr]; critical path in the sequencer's ALU chains (`u_gen._tmp_b_...`: 12.5 ns logic + 7.0 ns routing).  Resources (nextpnr): LUT4 16,873 (81 %, includes the ALU slots), ALU 5,708, DFF 5,378, BSRAM 46 (100 %), MULT18X18 47 (97 %), rPLL 1, IOB 33.  The result was reproduced a second time with `pnr_top.sh` (same Fmax; the two `pnr.json` differ byte-wise, the packed bitstreams are identical).
**Bitstream**: `gowin_pack -d GW2A-18C` (apycula 0.35) -> `bitnet.fs`, 7,261,470 bytes, **sha256 `3576286a4983fe06cfc2504b1223e3c7314adf95db4d51cfa34be399e21e7a8f`**; `gowin_unpack` (0.35) parses it.  Copy: `artifacts/bitnet_top.fs` next to the report.  Caveat found on the way: inside the pinned `nix develop` shell `PYTHONPATH` points at apycula 0.28, and the 0.35 packer run there produced a *different* file (sha256 `9852d8d3...`, built from mixed versions); `pnr_top.sh` now packs with `env -u PYTHONPATH`.  **Not simulated at gate level and not run on a board**: the bitstream is a toolchain output; timing is only the nextpnr estimate; the I/O, PLL and SDRAM assumptions of section 6 stand.

**Other runs on the smaller netlists** (all [pnr]):
| netlist | tool | result |
|---|---|---|
| 16 lanes + minimal link (82.4 %, `6f6421412`) | 0.11.1, seed 1 | `Unable to find legal placement` (3 min) |
| 16 lanes + minimal link | 0.9 pinned, seed 1 | HeAP iteration 1, LUT4: legalised wirelength 678,838 against 337,338 spread, no progress; stopped by me after about 16 min (below the cap) |
| 8 lanes + minimal link (79 %) | 0.9 pinned, seed 1 | the same stall (legal 609,330 against 305,812 spread); **killed by the 3,600 s cap** (`timeout`, exit 124) |
| 8 lanes + minimal link | **0.11.1**, seed 1 | **placed, routed, 51.24 MHz** (twice, identical bitstream) |
| 8 lanes + minimal link | 0.11.1, seeds 2, 3, 4, 5, 6 | all five: `Unable to find legal placement for all cells` (after 7-14 min) |
**The success is therefore marginal: 1 seed of 6 places.**  The result is deterministic for seed 1 (reproduced), but any change of the netlist may need a new seed search or a smaller design.  So with the pinned 0.9 the board top still does not place at 79 %, and with 0.11.1 it places at 79 % but not at 82-84 %: the threshold of the new tool is between 81 % and 82 % of the slots for this design [from these runs only].
**Proposal (a toolchain change; the person deciding should know it is one)**: pin nextpnr-himbaechel 0.11.1 and apycula 0.35 as a second tool set `fpga/tangNano20k/nix-pnr011/flake.nix` (own commit): yosys, iverilog, openFPGALoader stay those of the pinned flake (the netlist is the same), `NEXTPNR` / `GOWIN_PACK` are exported to `scripts/bitnet/pnr_top.sh`.  The flake is now **locked** (round `sparkle-bitnet-lock`, see "Locked tool set and seed results" below); the nixpkgs revision first written in it (NixOS 26.05 of the experiment machine) turned out to provide nextpnr 0.10 / apycula 0.32, so it was replaced.  The first pinned flake is untouched.  Seeds 7-12 and option variants: see below.  Not tried: yosys 0.71 for the 8-lane netlist, the shared round / clamp stage (not needed).

**Locked tool set and seed results** (round `sparkle-bitnet-lock`; all [pnr] = tool output, measured on the build machine with network access; nothing flashed)
* `fpga/tangNano20k/nix-pnr011/flake.lock`: `nixpkgs` (yosys 0.55, iverilog, python, openFPGALoader) = nixos-25.11 at `b6018f87da91d19d0ab4cf979885689b469cdd41` (same as the pinned flake); `nixpkgs-new` = nixos-unstable at `23bf3288d87fd6d46b0f2ef6e7050b770839f5d6` (2026-12-16).  The revision first written in the flake (`7dcdd873...`) gives nextpnr 0.10 / apycula 0.32 and was replaced.  Inside `nix develop path:fpga/tangNano20k/nix-pnr011`: `nextpnr-himbaechel --version` = 0.11.1, store paths `/nix/store/w1m6981cx7b5qc2c4byz8293izvba9i3-nextpnr-0.11.1` and `/nix/store/msk547k7w3yz8g30wv6hgyc2168r6j5a-python3.14-apycula-0.35` - **identical to the store paths of the original experiment** - and yosys `/nix/store/r7rnx2kqjmb0c9jkrgdym83ndhs159va-yosys-0.55`.
* **Reproduction**: sources of design head `dad8418e1` (`git archive`, `BitNetBoardVerilog` built with `kjob lake build`; generator sha256 `32c2c9ff...`, link / top / cst sha256 equal to the values above), `nix develop path:fpga/tangNano20k/nix-pnr011 -c scripts/bitnet/pnr_top.sh GEN OUT 40.5 1`: LUT4 16,873 (81 %), ALU 5,708, **Fmax 54.15 MHz after placement, 51.24 MHz after routing**, wall about 7 min, `bitnet.fs` sha256 **`3576286a4983fe06cfc2504b1223e3c7314adf95db4d51cfa34be399e21e7a8f` = the recorded value** (no difference to explain).
* **Seeds 1-12** (default options, `--freq 40.5`, cap 3,600 s, up to 5 in parallel; none hit the cap): **3 of 12 place and route**:
| seed | result | Fmax after routing | bitstream sha256 |
|---|---|---|---|
| 1 | placed | 51.24 MHz | `3576286a...` |
| 8 | placed | 54.51 MHz | `a983431dd84fe819952fa252a26076a53a4c42bb72b37a32b9f1b5c0ae51187a` |
| 10 | placed | 55.64 MHz | `57cf85f6990d64d66092e09421c7e94037f90672422ef82c2685376b9d5bc48c` |
| 2, 3, 4, 5, 6, 7, 9, 11, 12 | `Unable to find legal placement for all cells` | - | - |
  The other two successful seeds route faster than seed 1 (+3.3 / +4.4 MHz) but give different bitstreams; **the recorded bitstream stays seed 1** (the one the rest of the notes refer to).  Seed 1 is deterministic (reproduced three times).
* **Placement aids tried** (nextpnr options only, seeds 2-7 each, same cap): `--placer-heap-alpha 0.3 --placer-heap-beta 0.6` and `--placer-heap-cell-placement-timeout 0`: **0 of 12 runs place** (all `Unable to find legal placement`).  Not tried: a placement constraint for the SDRAM / UART I/O region, register retiming (both change the netlist or the constraints and so the bitstream; the value-preserving check would need the whole-top RTL tests again), yosys 0.71.  The 1-in-4 success rate stays a property of the 81 % utilisation: any netlist change needs a new seed search.

## 5. Tests
All on the integrated head (the Lean tests ran at the merge commit `0bebf598b`; only `Tests/BitNet/SdramTest.lean` changed afterwards and was re-run).

| test | result |
|---|---|
| `sdram-test` | ALL SDRAM TESTS PASSED at the 40.5 MHz profile (largest REF-to-REF gap 294 <= 315; 1 MiB read stream 273,408 cycles = 153 MB/s at 40 MHz [sim, arith]); needed two test constants made relative to the profile (section 3) |
| `bitnet-sdram-write-test`, `bitnet-weightbind-test`, `layer-seq-test`, `bitnet-generate-test`, `bitnet-kv-test`, `bitnet-nonlinear-test`, `tiled-linear-test`, `bitnet-memmap-test` | ALL PASS |
| `memmap/test_synth.py` | ALL PASS (synthetic image sha256 `a6a2f87fae95cf027b3770f2fd56ed7402c5597df178e97d9ae92ab4e4ed433b`, 20,320 bytes) |
| `pc_host.py --selftest` | ALL PASS (loader model incl. corrupt / drop, ERROR-reply cases, serial framing) |
| `bitnet-generate-real --synth 1 2` (real configuration, seeded synthetic image, no model weights) | done, 0 SDRAM violations, 0 binding violations, KV status 0, arbiter status 0, 1,429,300 weight words = expected; **856,221 / 863,646 cycles per token**, init 8,136 cycles |
| whole-top RTL `run_top.sh ... short` (small synthetic KV configuration, `bitnet_top.v` + link + UART + SDRAM model at the 40.5 MHz timings; bit period 16) | **114 checks, 0 errors, ALL PASS** (1,804,785 cycles) |
| `run_top.sh ... controls` | baseline passes (19 checks); inverted weight words, corrupted expected response, SDRAM model stricter by one tRCD cycle (3 vs 2), loader flip (corrupted LOAD data), loader drop (LOAD not written): **all detected** |
| `run_top.sh ... load` (the whole synthetic image loaded over the UART into an EMPTY SDRAM model, CHECKSUM, READBACK, then generation) | **555 checks, 0 errors, ALL PASS** (3,730,678 cycles) |
| `run_top.sh ... full` (board bit period: 352 cycles per bit) | 11 checks, 0 errors, ALL PASS |
| I/O boundary (`fpga/tangNano20k/controls/run_bitnet_controls.sh`) on the integrated netlist (generator sha256 `0d439153...`) | C1, C2, C5, C6 PASS; negative controls: all fail as required |

**Re-run on the final design head** (`dad8418e1`: minimal link + 8 lanes; the generator netlist sha256 `32c2c9ff...`; the table above is the earlier 16-lane head with its numbers):
| test | result |
|---|---|
| `layer-seq-test`, `bitnet-generate-test`, `bitnet-kv-test`, `tiled-linear-test`, `bitnet-nonlinear-test`, `bitnet-sdram-write-test`, `bitnet-weightbind-test`, `bitnet-memmap-test` (23 checks) | ALL PASS (value goldens unchanged; only the cycle schedule of the 8-lane engines differs) |
| `bitnet-generate-real --synth 1 2` (real configuration, seeded synthetic image) | done, 0 SDRAM violations, 0 binding violations, KV status 0, arbiter status 0, 1,429,300 weight words = expected; **1,522,334 / 1,529,779 cycles per token** (was 856,221 / 863,646), init 8,136 |
| `pc_host.py --selftest` | ALL PASS (8-word frames) |
| whole-top RTL `short` | **120 checks, 0 errors**, 2,326,591 cycles |
| `controls` | baseline 9 + 31 checks pass; the five controls (inverted weights, corrupted expected response, tRCD 3, loader flip, loader drop) **all detected** |
| `load` | **2,163 checks, 0 errors**, 6,169,849 cycles (image loaded in 8-word frames into an empty SDRAM model) |
| `full` (board bit period) | 11 checks, 0 errors, 455,531 cycles |
Also re-run on this head: `sdram-test` (ALL SDRAM TESTS PASSED, 153 MB/s read stream), `memmap/test_synth.py` (ALL PASS, same synthetic image sha256 `a6a2f87f...`), I/O boundary controls `run_bitnet_controls.sh` on the new netlist (generator `32c2c9ff...`, new link): ALL PASS (positive checks and every negative control as required).

What the tests do not show: the real model (no weights are in the repository; the local real-model comparison with fxref of `generate.md` was not repeated on this branch), the real clock / PLL, the SDRAM part, UART at 115,057 baud on a board.

## 6. What is NOT done
* **The bitstream exists only with the newer toolchain** (section 4.7: nextpnr 0.11.1 + apycula 0.35); the pinned flow still cannot place the board top, and the second tool set is locked (flake.lock, section 4.7).  Timing is nextpnr's estimate only (no SDRAM / UART pin constraints, as before).
* **No board run**; nothing was flashed.  PLL lock, UART, SDRAM, the loader and the timings on a real device are unconfirmed.
* **SDRAM**: part, organisation, timing values, pin voltage standard and clock phase are **[assumed]** (`board-top.md` 2.3); the SDRAM pins are bound by name by the pinned toolchain (no `IO_LOC`), not by a board schematic.
* **Loader and the KV arbiter**: the loader is **not** a requester of the #259 arbiter.  It is a 2:1 multiplexer in front of the SDRAM controller's request / write-data / stream-ready inputs (`genTopL`, `ldSel`), selected by the link only while no generation is running (the link ignores bytes while it serves a request and
  accepts a loader frame only in its idle state).  Making it a third requester needs a new port in `KvPort.lean` and the arbiter's fairness / drain rules re-verified (kv-test), plus area (the design is already over the placement threshold).  Not attempted.  Not exercised in simulation: a LOAD immediately after a generation (the KV write FIFO of the last token may still be draining when the response frame has left; the host waits for the GENERATED frame and the drain of the last position is not checked against the first LOAD word).
* The loader frames are now 8 words: a whole-image load is about 8.3 min of line time plus host latency per frame (section 4.6), not the 4.5 min of the 32-word frames.
* The loader's CHECK and READBACK are exercised on the 64-word and whole synthetic image only; a full 2.88 MB real image over 115,057 baud takes about 4.5 min of line time [arith] (`2,879,008 B x 10 bit / 115,057` plus 4.4 % framing) before the writes.
* Pipelining of the nonlinear units (Fmax of the board top is 51.2 MHz).
* 8 lanes: 37.6 ms per token instead of 21.1 ms (section 4.6); the 16-lane design does not place with either tool.
* Generation from the real model on this branch (the golden comparison of `generate.md` was made on the earlier head).

## 7. Mac procedure (prepared; **nothing of it has been run on a board; the bitstream is a toolchain output, section 4.7**)
Pieces: the sources, `scripts/bitnet/pnr_top.sh`, `pc_host.py` (serial transport, `--load` with 8-word frames, `--selftest`), the bitstream `artifacts/bitnet_top.fs` (sha256 `3576286a4983fe06cfc2504b1223e3c7314adf95db4d51cfa34be399e21e7a8f`) built from head `dad8418e1`'s sources.  To rebuild it:
```sh
# on the build machine (outside the source tree).  GEN = the Verilog written by `lake env lean Tests/BitNet/BoardVerilog.lean` into fpga/tangNano20k/build (copy it out; a cached `lake build BitNetBoardVerilog` does not rewrite the files):
nix develop path:fpga/tangNano20k/nix-pnr011 -c scripts/bitnet/pnr_top.sh GEN SCRATCH/pnr 40.5 1   # locked second tool set: nextpnr 0.11.1 + apycula 0.35 (reproduced the sha256 below)
# (the pinned nextpnr 0.9 does not place it; seeds 8 and 10 also place but give other bitstreams, section 4.7)   prints utilisation, Fmax and the sha256 of SCRATCH/pnr/bitnet.fs
# on the Mac (board connected by USB-C, nothing else on its pins):
brew install openfpgaloader
openFPGALoader --detect                                              # must name the GW2AR-18 device
ls /dev/cu.usbserial-*                                               # two ports: one JTAG, one UART
shasum -a 256 bitnet.fs                                              # must equal the recorded sha256
openFPGALoader -b tangnano20k bitnet.fs                              # volatile SRAM load, after the person at the board confirms
python3 -I notes/bitnet-tang20k/memmap/memmap.py pack MODEL_PACKED_BIN --out sdram_image.bin    # build the SDRAM image (placement table incl. RoPE rows) from the pinned model file; record its sha256 (the earlier 1b0d2acc... of generate.md predates the RoPE rows of the fit; not re-measured); needs numpy
python3 pc_host.py --port /dev/cu.usbserial-XXXX --timeout 900 --load sdram_image.bin           # the SDRAM IMAGE (not the raw model file) over the UART; checks length and the FPGA's CRC-32
python3 pc_host.py --port /dev/cu.usbserial-XXXX --timeout 900 --ids 5 17 33 --max-new 2         # link check with raw ids (a token takes ~38 ms; the first reply also waits for the SDRAM init and the prompt steps)
python3 pc_host.py --port /dev/cu.usbserial-XXXX --timeout 3600 --tok tokenizer.json --prompt "Once upon a time" --max-new 8
```
Expected times [arith]: image load about 8.3 min line time + host latency per 8-word frame (90 k frames); each generated token about 38 ms (+ prompt tokens: every prompt id is one step); `--timeout` of `pc_host.py` is for the whole response.  Do not write the flash before the volatile run has worked (`board-bringup.md`).
