# Tang Nano 20K embedded SDRAM controller and weight stream reader (simulation only)

> **Update (integration)**: the table below is the assumed 100 MHz profile (`params100MHz`); the board uses the 40.5 MHz profile (`defaultParams` / `boardParams`, same assumed nanoseconds), see `clock.md`.

Tags: **(assumed)** = a value with no primary source; **(arith)** = arithmetic from assumed values;
**(simulated)** = measured in the JIT simulation of the controller against the behavioural model
(`sdram-test`).  Timing values stay assumptions.  Nothing here was run on a board.

Files: `IP/BitNet/SDRAM/{Params,Controller,Model}.lean`, tests `Tests/BitNet/Sdram{Bench,Test}.lean`,
exe `sdram-test` (CI group `bitnet`).  Controller interface (ports, 88-bit output) is unchanged by the `done` fix; `sdramTop` gained one generator argument `legacyDone` (constant, negative control only), so callers of `sdramTop` pass `(kk 1 0)`.

## 1. Parameters (`SdramParams`, one structure)

No vendor datasheet or schematic was in the repository or the input directory, so **every timing
below is an assumption**: conservative figures for a common 64 Mbit x32 SDR SDRAM (4 banks x 2048
rows x 256 columns x 32 bit = 8 MiB) at an assumed 100 MHz (10 ns cycle).  All are plain fields;
replacing them by datasheet values is one structure literal.  Geometry widths are fixed in the
types of the generator (checked by `example`s in `Params.lean`).

| field | default | source / assumption |
|---|---|---|
| clkMHz | 100 | assumed (feasibility note: clock not in any source found); only converts cycles to MB/s |
| cl | 3 | assumed conservative CAS latency (2 would do at 100 MHz for most dies) |
| tRCD | 3 cycles | assumed (~20 ns rounded up to 30 ns) |
| tRP | 3 | assumed (~20 ns rounded up) |
| tRC | 9 | assumed (~60-70 ns, rounded up to 90 ns); equals tRAS + tRP |
| tRAS | 6 | assumed (~42 ns, rounded up to 60 ns) |
| tWR | 2 | assumed (2 clocks, common SDR value) |
| tMRD | 2 | assumed (2 clocks, common SDR value) |
| tRFC | 9 | assumed (= tRC) |
| refInterval | 700 | assumed: 7 us. Conservative for 64 ms / 8192 rows = 7.8 us (a 4096-row part allows 15.6 us) |
| refMaxGap | 780 | assumed device limit used by the model (7.8 us); the controller targets `refInterval` |
| initRefreshes | 8 | assumed (common power-up sequence; JEDEC minimum is 2) |
| initWait | 20000 | assumed 200 us at 100 MHz (typical power-up wait 100-200 us) |
| burstLen | 8 | design choice (mode register BL=8, sequential) |
| colBits / bankBits / rowBits | 8 / 2 / 11 | from "64 Mbit, 32-bit" of the feasibility note: 2^21 words x 4 B = 8 MiB (arith); organisation 4 banks assumed |
| dataBits | 32 | feasibility note (board vendor comparison table, via web search) |

Word address layout `{row(11), bank(2), col(8)}`: consecutive 256-word rows rotate through the four
banks, so a long linear stream crosses a bank boundary every 256 words and a row boundary every 1024.

## 2. Controller (`sdramTop`)

* Init: wait `initWait`, PRECHARGE ALL, `initRefreshes` x AUTO REFRESH (spaced tRFC), MODE REGISTER
  SET (`modeWord` = BL code + 16*CL), tMRD; then `initDone` (output) goes high.
* Refresh: a timer requests a refresh every `refInterval` cycles; a pending refresh has priority
  over any new READ/WRITE burst (it waits only for a burst in flight): PRECHARGE ALL if a row is
  open, then AUTO REFRESH.
* Row policy: **single open row, open page.** At most one (bank, row) is open; it is left open after
  a burst so sequential requests hit; on a different row/bank the controller PRECHARGEs, then
  ACTIVATEs.  Chosen because the weight stream is linear.  All spacing uses down-counters
  (`actLock` tRC/tRP/tRFC, `rwLock` tRCD/BL, `preLock` tRAS/read-to-PRE/tWR, `wrLock` read-to-write
  bus turnaround, `anyLock` tMRD); a value T-1 loaded at the decision gives a gap of exactly T cycles.
* Bursts: READ/WRITE with BL=8, one command per burst, back-to-back every BL cycles on a row hit.
  Address and length must be multiples of BL (**restriction**; the test requests obey it).
* Interface (all outputs are functions of registers only):
  inputs `reqValid reqWrite reqAddr(21, words) reqLen(22, words)`, `wValid wData(32)` (write data,
  consumed in cycles where `wReady` is high; the source must not stall during a write), `sReady`,
  `dqIn(32)`; outputs: SDRAM pins `cmd(RAS#,CAS#,WE#) ba addr dqOe dqOut`, `reqReady` (accept when
  `reqValid && reqReady`), `wReady`, raw `rdValid rdLast`, `initDone`, stream `sValid sData(32)`,
  `done`.  A read request streams `reqLen` words; `rdLast` marks the last word of the request.
* Stream reader (in the same module): read data enters a 32-word FIFO; `sValid/sData/sReady` is the
  ready/valid word stream.  A READ burst is issued only if `reserved + BL <= 32` (`reserved` = words in
  the FIFO plus words in flight), so back-pressure never drops a word and a stalled consumer stops READ
  issue within one burst.
* Weight format: the SDRAM word is exactly a TiledLinear stream word (32 bits, 16 weights, weight
  `16j+i` of a row in bits `[2i+1:2i]`, code 10 = +1, 01 = 0, 00 = -1; row-major, N*K/16 words).  The
  adapter is therefore the identity: the host stores the packed words linearly from a base address
  and the reader emits them in that order (`wValid=sValid`, `wData=sData`, `wReady=sReady`).  Test
  (7) packs seeded ternary matrices (N=64,K=320 and N=16,K=1280), streams them with consumer stalls and
  decodes them on the consumer side.  TiledLinear itself lives on another branch and is not imported.
* `#synthesizeVerilog sdramTopD` and `#sim` both elaborate (named ports: `SdramPins`, one output port per controller field; `notes/bitnet-tang20k/named-io.md`).

## 3. Behavioural model (`Model.lean`)

Per-cycle model (banks, open rows, mode-register CL/BL, burst data scheduled CL cycles after READ,
write beats in the WRITE cycle and the following BL-1) that records violations with the cycle:
`tRCD tRP tRC tRAS tWR tMRD tRFC` (gap checks), `readTrunc` (PRECHARGE before the read burst
completed), `rowClosed` (READ/WRITE to a closed bank), `rowOpen` (ACTIVATE to an open bank),
`refreshMissed` (no refresh within `refMaxGap`), `refBankOpen` (REFRESH/MRS with an open bank),
`initEarly` (command during the power-up wait), `initOrder` (ACT/READ/WRITE before the mode register
is set, wrong first command, MRS before the required refreshes), `modeBad`, `burstOverlap`,
`dqContention`, `writeData` (write beat with the bus not driven).  It is plain Lean driven from the
JIT test loop (`m.dq` before a step, `m.step pins` after it).

## 4. Tests (`sdram-test`) and results

All data is synthetic and seeded (LCG); nothing is read from disk.  All results below are
**simulated** (single run, deterministic).

1. Init sequence: first command PRECHARGE at cycle 20002, then 8 REF (spaced >= tRFC), then MRS;
   `initDone` with the MRS cycle; no violation.
2. Write then read of seeded data across column, bank and row boundaries (start 248, top of memory,
   deep row, short region; plus odd sub-range reads): stream equals the written data, the model memory
   holds every written word, `rdLast` once per read.
3. Back-pressure: consumer ready 1/3, seeded 50%, 1/16 of the cycles, and a 1500-cycle full stall.  The
   stall starts 40 cycles after the first READ command (found with a calibration run; the stalled run is
   identical up to the stall).  Simulated evidence: first READ at cycle 24386, stall [24426, 25926); 5 READ
   bursts before the stall began, 3 more after it began (last at +16 cycles, none in the remaining 1484);
   35 words consumed before the stall, 64 words entered the buffer by its end, so occupancy 29 words and
   free space 3 < one burst (8): the READ credit is exhausted; no word consumed in the stall; 2 REF
   commands in the stall (refresh continues); READ issue resumes after release; all 4096 words match.
   (The previous version started the stall about 2200 cycles in, while the 4096-word WRITE was still
   running, so it did not exercise this; that was a test defect.)
3b. `done` completion (checked on every cycle, not only at the end): `done` now also requires no READ
   issued in the previous cycle (`issueR`, whose reservation is not yet in `rsv`), no write beat left
   to take (`wBeat`) and no DQ beat on the pins (`dqOe` register).  Cases: 1-burst READ (also with a
   consumer ready 1 of 5), 1-burst WRITE, 8-burst READ, 8-burst WRITE, WRITE then READ with a stalling
   consumer: `done` is never high while accepted read words are not all consumed or write DQ beats not
   all driven (0 early cycles), and the first `done` is one cycle after the last stream word / last DQ
   beat.  Negative control: the superseded condition (a generator constant `legacyDone`, not a port,
   `sdramTopOldDone`) is detected on the same stimulus: 1-burst READ 1 early cycle, 1-burst WRITE 7
   early cycles, mixed case detected; an 8-burst READ masks the old glitch (earlier bursts keep `rsv`
   non-zero) so detection is not required there (reported as a note).  The 24-cycle quiet period of the
   bench hid the glitch before, which is why the bench now records `done` per cycle.
4. Acceptance predicate `accept` = exact data, order and count, no violation, no timeout.  Meta-controls
   that must be rejected (all rejected): dropped word, duplicated word, swapped neighbours, extra word,
   missing last word, flipped bit, empty stream, timeout flag, injected violation, rotated order.
5. Crafted command traces on the model alone: for each of the 15 gap/state classes a legal twin
   (clean) and a bad trace (flagged), plus initEarly, initOrder (two ways) and modeBad.
6. Negative controls on the real controller: baseline accepted; a model configured stricter than the
   controller by one cycle (tRCD, tRP, tWR, tMRD, tRFC) or beyond its behaviour (tRC=15, tRAS=12,
   refMaxGap=500, initWait+1000, 9 init refreshes) flags the matching class and the acceptance
   predicate rejects; a controller that never issues ACTIVATE is flagged `rowClosed` (588 times).
   The one-cycle bumps show the controller's spacing is exact (not padded) for those fields.
7. TiledLinear order, see section 2.
8. 1 MiB (262144 words) written then streamed back with an always-ready consumer: exact data, no
   violation; 388 refreshes inside the stream window (>= 351 needed), largest REF-to-REF gap 712 <= 780;
   a refresh falls between two READ bursts of the stream.

### Bandwidth (simulated) vs the feasibility estimate

| quantity | value | tag |
|---|---|---|
| read stream, 1 MiB, first to last word | 274,207 cycles | simulated |
| cycles per MiB | 274,207 (ideal: 262,144 = 1 word/cycle) | simulated |
| bandwidth at the assumed 100 MHz | 382 MB/s (95% of the 400 MB/s bus peak) | simulated (clock assumed) |
| write phase 1 MiB (request to next request) | 275,265 cycles | simulated |
| commands for 2 MiB moved | ACT 2789, PRE 2789, REF 784 (8 init), RD 32768, WR 32768 | simulated |
| feasibility estimate: 100 MHz, 60% | 240 MB/s | estimate (arith, from the feasibility note) |
| feasibility estimate: 64 MHz, 50% | 128 MB/s | estimate (arith) |

The simulated efficiency (95%) is higher than the estimate's 60% because a linear stream pays only
PRE+ACT per 256-word row (about 6-7 cycles per 256-word row, arith) and one refresh sequence per 700 cycles; it excludes
everything the board adds (pin delays, real clock, IO timing).  The loss is 4.6% (12,063 of 262,144 cycles);
the split between row changes and refresh was not measured separately.  Bandwidth scales with the clock, which is itself an assumption: at
the pessimistic 64 MHz the same simulated efficiency would give about 244 MB/s (arith).

## 5. Not covered

* Real board: pin assignment, PHY / IO timing, clock phase and IO delay, the actual die's datasheet
  values, the board's real clock, data-bus turnaround at the pins, P&R and timing closure, power-up
  with real voltages.  No board was flashed.
* Only single open row, burst length 8, no auto-precharge, no bank interleaving, no burst terminate,
  no data mask use (DQM tied inactive), no self-refresh / power down; unaligned addresses or lengths
  that are not multiples of BL are not supported.
* Write data source must not stall mid-burst (`wValid` is not used).
* The model checks the rules listed in section 3 only; it is not a vendor model.
* TiledLinear is not instantiated here (other branch); only its packed-word stream format is
  reproduced and tested on the consumer side.
