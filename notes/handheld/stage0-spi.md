# Stage 0: SD SPI path with an independent chip select (simulation)

Status: **[V] simulation only**. Nothing here was measured on hardware. The
schematic reading and the on-board measurements of Stage 0 are still open (see
"What remains").

## 1. The problem

`IP/Bus/SPIHW.lean` (`spiMasterHW`) transfers one byte per `start`. Its `cs`
register goes low on `start` and returns high when the byte ends (`csGoLow` /
`csGoHigh`). An SD card in SPI mode takes a command as a 6-byte frame and
treats a rising CS as the end of the frame, so CS has to stay low across the
frame, the response polling and (for a block read) token, 512 data bytes and
CRC. SPIHW's own `cs` cannot be used for that.

## 2. Approach: (a) wrap SPIHW unchanged, ignore its `cs`

`IP/Bus/SDSPIFront.lean`, `sdSpiFront`:

- instantiates `spiMasterHW` unchanged in mode 0 (CPOL=0, CPHA=0);
- its `cs` output is not used;
- an independent CS register follows an input level `csAssert` (one cycle
  delay); the controller holds it across the whole byte sequence;
- `start` is a one-cycle pulse accepted only while CS is asserted and no byte
  is running (`busy` low); in the cycle of `done` `busy` is still high, so a
  pulse there is dropped and the earliest accepted `start` is the cycle after
  `done` (tested directly, section 3); CS goes low one cycle after `csAssert`
  rises and the controller holds `csAssert` until the last `done`;
- outputs `sclk`, `mosi`, `cs` (active low), `rxByte` (valid at `done`), `done`,
  `busy`.

Why (a) and not (b), a modified byte engine: SPIHW already has the right
byte timing, the four modes and a JIT co-sim of its own; the only thing wrong
for SD is the `cs` policy, which (a) replaces with about two flip-flops and no
change to the existing block (so its existing tests stay valid). (b) would only
pay off to remove the per-byte gap below (a fused engine could keep SCLK
running between bytes); whether that is needed is decided by section 4.

## 3. Simulation tests

`Tests/IP/Bus/SDSPIFrontJITTest.lean`, run with
`kjob lake exe sd-spi-front-jit-test` (JIT co-sim like `spi-hw-jit-test`;
closed loop per cycle: controller + card model on the pins). Result: ALL PASS.

| Test | Result |
|---|---|
| 5-byte sequence A5 3C FF 00 81: CS low from before the first SCLK edge to after the last, one CS fall, release only at the end; SCLK low whenever CS is high and at every `done`; 40 rising edges; MOSI at each rising edge (and the cycle before) = the bytes, MSB first | pass |
| CMD0 `40 00 00 00 00 95` + 8 x `FF`: exact bit stream; card model returns `FF` until byte 7, R1 = `0x01` captured at rx byte 7; no frame aborted | pass |
| CMD17 `51 00 00 00 00 FF` + 518 x `FF` (524 bytes): exact bit stream; rx bytes: `FF`, R1 `0x00` (byte 7), `FF`, token `0xFE` (byte 9), 512 data bytes (pattern), 2 filler CRC bytes; no frame aborted | pass |
| Gap constant at every byte boundary, bitDiv 0/1/3/7, start 1 or 2 cycles after `done` | pass |
| Start acceptance (direct one-cycle pulses, bitDiv 1): a `start` in the cycle of `done` is dropped (1 byte, `busy` stays low); a `start` in the cycle after `done` is accepted (2 bytes, `busy` rises again); `cs` low exactly one cycle after `csAssert` rises | pass |
| Negative control: same runs on SPIHW alone with CS = SPIHW's own `cs` | flagged: CS falls 5 times for 5 bytes; for CMD0 the card model sees 14 aborted frames and R1 never arrives (rx all `0xFF`) |

The card model is simple (byte-aligned answers, drops the frame when CS rises);
the CRC bytes are fixed filler, not a computed CRC. It checks the controller
and wire behaviour, not a real card's timing (Ncr, busy, data latency).

## 4. Measured per-byte gap (cycles, [V] simulation)

Gap = system cycles from the last SCLK edge of byte n (the falling edge) to
the first SCLK edge of byte n+1. `start after done` is the controller's delay:
1 = `start` in the cycle after `done` (the earliest SPIHW can accept it, since
it is still in its post state in the `done` cycle); 2 = a controller that
registers `done` first. Rise-to-rise is the full byte period.

| bitDiv | SCLK = sys/(2(bitDiv+1)) | start after done | gap (cycles) | cycles per byte |
|---|---|---|---|---|
| 0 | sys/2 | 1 | 3 | 18 |
| 0 | sys/2 | 2 | 4 | 19 |
| 1 | sys/4 | 1 | 5 | 35 |
| 1 | sys/4 | 2 | 6 | 36 |
| 3 | sys/8 | 1 | 9 | 69 |
| 3 | sys/8 | 2 | 10 | 70 |
| 7 | sys/16 | 1 | 17 | 137 |
| 7 | sys/16 | 2 | 18 | 138 |

Fit to the measured values: gap = 2 (bitDiv + 1) + (start delay), cycles per
byte = 17 (bitDiv + 1) + (start delay), i.e. about 8.5 SCLK periods per byte
instead of 8 (the gap is one full SCLK period, split over SPIHW's post state
and the wait for the first edge, plus the controller delay).
Compared with the ideal 16 (bitDiv + 1) cycles per byte (8 SCLK periods), the
structural part (one extra half SCLK period, bitDiv + 1 cycles) is 6.25%, and the controller
delay adds on top: at bitDiv 0 with delay 1, 18 vs 16 cycles = 12.5% longer
byte period than ideal; at bitDiv 7 with delay 1, 137 vs 128 = 7.0% longer.
Seen from the other side, removing the gap would shorten the byte period by
11.1% (18 -> 16) and 6.57% (137 -> 128).

### Throughput, from the cycle counts above (start delay 1)

Bytes/s = system clock / cycles per byte. "512 B payload" scales by 512/515
(token and 2 CRC bytes per sector; multi-block read, no per-sector command).
Time for the 9-tile worst case (294,912 B) of map-plan §3 uses the payload
rate. Card latency, busy waits and per-sector command overhead are **not**
included.

| System clock | bitDiv | SCLK | bytes/s | payload B/s | 9 tiles |
|---|---|---|---|---|---|
| 27 MHz | 0 | 13.5 MHz | 1.50 M | 1.49 M | 0.20 s |
| 27 MHz | 1 | 6.75 MHz | 0.771 M | 0.767 M | 0.38 s |
| 27 MHz | 3 | 3.375 MHz | 0.391 M | 0.389 M | 0.76 s |
| 27 MHz | 7 | 1.69 MHz | 0.197 M | 0.196 M | 1.5 s |
| 13.5 MHz | 0 | 6.75 MHz | 0.750 M | 0.746 M | 0.40 s |
| 13.5 MHz | 1 | 3.375 MHz | 0.386 M | 0.383 M | 0.77 s |
| 13.5 MHz | 3 | 1.69 MHz | 0.196 M | 0.195 M | 1.5 s |
| 13.5 MHz | 7 | 0.84 MHz | 0.099 M | 0.098 M | 3.0 s |

Reading: the block does not limit SD SPI mode at 27 MHz (up to about 1.5 MB/s,
inside the 0.25 to 3 MB/s band of map-plan §3); the gap makes a byte 7.0% to 12.5% longer than the ideal
byte period (depending on bitDiv), not a factor. Whether a card and the board's wiring tolerate SCLK of 6.75 to 13.5 MHz
is a hardware question (section 5). Initialisation needs SCLK at or below
400 kHz: 27 MHz needs bitDiv >= 33 (16-bit field, fine).

## 5. What remains

- Read the schematic (TF slot wiring, which FPGA pins and bank voltage, whether
  the slot is in SPI-capable wiring with CS/MISO pull-ups) and correct map-plan
  §4. The schematic is not available yet.
- On-board measurement: real SCLK limit through the board wiring, card init
  sequence (CMD0/CMD8/ACMD41/CMD58), Ncr and read latency of the chosen card,
  sustained multi-block rate (map-plan §3 item 2). Simulation does not cover
  these.
- A real controller (init sequence, CMD17/CMD18 sequencing, a sector buffer
  interface) on top of `sdSpiFront`; not written. Synthesis of `sdSpiFront`
  was not run in this job (only the JIT simulation).
- Option (b) (a fused byte engine with no gap, 6.57% to 11.1% shorter byte
  period than the measured one at delay 1) is only worth
  building if on-board measurement shows the byte rate, not the card, limits
  the jump time; not expected.

## 6. Effect on map-plan

§3 item 1 (per-byte gap and the reuse boundary) is answered in simulation
[V]: SPIHW is reused unchanged, `cs` is ignored, CS is held by `sdSpiFront`;
the gap is 3 to 4 cycles at bitDiv 0, and a byte takes 136 + delay
cycles at bitDiv 7 (about 8.5 SCLK periods per byte). No burst SPI block is needed on
simulation grounds. Items 2 to 4 stay open; this note is not a hardware result.
