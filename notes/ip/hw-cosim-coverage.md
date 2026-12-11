# HW-level (cycle-accurate JIT co-sim) coverage of handshake outputs

Scope: every hardware module under `IP/` with a done / valid / strobe / ready /
busy-like output. "Co-sim" means the generated hardware is run through
`#sim` / the JIT cycle by cycle and the handshake outputs are checked against
a reference (exactly once per request, none before the first request or after
the last, stable while valid).

Test classes:
- **P**  pure-data test only (no `Signal` hardware run)
- **S**  `Signal`-level interpreter run of the hardware (`Signal.val t`), done
  waited for and value compared; handshake checks are "seen at least once"
- **J**  JIT run, values compared, handshake not checked per cycle
- **C**  JIT co-sim with strict handshake / framing checks

| IP file | Top(s) | Handshake outputs | Existing tests | Class | Priority |
|---|---|---|---|---|---|
| IP/Net/UART.lean | `uartTxHW`, `uartRxHW` | `txReady`, `rxValid` | UARTTest (S, loopback happy path only); UsbWebServerJITTest (indirect); **uart-hw-jit-test (C)** | C | was **high** (every UART top is built on it; user-facing serial protocol) |
| IP/Bus/SPIHW.lean | `spiMasterHW` | `done`, `cs` | SPIHWTest (S: "done seen"); **spi-hw-jit-test (C)** | C | was **high** (multi-cycle FSM, `done` exactly-once never checked) |
| IP/Net/SLIP.lean | `slipFramerHW`, `slipDeframerHW` | `txValid`, `txReady`, `outValid`, `frameDone` | SLIPTest (P + S loopback); **slip-hw-jit-test (C)** | C | was **high** (framing/escape protocol) |
| IP/Bus/I2CHW.lean | `i2cMasterHW` | `busy` | I2CHWTest (S state trajectory, eyeballed); **i2c-hw-jit-test (C)** | C | was medium |
| IP/Bus/CANHW, CANopenHW, DroneCANHW | `crc15HW`, `nmtStateFsmHW`, `transferIdTrackerHW` (no CAN frame controller exists) | crc start/valid, NMT state, tracker `error` strobe | `*HWTest` (S); **can-family-hw-jit-test (C)** | C | was medium |
| IP/Bus/LINHW, MIL1553HW, SBUSHW, CRSFHW | per file | frame-done / error strobes | `*HWTest` (S); **bus-framing-hw-jit-test (C)** | C | was medium. No frame controller exists in these files; checked per cycle vs documented models and per frame vs `LIN` / `CRSF` / `SBUS` / `MIL1553` pure code: LIN accumulator residue 0xFF on good frames only, PID parity (all 64 / 256); CRSF crc register and zero residue, bit 0 / bit 7 flips of each byte detected; S.BUS `footerOk` exactly once at byte 24 (never for bad header/footer/truncated frame, junk while `valid` low), `ch0`, `headerOk`, 5-bit idx wrap; 1553 parity (all 65536; vs encodeWord last bit on sampled contents only) and Manchester line (mid-bit transition, start beats enable; unique expected waveform with a rejected wrong-waveform control). Not checked: line bit timing, S.BUS flag byte / channels 1-15. No defect found. |
| IP/Net/MemcachedHW.lean | memcached HW | `replyValid`, `busy` | MemcachedHWTest (S), MultiOutputSubModuleHangRepro; **memcached-hw-jit-test (C)** | C | was medium |
| IP/Net/MemcachedServer.lean | server top | `outValid` | MemcachedServerJITTest (J); **memcached-server-hw-jit-test (C)**; probe `memcached-server-hw-jit-probe` (bare-LF defect, not in CI) | C | was medium |
| IP/Net/UsbWebServer.lean | web server top, `txSequencer`, `sopPulse` | `valid`, `frameEnd`, `uartTx` | UsbWebServerSimTest (S), UsbWebServerJITTest (J); **usb-webserver-hw-jit-test (C)**; probe `usb-webserver-e2e-hw-jit-probe` (response truncated to 1 byte, not in CI) | C (sequencer; first UART byte only: defect) | was medium |
| IP/Net/ARP, ICMP | `arpRxParser/arpResponder/arpRequester`, `icmpRxParser/icmpEchoResponder/icmpEchoRequester` | `done`, `txStart`, `payloadValid/txValid`, `last`, `cacheValid/replyOk` | per-file tests (S); **arp-hw-jit-test, icmp-hw-jit-test (C)** | C | was medium |
| IP/Net/Ethernet | `rxFramer`, `txFramer` | `hdrDone`, `payloadValid`, `txValid`, `txSop`, `txEop` | EthernetTest, EthernetTxTest (S); **ethernet-hw-jit-test (C)**; probe `ethernet-rx-sop-payload-hw-jit-probe` (phantom payload beat, not in CI) | C (payloadValid at sop: defect) | was medium |
| IP/Net/IPv4, TCP | `ipv4HeaderChecksumSig/ipv4TxBuilder/ipv4RxParser`, `tcpHeaderChecksumSig/tcpHeaderByte/tcpRxParser` | `done`, `headerOk`, `headerValid/headerLast` | IPv4JITTest (J, one `srcIp` read); **ipv4-hw-jit-test, tcp-hw-jit-test (C)**; probe `ipv4-rx-headerok-hw-jit-probe` (not in CI) | C (headerOk timing / TTL: defect) | was medium |
| IP/Net/HTTP | `httpGetEmitter/httpRespEmitter`, `httpRequestParser`, `httpStatusParser` | `valid`, `last`, `start`, `gotRequest`, `done` | HTTPTest (S); **http-hw-jit-test (C)**; probe `http-request-parser-hw-jit-probe` (not in CI) | C (byte after "GET " skipped: defect) | was medium |
| IP/Net/HFTStrategy | | | HFTStrategyTest (S) | S | medium (not in this batch) |
| IP/Bus/PCIe, PCIeHFT | | `valid`, `cplValid`, `writePulse`, `outValid` | PCIeTest, PCIeHFTTest (S) | S | low |
| IP/USB/Fido2Demo.lean (+CTAPHID, CBOREmitHW) | `fido2Demo` UART top | `assertionDone`, `msgDone`, `headValid` | Fido2DemoHWJITTest | **C** | done |
| IP/Crypto/PolicySignDemo, PolicySignDemoM2 | UART tops | `signDone`, `rejected` | `*HWJITTest` | **C** | done |
| IP/Crypto/EcdsaSignDemo, P256SignDemo, EcdsaSign cores | sign cores / UART top | `done`, `signDone` | `*HWJITTest` | **C** | done |
| IP/Crypto/EcdsaSignSmall(+Demo) | small sign core | `done`, `busy` | Drivers/EcdsaSignSmallSim (S/driver) | S | low (driver-only, not in CI) |
| IP/Crypto/SHA256, SHA256Stream, Keccak256Sponge, HMACSHA256HW, Rfc6979HW | | `done` | `*JITTest`; **`*-done-hw-jit-test` (C)** | C | was medium |
| IP/Crypto/{AES,AESGCM,GHASH,Keccak256,SHA512Block,HMACSHA512,HKDF,Merkle,RLP,Eip1559Envelope,BIP32CKD,ModInv,Goldilocks}HW | | `done`, `ready`, `headerValid` | `*HWTest` (S); **batch 3 `*-hw-jit-test` (C)** for all but `aes128BlockHW` | C (AES: S) | was low-medium; 4 real defects found (see Batch 3) |
| IP/Crypto/{Secp256k1,P256,Ed25519,BLS12-381,G2}* HW (Field/Order/PointOp/ScalarMul/ECDSA/Sign, Fp2/6/12) | | `done` | `*HWTest` (S); sign cores `SignHWJITHarness`; **batch 3: field/order multipliers, point-op and scalar-mul controllers of secp256k1, P-256, Ed25519, G2 (C)** | C (BLS Fp Montgomery, Fp2/6/12, Miller: S) | `montMulHW` not simulable by the JIT (wide multiply), Fp2/Fp6/Fp12/Miller not covered |
| IP/Control, IP/Drone, IP/Humanoid, IP/YOLOv8, IP/BitNet, IP/RV32 | datapaths / SoCs | internal `done`/`valid` of sub-blocks; no top-level protocol | pure-data / SoC tests | P/S | out of scope (SoC-level tests) |

## Chosen for this issue (top priority lacking HW co-sim)

1. UART transmitter + receiver (`uartTxHW` / `uartRxHW`)
2. SPI master (`spiMasterHW`)
3. SLIP framer + deframer, if time allows (`slipFramerHW` / `slipDeframerHW`)

Added (all in CI, with synthetic negative controls): `uart-hw-jit-test`
(group usb-webserver), `spi-hw-jit-test` (group bus-hw), `slip-hw-jit-test` (group
usb-webserver).  The three defects they found are fixed, and every probe is now in CI:
- UART: `uartRxHW` waits for the idle line after a framing error;
  `uart-rx-framing-error-hw-jit-test` is in CI (group usb-webserver).
- SPI: `spiMasterHW` accepts start on any idle cycle, MOSI is valid at its sampling edge, CPHA 0/1 is
  implemented; the probe cases are folded into `spi-hw-jit-test` (MOSI/MISO at the sampling edge for
  modes 0-3).
- SLIP: see below.
Before the fixes, each probe header described inputs, cycle, expected vs
observed and the suspected source.

The SLIP defect (deframer in idle took ESC as data, so a frame whose first
payload byte is C0/DB decoded wrongly) is fixed in `slipDeframerHW`; its
probe is folded into `slip-hw-jit-test` together with a framer→deframer
loopback over every first byte.

## Batch 2

### I2C master (`i2cMasterHW`) — `i2c-hw-jit-test` (group bus-hw)
Checks, per cycle on the JIT: `busy` rises once per start at start+1 and is
39 half-periods wide (never before the first / after the last start); state, SCL
and SDA per half-period against the documented FSM (START half, 18 bit slots of an
SCL-low + SCL-high half, STOP); an independent I2C slave view of every live
transaction (START = SDA falls while SCL high, 18 bits 101000001101001011 sampled at
SCL rises, SDA stable while SCL high, STOP = SDA rises while SCL high); start pulse
on every cycle of the divider period (bitDiv 1/3/5); extra start while busy
ignored; start held 3 cycles; back-to-back transactions; bitDiv 0/1/2/3/5.
Controls: synthetic (checker accepts ideal, rejects each defect incl. missing
START / STOP, wrong bit, SDA changing while SCL high, the old toggling waveform) and
live (the same defects injected into the real trace, bitDiv 1/3; at bitDiv 0 a
one-sample SCL-high half cannot show a change inside it).
Not checked: slave ACK (latched internally, never checked: no ACK-error output, so a NACK is invisible), read data (none), hold time
between SCL fall and SDA change (same cycle), clock stretching / arbitration (no SCL input).

Fixed (was: probe `i2c-bus-protocol-hw-jit-test`, rc=1; its cases are now in
`i2c-hw-jit-test`, rc=0): SCL toggled at every slot boundary together with SDA
(no START / STOP, 9 SCL pulses for 18 bits) → each bit slot is now an SCL-low and
an SCL-high half, START/STOP slots added; and a one-cycle `start` off a divider
tick was lost (`stNext := mux tick …` in idle) → idle accepts `start` on any cycle,
reloads the divider and latches addr/rw/data at that pulse.

### Memcached KV engine (`kvHw`) — `memcached-hw-jit-test` (group memcached)
63 commands (set/add/get/del, hits, misses, overwrite, FIFO wrap over 20 keys)
vs `applyCommand`, four start schedules, op inputs garbage except on the start
pulse.  Checks `replyValid` exactly once per command at start+4+slot (hit) /
start+19 (miss), nothing before the first start / after the last reply, `busy`
window per command, kind and VALUE key/flags/value; synthetic + live controls.
Not checked: reply fields of non-VALUE replies (don't care), `memcachedServer`
byte stream (MemcachedServerJITTest).
`memcached-hw-busy-start-probe` (CI group memcached): an `opStart` pulse while busy
must be ignored.  Cause of the former failure: op fields, scan index and hit flags
were reloaded on every `opStart`, not only in idle.  Fix: all `opStart` uses in
`kvHw` (IP/Net/MemcachedHW.lean) are gated by `startOk = opStart && isIdle`.  Probe: get
key1 started, del key1 pulse mid-command -> still one reply of kind VALUE.

### CAN family — `can-family-hw-jit-test` (group bus-hw)
`IP/Bus/CANHW.lean` holds only the CRC-15 LFSR (no frame controller). Covered per
cycle on the JIT: `crc15HW` (start priority, valid gating, hold; 4x3000 random
cycles vs `crc15Step`; 7 real classic frames: CRC field and residue 0),
`nmtStateFsmHW` (vs the `NmtCommand` table, reset priority, unknown bytes hold),
`transferIdTrackerHW` (sticky `error` strobe by construction: rises the cycle
after the first bad mid frame incl. lost frame, cleared by the next SOT, ignores
garbage while `valid` is low; plus 3x3000 random cycles vs the documented model).
Synthetic + live controls for each.  Not checked: CAN-FD CRCs (no HW), frame
parsing (no HW).  No defect found.

### Generic done-once-per-request harness (crypto cores) — group crypto-hw
`Tests/IP/Crypto/DoneHWJITHarness.lean`: a `Dut` (apply request + start, junk
inputs, sample) and a pure checker `doneErrors` (exactly one `done` run per
request in [minLat, maxLat], width, value at `done` = reference, outputs stable
until the next start, optional fixed latency, no `done` before the first start /
after the last request).  Controls: `done-hw-jit-harness-test` (synthetic) plus
live controls in every instance.  Instances (all pass, ~35 s each incl. build):
`sha256-block-done-hw-jit-test` (latency 66, block held or garbage after start),
`sha256-stream-done-hw-jit-test` (68 / 135), `hmac-sha256-done-hw-jit-test`
(269 / 336), `keccak256-sponge-done-hw-jit-test` (27 / 54; done 1 cycle wide,
digest held), `rfc6979-done-hw-jit-test` (1486, d = 1).  Not covered: the
Secp256k1/P256/Ed25519/BLS cores (`*HWTest`, S) — same harness applies.

## Batch 3 (net: ARP, Ethernet, ICMP, IPv4, TCP, HTTP, memcached server, USB web server)

Shared harness `Tests/IP/Net/NetHWJITHarness.lean`: `runJit` (one input row per cycle,
all outputs sampled before the tick), `Model` / `runModel` (a documented cycle model per
test, written next to it because no pure model of the parsers exists), `diffRows`,
`parserPacketErrors` (one `done` per packet exactly one cycle after its last byte, fields =
pure parse, stable until the next packet; reuses the crypto `doneErrors`), `burstErrors`
(valid window, `last`, `start`, bytes of a builder burst); both reject a trace that is too short to show an expected event (empty / cut traces, with synthetic range controls) and `randRows` (random packets
with aborts, valid-without-sop, byte gaps).  Every test checks (1) the packet-level
handshake against a pure reference and (2) every output of every cycle against the cycle
model, over directed cases and 3 x 4000 random cycles, with synthetic checker controls and
live controls (wrong reference on the real trace).  All exes ~30-50 s including build.

| exe (group) | checks | not checked |
|---|---|---|
| `arp-hw-jit-test` (ethernet) | rx: done +1 after byte 27, oper/sha/spa/tpa; responder: txStart at done, 28-byte reply only for requests for ownIp, replyDmac / EthType; requester: 28-byte request, target latched at trigger, cache + cacheValid | Ethernet side; trailing bytes (hazard probe) |
| `icmp-hw-jit-test` (ethernet) | rx: done +1 after byte 7, typ/ident/seq; responder: 8-cycle reply only for type 8, checksum vs pure `icmpEchoChecksum` + RFC 1071 residue; requester: request burst, replyOk only for the matching reply, clear at next trigger | RX checksum (never verified by design), payload |
| `ethernet-hw-jit-test` (ethernet) | rx: hdrDone once per frame +1 after EtherType, fields, payload beats / bytes, short frames; tx: txSop at start, 14 header cycles, wire stream = frame, txEop, header latched at start, back to back, payload gaps; contract violations vs model | FCS, `rxEop` (unused) |
| `ipv4-hw-jit-test` (ethernet) | checksum vs pure `ipv4HeaderChecksum` (400 inputs), tx 20-cycle burst, rx done +1, fields, headerOk at done + 1 | options, payload |
| `tcp-hw-jit-test` (ethernet) | checksum vs pure `tcpHeaderChecksum` + RFC 793 residue, `tcpHeaderByte` for all 20 counters x 150 field sets, rx done +1 and 8 fields (no TX wrapper exists in TCP.lean) | options, payload, state machine |
| `http-hw-jit-test` (ethernet) | emitters: 18 / 34-byte bursts, start = trigger, last; request parser: pulse +1 after each "GET " incl. near misses and byte gaps; status parser: done +1 after byte 11, decimal status | path / headers |
| `memcached-server-hw-jit-test` (memcached) | `outValid` runs: one run per command, exact length per reply kind, start at last byte + 6 + slot (hit) / + 21 (miss), bytes = oracle reply in the T1 format, no `outValid` elsewhere; whole-FSM cycle model incl. junk, dropped commands, over-long values, FIFO wrap | ERROR replies (never emitted), key echo / flags (fixed text) |
| `usb-webserver-hw-jit-test` (usb-webserver) | `txSequencer` valid t+1..t+74 / frameEnd t+75 / bytes = `respPacketBytes`; `sopPulse`; real `usbWebServer` on its pins: exactly one reply frame per GET window, none for non-GET / noise / header-only, serial framing | the response beyond its first byte (defect; the guarantee is the sequencer alone and the first UART byte, not a complete HTTP response), 1 Mbps timing |

### Defects found (probes, all NOT in CI, each header gives inputs / cycle / expected / observed / suspected source)
1. `ethernet-rx-sop-payload-hw-jit-probe` (rc=1): `rxFramer` sticky payload state makes the sop cycle of every frame after the first report `payloadValid` with the new DMAC byte 0.
2. `ipv4-rx-headerok-hw-jit-probe` (rc=1): `headerOk` is valid one cycle after `done` (documented: together with done), and a valid header with TTL != 64 / ident != 0 gets `headerOk = 0`.
3. `http-request-parser-hw-jit-probe` (rc=1): the byte after a recognised "GET " is skipped ("GET GET /" -> one pulse).
4. `memcached-server-hw-jit-probe` (rc=1): a bare-LF terminated command is never executed.
5. `usb-webserver-e2e-hw-jit-probe` (rc=1): `usbWebServer` sends only the first byte of its response (no flow control from `txSequencer` into the UART).
6. `net-hazards-hw-jit-probe` (rc=1): parser counters wrap (ICMP 4 bit / IPv4, TCP, HTTP status 5 bit) so a packet followed by its payload with valid high yields a second `done` (4 echo replies for a 64-byte ping); builders / sequencers restart on a trigger while busy (burst cut, no `last`).
Each of the first five has its model-equals-hardware counterpart in the main test; the main
tests pass because the cycle models reproduce the observed behaviour, and the probes assert
the documented / expected behaviour.


## Batch 3 — remaining crypto cores (branch test/hw-cosim-3-crypto)

Method.  Standalone start/done cores: `DoneHWJITHarness` (added `busyStart` / `busyVerdict` + synthetic
controls).  Controllers that drive an external engine over start/done (HMAC-SHA512, BIP-32, ModInv, point-op,
scalar-mul): new `BlockEngineJITHarness`, a closed loop in which the testbench plays the sub-engine cycle by
cycle from the pure reference (result ports garbage unless `done`, restart on a new start, configurable latency
1..82).  Byte-stream / Merkle / HKDF / GHASH / AES-GCM handshakes: own drivers (`HeaderStreamHWJITHarness`
for RLP and the EIP-1559 header).  Every test has synthetic and live negative controls.  Convention for start
while busy (as the earlier fixes): the second pulse must be ignored; observed behaviour is recorded per probe.

| exe | checks | rc / time | CI |
|---|---|---|---|
| `rlp-hw-jit-test` | `rlpHeaderHW`: valid/byte/done on every cycle vs `RLP.encodeLength`, boundary examples of its items (string 0, 1, 55, 56, 255, 256, 2047, 7; list 0, 55, 56, 255, 256, 2047, 300 — not all of 0..2047), 3 gap schedules, back-to-back, junk inputs | 0 / 46 s | crypto-cosim |
| `eip1559-envelope-hw-jit-test` | `eip1559EnvelopeHW`: 0x02 on the start cycle, RLP list header from +2 (one-cycle bubble, doc says back-to-back), done once, per cycle | 0 / 52 s | crypto-cosim |
| `goldilocks-hw-jit-test` | `mulHW` (Goldilocks): 34 requests incl. boundaries, latency 66, held/garbage operands | 0 / 44 s | crypto-cosim |
| `keccakf-hw-jit-test` | `keccakF1600HW`: 25 lanes vs `keccakF`, latency 25, chained permutations | 0 / 54 s | crypto-cosim |
| `mod-inv-hw-jit-test` | `modInvHW` controller, mod p and n, 512 multiplier ops/request in order, latency 512(lat+1)+1, exponent 0/1/all-ones | 0 / 49 s | crypto-cosim |
| `merkle-hw-jit-test` | `merkleRootHW` with modelled SHA-256 combiner (lat 0/1/3): leaf counts 1..15, ready window, combine operands and timing, `combineReq` level compared on every cycle with the expected train (controls: extra req on the last busy cycle, 1-cycle stretch, extra req while idle, dropped req, all injected into the live trace and rejected), slots/occ, start mid-combine, junk push | 0 / 32 s | crypto-cosim |
| `hkdf-hw-jit-test` | `hkdfExpandHW` with modelled HMAC round: trig/counter/tPrev per round, sticky done, N up to 255, restart | 0 / 60 s | crypto-cosim |
| `ghash-full-hw-jit-test` | `ghashFullHW`: ready/result/acceptance per cycle over 5 messages (blocks chosen so the multiplier operand is even, see gmul defect) | 0 / 64 s | crypto-cosim |
| `aes-gcm-hw-jit-test` | `gcmCounterHW` (inc32, 12k random cycles; separate trace and checker; controls: correct trace accepted, wrong value / upper 96 bits on wrap / update one cycle late or early rejected) and `gcmTagAccumulatorHW` with modelled multiplier | 0 / 28 s | crypto-cosim |
| `curve-mul-hw-jit-test` | secp256k1 / P-256 / Ed25519 field + order multipliers: 27 requests each, `done` observed at +258 on every request (checked exactly, windows [257,257] and [259,259] rejected) | 0 / 36 s | crypto-curve-cosim |
| `secp256k1-jac-hw-jit-test`, `p256-jac-hw-jit-test` | `pointOpHW` (7/8/16 multiplies, exact latency, raw formulas) and `scalarMulHW` ladder (512 ops, R0 = ladder model, affine = `PointJac.mulScalar`), engines modelled, lat 1/3 | 0 / 48 s, 74 s | crypto-curve-cosim |
| `ed25519-point-hw-jit-test` | Ed25519 point-op (8/9 multiplies) and scalar-mul (data-dependent op count) | 0 / 89 s | crypto-curve-cosim |
| `g2-point-hw-jit-test` | G2 point-op over Fp2 (Montgomery domain) and scalar-mul (510 ops) | 0 / 173 s | not in CI (time) |

Not checked: per-operand sequences of the point-op controllers (count, timing and final coordinates only),
operands outside the field/scalar domain, degenerate ladder operands (k = n-1), `nBlocks = 0` of HKDF,
`aes128BlockHW` (see below), Fp2/Fp6/Fp12/Miller controllers.

### Defects found (tests committed; an item marked FIXED is fixed on this branch and its test is in CI, the other items stay NOT in CI with the design unchanged)
(Each item separates what the tests observed from the cause inferred from the source; a finite test does not prove the inferred cause for inputs not run.)
1. FIXED (`gmulHW` finish count now 129, so all 128 iterations run; `done` at +130, was +129): after the fix,
   `gmul-hw-jit-test` passes on all its requests and is in CI (crypto-cosim); `ghash-hw-test` has odd operands;
   `ghash-full-hw-jit-test` uses unrestricted random blocks and the +131 block latency.  Before the fix — Observed (`gmul-hw-jit-test`): of 18 requests, 4 (indices 1, 4, 7, 9) differ from the
   reference, e.g. gmul(1,1) = 0 instead of 0xe608…03, the other 14 match; re-running the same 18 requests with bit 0 of x
   cleared, all match.  Inferred from the source: bit 0 of `xIn` is ignored (127 iterations, `done` presented at cycle 129),
   so a GHASH / GCM tag over a block with that operand bit set is expected to be wrong (the tag path itself is not run by
   this test).  The existing `ghash-hw-test` uses an LSB-clear operand.  `ghash-hw-natural-blocks-probe`.
2. FIXED (`sha512BlockHW` σ1 now `rotr w14 c61 c3`): after the fix, `sha512-block-hw-jit-test` passes on all its requests,
   including the FIPS 180-4 "abc" vector, and is in CI (crypto-cosim).  Before the fix — Observed (`sha512-block-hw-jit-test`): of 10 requests, the all-zero one matches, 8 (indices 0, 1, 3..8)
   differ from FIPS 180-4 (abc: 0xac88… vs 0xddaf…) and request 9 is cut by the 8-error cap; the 10 requests all match a
   model with σ1's second rotation = ROTR63 instead of ROTR61.  Inferred from the source: `rotr w14 c63 c1` in σ1, which is
   only used from round 16 and vanishes for an all-zero block.  Request 5 is the "abc" output fed as the state of an empty
   padded block, not a two-block message of a real 112-byte input.
3. FIXED (`hmacSha512HW` latches the inner digest in q0..q7 at the phase-2 ack and uses it as the block-4 message):
   after the fix, `hmac-sha512-hw-jit-test` and `bip32-ckd-hw-jit-test` (also checked against BIP-32 test vector 1)
   pass on all their requests and are in CI (crypto-cosim).  Before the fix — Observed (`hmac-sha512-hw-jit-test` 7 requests, lat 1/2/5/82; `bip32-ckd-hw-jit-test` 8 requests,
   lat 1/3/82): the 4th block start carries message words 0..7 that differ from the expected inner digest in every run; the
   digest at `done` of request 0 differs (HMAC); the BIP-32 `done` values are not shown by the capped output.  Re-running the
   same requests against a model whose block 4 message is the chaining value: handshake, timing, operands, digest and the
   (kpar+IL) mod n / chain-code split all match on these vectors.  Inferred from the source: phase 4 takes the message
   words from the same registers p0..p7 that hold the outer-block-1 chaining value.
4. `merkleRootHW`: the 16th leaf (doc: "up to 2^4 = 16 leaves") loses the root: the carry reaches level 4, there
   is no slot, occ bit 3 is set over the stale 8-leaf root.  `merkle-hw-overflow-probe`.
5. Start while busy (convention: ignored).  Observed: a pulse RESTARTS the core (last start wins, first request
   lost) for goldilocks, gmul, keccakF, sha512Block, the curve multipliers, modInv, hmac, point-op and
   scalar-mul controllers; a pulse on the last busy cycle additionally lets the first `done` fire with an
   unfinished value.  `rlpHeaderHW` and `eip1559EnvelopeHW` get their header CORRUPTED (mixed bytes, early done,
   a spurious 0x02).  `ghashFullHW` / `gcmTagAccumulatorHW`: a start mid-block, or a stray `mulDone` while idle,
   lets the stale multiply latch its result into Y later (`ghash-hw-start-busy-probe`,
   `gcm-tag-acc-stale-done-probe`).  HKDF and Merkle define `start` as a reset and behave as documented.
   Probes: `*-busy-start-probe`.  Design choice for the coordinator (ignore vs restart); undocumented today.

### Tool limitations found
- `aes128BlockHW` cannot be elaborated for the JIT (`#sim`): "Cannot synthesise Signal.map … Unbound variable
  (slice_src)" inside the round byte slicing; no JIT co-sim of AES.  Left to the Signal-level `aes-hw-test`.
- The JIT C backend's wide multiply (`Sparkle/Backend/CSim.lean`, `.mul` arm) uses only the low 64 bits of each
  operand: `montMulHW` (384x32 CIOS) returns 0 under the JIT.  `fp381-mont-hw-jit-probe`.
