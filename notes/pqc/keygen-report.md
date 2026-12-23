# leanSPHINCS keygen: current status (read this first)

Revision after review of PR #243 (59cceb30). The sections below are a history written at the time of each run or
commit; where an old "Not done", "nothing pushed" or "not run" line contradicts this summary, this summary is current.

**Shown (functional, with the sources and logs named in the sections below)**
- Baseline core, `IP.PQC.KeygenHW`: JIT against the Lean reference at b = 1, 2, 3 (150,519 / 297,433 / 591,433 cycles);
  Icarus RTL against the independent Python reference at b = 1, 2, 3 and **b = 10** (2,060 kept entries, pk equal,
  75,309,890 cycles). The b = 10 PASS was run on the Verilog generated BEFORE the idle-load fix below (sha256 c90bc10e);
  it was not repeated (9 h). See "Unit 2 at b = 10" for the mapping to the committed entry `drive_keygen.sh` and for why the
  fix does not touch a run.
- Narrow core (unapproved candidate), `IP.PQC.KeygenHWNarrow`: JIT and Icarus RTL at b = 1, 2 (245,519 / 485,685 cycles).
- Output holding contract (new): a seed load while idle changes only S; pk outputs and kept P/root/nodes stay until the
  next start. Stated in the header of `IP/PQC/KeygenHW.lean`, checked by a control in both JIT tests and in
  `tb_keygen.sv`; the control fails on the Verilog before the fix and passes after ("Output holding" below).
- Physical, **narrow core, b wired to 2**: keygen unit alone, `-nowidelut`, 13.5 MHz constraint, one seed: 9,172 LUT4,
  33 / 46 BSRAM, routed Fmax 116.54 MHz. This is a b = 2 result of a diagnosis wrapper (see "Step 3").

**Not shown / not evaluated**
- b = 5..9 on any core (b = 4 ran once as a short path check on the base core: PASS, no measured cycle count, below); b = 10 on the narrow core; b = 3 on the narrow core.
- b = 10 on the post-fix RTL (argued, not run).
- Any fit, LUT count or Fmax at b = 10 or with a variable `bIn`; any board fit of the narrow keygen with a variable b; the
  baseline core has no physical result at all.
- Integration of keygen with the verifier or a signer in one device: not measured. It is a risk, not a conclusion
  (the two units have not been put through one place and route).
- Signer, TRNG / external seed delivery, 1-second target, board run.
- CI: the keygen JIT tests and the RTL benches are not registered (run time); the WOTS tests are
  (`.github/workflows/ip-tests.yml`).

# History: unit 1, WOTS public-key hardware (`IP.PQC.WotsHW`)

Issue sparkle-pqc-keygen, first unit. Branch pqc/keygen on the pinned candidate 5b214fa2
(`IP/PQC/SpongeHW.lean` and `IP/PQC/VerifierHW.lean` are not modified; the sponge is not approved).

## Design
`scripts/pqc/gen_wots_hw.py` generates `IP/PQC/WotsHW.lean` (edit the generator, not the output). It
follows `gen_verifier_hw.py`: one control FSM, one `spongeHW`, a segment-descriptor byte feeder, a
176-bit ADRS shift register, a registered-address memory with a `fresh` bubble.

- Memory: 1 KiB x 8; the 40 values at 0..799 (40 x 20 B); no other scratch (the chain value lives in
  the 160-bit register `cur`, P in a rotating 160-bit register, S in a rotating 256-bit register).
- Secrets: sponge ds 0x1F, outLen 800, input P || adrs(layer,tree,WOTS_PRF,leaf) || S; the output
  byte is registered one cycle and written to the memory (single write port, shared with the write-back).
- Per value i: copy 20 B to `cur`, 15 chain steps (ds 0x01, outLen 20, input P || adrs(CHAIN,leaf,i,j)
  || cur, j = 0..14, result shifted into `cur`), write `cur` back.
- Then th(P, adrs(WOTS_PK,leaf), 800 B from the memory); the result is `cur` = pk.
- Ports: `start, loadEn, loadData(8), layer(8), tree(64), leaf(32)` ->
  `busy, done, stage(5), pkLo(64), pkMid(64), pkHi(32)`. P || S (52 bytes) are shifted in while idle and
  stay across runs; layer/tree/leaf are latched at `start`. `done` is one cycle after the last step;
  pk is held until the next start.

## Tests run
`Tests/PQC/WotsHWJIT.lean`, exe `pqc-wots-hw-jit-test` (registered in `.github/workflows/ip-tests.yml`,
group `pqc`). P, S from `keygen` of the test seed (0x80..0x9f). Run at the commit that adds the test
(build `kjob lake build pqc-wots-hw-jit-test`, run `kjob lake exe pqc-wots-hw-jit-test`):

```
  ✓ (0,0,0): pk=d0cd074daf8333ad77e165a0d71e7650779c29f6 (ref d0cd074daf8333ad77e165a0d71e7650779c29f6), 73371 cycles
  ✓ (0,3,17): pk=a2c925b69cd3dd4ca02cbef3f47eaa2feae899f5 (ref a2c925b69cd3dd4ca02cbef3f47eaa2feae899f5), 73371 cycles
  ✓ (1,5,31): pk=6d1f1995d545e07fc8ca133b5e2b39afa16f0c33 (ref 6d1f1995d545e07fc8ca133b5e2b39afa16f0c33), 73371 cycles
  ✓ (2,0,0): pk=d3f9c678163b8cb3e67c18d34dc2675ab061167b (ref d3f9c678163b8cb3e67c18d34dc2675ab061167b), 73371 cycles
  ✓ (2,0,1023): pk=718687abdfddc26207c8aa2024251dcead1c3e8d (ref 718687abdfddc26207c8aa2024251dcead1c3e8d), 73371 cycles
  ✓ (0,3,17) again, back to back: ... 73371 cycles
  ✓ control: one bit of S flipped, (2,0,0): pk=dcd000f0d0ca2912104a5e315ca614414c07081c (ref dcd000f0d0ca2912104a5e315ca614414c07081c), 73371 cycles
  ✓ control: the reference pk of the flipped S differs from the unflipped one
  ✓ reset mid-run (busy true -> false), then a clean run (2,0,5): 73371 cycles
ALL PASS
```
The pks of (2,0,0) and (2,0,1023) equal the "WOTS pk of top leaf" constants of
`Tests/PQC/LeanSphincsRef.lean`. Runs 1-6 and 7 are back to back without reset (the control reloads
P || S only).

## Cycles and size
- 73,371 cycles per `wotsPk` (identical for every position; 602 hashes: 1 secrets, 600 chain steps, 1 pk).
  1024 top-tree leaves would be about 75.1 M cycles of this unit alone (arithmetic, not measured;
  clock frequency not measured here).
- Verilog: `Tests/PQC/WotsHWVerilog.lean` (`kjob lake build Tests.PQC.WotsHWVerilog`) writes
  `/tmp/pqc_wots_hw.sv`: 67,549 bytes, 1,889 lines, 3 modules. DRC010 warns that `busy` is combinational.

## Not done (at the time of the unit-1 commit; see the current status above)
- RTL (Icarus) simulation: see the last section.
- No keygen tree / merkle / surrogates, signer, FPGA fit, or sponge change.
- The 20-cycle copy-in and write-back around each chain are not optimised (the first step could read
  the memory directly).

# History: unit 2, keygen tree (`IP.PQC.KeygenHW`)

`keygen S b` of `IP/PQC/LeanSphincs.lean` as one FSM around ONE sponge. `scripts/pqc/gen_keygen_hw.py`
(a copy of the unit-1 generator, extended; unit 1 and its generator are unchanged) writes
`IP/PQC/KeygenHW.lean`. `SpongeHW` and `VerifierHW` are not modified.

## Design
- `b` (1..10) is latched at `start`; S (32 bytes) is shifted in while idle (`loadEn/loadData`).
- Steps: (1) SHAKE256(TAG || 0^8 || be 1 b || adrs KEYS || S, 52): P into a register, P and prf into
  `kept`; (2) 2^b times the unit-1 WOTS FSM (layer 2, tree 0, leaf j), the 20-byte pk streamed into
  `kept`; (3) levels 1..b level by level from `kept` (children 2i, 2i+1 are 40 contiguous bytes);
  (4) SHAKE256 of the surrogates, (20-b)*20 bytes, into `kept`; (5) root fold from level b node 0
  through the surrogates, result also written at the root address.
- Memories: scratch 1 KiB x 8 (unit 1) and `kept`, one array, 16-bit address (65,536 x 8 declared),
  level-major: node (z, i) at byte 20*(off z + i), off z = sum_{k<z} 2^(b-k); b = 10 needs 40,940 B.
  After the tree: surrogates at 40,940 (up to 19 x 20), P at 41,320, prf at 41,340, root at 41,372;
  41,392 B used. The declared depth is 64 KiB because the memory primitive takes a power-of-two address.
- Ports: in `start, bIn(4), loadEn, loadData(8), rdLevel(5), rdIdx(10), rdByte(5)`; out `busy, done,
  stage(6), pLo/pMid/pHi, rootLo/rootMid/rootHi (pk = P || root), rdData(8)`. Read port (idle only):
  rdLevel 0..10 = node (level, idx), 11 = surrogate, 12 = P, 13 = prf, 14 = root; latency exactly 2 clock edges
  (measured, see "Output holding"). The full contract is in the header of `IP/PQC/KeygenHW.lean` (generator header).

## Tests run
`Tests/PQC/KeygenHWJIT.lean`, exe `pqc-keygen-hw-jit-test` (seed 0x80..0x9f), run with
`kjob lake exe pqc-keygen-hw-jit-test` at commit a6bb2bb4d. Every kept node of every level, the
surrogates, P, prf and root are read through the port and compared with the reference:

```
=== keygenHW (JIT) vs the reference keygen S b ===
  ✓ b=1: 150519 cycles; pk=c406d6ae2b69… (= ref) pk:true kept nodes:3 true surrogates:19 true P:true prf:true root:true
  ✓ b=2: 297433 cycles; pk=232d9b60681a… (= ref) pk:true kept nodes:7 true surrogates:18 true P:true prf:true root:true
  ✓ b=3: 591433 cycles; pk=fb3f3a26f973… (= ref) pk:true kept nodes:15 true surrogates:17 true P:true prf:true root:true
  ✓ control: one bit of S flipped, b=2: 297433 cycles; pk=52bd157b1377… (= ref) pk:true kept nodes:7 true surrogates:18 true P:true prf:true root:true
  ✓ control: the reference pk of the flipped S differs from the unflipped one
  ✓ control: the hardware pk of the flipped S differs from the reference pk of S
  ✓ reset mid-run (busy true -> false), then a clean run b=2: 297433 cycles; pk=232d9b60681a… (= ref) pk:true kept nodes:7 true surrogates:18 true P:true prf:true root:true
ALL PASS
```
The run took about 25 minutes wall clock (JIT), so it is NOT registered in `.github/workflows/ip-tests.yml`.

## Cycles
Measured: b=1 150,519; b=2 297,433; b=3 591,433. Differences are about 73.5 k cycles per added leaf
(unit 1: 73,371 per wotsPk, plus loop overhead, plus the tree nodes). Arithmetic, not measured:
cycles ~ 73.5 k x 2^b + a small term (key derivation, 2^b - 1 node hashes, up to 19 fold hashes);
b = 10 was estimated at about 75 M cycles. It was later run in RTL: 75,309,890 cycles, see "Unit 2 at b = 10"
below. Clock frequency not measured.

## Verilog
`Tests/PQC/KeygenHWVerilog.lean` (`kjob lake build Tests.PQC.KeygenHWVerilog`) writes `/tmp/pqc_keygen_hw.sv`:
81,536 bytes, 2,139 lines, 3 modules at the time of that commit (81,214 bytes, 2,130 lines after the idle-load fix,
sha256 64b8466368a640abb31d705ccb7c4d280af7450bd96abdd29dd67cd443fec258). It holds two arrays: scratch `[0:1023]` and `kept` `[0:65535]`
(kept is a single inferred array). DRC010 warns that `busy` is combinational.

## Not done (at the time of this unit-2 commit, history; see the current status above)
No signer; no FPGA fit (the 64 KiB kept array vs Tang20K BSRAM is not checked);
no sponge change; b = 4..10 not run at that commit (b = 4 ran later as a path check, b = 10 later still); no CI registration (run time). (Later: b = 10 RTL, the narrow core and a fit screen.)

# History: RTL (Icarus) simulation of units 1 and 2 (at the time of those runs)

Tool: Icarus Verilog 12.0 (nix store build `iverilog-12.0`; the pinned flake path
`<sparkle-io>/fpga/tangNano20k/nix` does not exist in the job Pod, so the
store binary was put on PATH directly). Verilog generated at ee3b7a23 with `kjob lake build Tests.PQC.WotsHWVerilog
Tests.PQC.KeygenHWVerilog`, sha256:
- `pqc_wots_hw.sv` (67,549 B) `d4347d18756f31042eb3756d853a2684ce52b642193c834b18d90868403aa554`
- `pqc_keygen_hw.sv` (81,536 B, the pre-fix RTL) `c90bc10e8063918000b214c585e58d98a6306e45f59b8e1fd3f4cca0ce35b89c`

Expected values come from `scripts/pqc/rtl_sim/pqc_ref.py`, an independent Python reference (own Keccak-f[1600],
Keccak-256 with pad 0x01, SHAKE256 checked against `hashlib.shake_256`, `adrs`/`th`/`secrets`/`wotsPk`/`keygen` written
from `IP/PQC/LeanSphincs.lean`); it does not call the Lean code or the hardware. Its values equal the JIT/Lean ones.
Benches: `tb_wots.sv` + `run_wots.sh` + `make_wots_vectors.py`; `tb_keygen.sv` + `run_keygen.sh` +
`make_keygen_vectors.py`. The scripts exit non-zero on a simulator ERROR, a missing RESULT line, any FAIL or a nonzero vvp exit.
Cycles are counted from the start edge to the edge at which `done` is visible (same as the JIT tests).
Run: `scripts/pqc/rtl_sim/run_wots.sh <sv>`, `scripts/pqc/rtl_sim/run_keygen.sh <sv> [bmax] [--only B]`.

## Unit 1 (WotsHW): 8 cases, ALL PASS, 1 m 23 s wall (one core)
(0,0,0), (0,3,17), (1,5,31), (2,0,0), (2,0,1023): pk = Python reference (the (2,0,0) and (2,0,1023) pks are the
`LeanSphincsRef` constants), 73,371 cycles each (= JIT). Also: (0,3,17) back to back without reset (both runs equal),
control with one bit of S flipped (2,0,0) = `dcd000f0...` = reference, reset mid-run (busy 1 -> 0, done 0 after two edges)
then a clean run (2,0,5): pk = reference, 73,371 cycles.

## Unit 2 (KeygenHW): ALL PASS
Seed 0x80..0x9f; every kept node of every level, all surrogates, P, prf and root read through the read port
(`entries`: 25 for b=1, 28 for b=2, 35 for b=3; 0 bad bytes) and the pk compared with the Python reference.
- b=1: 150,519 cycles, b=2: 297,433, b=3: 591,433 (all equal to the JIT counts).
- control, one bit of S flipped, b=2: pk = reference of the flipped S and different from the pk of S; 297,433 cycles.
- reset mid-run (20,000 cycles after start; busy 1 -> 0, done 0), reload, clean run b=2: all values and cycles = reference.
- Wall time (one core): b=1,2 plus controls 2 m 15 s; including b=3 3 m 29 s. b=3 is therefore in `run_keygen.sh ... 3`; the
  default is bmax=2. b >= 4 not run at that time (b = 10 later, below).
- Reset note: the top-level registers use a synchronous reset (the sponge registers are asynchronous), so busy clears
  at the first clock edge with rst high; the benches sample after two edges. The JIT tests' reset takes effect at once.

## Unit 2 at b = 10 (the official height): PASS

Run: `kjob-run-sparkle-pqckg-62eb`, at pqc/keygen `ba7f8078`, on the baseline core.
- **Verilog:** `pqc_keygen_hw.sv`, sha256 c90bc10e…. This is the same file as in the b = 1..3 runs.
- **Simulator:** Icarus 12, from the pinned flake. That flake comes from `sparkle-io` at `b8958290`; see the fit
  report.
- **Bench:** `tb_keygen.sv` with `+B=10 +MODE=0`, seed bytes 0x80..0x9f.
- **Expected values:** from `pqc_ref.py`. The Python reference wrote a manifest of the pk and 2,060 kept entries
  (2,047 tree nodes plus surrogates, P, prf and root). It took 14 m 11 s.

Result:

| check | value |
|---|---|
| pk | 4b6343830085…29a18c6a067d5ec9a48c4e48, equal to the reference |
| kept entries read back | 2,060, with 0 bad bytes |
| result | **PASS** |
| cycles | **75,309,890**, start edge to `done` |
| simulator wall time | 8 h 57 m (one core) |

The cycle count matches the earlier estimate of 73.5 k x 2^b. There is no JIT run at b = 10 to compare the count
with: the bench's expected count was −1, meaning not checked. 75.3 M cycles at the 13.5 MHz board clock is about
5.6 s. That figure is arithmetic only: no clock was measured, and the keygen has no board fit.

The run's driver, logs, seed and manifest are outside the tree, in `pqc-rtl-out/keygen-b10/`:
`drive2.sh`, `sim.log`, `ref.log`, `seed.hex`, `b10.man`.

| file | sha256 |
|---|---|
| `b10.man` | 11cff1ab6bd1c17617eec1fb1e54df431b2bce2a212ddc3d3a5848064b7945a3 |
| `seed.hex` | 618b419d4d058f2ccd13cd142200a668899a611daef797906a655c30050f0255 |

Not run: b = 5..9 (b = 4 only as a short path check, below), b = 10 on the narrow core, and a reset or back-to-back run at b = 10 (still true).

### Mapping of this b = 10 run to the committed entry (added after review)
- **RTL of the run:** Verilog sha256 c90bc10e… = the keygen RTL **before** the idle-load fix (see "Output holding"). The fix
  removes the path `ldP = isIDLE && loadEn -> pR` that shifted the top byte of S into P on every idle load. The b = 10 run
  loaded S once (32 bytes) with no start in between, then started; `pR` is overwritten completely by the 20 bytes of the KEYS
  hash (`capP`, 20 shifts) before anything reads it in a run, so the garbage the load left in `pR` never reaches a
  hash input, a kept byte or the pk of the run. The other change in the RTL is the removed mux input on `pR`/`sR` (the `sR`
  load uses the renamed `ldS`, same condition). So the PASS is evidence for the post-fix RTL by this argument only; the
  post-fix RTL itself was run at b = 1, 2 (baseline and narrow) and not at b = 10. Both Verilog files differ only in
  that mux and in temporary names.
- **Seed and manifest:** `seed.hex` sha256 618b419d4d058f2ccd13cd142200a668899a611daef797906a655c30050f0255 and
  `b10.man` sha256 11cff1ab6bd1c17617eec1fb1e54df431b2bce2a212ddc3d3a5848064b7945a3. The committed generator reproduces both
  byte for byte: `make_keygen_vectors.py DIR --only 10` printed the same two sha256 (2 m 50 s here; 14 m 11 s in the
  original run), `cases.txt` line `b=10 seed b10 0 10 - - 0 -` (no expected cycles, no control).
- **Command lines.** Original (`drive2.sh`, workspace-local paths): `iverilog -g2012 -o tb.vvp tb_keygen.sv pqc_keygen_hw.sv;
  vvp -n tb.vvp +SEED=seed.hex +MAN=b10.man +B=10 +MODE=0 +LIM=200000000`. New public entry:
  `scripts/pqc/rtl_sim/drive_keygen.sh OUTDIR 10` (equivalently `run_keygen.sh SV --only 10`), which passes
  `+SEED +MAN +B=10 +MODE=0 +LIM=82920000` (80,000 x 2^10 + 1,000,000) and no `+CYC`, so the bench prints
  "cycles not checked". Same bench arguments except the limit; same manifest and seed.
- **Not rerun:** the 9 h simulation. Same path checked at b = 3 and b = 4 below.

## Negative control
`BENCH_EXPECT_MUTATE=1` (env of the run scripts, not a source mutation) corrupts one expected value of the first case:
`run_wots.sh` prints FAIL for (0,0,0) (pk `d0cd...` vs expected `f0cd...`) and exits 1; `run_keygen.sh` reports
`ERROR: entry level 0 idx 0 byte 0: got 6e want 0e`, FAIL, exit 1. Logs of the runs are kept outside the tree.

## Still not done (at the time of the baseline RTL runs; history)
FPGA fit of the 64 KiB kept array, keygen on the narrow core (both done later, below), signer, b = 5..9 (still open; b = 4 ran as a path check; b = 10 passed later, see above), CI registration of the RTL benches (still open for keygen).

# Review follow-up: output holding contract, public single-b entry

## Output holding (P2-2)
Problem: `ldP = isIDLE && loadEn` also shifted the top byte of S into `pR` (a leftover of the unit-1 interface, where P
was loaded). Loading the next seed with no start therefore changed the pk output (P part) and made it differ from the kept
P (`rdLevel 12`). Fix, in `scripts/pqc/gen_keygen_hw.py` (both cores regenerated from it, nothing hand-edited): `pR` is
updated only by `capP` (KEYS hash) and `rotP`; the load condition is renamed `ldS` and shifts `sR` only. Nothing else used
the `ldP -> pR` path: P comes only from the KEYS hash (`capP`), and `rotP` is the rotation while P is streamed into hashes.
Cycle counts unchanged: baseline b = 1/2/3 150,519 / 297,433 / 591,433; narrow b = 1/2 245,519 / 485,685 (JIT and RTL).

Contract (header of `IP/PQC/KeygenHW.lean`, generated): results (pk outputs and every kept entry) are held from `done`
while idle until the clock edge that accepts the next `start`; `loadEn` while idle changes only S (a partial load leaves a
mixed S that only the next start uses; results stay valid); `loadEn` while busy is ignored; `loadEn` and `start` in the
same idle cycle are both taken and the byte presented with `start` is the last byte of S (checked in the bench, case (d));
reset clears the registers (pk outputs 0, idle) and not the RAMs (inferred block RAM without reset), so kept is undefined after
a reset until a run finishes; the read port latency is **2 clock edges** (measured in the bench: after the address inputs
change at edge t, `rdData` shows the new byte after edge t+2 and the old one after t+1), valid when idle and the inputs
were stable for 2 edges, not defined while busy.

Control (JIT, baseline and narrow, and `tb_keygen.sv`): after a completed run (b = 2): (a) 1 byte of a new S, no start:
pk outputs, kept P / root / node (0,0) (and node (b,0) in the JIT) unchanged; (b) all 32 bytes, no start: unchanged; (c)
start: pk = reference pk of the new S, cycles = the expected count. The RTL bench adds (d) the 32nd byte sent in the start
cycle.

| | old RTL (59cceb30, baseline sha c90bc10e, narrow 797f8fc8) | new RTL (baseline 64b84663, narrow 7805511e) |
|---|---|---|
| JIT baseline (a)(b)(c) | (a) ✗ (b) ✗ (c) ✓, FAIL | all ✓, ALL PASS |
| JIT narrow (a)(b)(c) | (a) ✗ (b) ✗ (c) ✓, FAIL | all ✓, ALL PASS |
| Icarus baseline, b=1 / b=2 | (a)(b) fail, (c)(d) ok: FAIL, vvp exit 1 | (a)-(d) ok: ALL PASS |
| Icarus narrow, b=1 / b=2 | (a)(b) fail, (c)(d) ok: FAIL, vvp exit 1 | (a)-(d) ok: ALL PASS |

The old-RTL runs use the generated Lean and Verilog of 59cceb30 (re-generated, the sha256 of both Verilog files equal the
recorded ones). Logs: kept in the Job report directory (`jit-{base,narrow}-{OLD,new}.log`, `rtl-{base,narrow}-{OLD,new}.log`).
Flipped-S control and reset mid-run pass on both. The JIT runs of the new RTL were made before the final wording of the
generated header comment; only comments changed afterwards (the Lean files were rebuilt).

## Public single-b entry (P2-1)
- `scripts/pqc/rtl_sim/drive_keygen.sh OUTDIR B [--core narrow] [--seed FILE] [--ctl] [--sv FILE]`: Lean Verilog generation
  (`LAKE="kjob lake"` in a kjob Pod), manifest from the Python reference, Icarus, verdict; records head, Verilog sha256,
  seed/manifest sha256, `sim.log`. Exit 0 only on `RESULT ... PASS` and a zero vvp exit.
- `run_keygen.sh SV [bmax] --only B`; vectors `make_keygen_vectors.py DIR --only B`: any b = 1..10; a b without a measured
  count has no expected-cycle argument and the RESULT line says "cycles not checked"; limit `80,000 x 2^b + 1,000,000` passed
  as `+LIM`; a nonzero vvp exit and `$fatal` on FAIL propagate (`|| true` is gone).
- The bench compares against the expected entry set derived from b (b = 10: 2,047 + 10 + 3 = 2,060): missing, duplicated and
  out-of-range entries fail. Negative controls at b = 1 through the entry: a wrong manifest byte (`BENCH_EXPECT_MUTATE=1`)
  and a dropped entry (`BENCH_EXPECT_DROP=1`, "24 entries read, 25 expected; missing 1") both exit 1.
- Short runs through the new entry (Icarus 12.0, nix store `/nix/store/49sr1m6qw81ja2hzlva163qlvj5vqmnq-iverilog-12.0`):
  b = 3 with Verilog generated by the entry (`LAKE="kjob lake"`): PASS, 591,433 cycles (= JIT), 35/35 entries, 1 m 55 s;
  b = 4 (no measured count): PASS, pk 33b81fe8…, 1,179,605 cycles, "cycles not checked", 50/50 entries, 2 m 33 s.
- The 9 h b = 10 run was not repeated; its mapping to this entry is in "Unit 2 at b = 10" above.

# History: narrow Keccak core, WotsHW and KeygenHW (unapproved candidate), memory mapping, fit screen (at that time)

Branch pqc/keygen on 5d446ce5 (pqc/fit with the narrow core merged). The narrow core `Keccak256Narrow` and the
sponge variant A are unapproved candidates (notes/pqc/keccak-narrow.md, sponge-narrow.md); the baseline units and
generators are unchanged. At that time nothing was pushed; nothing was flashed or run on a board (still true).

## What was added
- `scripts/pqc/gen_wots_hw.py --core narrow > IP/PQC/WotsHWNarrow.lean` and
  `scripts/pqc/gen_keygen_hw.py --core narrow > IP/PQC/KeygenHWNarrow.lean`: the same generators, a text swap after
  generation (header line, import `IP.PQC.SpongeHWNarrow`, namespace, `wotsHWNarrow` / `keygenHWNarrow`, the one
  `spongeHWNarrow` call). Without the option both generators reproduce `IP/PQC/WotsHW.lean` and `KeygenHW.lean` byte
  for byte (checked with cmp).
- JIT: `Tests/PQC/WotsHWNarrowJIT.lean` (exe `pqc-wots-hw-narrow-jit-test`) and `Tests/PQC/KeygenHWNarrowJIT.lean`
  (exe `pqc-keygen-hw-narrow-jit-test`), copies of the baseline tests on the narrow modules; #sim targets
  `wotsHWNarrowTop`, `keygenHWNarrowTop` (scripts/ci/sim_names.py: 125 names, no clash). The keygen test runs b = 1 and 2
  (b = 3 is not run on the narrow core). Not registered in ip-tests.yml (run time).
- Verilog writers `Tests/PQC/WotsHWNarrowVerilog.lean`, `KeygenHWNarrowVerilog.lean` (modules `wotsTop`, `keygenTop`, the
  names the benches instantiate).
- Icarus benches: `run_wots.sh` / `run_keygen.sh` unchanged; `PQC_CORE=narrow` (env) selects the narrow cycle tables in
  `make_wots_vectors.py` / `make_keygen_vectors.py`.
- `scripts/pqc/fit/keygen_wrap.v`: LFSR / parity diagnosis wrapper for the keygen unit (scheme of core_wrap.v).

## Step 1: functional, ALL PASS
JIT (`kjob lake exe`, same reference and test seed as the baseline tests):
- WotsHW narrow: the five points (0,0,0), (0,3,17), (1,5,31), (2,0,0), (2,0,1023), back to back, flipped-S control, reference
  difference of the control, reset mid-run then clean run: all equal the reference, **119,959 cycles** each. ALL PASS.
- KeygenHW narrow: b=1 **245,519**, b=2 **485,685** cycles; pk, every kept node, surrogates (19 / 18), P, prf and root equal
  the reference; flipped-S control (b=2) equal to the reference of the flipped S and different from the pk of S; reset
  mid-run then clean run b=2. ALL PASS.

Icarus 12.0, **not** the pinned flake (its path `.../sparkle-io/fpga/tangNano20k/nix` is not mounted in this Pod): the nix-store
build `/nix/store/49sr1m6qw81ja2hzlva163qlvj5vqmnq-iverilog-12.0` put on PATH, as the previous agent did. Verilog from this tree
(modules `wotsTop`, `keygenTop`), independent Python reference `pqc_ref.py`:
- `run_wots.sh` (8 cases): ALL PASS, 119,959 cycles per case (= JIT), 4 m 42 s.
- `run_keygen.sh ... 2` (b=1, b=2, flipped-S control, reset mid-run): ALL PASS, 245,519 / 485,685 / 485,685 / 485,685 cycles
  (= JIT), 0 bad bytes over 25 and 28 entries, 7 m 30 s.
- sha256: `pqc_wots_hw_narrow.sv` (88,664 B, 2,334 lines) 43bb9a7a2d0397c9bfa6b3faa56f75880168fc2b66f2171f7d8f72ab79954bc9;
  `pqc_keygen_hw_narrow.sv` (102,651 B, 2,584 lines) 797f8fc8861ebf2e92914f10eb1e78c7f1acb83f30098265dde81bb11e7dd4c5
  (after the idle-load fix: 102,329 B, 2,575 lines, 7805511e04d3ec9f4e40705ee77409ea0ee4747754b2b96a0ecef7f984221599).
  The negative controls of the benches (`BENCH_EXPECT_MUTATE=1`) were not re-run; the scripts are the ones already
  checked, only the cycle table differs.

Cycles against the baseline:

| | baseline | narrow | ratio |
|---|---|---|---|
| wotsPk | 73,371 | 119,959 | 1.63 |
| keygen b=1 | 150,519 | 245,519 | 1.63 |
| keygen b=2 | 297,433 | 485,685 | 1.63 |

Arithmetic, not measured: about 120.1 k cycles per added leaf (b=1 to 2: 240,166 for two leaves), so b = 10 is about 123 M
cycles (baseline about 75 M). At the 13.5 MHz board clock that is about 9 s, at 100 MHz about 1.2 s; the clock of a full
keygen design was not measured. At that commit b = 4..10 were not run (later: b = 4 path check, b = 10 pre-fix RTL).

## Step 2: how the kept array maps (yosys 0.55 synth_gowin)
Netlist of `keygenTop` alone, default `synth_gowin` and again with `-nowidelut` (the second inside the wrapper, step 3):
both memories are inferred as block RAM, none became logic or flip-flops (`Number of memories: 0` after mapping;
`memory_libmap` log: both mapped via `$__GOWIN_DP_`).
- `kept` (65,536 x 8): **32 x DPB** (16,384 x 1 each; 8 bit lanes x 4 depth blocks = 524,288 bits).
- scratch (1,024 x 8): **1 x DPX9B**.
- Total **33 of 46 BSRAM** (the 46 of the Tang Nano 20K, 18 Kbit each), both flows; the report of nextpnr says 33/46 (71 %).
  So the earlier "46" figure is the device total, not the use.
- Waste: the used 41,392 bytes need 331,136 bits = 17.97 blocks of 18,432 bits at the very least. With a 16 K x 1 layout the
  smallest depth that holds 41,392 B is 3 x 16,384 = 49,152 B, i.e. 24 blocks for kept (8 fewer); a 2,048 x 9-style layout
  (DPX9B, 8 of 9 bits used) would take 21 blocks (20.2 -> 21; 11 fewer). A smaller declared depth (for example 49,152 or the
  exact 41,392, if the memory primitive accepts a non power of two address) is a design change of KeygenHW and its read/write
  address paths; it was **not made**. Whether yosys picks those shapes for such a depth was not tried. The 33 blocks leave
  13 free for a signer or other users.

## Step 3: keygen unit alone, physical screen (narrow core, b wired to 2)
Tools, nix store paths (the flake path is not mounted): yosys 0.55 `/nix/store/r7rnx2kqjmb0c9jkrgdym83ndhs159va-yosys-0.55`,
nextpnr-himbaechel 0.9 `/nix/store/s1jkwvgqls3inb5hzskp65h8rkzap05i-nextpnr-0.9` (default router1), apycula 0.28
`/nix/store/b4lhibs1ysc1x6wpr5rw80fs5sbxlxm3-python3.13-apycula-0.28` (PYTHONPATH; `gowin_pack` was not run).
Flow: `read_verilog -sv pqc_keygen_hw_narrow.sv keygen_wrap.v; synth_gowin -top keygen_wrap -nowidelut`, then
`nextpnr-himbaechel --device GW2AR-LV18QN88C8/I7 --freq 13.5 --vopt family=GW2A-18C --vopt cst=keygen.cst --seed 1 --threads 8`
under `timeout 900`. Only the clock and the parity pin are constrained. Wrapper: seed load, then `start` with b=2 whenever
`done`; the read port runs from the LFSR; all outputs folded into one parity flip-flop.

| item | value |
|---|---|
| LUT4 | 9,172 / 20,736 (44 %); LUT3 7,374; MUX2_LUT5..8 0 (`-nowidelut`) |
| ALU | 278 |
| DFF | 6,082 / 15,552 (39 %) |
| BSRAM | 33 / 46 (71 %) |
| placement | analytical placer + annealing, Fmax estimate 109.33 MHz |
| routing | router1, 43,163 arcs, "Routing complete", 131,205 iterations, router1 183.26 s, no overuse left |
| nextpnr wall time | 4 min 27.7 s (900 s limit not reached; the 3600 s retry was not needed), peak RSS 321 MB, exit 0 |
| **routed Fmax** | **116.54 MHz** (`u.clk`, PASS at 13.50 MHz); critical path 5.35 ns logic + 3.23 ns routing |

Reading: this is the **narrow core with `bIn` wired to the constant 4'd2** (`scripts/pqc/fit/keygen_wrap.v`, also under
reset), one seed, one run, the diagnosis wrapper and two pins, not the board top. The numbers above are therefore a b = 2
synthesis and routing result. Constant propagation from the fixed b may have removed or simplified logic that depends on b,
so the 9,172 LUT / 116.54 MHz figures may be low for a variable b; how much was not measured.
The screen says: the narrow keygen unit with b = 2 wired and the 33 BSRAM places, routes and meets 13.5 MHz in
the pinned 0.9 flow with `-nowidelut`.

It does **not** say anything about b = 10, about a variable `bIn`, about the baseline core, about the unit together with
a verifier or signer, or about the full board top; none of these was evaluated, and it was not run on a board. Whether
keygen and the verifier fit together is unmeasured: adding their separate LUT shares is not a conclusion either way, and
integration is a risk to be measured (a combined place and route), not a result. The keygen unit alone at 44 % LUT leaves
the question open. The FF count is about 1 k above the sponge + narrow core wrapper (5,082): keygen's control, adrs and
52 B of key registers.

| file (outside the tree, Job report directory) | sha256 |
|---|---|
| `rtl/pqc_keygen_hw_narrow.sv` | 797f8fc8861ebf2e92914f10eb1e78c7f1acb83f30098265dde81bb11e7dd4c5 |
| `fit/keygen_wrap.v` (= `scripts/pqc/fit/keygen_wrap.v` at that run; the file in the tree has only comment changes since) | 7c26b009eaf02ee268546e6f0b1659b4062bf679fef6b323b0a6a1a5452675fa |
| `fit/keygen.json` (yosys netlist, `-nowidelut`) | e0af0ba87fef980f847536ab4b074ae6d50af90bdc28a434bc0d06ac7462cabc |
| `fit/pnr.json` (nextpnr routed) | 8dc84aa1cd907beab9cbb9d1c2979bee37e51e34b805e0a65eb6e3ae9358161a |

Logs there: `logs/` (builds, JIT, Icarus), `mem/` (default-flow yosys log, netlist, stat), `fit/{yosys.log,stat.txt,pnr.log,run_pnr.sh,keygen.cst}`.

## Still not done (at the time of the narrow runs; history)
b = 3..10 (narrow), the signer, the keygen unit inside the board top, the smaller kept depth (described above only),
CI registration of the narrow JIT tests and the RTL benches, mutation controls re-run on the narrow Verilog.

## Whole-signature runs that use this keygen (signer top)

`IP.PQC.SignerTopHW` (notes/pqc/signer-plan.md section 12) contains this keygen unit as its cold start and reads the kept
memory (P, root, prf, the layer-2 path and surrogates) through the read port. Measured in Icarus RTL: at b = 1 the cold
keygen inside the top takes 150,521 cycles and the public key equals the reference; at the official profile the warm
sign (kept memory loaded by `$readmemh` from an image of the independent Python reference, `scripts/pqc/rtl_sim/kept_image.py`,
which equals the Lean `keygen S 10` image byte for byte) gave all 6,772 bytes equal to the official signature. A warm
backdoor must also set the keygen's latched b: the read-port address map of levels >= 1 depends on it (found by a failing
first attempt). The cold b = 10 run inside the top is recorded in the signer plan. Keygen cold cost stays 75,309,890
cycles (measured, baseline core); it is paid once per key.
