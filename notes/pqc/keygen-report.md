# leanSPHINCS keygen, unit 1: WOTS public-key hardware (`IP.PQC.WotsHW`)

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
- 73,371 cycles per `wotsPk` (identical for every position; 601 hashes: 1 secrets, 600 chain steps, 1 pk).
  1024 top-tree leaves would be about 75.1 M cycles of this unit alone (arithmetic, not measured;
  clock frequency not measured here).
- Verilog: `Tests/PQC/WotsHWVerilog.lean` (`kjob lake build Tests.PQC.WotsHWVerilog`) writes
  `/tmp/pqc_wots_hw.sv`: 67,549 bytes, 1,889 lines, 3 modules. DRC010 warns that `busy` is combinational.

## Not done
- RTL (Icarus) simulation: see the last section.
- No keygen tree / merkle / surrogates, signer, FPGA fit, or sponge change.
- The 20-cycle copy-in and write-back around each chain are not optimised (the first step could read
  the memory directly).

# Unit 2: keygen tree (`IP.PQC.KeygenHW`)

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
  rdLevel 0..10 = node (level, idx), 11 = surrogate, 12 = P, 13 = prf, 14 = root; a few cycles of latency.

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
81,536 bytes, 2,139 lines, 3 modules. It holds two arrays: scratch `[0:1023]` and `kept` `[0:65535]`
(kept is a single inferred array). DRC010 warns that `busy` is combinational.

## Not done
No signer; no FPGA fit (the 64 KiB kept array vs Tang20K BSRAM is not checked);
no sponge change; b = 4..10 not run; no CI registration (run time).

# RTL (Icarus) simulation of units 1 and 2

Tool: Icarus Verilog 12.0 (nix store build `iverilog-12.0`; the pinned flake path
`/home/junji-hashimoto/git/verilean/workspaces/sparkle-io/fpga/tangNano20k/nix` does not exist in the job Pod, so the
store binary was put on PATH directly). Verilog generated at ee3b7a23 with `kjob lake build Tests.PQC.WotsHWVerilog
Tests.PQC.KeygenHWVerilog`, sha256:
- `pqc_wots_hw.sv` (67,549 B) `d4347d18756f31042eb3756d853a2684ce52b642193c834b18d90868403aa554`
- `pqc_keygen_hw.sv` (81,536 B) `c90bc10e8063918000b214c585e58d98a6306e45f59b8e1fd3f4cca0ce35b89c`

Expected values come from `scripts/pqc/rtl_sim/pqc_ref.py`, an independent Python reference (own Keccak-f[1600],
Keccak-256 with pad 0x01, SHAKE256 checked against `hashlib.shake_256`, `adrs`/`th`/`secrets`/`wotsPk`/`keygen` written
from `IP/PQC/LeanSphincs.lean`); it does not call the Lean code or the hardware. Its values equal the JIT/Lean ones.
Benches: `tb_wots.sv` + `run_wots.sh` + `make_wots_vectors.py`; `tb_keygen.sv` + `run_keygen.sh` +
`make_keygen_vectors.py`. The scripts exit non-zero on a simulator ERROR, a missing RESULT line or any FAIL.
Cycles are counted from the start edge to the edge at which `done` is visible (same as the JIT tests).
Run: `scripts/pqc/rtl_sim/run_wots.sh <sv>`, `scripts/pqc/rtl_sim/run_keygen.sh <sv> [bmax]`.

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
  default is bmax=2. b >= 4 not run.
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

Not run: b = 4..9, b = 10 on the narrow core, and a reset or back-to-back run at b = 10.

## Negative control
`BENCH_EXPECT_MUTATE=1` (env of the run scripts, not a source mutation) corrupts one expected value of the first case:
`run_wots.sh` prints FAIL for (0,0,0) (pk `d0cd...` vs expected `f0cd...`) and exits 1; `run_keygen.sh` reports
`ERROR: entry level 0 idx 0 byte 0: got 6e want 0e`, FAIL, exit 1. Logs of the runs are kept outside the tree.

## Still not done
FPGA fit of the 64 KiB kept array, keygen on the narrow core, signer, b = 4..9 (b = 10 passed later, see above), CI registration of the RTL benches.

# Narrow Keccak core: WotsHW and KeygenHW (unapproved candidate), memory mapping, fit screen

Branch pqc/keygen on 5d446ce5 (pqc/fit with the narrow core merged). The narrow core `Keccak256Narrow` and the
sponge variant A are unapproved candidates (notes/pqc/keccak-narrow.md, sponge-narrow.md); the baseline units and
generators are unchanged. Nothing was pushed, flashed or run on a board.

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
  `pqc_keygen_hw_narrow.sv` (102,651 B, 2,584 lines) 797f8fc8861ebf2e92914f10eb1e78c7f1acb83f30098265dde81bb11e7dd4c5.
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
keygen design was not measured. b = 4..10 not run.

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

## Step 3: keygen unit alone, physical screen (narrow core)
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

Reading: one seed, one run, the diagnosis wrapper and two pins, not the board top; it says the keygen unit alone, with the
narrow core and the 33 BSRAM, places, routes and meets 13.5 MHz in the pinned 0.9 flow with `-nowidelut`. It does not say
the unit fits together with a signer or the full board top, and it was not run on a board. FF count is about 1 k above the
sponge + narrow core wrapper (5,082): keygen's control, adrs and 52 B of key registers.

| file (outside the tree, Job report directory) | sha256 |
|---|---|
| `rtl/pqc_keygen_hw_narrow.sv` | 797f8fc8861ebf2e92914f10eb1e78c7f1acb83f30098265dde81bb11e7dd4c5 |
| `fit/keygen_wrap.v` (= `scripts/pqc/fit/keygen_wrap.v`) | 7c26b009eaf02ee268546e6f0b1659b4062bf679fef6b323b0a6a1a5452675fa |
| `fit/keygen.json` (yosys netlist, `-nowidelut`) | e0af0ba87fef980f847536ab4b074ae6d50af90bdc28a434bc0d06ac7462cabc |
| `fit/pnr.json` (nextpnr routed) | 8dc84aa1cd907beab9cbb9d1c2979bee37e51e34b805e0a65eb6e3ae9358161a |

Logs there: `logs/` (builds, JIT, Icarus), `mem/` (default-flow yosys log, netlist, stat), `fit/{yosys.log,stat.txt,pnr.log,run_pnr.sh,keygen.cst}`.

## Still not done
b = 3..10 (narrow), the signer, the keygen unit inside the board top, the smaller kept depth (described above only),
CI registration of the narrow JIT tests and the RTL benches, mutation controls re-run on the narrow Verilog.
