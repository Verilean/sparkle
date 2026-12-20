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
- No RTL (Icarus) simulation of this unit; JIT only.
- No keygen tree / merkle / surrogates, signer, FPGA fit, or sponge change.
- The 20-cycle copy-in and write-back around each chain are not optimised (they are about 40 of ~122
  cycles per chain-step-group share; first step could read memory directly).
