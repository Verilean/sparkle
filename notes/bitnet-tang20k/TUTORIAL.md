# Tutorial: a ternary language model on the Tang Nano 20K, from Sparkle to a bitstream

This tutorial walks through the BitNet work collected in integration PR #260 (branch `bitnet/integration`): a small public
ternary language model whose whole forward pass (all layers, final logits, token choice) runs in FPGA logic, with the
weights in the board's 8 MiB SDRAM. The host (a Mac or Linux PC) only tokenizes the prompt, sends token ids over the UART,
receives the generated ids and decodes them to text. The host does no model arithmetic.

**Status in one paragraph.** Everything below runs in simulation and in synthesis / place-and-route. **Nothing has been run
on a board.** The SDRAM part's timing, the SDRAM clock phase, the PLL settings, the I/O timing and the UART on real hardware
are unconfirmed (all SDRAM timing values are assumptions). The bitstream exists only with a newer place-and-route tool than
the pinned one (section 5).

## 1. What runs where

| part | where | source |
|---|---|---|
| tokenizer, detokenizer, UART framing (SLIP + CRC-32), model upload | host, `notes/bitnet-tang20k/generate/pc_host.py` (Python standard library; the tokenizer needs the `tokenizers` package) | |
| UART RX/TX, frame layer, model loader (LOAD / CHECK / READBACK frames) | FPGA, `fpga/tangNano20k/bitnet_link.v` + Sparkle UART | `board-top.md` |
| SDRAM controller, weight stream, KV cache in SDRAM, weight/KV arbiter | FPGA, `IP/BitNet/SDRAM/*`, `IP/BitNet/Seq/{WeightBind,KvPort,Placed,GenTop}.lean` | `sdram.md`, `kv-sdram.md` |
| layer sequencer: RMSNorm, Q/K/V, RoPE, attention, O, FFN, residuals, final norm, head, argmax, token loop | FPGA, `IP/BitNet/Seq/LayerSeq.lean`, `IP/BitNet/BitLinear/*`, `IP/BitNet/Nonlinear/*` | `layer-seq.md`, `tiled-linear.md`, `nonlinear.md` |
| memory layout (one source of addresses) | generator `notes/bitnet-tang20k/memmap/memmap.py` → `IP/BitNet/Placement/*.lean` | `memmap.md` |
| unit I/O and state as named structures; board ports named `<unit>_<field>` | all of the above | `named-io.md` |
| fixed-point reference the hardware must equal bit for bit | `notes/bitnet-tang20k/fixedpoint/fxref.py` | `fixedpoint.md` |

## 2. Fixed versions

- Source: branch `bitnet/integration`; the bitstream below was built from design head `dad8418e1`. The later named-I/O
  refactor (`named-io.md`: unit I/O and loop state as named structures, same registers, memories, multipliers and cycle counts,
  synthesis +44 LUT) changes the netlist, so that bitstream is from the design before the refactor; place-and-route of the
  refactored design has not been re-run.
- Lean toolchain: `lean-toolchain` of the repository (v4.36.0); Lean builds and tests with `lake build` / `lake exe`.
- FPGA tools, pinned flake `fpga/tangNano20k/nix` (nixpkgs 25.11): yosys 0.55, nextpnr-himbaechel 0.9, Icarus Verilog 12.0.
- Place-and-route of the full board top: **nextpnr-himbaechel 0.11.1 + apycula 0.35** (second tool set
  `fpga/tangNano20k/nix-pnr011`, not yet locked; see section 5). Seed 1.
- Model: the pinned public ternary model and tokenizer of `feasibility.md` (revision and sha256 there). No weights are in the
  repository; committed test data is synthetic and seeded.
- Board clock 40.5 MHz (rPLL 27 MHz × 3 / 2, `clock.md`).

## 3. What was verified in simulation — and on which model

Two different kinds of evidence; keep them apart.

**A. Synthetic, seeded small configuration — the whole board top in RTL** (Icarus, `scripts/bitnet/rtl_sim/run_top.sh`):
UART → link → sequencer → SDRAM controller → behavioural SDRAM model, at the 40.5 MHz timing profile.

| run | what it checks | result on the final design head |
|---|---|---|
| `short` | protocol cases, reset/LOCK, glitches, generation of the reference tokens | 120 checks, 0 errors |
| `load` | the whole synthetic image loaded over the UART into an **empty** SDRAM model (8-word LOAD frames), FPGA CRC-32 equal, READBACK equal, then generation equal to the reference | 2,163 checks, 0 errors |
| `full` | board bit period | 11 checks, 0 errors |
| `controls` | inverted weights, corrupted expected response, SDRAM model stricter by one tRCD cycle, corrupted LOAD data, dropped LOAD | all detected |

**B. Lean tests (JIT simulation of the Sparkle design), CI group `bitnet`:** `tiled-linear-test`, `bitnet-nonlinear-test`,
`layer-seq-test` (every intermediate vector bit-exact with fxref), `bitnet-memmap-test`, `sdram-test`,
`bitnet-sdram-write-test`, `bitnet-weightbind-test`, `bitnet-generate-test` (whole model through the SDRAM path, synthetic
config), `bitnet-kv-test` (context beyond the old 16 positions). All pass; acceptance predicates with injected faults and
negative controls are part of each test.

**C. The real model — all layers, real weights, local only** (weights never committed): `bitnet-generate-real` compared with
fxref token by token, every layer output and the logits of every step:
- 16 steps of "Once upon a time" (16 weight lanes, internal KV, design `8acf6869`): all equal.
- 40 steps through the SDRAM KV path (16 lanes, `4e59c2a7`): all equal.
- Final 8-lane design (`--synth`, seeded synthetic image): 1,522,334 cycles per token, 0 violations.
- Final 8-lane design, real weights: 12 steps of "Once upon a time", tokens and the logits of every step equal to fxref
  (run twice; image sha256 `1b0d2acc43ca917e5ec07e7926798325abdf16def7d804b7cfa74235f2d4cf4b`), 1.52–1.61 M cycles per token,
  0 SDRAM and 0 binding violations (`integration.md` section 8).

Cycles per token on the final design: about 1.52 M = **about 38 ms at 40.5 MHz** (arithmetic from simulated cycles).

## 4. Rebuild and re-run the tests

```sh
# Lean tests (any machine with the repository toolchain)
lake exe layer-seq-test && lake exe bitnet-generate-test && lake exe bitnet-kv-test   # and the other bitnet tests above
python3 -I notes/bitnet-tang20k/memmap/test_synth.py
python3 -I notes/bitnet-tang20k/generate/pc_host.py --selftest

# Whole-top RTL (pinned tools); GEN = the Verilog written by `lake env lean Tests/BitNet/BoardVerilog.lean`
nix develop path:fpga/tangNano20k/nix -c scripts/bitnet/rtl_sim/run_top.sh GEN OUT short
nix develop path:fpga/tangNano20k/nix -c scripts/bitnet/rtl_sim/run_top.sh GEN OUT load
```
Exact commands, netlist hashes and expected outputs: `integration.md` sections 5 and 7.

## 5. Synthesis, place-and-route and the bitstream

- [pnr] 81 % of logic slots (LUT4 + ALU 16,873 / 20,736), BSRAM 46/46, MULT18X18 47/48, Fmax 51.24 MHz after routing at the
  40.5 MHz target (a tool estimate).
- The pinned nextpnr 0.9 cannot place the board top (its legaliser stalls above roughly 73–75 % of the slots); 0.11.1 placed
  it with seed 1 of 6 (`integration.md` 4.5–4.7). Adopting 0.11.1 is a toolchain change pending the user's decision.
- Bitstream `bitnet_top.fs`, 7,261,470 bytes, sha256 `3576286a4983fe06cfc2504b1223e3c7314adf95db4d51cfa34be399e21e7a8f`
  (reproduced twice). It is not committed; rebuild with `scripts/bitnet/pnr_top.sh` (`integration.md` section 7).
- Gate-level simulation (synthesised netlist, small synthetic configuration, `scripts/bitnet/rtl_sim/run_top_gl.sh`): `controls`
  passes and detects both faults; `short` matched the RTL log line for line until the 2 h cap, without its summary line
  (`integration.md` section 8). The block-RAM model used there is written for this check, not a vendor model.
- Not done: gate-level `short` to the end and `load`, the board configuration at gate level, timing of the SDRAM / UART pins.

## 6. On the Mac (prepared, not yet run on a board)

```sh
# run from the repository root (a checkout of branch bitnet/integration)
brew install openfpgaloader
openFPGALoader --detect                     # must name the GW2AR-18 device
ls /dev/cu.usbserial-*                      # two ports: one JTAG, one UART
shasum -a 256 bitnet_top.fs                 # must equal the sha256 above
openFPGALoader -b tangnano20k bitnet_top.fs # volatile SRAM load (lost at power-off); only after the person at the board confirms
# SDRAM image from the pinned model file (needs numpy), then upload over the UART:
python3 -I notes/bitnet-tang20k/memmap/memmap.py pack MODEL_PACKED_BIN --out sdram_image.bin
python3 -I notes/bitnet-tang20k/generate/pc_host.py --port /dev/cu.usbserial-XXXX --timeout 900 --load sdram_image.bin      # length + FPGA CRC-32 checked
python3 -I notes/bitnet-tang20k/generate/pc_host.py --port /dev/cu.usbserial-XXXX --ids 5 17 33 --max-new 2                  # link check
python3 -I notes/bitnet-tang20k/generate/pc_host.py --port /dev/cu.usbserial-XXXX --tok tokenizer.json --prompt "Once upon a time" --max-new 8
```
The image upload takes about 8 minutes of line time (8-word frames). Write the flash (`-f`) only after the SRAM run works.

## 7. What is not done

Board run; SDRAM part timing, clock phase, PLL and I/O timing confirmation; the UART on real hardware; complete gate-level
simulation (section 5); locking the newer place-and-route tool set; pipelining
(the design runs at 40.5 MHz without it); non-greedy sampling. Detailed notes: `integration.md`, `board-bringup.md`,
`fit.md`, `clock.md`.
