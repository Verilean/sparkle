# Sparkle Tutorial

A 23-file beginner course (chapters 0 to 15, with sub-chapters 1b, 3b, 7b, 7c, 8b, 8c and 9b) on writing, synthesising, and proving
hardware in Sparkle.

For a post-quantum hardware case study, see [Chapter 11, §11.10](md/Ch11_Web3Signer.md#1110-how-do-we-check-a-leansphincs-signer).
It traces a 6,772-byte signature from an upstream test vector through
Sparkle's Lean reference and a simulated FPGA design.

## Layout

```
docs/tutorial/
├── md/                           ← MASTER (.md, edit here)
│   └── Ch??_*.md                 ← 23 chapter files
├── Notebooks/                    ← lake_lib srcDir
│   ├── Gen/                      ← gitignored, regenerated from md/
│   │   ├── Ch??_*.lean           ← lake build target
│   │   └── notebooks/ch*.ipynb   ← JupyterLab
│   ├── Solutions/                ← hand-written reference proofs
│   │   └── Ch*.lean
├── Display.lean                  ← portable Display.* fallback
├── Notebooks.lean                ← lib root (manual import list)
├── build-from-md.sh              ← `xlean-convert` driver
└── README.md                     ← this file
```

Edit chapter content in [`md/`](md/).  Run
[`build-from-md.sh`](build-from-md.sh) to regenerate the
`Notebooks/Gen/` artefacts; CI and the Docker image do this
automatically.

## Chapters

| # | Title | Markdown master |
|---|---|---|
| 0 | Setup | [`md/Ch00_Setup.md`](md/Ch00_Setup.md) |
| 1 | Lean 4 for HDL Authors | [`md/Ch01_LeanForHdl.md`](md/Ch01_LeanForHdl.md) |
| 1b | Your First Sparkle Project | [`md/Ch01b_YourFirstProject.md`](md/Ch01b_YourFirstProject.md) |
| 2 | Combinational Circuits | [`md/Ch02_Combinational.md`](md/Ch02_Combinational.md) |
| 3 | Sequential Circuits | [`md/Ch03_Sequential.md`](md/Ch03_Sequential.md) |
| 3b | From C-like Source to a Circuit (experimental, `c_like_def`) | [`md/Ch03b_CLike.md`](md/Ch03b_CLike.md) |
| 4 | Modules and Composition | [`md/Ch04_Modules.md`](md/Ch04_Modules.md) |
| 5 | Verilog Generation | [`md/Ch05_Verilog.md`](md/Ch05_Verilog.md) |
| 6 | Proofs: LTL Invariants | [`md/Ch06_LTL.md`](md/Ch06_LTL.md) |
| 7 | Proofs: Equivalence Checking | [`md/Ch07_Equivalence.md`](md/Ch07_Equivalence.md) |
| 7b | Equivalence across number types (FP, fixed-point, quantisation) | [`md/Ch07b_FpQuantEquivalence.md`](md/Ch07b_FpQuantEquivalence.md) |
| 7c | Synthesis With a Proof Attached (`#ved_u1`) | [`md/Ch07c_VerifiedSynthesis.md`](md/Ch07c_VerifiedSynthesis.md) |
| 8 | Netlist Generation with Yosys | [`md/Ch08_Yosys.md`](md/Ch08_Yosys.md) |
| 8b | Three Ways to Simulate, One Interface (pure-Lean / JIT / Verilator) | [`md/Ch08b_Simulation.md`](md/Ch08b_Simulation.md) |
| 8c | From Signal to Silicon — DFF, clocks, STA, gate count, ASIC vs FPGA mapping | [`md/Ch08c_Silicon.md`](md/Ch08c_Silicon.md) |
| 9 | FPGA Bring-Up | [`md/Ch09_FPGA.md`](md/Ch09_FPGA.md) |
| 9b | Design Rule Checks and Debugging Synthesis | [`md/Ch09b_DRC_Debugging.md`](md/Ch09b_DRC_Debugging.md) |
| 10 | Sparkle Architecture | [`md/Ch10_Architecture.md`](md/Ch10_Architecture.md) |
| 11 | Running the web3 Signing Device on Real Hardware | [`md/Ch11_Web3Signer.md`](md/Ch11_Web3Signer.md) |
| 12 | Control, Estimation, and the Engineering of Precision | [`md/Ch12_ControlPrecision.md`](md/Ch12_ControlPrecision.md) |
| 13 | GPU Simulation: Monte-Carlo Sweeps and Systolic Arrays | [`md/Ch13_GpuSimulation.md`](md/Ch13_GpuSimulation.md) |
| 14 | Market Making on Silicon: a Quoting Engine with a Proved Position Bound | [`md/Ch14_HftMarketMaking.md`](md/Ch14_HftMarketMaking.md) |
| 15 | Rules with Guards (GAA, experimental) | [`md/Ch15_Gaa.md`](md/Ch15_Gaa.md) |

`Notebooks.lean` imports every chapter, 0 to 15, so `lake build
TutorialNotebooks` type-checks the Lean cells that `xlean-convert`
puts into each generated chapter file. The tests a chapter mentions
(for example `lake exe hft-quote-test` and `lake exe cuda-sim-test`)
check the related implementation in the repository, not the chapter's
cells.

## How to run

### Docker (recommended)

The Sparkle tutorial Docker image ships everything pre-installed:
Lean, Lake, xeus-lean, JupyterLab, yosys, nextpnr-ice40,
nextpnr-ecp5, icestorm, and prjtrellis.

```bash
docker run --rm -p 8888:8888 ghcr.io/verilean/sparkle-tutorial:latest
```

Open `http://localhost:8888` in your browser.  See
[`docker/tutorial/README.md`](../../docker/tutorial/README.md).

> **Switching chapters.**  Close each chapter's tab (`File → Close
> and Shut Down Notebook…` or the `×` on the tab) before opening
> the next one.  Each open notebook holds a Lean kernel; starting
> a second kernel while the first is alive can deadlock the new
> one at startup.  The image overrides JupyterLab's default so
> closing the tab also shuts the kernel down — but you have to do
> the closing.  In-place "Restart Kernel and Run All" within a
> chapter is unaffected.

### Local

```bash
git clone https://github.com/Verilean/sparkle.git
cd sparkle

# 1. Build xlean-convert from upstream xeus-lean.
git clone https://github.com/Verilean/xeus-lean /tmp/xeus-lean
(cd /tmp/xeus-lean && lake build xlean-convert)
export PATH="/tmp/xeus-lean/.lake/build/bin:$PATH"

# 2. Regenerate Notebooks/Gen/ from md/.
bash docs/tutorial/build-from-md.sh

# 3. Typecheck the code cells of every chapter (Notebooks.lean imports
#    chapters 0 to 15).
lake build TutorialNotebooks

# 4. (optional) launch JupyterLab to actually run the cells.
jupyter lab docs/tutorial/Notebooks/Gen/notebooks/
```

## Authoring guide

Edit a chapter by editing its `md/Ch??_*.md` file.

Cell-format conventions:

- ` ```lean ` fences become executable code cells.
- ` ```text ` (or any other tag, like ` ```bash `) stays as
  illustrative content inside the surrounding Markdown cell.
- Plain Markdown is rendered as-is.

See [`md/README.md`](md/README.md) for the full conventions and
the synthesis-safety rules every ` ```lean ` cell must follow.

## CI

`.github/workflows/build.yml` defines a `tutorial-notebooks` job
that builds `xlean-convert` from upstream xeus-lean, runs
`build-from-md.sh`, and then `lake build TutorialNotebooks`.  A
chapter whose code cells stop typechecking fails CI.

## Research release

The verified-synthesis work behind Chapter 7c (per-circuit proofs, the paused compiler
general theorem, the row-by-row coverage table, related work and open problems) is described
in [`docs/research/README.md`](../research/README.md).
