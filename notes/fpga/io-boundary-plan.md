# I/O boundary structure check for the Tang Nano 20K tops: plan

Status: plan for review (Issue sparkle-io-boundary-check). Base: main 5818b146. `matvec_top.v` is in
#231/#232. This check is separate from #233: #233 fixes the UART RX state machine's behaviour, while
this checks the structure around it in the netlist.

## 1. What exists and what it does not see

- **DRC005** (error class): a register whose clock or reset is not a declared name.
- **DRC010** (warning): a module output that is not driven by a register in Sparkle's IR. It is
  conservative: it also flags an output computed combinationally from one register bit. One example
  is the UART `txLine` = `(shiftReg & 1) == 1`, which synthesis reduces to a wire from that flip-flop.
- Both rules run on the **IR of one generated module**. Neither sees:
  - the hand-written board wrapper;
  - pins, IBUF/OBUF;
  - two-flip-flop synchronisers;
  - how reset is produced and released;
  - the PLL.
- Nothing in the repo checks those today. The netlist facts recorded for the matvec fit (Issue note at
  5ccbda90) were a one-off manual trace:
  - `uart_tx` = DFFSE Q → OBUF;
  - `uart_rx_line` → IBUF → DFFS → DFFS;
  - the reset button enters the synchronous reset unsynchronised;
  - rPLL `LOCK` is unused.

## 2. The check

`scripts/fpga/io_boundary.py NETLIST.json SPEC.json` reads the yosys JSON that the build scripts
already write after `synth_gowin` (for example `build/matvec.json`). `SPEC.json` names, for one top,
its asynchronous input pins, its outputs that must be registered, the reset input of the generated
core, and the PLL cell. Checks:

| id | rule (on the flattened netlist) | fails when |
|---|---|---|
| C1 input sync | each listed asynchronous input pin: IBUF → exactly one DFF (stage 1) → exactly one DFF (stage 2), on the same clock net; nothing else reads the IBUF output or stage 1 | logic reads the pin or stage 1 directly; there is only one stage; the stages use different clocks |
| C2 registered output | each listed output pin: OBUF input is a DFF Q (no LUT in between) | a LUT or anything other than a flip-flop drives the OBUF |
| C3 reset release | every input of the logic that drives the core's reset net is a DFF Q, and any listed asynchronous source (for example the button) reaches it only through C1-style stages | an asynchronous pin reaches the reset logic without synchronisation |
| C4 PLL lock | the PLL `LOCK` net has a load, and reset is held while it is low (`LOCK` reaches the reset logic through registers) | `LOCK` is unused or does not reach the reset logic |

**Not claimed:** CDC safety, metastability MTBF, glitch filtering in the analog sense, or timing. The
check only says that the netlist has the listed structure. It is not a general CDC analyser: it knows
only the pins and nets named in `SPEC.json`.

## 3. Controls

The checks themselves are tested in CI with Python only (no yosys). Small hand-written netlist JSON
fixtures cover, for each of C1–C4, one passing case and one or more failing cases:
- C1: a missing stage 2; a LUT on the IBUF output.
- C2: a LUT before the OBUF.
- C3: a raw button feeding the reset logic.
- C4: `LOCK` unconnected.

Real netlists, run with the pinned FPGA flake (`fpga/tangNano20k/nix`), outside CI because CI has no
pinned yosys:
- **`matvec_top` as it is:** expected C1 (rx) pass, C2 (tx) pass, C3 **fail** (button), C4 **fail**
  (lock). These are recorded as findings, not suppressed.
- **Negative controls:** `matvec_top` variants with a one-stage `rxsync` (C1 must fail) and with
  `uart_tx` through logic from an extra input (C2 must fail).
- **Positive control:** a variant with a two-stage button synchroniser and `LOCK` gating the reset.
  C3 and C4 must pass. This variant is also the proposed wrapper fix for the board unit; adopting it
  in the real wrapper is a separate change with a new fit.
- **`sign_z_uart_top`:** the same four checks, recorded. It also has a two-stage `rxsync`
  (line 33), so C1 is expected to pass. Its hand-written RX logic has no stop-bit check and no
  inter-byte timeout; those are functional gaps for the signer's protocol unit (S4), not for this
  structure check.

## 4. Output and where it runs

- `matvec_build.sh` (and the signer build) runs the check after synthesis and prints one line per
  rule. It records the result next to the fit report.
- The build fails only on rules marked required in `SPEC.json`. Initially C1 and C2 are required for
  `matvec_top`. C3 and C4 are reported only, until the wrapper fix lands.
- The CI job runs only the fixture tests.

## 5. Size

- One Python script, about 200 lines, with fixtures.
- Two `SPEC.json` files.
- Three wrapper variants for the controls, under `fpga/tangNano20k/controls/`.
- One line in each build script.

No change to the Sparkle compiler or DRC; DRC010 stays as it is.
