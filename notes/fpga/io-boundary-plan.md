# I/O boundary structure check for the Tang Nano 20K tops: plan

Status: plan approved by the reviewer at 18c2251d (revision 3; revisions 1 and 2 were ca3695d7 and
0c3a2979). Approval covers the design only, not CDC or analog safety. Base:
main 5818b146. `matvec_top.v` is in #231/#232. This check is separate from #233: #233 fixes the
UART RX state machine's behaviour, while this checks the structure around it in the netlist.

## 1. What exists and what it does not see

- **DRC005** (error class): a register whose clock or reset is not a declared name.
- **DRC010** (warning): within one module, it follows the `assign` that drives each output through
  aliases, concatenations and slices. It warns when that expression is not a register or a
  synchronous memory read. It is a module-local syntactic check: it can also flag an output that
  synthesis reduces to a wire from a flip-flop (the UART `txLine` = `(shiftReg & 1) == 1`).
- Both rules run on the **IR of one generated module**. Neither sees:
  - the hand-written board wrapper;
  - pins, IBUF/OBUF;
  - synchronisers;
  - how reset is produced and released;
  - the PLL.
- Nothing in the repo checks those today. The netlist facts recorded for the matvec fit (Issue note at
  5ccbda90) were a one-off manual trace:
  - `uart_tx` = DFFSE Q → OBUF;
  - `uart_rx_line` → IBUF → DFFS → DFFS;
  - the reset button enters the synchronous reset unsynchronised;
  - rPLL `LOCK` is unused.

## 2. The check

`scripts/fpga/io_boundary.py NETLIST.json SPEC.json` reads the yosys JSON that the build already
writes after `synth_gowin` (for example `build/matvec.json`).

### 2.1 Resolving names (before any rule)

`SPEC.json` names:
- the expected top module;
- each listed pin with its direction and bit;
- the clock net each rule receives on, with its edge;
- the core reset net;
- the PLL cell.

The checker resolves each name to yosys bit IDs in the top module of the (flattened) netlist.
- It knows a fixed list of Gowin primitives and their pin roles:
  - `IBUF`/`OBUF`;
  - `DFF`, `DFFE`, `DFFS`, `DFFSE`, `DFFR`, `DFFRE`, `DFFC`, `DFFCE`, `DFFP`, `DFFPE`, and their
    negative-edge `DFFN*` forms: D, CLK, CE, SET/RESET/CLEAR/PRESET, Q;
  - `LUT1`–`LUT4`, `MUX2_*`, `ALU`, `rPLL`.
- A rule result is `PASS`, `FAIL`, `UNKNOWN` or `ERROR`:
  - `ERROR`: a name does not resolve, resolves to more than one candidate, the top is not the
    expected one, or the netlist is not flattened.
  - `UNKNOWN`: a path the rule needs to follow reaches a cell type outside the list.
- Neither result is ever reported as a pass. A required rule that is not `PASS` fails the build. A
  run where every rule is skipped, or a rule matches nothing (for example no pins listed), is an
  `ERROR`, not a success.

### 2.2 Rules

| id | rule | fails when |
|---|---|---|
| C1 input sync | each listed asynchronous input pin: IBUF → stage-1 DFF **D** → stage-1 Q → stage-2 DFF **D** → core. Both stages are clocked by the SPEC clock net on the SPEC edge. Neither stage's CE/SET/RESET/CLEAR/PRESET input is driven from the pin or from stage 1 (they may be constant or come from the reset net). Nothing else reads the IBUF output or stage-1 Q | the pin or stage 1 reaches any other cell input (a LUT, another FF's D, any FF control pin), even through a branch; only one stage; the stages are on another clock or edge than the SPEC says |
| C2 registered output | each listed output pin: the OBUF input is a DFF Q (no LUT in between), clocked by the SPEC clock | anything other than a DFF Q drives the OBUF |
| C3 reset source | the logic cone that drives the core reset net, back to its sources: every source is (a) a DFF Q clocked by the SPEC clock, (b) a constant, or (c) a C1-style stage-2 output of a listed asynchronous input (for example the button) | an asynchronous pin, or a DFF on another clock, reaches the cone without C1-style stages |
| C4 reset template (structure only) | the core reset net matches one allowed template: `rst_core = R` where R is a DFF Q on the SPEC clock whose D is the OR of `~LOCK_s` (`LOCK` through two DFFs on the SPEC clock), the POR register Q, and the synchronised button, with reset active high | any other structure: `LOCK` unused, `LOCK` masked by another input (AND), the wrong polarity, `LOCK` only observed |

**C4 is a structure match, not a functional proof.** Whether reset is actually held while `LOCK` is
low (after the template's propagation delay of three edges), and released only after it rises, is checked separately by a **bounded functional control** on
the wrapper: a simulation of the wrapper alone with a small stub for the PLL and the core.
- **Model.** The scoreboard follows the template's registers exactly. All registers update on the
  clock edge at the end of cycle t:
  - `Q1(t+1) = LOCK(t)`, `Q2(t+1) = Q1(t)`;
  - `R(t+1) = ~Q2(t) | POR(t) | btnSync(t)`;
  - `btnSync` is the button's own two-stage output, delayed the same way:
    `B1(t+1) = btn(t)`, `btnSync(t+1) = B1(t)` (active-high "pressed").
  - Initial values (configuration, no reset on these registers): `Q1 = Q2 = 0`, `B1 = btnSync = 0`,
    `R = 1`, and `POR` high from cycle 0 until its counter expires.
- **Check.** The scoreboard computes `R` from the driven `LOCK`, `btn` and `POR` with these delays, and
  compares it with the wrapper's `rst_core` on every cycle. So `R` rises three edges after `LOCK`
  falls, not at once. It falls only on the edge after `Q2`, POR and `btnSync` all allow it.
- **Stimulus**, each as a separate run:
  - `LOCK` low → high after POR expiry;
  - `LOCK` high → low → high (a dropout of 1 cycle and one of several cycles);
  - POR alone with `LOCK` held high;
  - a button press alone (shorter and longer than 2 cycles) with `LOCK` high and POR expired;
  - all three overlapping.
- **The template is fixed.** All its flip-flops are on the SPEC clock and edge, with CE tied high
  (always enabled). It distinguishes two kinds:
  - **The two `LOCK` synchroniser flip-flops** are plain: no enable and no set/reset pin of any
    kind. A `LOCK` stage with a set/reset pin does not match C4.
  - **The reset output flip-flop** may use a **synchronous** set or reset pin (`DFFS`/`DFFR` and their
    `E` forms with CE tied high), because synthesis folds one term of the OR into it. It matches only
    when the whole next-state function, D together with that pin, equals `~LOCK_s2 | POR | button`
    (see "Synchronous set/reset in C4" below). An asynchronous set or clear (`DFFP`/`DFFC`) or a real
    enable does not match.
- **Single drivers.** Every net on a checked path (C1: the IBUF output and both stage outputs; C4:
  `LOCK` and both of its stage outputs; C2/C3: the bits they resolve) must have exactly one driver.
  A second driver is an ERROR, whichever cell comes first in the netlist.

**Not claimed:**
- CDC safety, metastability MTBF or glitch filtering in the analog sense;
- timing, and behaviour when the clock stops (a PLL without a clock cannot run the synchroniser that
  releases reset);
- reset release within a fixed time beyond what the functional control simulates.

The checks know only the pins and nets named in `SPEC.json`; this is not a general CDC analyser. The
rule names say what they check: "input sync", "registered output", "reset source", "reset
template".

## 3. Controls

**Fixtures, run in CI with Python only (no yosys).** Small hand-written netlist JSON fixtures, one
passing and the listed failing cases per rule:

| rule | failing cases |
|---|---|
| C1 | one stage only; the two stages on different clocks; a negative-edge stage when the SPEC says posedge; the raw pin also on a stage's CE or SET; a branch from stage 1 into a LUT |
| C2 | a LUT before the OBUF; a DFF on another clock |
| C3 | the raw button in the reset cone; a DFF from another clock in the cone |
| C4 | `LOCK` unused; `LOCK` ANDed with another input; inverted polarity; `LOCK` only observed (read by unrelated logic) |
| resolution | unresolved pin name; two candidates; unknown cell on a path; wrong top; no pins listed (must be `ERROR`, not `PASS`) |

**Real netlists, with the pinned FPGA flake (outside CI: CI has no pinned yosys):**
- **`matvec_top` as it is:**
  - C1 (rx) pass, C2 (tx) pass;
  - C3 **fail** (button);
  - C4 **fail** (no `LOCK`).
  These are recorded as findings. Report-only results are listed per rule and are not folded into an
  overall pass.
- **Negative controls:** `matvec_top` variants with a one-stage `rxsync` (C1 must fail) and with
  `uart_tx` through logic from an extra input (C2 must fail).
- **Positive control:** a variant with a two-stage button synchroniser and the C4 template. C3 and C4
  must pass, and the bounded functional control must pass on it.
- **`sign_z_uart_top`:** the same rules, recorded. It also has a two-stage `rxsync` (line 33), so C1
  is expected to pass. Its hand-written RX logic has no stop-bit check and no inter-byte timeout;
  those are functional gaps for the signer's protocol unit (S4), not for this check.

## 4. Output and where it runs

- `matvec_build.sh` (and the signer build) runs the check after synthesis. It prints one line per rule
  with its result, and records the result next to the fit report.
- `SPEC.json` marks each rule required or report-only:
  - **Required from the start:** C1, C2 and name resolution, for `matvec_top`.
  - **Report-only:** C3 and C4, until the wrapper fix lands. That fix is the positive-control
    variant, adopted with a new fit and its functional control. It is owned by the Tang20K board
    unit (Issue sparkle-tang20k-bitlinear board-link, or a new Issue if that one is not started).
    With it, C3 and C4 switch to required in the same change.
- The CI job runs only the fixture tests.

## 5. Size

- One Python script with fixtures, roughly 200–300 lines. That is an estimate, not a limit.
- Two `SPEC.json` files.
- Three wrapper variants and the bounded functional control, under `fpga/tangNano20k/controls/`.
- One line in each build script.

No change to the Sparkle compiler or DRC; DRC010 stays as it is.

## 6. Implementation notes (after approval)

- **Synchronous set/reset in C4.** Synthesis (yosys `synth_gowin`) maps the registered reset of the
  fixed wrapper to a `DFFS` with the constant term folded into its synchronous `SET` pin. C4 accepts
  `DFFS`/`DFFR` (and the `E` forms with CE tied high) when the whole next-state function — D plus
  the synchronous set/reset pin — equals `~LOCK_s2 | POR | button`. An asynchronous set or clear
  (`DFFP`/`DFFC`) or a real enable still fails. A fixture of each shape is in the test.
- **Tools of the controls run.** The pinned flake's yosys 0.55 was no longer in the host's nix store
  and could not be fetched while the store's garbage-collector lock was held. The wrapper controls
  were run with yosys 0.62 and Icarus Verilog 13.0 from the store; they are recorded as unpinned.
  The flake now also lists `iverilog`, for runs with the pinned tools. Once the store lock was
  free, the controls were re-run with the pinned flake (yosys 0.55, nextpnr 0.9, Icarus 12.0):
  identical results.
- **Ambiguous names.** A bit with more than one driver is an ERROR (it used to take one of them
  silently), and unknown `level`, clock `edge` and `button_active` values are ERRORs, so a misspelt
  `required` cannot pass.
- **Reset control run 5** keeps `LOCK` low until 50 cycles after POR expiry: reset must stay
  asserted until `LOCK` has been through its two stages.
- **Scope of this change: the matvec board top only.** The signer top (`sign_z_uart_top`), its SPEC
  and the hook in the signer's build are moved to Issue sparkle-io-boundary-signer.


- **C5 whole-design scan (added with the PQC tops, notes/pqc/io-boundary-top.md).** Independent of the
  names in SPEC: every flip-flop is on the SPEC clock and edge, and every top input pin (other than the PLL
  clock input) and the PLL `LOCK` output feeds only a two-flip-flop synchroniser. It catches an input that the
  SPEC does not list. It does not look at the flip-flops' set/reset pins (see the PQC note: the frame layer
  uses the registered core reset on asynchronous clear pins).
