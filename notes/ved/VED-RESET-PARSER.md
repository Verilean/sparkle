# VED with reset, unit 3: the SystemVerilog parser keeps the reset kind (draft for review)

Issue sparkle-ved-reset-parser (unit 3).  This is a parser and lowering change, so it gets its own
review.  Revision 2, after the review of 02102ac5.  Nothing is implemented yet.

## What happens today

- **Parser** (`Tools/SVParser/Parser.lean:629-640`): `always @(posedge clk or posedge rst)` keeps
  only the first edge.  The rest are parsed and dropped:
  ```
  lparen; let sens ← parseSensitivity
  let _ ← many (do keyword "or"; let _ ← parseSensitivity; pure ())
  ```
  `SVModuleItem.alwaysBlock` holds one `SVSensitivity`.
- **Lowering** (`Tools/SVParser/Lower.lean:2244-2277`): when an `if` looks like a reset check, the
  register is made **asynchronous**, whatever the sensitivity list says.  Only a block without a
  reset pattern is made synchronous (with the constant-0 `_no_rst`).

So the gap is wider than the note in `EmitAst.lean:413` says: a **synchronous** reset register
(`always_ff @(posedge clk)` with `if (rst) …`) is lowered as **asynchronous**.  The two kinds give
the same text after parse → lower → print only by accident of the default.  Since units 1 and 2,
the two kinds have different theorems, so this matters.

## Proposal

1. **AST.**  `alwaysBlock` holds the whole list: `alwaysBlock (sens : List SVSensitivity) (body)`,
   with `[.star]` for `@*`.  There are 18 uses, in five files under `Tools/SVParser/`.  Patterns
   `.alwaysBlock (.posedge clk) b` become `.alwaysBlock (.posedge clk :: rest) b`.
2. **Parser.**  Keep every edge, in order.
3. **Lowering: an acceptance rule for the whole list** (revision 2).  Checking only "is the reset an
   edge" is not enough: lowering `@(posedge clk or posedge rst or posedge wake)` to one clock and one
   reset would lose the updates on `wake`.  An edge list is classified once, into
   `(clock, reset?)`, and every branch uses that classification:
   - **Clock.**  Exactly one clock edge, `posedge c`.  `negedge c` is refused: IR registers are
     rising-edge.
   - **Synchronous.**  No other event.  The `if` reset, if any, is synchronous.
   - **Asynchronous.**  Exactly one more edge.  It is on the detected reset signal **as written in
     the source**, before the active-low inversion makes `_rst_<sig>_inv`.  Its polarity must match
     the check: `posedge r` with `if (r)`, `negedge r` with `if (!r)` / `if (~r)`.  Any order is
     accepted: `@(posedge rst or posedge clk)` is classified the same way.
   - **Duplicates.**  An edge repeated with the same polarity (`posedge clk or posedge clk`) is
     normalised to one.  The same signal with both polarities is refused.
   - **Refused, each with a message naming the edge:**
     - a third edge;
     - two edges with no reset detected in the body;
     - an edge on a signal that is neither the clock nor the detected reset;
     - polarity disagreeing with the check;
     - `negedge` clock;
     - `*` mixed with edges.
   - **Every branch** that handles an `always` block uses this classification, never the raw head
     of the list.  That includes register extraction, memory extraction (`Lower.lean:2427`, `:2510`)
     and enable-only blocks, so no edge in the rest of the list is silently dropped.
4. **Emitter mirror** (`EmitAst.lean`, `emitAstModule`): emit the same list the shipping emitter
   prints (`posedge clk` alone for sync; `posedge clk or posedge rst` for async).  The
   parse-equality contract `parse (emitModule m) = .ok ↔ emitAstModule m = some _` then
   distinguishes the kinds.  The pinned "same tree" example in
   `docs/research/examples/tutorial/Ex8_Roundtrip.lean` and the text in Ch07c §"Text to tree" are
   updated: the loss is gone.

## Effect on existing outputs (compiler output policy)

- **Changed outputs.**  Corpus files where a synchronous reset was lowered as async change: the
  printed sensitivity list loses `or posedge rst`.  This is a deliberate golden update.
- **Roles of the checks.**
  - The golden diff shows **which texts changed**, and the number of changed files is recorded.
  - Co-simulation of the changed files against their original SystemVerilog checks that the
    **function** is kept, on the simulated inputs only.
  - Neither is a proof.  The proof claims stay those of the round-trip contract.
- **Refused files.**  Corpus files that the new acceptance rule refuses (for example three edges)
  are listed with their reason.  They were lowered wrongly before.
- **Sparkle's own modules** are unchanged: the emitter already prints the kind it has.
- **Out of scope:** a register missing from the reset branch gets init 0 by default (`initMap`).
  That is an existing behaviour, not changed or claimed here, and it is noted as a known gap.

## Controls

- **Accepted**, with parse, lower and the kind checked:
  - sync active-high;
  - async active-high (`posedge rst`);
  - async active-low (`negedge rst_n`, checked against `rst_n`, not the inverted name);
  - reversed order (`posedge rst or posedge clk`);
  - a duplicate clock edge (normalised);
  - no reset (`_no_rst`, sync).
- **Refused**, with the message checked:
  - three edges (`clk`, `rst`, `wake`);
  - both polarities of `rst`;
  - two edges with no reset detected;
  - an edge on an unrelated signal;
  - mismatched polarity (`negedge rst` with `if (rst)`);
  - `negedge clk`;
  - `*` mixed with an edge;
  - a memory-write block with an extra edge (the memory branch uses the classification).
- **Round trip:** `delayModAsync` and `delayMod` (`Ex8_Roundtrip.lean`) now parse to different
  trees.  The `#guard` is flipped and its comment updated.
- **Corpus:** the XiangShan corpus round trip still passes.  Changed and refused files are listed.

## Decided in the first review

- The list-valued `alwaysBlock` is accepted.
- A mismatched polarity is refused.

## Questions for the review (first round, answered above)

1. Is the list-valued `alwaysBlock` acceptable?  The alternative is keeping the first edge plus an
   `asyncReset? : Option String` field: a smaller diff, but it still drops other edges.
2. Should a mismatched edge (polarity disagreeing with the `if`) be refused, or lowered as
   synchronous with a warning?  The proposal is to refuse.
