# VED with reset, unit 3: the SystemVerilog parser keeps the reset kind (draft for review)

Issue sparkle-ved-reset (unit 3).  This is a parser and lowering change, so it gets its own review.
Nothing is implemented yet.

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
3. **Lowering.**  For a detected reset signal `r`:
   - asynchronous if `r` appears as an edge in the list (`posedge r` for an active-high reset,
     `negedge r` for an active-low one);
   - synchronous if `r` is not in the list.

   An edge on `r` that does not match the detected polarity is refused with a message.  It is not
   guessed.
4. **Emitter mirror** (`EmitAst.lean`, `emitAstModule`): emit the same list the shipping emitter
   prints (`posedge clk` alone for sync; `posedge clk or posedge rst` for async).  The
   parse-equality contract `parse (emitModule m) = .ok ↔ emitAstModule m = some _` then
   distinguishes the kinds.  The pinned "same tree" example in
   `docs/research/examples/tutorial/Ex8_Roundtrip.lean` and the text in Ch07c §"Text to tree" are
   updated: the loss is gone.

## Effect on existing outputs (compiler output policy)

- Re-lowered SystemVerilog from the corpus changes where a synchronous reset was lowered as async:
  the printed sensitivity list loses `or posedge rst`.  That is a deliberate golden update.  The
  function is checked by co-simulation on the affected corpus files, and the number of changed
  files is recorded.
- Modules emitted by Sparkle itself are unchanged: the emitter already prints the kind it has.

## Controls

- Parse, lower and check the kind for each case:
  - sync active-high;
  - async active-high (`posedge rst`);
  - async active-low (`negedge rst_n`);
  - no reset (`_no_rst`, sync).
- **Negative:** `@(posedge clk or negedge rst)` with an active-high `if (rst)` check is refused,
  and the test checks the message.
- **Round trip:** `delayModAsync` and `delayMod` (`Ex8_Roundtrip.lean`) now parse to different
  trees.  The `#guard` is flipped and its comment updated.
- The XiangShan corpus round trip (`Tests/Verification/XiangShanDslRoundtrip.lean`, the
  `bench/xiangshan` runs) still passes.  The changed files are listed.

## Questions for the review

1. Is the list-valued `alwaysBlock` acceptable?  The alternative is keeping the first edge plus an
   `asyncReset? : Option String` field: a smaller diff, but it still drops other edges.
2. Should a mismatched edge (polarity disagreeing with the `if`) be refused, or lowered as
   synchronous with a warning?  The proposal is to refuse.
