/-
  SystemVerilog Parser — Recursive descent for synthesizable RTL

  Supports: module with #(parameter), input/output/output reg, wire/reg,
  assign, always @(posedge)/always @*, if/else, case/casez,
  localparam, integer, for loops, generate if, (* attributes *),
  `ifdef/`endif preprocessing, multiple modules.
-/

import Tools.SVParser.AST
import Tools.SVParser.Lexer

open Tools.SVParser.AST
open Tools.SVParser.Lexer

namespace Tools.SVParser.Parser

-- ============================================================================
-- Preprocessor: strip `ifdef/`endif blocks (take the default/else branch)
-- and remove `timescale, `define, `default_nettype, (* attributes *)
-- ============================================================================

/-- Simple preprocessor: remove ifdef blocks (keeping else branch),
    strip `timescale/`define/`default_nettype directives and (* ... *) attributes -/
def preprocess (input : String) : String := Id.run do
  let lines := input.splitOn "\n"
  -- Array + push: the previous `List ++ [line]` per line is O(lines²) —
  -- Rob.sv (15 MB, ~330k lines) spent minutes here before ever parsing.
  let mut result : Array String := #[]
  let mut ifdefDepth : Nat := 0
  let mut skipDepth : Nat := 0  -- depth at which we started skipping (0 = not skipping)
  for line in lines do
    let trimmed := line.trimAsciiStart.toString
    if trimmed.startsWith "`ifdef" then
      ifdefDepth := ifdefDepth + 1
      if skipDepth == 0 then
        -- `ifdef X: macros are not defined, skip this branch
        skipDepth := ifdefDepth
    else if trimmed.startsWith "`ifndef" then
      ifdefDepth := ifdefDepth + 1
      -- `ifndef X: macros are not defined, KEEP this branch (don't skip)
    else if trimmed.startsWith "`elsif" then
      if skipDepth == ifdefDepth then
        -- Was skipping this level: check elsif (treat as still skipping for simplicity)
        pure ()
      else if skipDepth == 0 then
        -- Was not skipping: now start skipping (elsif branch of a kept ifndef)
        skipDepth := ifdefDepth
    else if trimmed.startsWith "`else" then
      if skipDepth == ifdefDepth then
        skipDepth := 0  -- Was skipping: take the else branch
      else if skipDepth == 0 then
        skipDepth := ifdefDepth  -- Was keeping: skip the else branch
    else if trimmed.startsWith "`endif" then
      if skipDepth == ifdefDepth then
        skipDepth := 0
      if ifdefDepth > 0 then ifdefDepth := ifdefDepth - 1
    else if skipDepth > 0 then
      pure ()  -- skip this line
    else if trimmed.startsWith "`timescale" || trimmed.startsWith "`define" ||
            trimmed.startsWith "`default_nettype" ||
            trimmed.startsWith "`PICORV32" ||
            trimmed.startsWith "`assert" then
      pure ()  -- skip directive / macro invocation
    else if trimmed.startsWith "`debug" then
      -- Replace debug macro with empty statement (semicolon)
      result := result.push ";"
    else
      -- Normalise `@(*)` to `@*` BEFORE stripping `(* … *)` attributes:
      -- the stripper reads the `(*` of `@(*)` as an attribute opener and
      -- dropped the rest of the line (`always @(*) begin` → `always @`).
      let line := if containsSubstrP line "(*)" then
          (line.replace "@(*)" "@*").replace "@ (*)" "@*"
        else line
      -- Remove (* ... *) attributes
      let cleaned := removeAttributes line
      result := result.push cleaned
  -- Replace @(*) with @* (LiteX/Migen outputs @(*) which is equivalent)
  let joined := "\n".intercalate result.toList
  "@*".intercalate (joined.splitOn "@(*)")
where
  removeAttributes (s : String) : String := Id.run do
    -- Fast path: the overwhelming majority of lines have neither an
    -- attribute nor a backtick macro — don't pay for splitOn/replace.
    if !(containsSubstrP s "(*") && !(containsSubstrP s "`FORMAL_KEEP") then
      return s
    let mut result := s
    -- Remove (* ... *) attributes
    let mut cont := true
    while cont do
      match result.splitOn "(*" with
      | [_] => cont := false
      | before :: rest =>
        let afterStar := "*".intercalate rest
        match afterStar.splitOn "*)" with
        | _ :: after => result := before ++ " ".intercalate after
        | [] => cont := false
      | [] => cont := false
    -- Remove inline `MACRONAME (backtick macros used as modifiers)
    result := result.replace "`FORMAL_KEEP " ""
    result := result.replace "`FORMAL_KEEP" ""
    result
  containsSubstrP (s sub : String) : Bool :=
    (s.splitOn sub).length > 1

/-- System tasks with no effect on design state (simulation output / control). -/
def benignSysTasks : List String :=
  ["$display", "$displayb", "$displayh", "$displayo", "$write", "$writeb",
   "$writeh", "$writeo", "$strobe", "$monitor", "$finish", "$stop", "$fatal",
   "$error", "$warning", "$info", "$fdisplay", "$fwrite", "$fstrobe",
   "$fmonitor", "$fflush", "$fclose"]

/-- System functions that only compute a value. -/
def pureSysFuncs : List String :=
  ["$signed", "$unsigned", "$clog2", "$time", "$stime", "$realtime", "$bits",
   "$isunknown", "$onehot", "$onehot0", "$countones", "$rtoi", "$itor",
   "$test$plusargs"]

-- ============================================================================
-- Expression parsing (all mutually recursive)
-- ============================================================================

mutual

partial def parseExpr : P SVExpr := parseTernary

partial def parseTernary : P SVExpr := do
  let e ← parseLogOr
  match ← attempt qmark with
  | some _ => let t ← parseExpr; colon; let el ← parseExpr; pure (SVExpr.ternary e t el)
  | none => pure e

partial def parseLogOr : P SVExpr := do
  let mut e ← parseLogAnd
  let mut cont := true
  while cont do
    match ← attempt (op2 "||") with
    | some _ => let rhs ← parseLogAnd; e := SVExpr.binary .logOr e rhs
    | none => cont := false
  pure e

partial def parseLogAnd : P SVExpr := do
  let mut e ← parseBitOr
  let mut cont := true
  while cont do
    match ← attempt (op2 "&&") with
    | some _ => let rhs ← parseBitOr; e := SVExpr.binary .logAnd e rhs
    | none => cont := false
  pure e

partial def parseBitOr : P SVExpr := do
  let mut e ← parseBitXor
  let mut cont := true
  while cont do
    match ← attempt (do
      let _ ← token (matchStr "|")
      let next ← peekChar
      if next == some '|' then fail "||"
      pure ()) with
    | some _ => let rhs ← parseBitXor; e := SVExpr.binary .bitOr e rhs
    | none => cont := false
  pure e

partial def parseBitXor : P SVExpr := do
  let mut e ← parseBitAnd
  let mut cont := true
  while cont do
    match ← attempt (token (matchStr "^")) with
    | some _ => let rhs ← parseBitAnd; e := SVExpr.binary .bitXor e rhs
    | none => cont := false
  pure e

partial def parseBitAnd : P SVExpr := do
  let mut e ← parseEquality
  let mut cont := true
  while cont do
    match ← attempt (do
      let _ ← token (matchStr "&")
      let next ← peekChar
      if next == some '&' then fail "&&"
      pure ()) with
    | some _ => let rhs ← parseEquality; e := SVExpr.binary .bitAnd e rhs
    | none => cont := false
  pure e

partial def parseEquality : P SVExpr := do
  let mut e ← parseRelational
  let mut cont := true
  while cont do
    match ← attempt (op2 "!=") with
    | some _ => let rhs ← parseRelational; e := SVExpr.binary .neq e rhs
    | none =>
      match ← attempt (op2 "==") with
      | some _ => let rhs ← parseRelational; e := SVExpr.binary .eq e rhs
      | none => cont := false
  pure e

partial def parseRelational : P SVExpr := do
  let mut e ← parseShift
  let mut cont := true
  while cont do
    match ← attempt (op2 "<=") with
    | some _ => let rhs ← parseShift; e := SVExpr.binary .le e rhs
    | none =>
      match ← attempt (op2 ">=") with
      | some _ => let rhs ← parseShift; e := SVExpr.binary .ge e rhs
      | none =>
        match ← attempt (do let _ ← token (matchStr "<"); let next ← peekChar
                            if next == some '<' then fail "<<"; pure ()) with
        | some _ => let rhs ← parseShift; e := SVExpr.binary .lt e rhs
        | none =>
          match ← attempt (do let _ ← token (matchStr ">"); let next ← peekChar
                              if next == some '>' then fail ">>"; pure ()) with
          | some _ => let rhs ← parseShift; e := SVExpr.binary .gt e rhs
          | none => cont := false
  pure e

partial def parseShift : P SVExpr := do
  let mut e ← parseAdd
  let mut cont := true
  while cont do
    match ← attempt (op2 ">>>") with
    | some _ => let rhs ← parseAdd; e := SVExpr.binary .asr e rhs
    | none =>
      -- `<<<` (arithmetic left shift) is the same operation as `<<`.
      match ← attempt (op2 "<<<") with
      | some _ => let rhs ← parseAdd; e := SVExpr.binary .shl e rhs
      | none =>
        match ← attempt (op2 "<<") with
        | some _ => let rhs ← parseAdd; e := SVExpr.binary .shl e rhs
        | none =>
          match ← attempt (op2 ">>") with
          | some _ => let rhs ← parseAdd; e := SVExpr.binary .shr e rhs
          | none => cont := false
  pure e

partial def parseAdd : P SVExpr := do
  let mut e ← parseMul
  let mut cont := true
  while cont do
    -- `+:` is the indexed part-select, not an addition: `x[i*8 +: 8]`
    match ← attempt (do
        let _ ← token (matchStr "+")
        if (← peekChar) == some ':' then fail "+:") with
    | some _ => let rhs ← parseMul; e := SVExpr.binary .add e rhs
    | none =>
      match ← attempt (do let _ ← token (matchStr "-"); parseMul) with
      | some rhs => e := SVExpr.binary .sub e rhs
      | none => cont := false
  pure e

partial def parseMul : P SVExpr := do
  let mut e ← parseUnary
  let mut cont := true
  while cont do
    match ← attempt (token (matchStr "*")) with
    | some _ => let rhs ← parseUnary; e := SVExpr.binary .mul e rhs
    | none => cont := false
  pure e

partial def parseUnary : P SVExpr := do
  let c ← peekChar
  match c with
  | some '!' => let _ ← token (matchStr "!"); let e ← parseUnary; pure (SVExpr.unary .logNot e)
  | some '~' => let _ ← token (matchStr "~"); let e ← parseUnary; pure (SVExpr.unary .bitNot e)
  | some '-' =>
    -- Unary minus: -expr (two's complement negation)
    match ← attempt (do let _ ← token (matchStr "-"); let e ← parseUnary; pure e) with
    | some e => pure (SVExpr.unary .neg e)
    | none => parsePrimary
  | some '&' =>
    -- Check for reduction AND (unary &) vs binary &
    match ← attempt (do
      let _ ← token (matchStr "&")
      let next ← peekChar
      if next == some '&' then fail "&&"
      let e ← parseUnary; pure e) with
    | some e => pure (SVExpr.unary .reductAnd e)
    | none => parsePrimaryPost
  | some '|' =>
    match ← attempt (do
      let _ ← token (matchStr "|")
      let next ← peekChar
      if next == some '|' then fail "||"
      let e ← parseUnary; pure e) with
    | some e => pure (SVExpr.unary .reductOr e)
    | none => parsePrimaryPost
  | some '^' =>
    -- Prefix ^ is reduction XOR (parity); infix ^ never reaches here.
    match ← attempt (do
      let _ ← token (matchStr "^")
      let e ← parseUnary; pure e) with
    | some e => pure (SVExpr.unary .reductXor e)
    | none => parsePrimaryPost
  | _ => parsePrimaryPost

partial def parsePrimaryPost : P SVExpr := do
  let e ← parsePrimary
  parsePostfix e

partial def parsePostfix (e : SVExpr) : P SVExpr := do
  match ← attempt lbracket with
  | some _ =>
    -- Try [base +: width] part-select first.  The base is an arithmetic
    -- expression (`we_index*8 +: 8` in LiteX's byte-enable memories);
    -- `parseAdd` stops before `+:`.  It used to be a primary only, so a
    -- product as the base made the whole statement unparsable — and the
    -- always-block recovery dropped it without a word: LiteX's RAMs lowered
    -- to memories with write enable 0.
    match ← attempt (do
      let base ← parseAdd
      let _ ← token (matchStr "+:")
      let widthExpr ← parseAdd
      rbracket
      pure (base, widthExpr)
    ) with
    | some (base, widthExpr) => parsePostfix (SVExpr.partSelectPlus e base widthExpr)
    | none =>
    -- Normal: [idx], [hi:lo]
    let idx ← parseExpr
    match ← attempt colon with
    | some _ =>
      let lo ← parseExpr
      rbracket
      match idx, lo with
      | .lit (.decimal _ hi), .lit (.decimal _ lo') => parsePostfix (SVExpr.slice e hi lo')
      | .lit (.hex _ hi), .lit (.decimal _ lo') => parsePostfix (SVExpr.slice e hi lo')
      | _, _ => parsePostfix (SVExpr.slice e 0 0)
    | none =>
      rbracket
      parsePostfix (SVExpr.index e idx)
  | none => pure e

partial def parsePrimary : P SVExpr := do
  let c ← peekChar
  match c with
  | some '{' =>
    lbrace
    let first ← parseExpr
    -- Check for replication: {n{expr}}
    match ← attempt lbrace with
    | some _ =>
      let inner ← parseExpr; rbrace; rbrace
      pure (SVExpr.repeat_ first inner)
    | none =>
      let mut args := [first]
      let mut cont := true
      while cont do
        match ← attempt comma with
        | some _ => let e ← parseExpr; args := args ++ [e]
        | none => cont := false
      rbrace; pure (SVExpr.concat args)
  | some '(' => lparen; let e ← parseExpr; rparen; pure e
  | some '"' =>
    -- String literal: "text" → treat as constant 0 (debug strings not synthesizable)
    let _ ← nextChar  -- consume opening "
    let mut running := true
    while running do
      let ch ← nextChar
      if ch == '"' then running := false
    ws
    pure (SVExpr.lit (.decimal none 0))
  | some '$' =>
    -- System functions like $signed, $unsigned
    let _ ← nextChar  -- consume $
    let name ← identifier
    lparen; let arg ← parseExpr; rparen
    if name == "signed" then
      -- Keep the signedness marker for EVERY argument shape.  Dropping it
      -- for plain wire refs (the old behaviour) silently turned
      -- `$signed(x) > -7'sh1` into an UNSIGNED compare — a miscompile.
      -- Comparison lowering strips the marker and picks the signed IR op;
      -- in other positions the lowering arm is identity for refs.
      pure (SVExpr.unary .signed arg)
    else
      pure arg
  | some '\'' =>
    -- Unsized literal ('b0, 'h0, …) or SV assignment pattern '{a, b, …}.
    let _ ← token (matchStr "'")
    match ← peekChar with
    | some '{' =>
      -- '{…}: for packed arrays this is element-MSB-first, same as concat.
      lbrace
      let first ← parseExpr
      let mut args := [first]
      let mut cont := true
      while cont do
        match ← attempt comma with
        | some _ => let e ← parseExpr; args := args ++ [e]
        | none => cont := false
      rbrace
      return SVExpr.concat args
    | _ => pure ()
    let base ← nextChar
    match base with
    | 'b' | 'B' =>
      skipUnderscoresAndSpaces
      let bd ← binDigitsStr
      pure (SVExpr.lit (.binary none (binToNat bd)))
    | 'h' | 'H' =>
      skipUnderscoresAndSpaces
      let hd ← hexDigitsWithUnderscore
      pure (SVExpr.lit (.hex none (hexToNat hd)))
    | 'd' | 'D' =>
      skipUnderscoresAndSpaces
      let dd ← digits
      pure (SVExpr.lit (.decimal none dd.toNat!))
    | _ => fail s!"unexpected base '{base}' in unsized literal"
  | some c' =>
    if isDigit c' then
      -- Disambiguate `N'(expr)` (SV size cast — firtool emits these
      -- everywhere) from `N'h…` sized literals: try the cast form first,
      -- backtracking to the literal on anything else after the tick.
      match ← attempt (do
          let d ← digits
          let t ← nextChar
          if t != '\'' then fail "not a size cast"
          match ← peekChar with
          | some '(' => let _ ← nextChar; ws; pure d.toNat!
          | _ => fail "not a size cast") with
      | some w =>
        let e ← parseExpr
        rparen
        pure (SVExpr.sizeCast w e)
      | none =>
        let (lit, sgn) ← numericLiteral
        -- `'s` literals carry a signedness MARKER (`.unary .signed`) so a
        -- comparison against them lowers to the signed IR operator.
        pure (if sgn then SVExpr.unary .signed (SVExpr.lit lit) else SVExpr.lit lit)
    else if isAlpha c' then let name ← identifier; pure (SVExpr.ident name)
    else fail s!"unexpected char in expression: '{c'}'"
  | none => fail "unexpected end of input in expression"

-- Statement parsing
partial def parseStmtList : P (List SVStmt) := do
  match ← attempt (keyword "begin") with
  | some _ =>
    let _ ← attempt (do colon; let _ ← identifier; pure ())
    let stmts ← many parseStmt
    keyword "end"; pure stmts.toList
  | none =>
    -- Single statement or empty (;)
    match ← attempt semi with
    | some _ => pure []  -- empty statement
    | none => let s ← parseStmt; pure [s]

partial def parseStmt : P SVStmt := do
  -- Empty statement (standalone ;)
  match ← attempt semi with
  | some _ => return SVStmt.blockAssign (.lit (.decimal none 0)) (.lit (.decimal none 0))
  | none => pure ()
  -- Simulation-only system task (`$display("…", x);`, `$finish;`): consumed
  -- and ignored, like the empty statement.  Left unparsed, it made the
  -- ENCLOSING statement fail, and the always-block recovery then re-parsed
  -- the inner statements flat — VexRiscv DataCache's `if (reset) … else …`
  -- lost its structure (no reset, holds replaced by the reset constants).
  match ← attempt (matchStr "$") with
  | some _ =>
    let task ← identifier
    -- Only tasks with no effect on the design are dropped.  Any other task
    -- (`$readmemh`, `$readmemb`, user-defined ones, …) changes state or is
    -- unknown: the statement fails, so the enclosing always block goes to
    -- the skipped-block check, which refuses it instead of losing it.
    unless benignSysTasks.contains ("$" ++ task) do
      fail s!"system task ${task} is not supported"
    match ← attempt lparen with
    | some _ =>
      let mut depth : Nat := 1
      let mut inStr := false
      while depth > 0 do
        let c ← nextChar
        if inStr then
          if c == '\\' then
            let _ ← nextChar
            pure ()
          else if c == '"' then inStr := false
        else if c == '"' then inStr := true
        else if c == '(' then depth := depth + 1
        else if c == ')' then depth := depth - 1
      ws
    | none => pure ()
    semi
    return SVStmt.blockAssign (.lit (.decimal none 0)) (.lit (.decimal none 0))
  | none => pure ()
  -- Block-local variable declaration (`integer i;` at the top of a named
  -- block): it declares a loop variable and does nothing.  LiteX writes its
  -- byte-enable memories this way.  When the recovery below still skipped
  -- characters this parsed by accident; once an unparsable statement became
  -- an error, the whole memory block was rejected.
  match ← attempt (do
      keyword "integer"
      let _ ← identifier
      let _ ← many (do comma; identifier)
      semi) with
  | some _ => return SVStmt.blockAssign (.lit (.decimal none 0)) (.lit (.decimal none 0))
  | none => pure ()
  match ← attempt (keyword "if") with
  | some _ =>
    lparen; let cond ← parseExpr; rparen
    let thenB ← parseStmtList
    let elseB ← match ← attempt (keyword "else") with
      | some _ => parseStmtList | none => pure []
    pure (SVStmt.ifElse cond thenB elseB)
  | none =>
    match ← attempt (keyword "case") with
    | some _ => parseCaseBody
    | none =>
      match ← attempt (keyword "casez") with
      | some _ => parseCaseBody
      | none =>
        match ← attempt (keyword "for") with
        | some _ =>
          lparen
          let init ← parseAssignStmt
          let cond ← parseExpr; semi
          let step ← parseAssignStmtNoSemi
          rparen
          let body ← parseStmtList
          pure (SVStmt.forLoop init cond step body)
        | none =>
          match ← attempt (keyword "assert") with
          | some _ =>
            lparen; let cond ← parseExpr; rparen; semi
            pure (SVStmt.assertStmt cond)
          | none => parseAssignStmt

partial def parseCaseBody : P SVStmt := do
  lparen; let expr ← parseExpr; rparen
  let mut arms : List (List SVExpr × List SVStmt) := []
  let mut default_ : Option (List SVStmt) := none
  let mut cont := true
  while cont do
    match ← attempt (keyword "endcase") with
    | some _ => cont := false
    | none =>
      match ← attempt (keyword "default") with
      | some _ =>
        colon; let stmts ← parseStmtList; default_ := some stmts
      | none =>
        -- Parse one or more comma-separated labels
        let first ← parseExpr
        let mut labels := [first]
        let mut moreLabels := true
        while moreLabels do
          match ← attempt comma with
          | some _ =>
            -- Check it's not a new case label (followed by :)
            match ← attempt (do let e ← parseExpr; pure e) with
            | some e => labels := labels ++ [e]
            | none => moreLabels := false
          | none => moreLabels := false
        colon
        let stmts ← parseStmtList
        arms := arms ++ [(labels, stmts)]
  pure (SVStmt.caseStmt expr arms default_)

partial def parseAssignStmt : P SVStmt := do
  -- Try non-blocking first: lhs <= expr ;
  match ← attempt (do
    let lhs ← parsePrimaryPost
    op2 "<="; let rhs ← parseExpr; semi
    pure (SVStmt.nonblockAssign lhs rhs)) with
  | some s => pure s
  | none =>
    let lhs ← parsePrimaryPost
    eqSign; let rhs ← parseExpr; semi
    pure (SVStmt.blockAssign lhs rhs)

partial def parseAssignStmtNoSemi : P SVStmt := do
  let lhs ← parsePrimaryPost
  eqSign; let rhs ← parseExpr
  pure (SVStmt.blockAssign lhs rhs)

end -- mutual

-- ============================================================================
-- Module-level parsing (not mutually recursive with expressions)
-- ============================================================================

def parsePortDir : P SVPortDir := do
  match ← attempt (keyword "input") with
  | some _ => pure .input
  | none => match ← attempt (keyword "output") with
    | some _ => pure .output
    | none => keyword "inout"; pure .inout

def parseOptWidth : P (Option (Nat × Nat)) := do
  match ← attempt bitRange with
  | some (r, _) => pure (some r) | none => pure none

/-- Same as `parseOptWidth` but also returns the symbolic
    `(hiExpr, loExpr)` form when either bound of the range mentioned
    an identifier (parameter reference).  Used by the port / param /
    wire / reg declaration parsers so the lowering pass can resolve
    `[W-1:0]` against the parameter value map. -/
def parseOptWidthSym : P (Option (Nat × Nat) × Option (SVExpr × SVExpr)) := do
  match ← attempt bitRange with
  | some (r, sym) => pure (some r, sym)
  | none => pure (none, none)

/-- Parse a port: direction [reg] [width] name -/
def parsePortInList : P SVPort := do
  let dir ← parsePortDir
  let isReg ← match ← attempt (keyword "reg") with | some _ => pure true | none => pure false
  let _ ← attempt (keyword "logic")
  let _ ← attempt (keyword "wire")
  let isSigned := match ← attempt (keyword "signed") with | some _ => true | none => false
  let (width, widthExpr) ← parseOptWidthSym
  let name ← identifier
  pure { dir, isReg, width, name, widthExpr, isSigned }

/-- Parse port list with direction carry-over.
    In Verilog, `input clk, resetn` means both are inputs.
    Direction/reg/width persist until a new direction keyword appears. -/
def parsePortList : P (List SVPort) := do
  lparen
  let first ← parsePortInList
  let mut ports := [first]
  let mut lastDir := first.dir
  let mut lastIsReg := first.isReg
  let mut lastWidth := first.width
  let mut lastWidthExpr := first.widthExpr
  let mut lastIsSigned := first.isSigned
  let mut cont := true
  while cont do
    match ← attempt comma with
    | some _ =>
      -- Check if next token is a direction keyword
      match ← attempt parsePortDir with
      | some dir =>
        lastDir := dir
        lastIsReg := match ← attempt (keyword "reg") with | some _ => true | none => false
        let _ ← attempt (keyword "logic")
        let _ ← attempt (keyword "wire")
        lastIsSigned := match ← attempt (keyword "signed") with | some _ => true | none => false
        let (w, we) ← parseOptWidthSym
        lastWidth := w
        lastWidthExpr := we
        let name ← identifier
        let port := { dir := lastDir, isReg := lastIsReg, width := lastWidth,
                      widthExpr := lastWidthExpr, isSigned := lastIsSigned,
                      name : SVPort }
        ports := ports ++ [port]
      | none =>
        -- No direction keyword — carry over from previous
        let newSigned := match ← attempt (keyword "signed") with | some _ => true | none => lastIsSigned
        -- Check for new width override
        let (width, widthExpr) ← parseOptWidthSym
        let w := if width.isSome then width else lastWidth
        let we := if width.isSome then widthExpr else lastWidthExpr
        let name ← identifier
        let port := { dir := lastDir, isReg := lastIsReg, width := w,
                      widthExpr := we, isSigned := newSigned,
                      name : SVPort }
        ports := ports ++ [port]
    | none => cont := false
  rparen; pure ports

/-- Parse a single parameter declaration: parameter [width] name = value -/
def parseParamDecl (isLocal : Bool) : P SVParam := do
  let _ ← attempt (keyword "integer")  -- optional: integer type
  let _ ← attempt (keyword "signed")
  let width ← parseOptWidth
  let name ← identifier
  eqSign; let value ← parseExpr
  pure { name, width, value, isLocal }

/-- Parse parameter list in #(...) -/
def parseParamList : P (List SVParam) := do
  token (matchStr "#"); lparen
  let mut params : List SVParam := []
  let mut cont := true
  while cont do
    keyword "parameter"
    let p ← parseParamDecl false
    params := params ++ [p]
    match ← attempt comma with
    | some _ => pure ()
    | none => cont := false
  rparen
  pure params

def parseSensitivity : P SVSensitivity := do
  match ← attempt (keyword "posedge") with
  | some _ => let s ← identifier; pure (SVSensitivity.posedge s)
  | none => match ← attempt (keyword "negedge") with
    | some _ => let s ← identifier; pure (SVSensitivity.negedge s)
    | none => let _ ← token (matchStr "*"); pure SVSensitivity.star

partial def parseAlwaysBlock : P SVModuleItem := do
  -- Accept `always`, `always_ff`, or `always_comb`.  We try the
  -- variants longest-first because `keyword` enforces a word
  -- boundary — a bare `keyword "always"` would reject `always_ff`
  -- before we got a chance to look at the suffix.
  match ← attempt (keyword "always_ff") with
  | some _ => pure ()
  | none =>
    match ← attempt (keyword "always_comb") with
    | some _ => pure ()
    | none => keyword "always"
  ws
  match ← attempt at_ with
  | some _ =>
    -- Sensitivity list: @(posedge clk or negedge rst) or @*
    -- Note: @(*) is normalized to @* in preprocessing
    match ← attempt (do let _ ← token (matchStr "*"); pure ()) with
    | some _ =>
      -- always @* — try begin/end or single statement
      let body ← parseAlwaysBody
      pure (SVModuleItem.alwaysBlock [.star] body)
    | none =>
      lparen; let sens ← parseSensitivity
      -- Keep every event, in source order.  Both `or` and `,` separate events.
      let rest ← many (do
        match ← attempt (keyword "or") with
        | some _ => parseSensitivity
        | none => do comma; parseSensitivity)
      rparen
      let body ← parseAlwaysBody
      pure (SVModuleItem.alwaysBlock (sens :: rest.toList) body)
  | none =>
    -- always @* shorthand (without @)
    let body ← parseAlwaysBody
    pure (SVModuleItem.alwaysBlock [.star] body)
where
  parseAlwaysBody : P (List SVStmt) := do
    match ← attempt (keyword "begin") with
    | some _ =>
      let _ ← attempt (do colon; let _ ← identifier; pure ())
      -- Parse statements, tracking begin/end depth
      let mut stmts : List SVStmt := []
      let mut depth : Nat := 1  -- we already consumed one "begin"
      while depth > 0 do
        -- Try to parse a statement
        match ← attempt parseStmt with
        | some s =>
          stmts := stmts ++ [s]
          -- Count begin/end depth changes from the statement
          -- (parseStmt already consumed matching begin/end internally)
        | none =>
          -- Check for end keyword
          match ← attempt (keyword "end") with
          | some _ => depth := depth - 1
          | none =>
            -- Check for begin keyword (nested block we couldn't parse)
            match ← attempt (keyword "begin") with
            | some _ => depth := depth + 1
            | none =>
              -- An unparsable statement is a parse ERROR.  This used to
              -- skip one character and retry, which re-parsed the inner
              -- statements of a failed `if`/`case` as a flat sequence — a
              -- silently different circuit (see the system-task note in
              -- `parseStmt`).
              fail "unsupported statement in always block"
      pure stmts
    | none =>
      let s ← parseStmt; pure [s]

/-- Parse multiple comma-separated names: `reg [w] a, b, c;` → 3 items -/
def parseMultiNames (mkItem : String → SVModuleItem) : P (List SVModuleItem) := do
  let first ← identifier
  let mut items := [mkItem first]
  let mut cont := true
  while cont do
    match ← attempt comma with
    | some _ => let n ← identifier; items := items ++ [mkItem n]
    | none => cont := false
  semi; pure items

/-- The text `cs[lo:hi]` with comments and string-literal contents blanked
    (newlines kept), so `=` / `++` inside a `$display` format string or a
    comment are not read as code. -/
def stripNoise (cs : Array Char) (lo hi : Nat) : Array Char := Id.run do
  let blank := fun (c : Char) => if c == '\n' then '\n' else ' '
  let mut out : Array Char := #[]
  let mut i := lo
  while i < hi do
    let c := cs[i]!
    let nx := if i + 1 < hi then cs[i+1]! else ' '
    if c == '/' && nx == '/' then
      while i < hi && cs[i]! != '\n' do
        out := out.push ' '; i := i + 1
    else if c == '/' && nx == '*' then
      out := (out.push ' ').push ' '; i := i + 2
      while i < hi && !(cs[i]! == '*' && i + 1 < hi && cs[i+1]! == '/') do
        out := out.push (blank cs[i]!); i := i + 1
      if i < hi then
        out := (out.push ' ').push ' '; i := i + 2
    else if c == '"' then
      out := out.push '"'; i := i + 1
      while i < hi && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < hi then
          out := (out.push ' ').push ' '; i := i + 2
        else
          out := out.push (blank cs[i]!); i := i + 1
      if i < hi then
        out := out.push '"'; i := i + 1
    else
      out := out.push c; i := i + 1
  return out

/-- Words that may be followed by `(` or `;` without being a task/function call. -/
def stmtKeywords : List String :=
  ["if", "else", "for", "while", "repeat", "forever", "wait", "case", "casex",
   "casez", "endcase", "begin", "end", "always", "always_ff", "always_comb",
   "always_latch", "posedge", "negedge", "or", "and", "iff", "unique",
   "unique0", "priority", "return", "disable", "foreach", "do", "default",
   "fork", "join", "initial", "generate", "endgenerate", "function",
   "endfunction", "task", "endtask", "integer", "reg", "wire", "logic",
   "genvar", "signed", "unsigned", "break", "continue"]

/-- Names written by the skipped `always` block `cs[lo:hi]`, and — if some
    construct could not be classified — a reason.  Targets come from every
    assignment form: `=`, `<=`, the compound operators (`+=` … `>>>=`) and
    prefix/postfix `++`/`--`.  Over-approximates (a `<=` comparison counts),
    which only makes the "skipped block drives a used signal" check
    stricter.  A block is *unclassified* (the caller must refuse it) when
    an assignment target is not a plain name, it contains `assign`/`force`/
    `release`, a system task other than simulation output/control, a call
    to a user task/function, or a `++`/`--` with no operand. -/
def analyzeSkipped (cs : Array Char) (lo hi : Nat) : List String × Option String := Id.run do
  let t := stripNoise cs lo hi
  let n := t.size
  let isId := fun (c : Char) => c.isAlphanum || c == '_' || c == '$'
  let isSp := fun (c : Char) => c == ' ' || c == '\n' || c == '\t' || c == '\r'
  let isName := fun (w : String) => match w.toList with
    | c :: _ => !c.isDigit
    | [] => false
  let chAt := fun (i : Nat) => if i < n then t[i]! else ' '
  let baseLine := (cs.extract 0 lo).foldl (fun a c => if c == '\n' then a + 1 else a) 1
  let lineOf := fun (i : Nat) =>
    (t.extract 0 i).foldl (fun a c => if c == '\n' then a + 1 else a) baseLine
  -- position just after the name/`}` left of j, skipping spaces and `[…]` selects
  let skipBack := fun (j0 : Nat) => Id.run do
    let mut j := j0
    let mut go := true
    while go do
      while j > 0 && isSp t[j-1]! do j := j - 1
      if j > 0 && t[j-1]! == ']' then
        let mut depth := 0
        let mut k := j
        while k > 0 do
          k := k - 1
          if t[k]! == ']' then depth := depth + 1
          else if t[k]! == '[' then
            depth := depth - 1
            if depth == 0 then break
        j := k
      else go := false
    return j
  let wordBack := fun (j : Nat) => Id.run do
    let mut k := j
    while k > 0 && isId t[k-1]! do k := k - 1
    return (String.ofList (t.extract k j).toList, k)
  let wordFwd := fun (k : Nat) => Id.run do
    let mut j := k
    while j < n && isId t[j]! do j := j + 1
    return (String.ofList (t.extract k j).toList, j)
  let spFwd := fun (k0 : Nat) => Id.run do
    let mut k := k0
    while k < n && isSp t[k]! do k := k + 1
    return k
  let mut out : List String := []
  let mut bad : Option String := none
  let mut i := 0
  while i < n do
    let c := t[i]!
    if c == '=' then
      let prev := if i > 0 then t[i-1]! else ' '
      let next := chAt (i + 1)
      if next == '=' || prev == '=' || prev == '!' then
        pure ()
      else
        -- operator start: `=`, `<=`, `+=`, `<<=`, `>>>=`, …
        let mut j0 := i
        if prev == '+' || prev == '-' || prev == '*' || prev == '/' || prev == '%'
            || prev == '&' || prev == '|' || prev == '^' then
          j0 := i - 1
        else if prev == '<' || prev == '>' then
          let mut r := 1
          while i > r && t[i-1-r]! == prev do r := r + 1
          j0 := i - r
        if (prev == '>' && j0 + 1 == i) then
          pure ()   -- `>=` comparison
        else
          let j := skipBack j0
          if j > 0 && t[j-1]! == '}' then
            let mut depth := 0
            let mut k := j
            while k > 0 do
              k := k - 1
              if t[k]! == '}' then depth := depth + 1
              else if t[k]! == '{' then
                depth := depth - 1
                if depth == 0 then break
            let mut cur := ""
            for m in [k:j] do
              if isId t[m]! then cur := cur.push t[m]!
              else
                if isName cur then out := cur :: out
                cur := ""
            if isName cur then out := cur :: out
          else if j > 0 && isId t[j-1]! then
            let (w, _) := wordBack j
            if isName w then out := w :: out
          else
            bad := bad <|> some s!"line {lineOf i}: assignment target is not a plain name"
      i := i + 1
    else if (c == '+' || c == '-') && chAt (i + 1) == c then
      let j := skipBack i
      let (lw, _) := if j > 0 && isId t[j-1]! then wordBack j else ("", 0)
      let k := spFwd (i + 2)
      let (rw, _) := wordFwd k
      if lw.isEmpty && rw.isEmpty then
        bad := bad <|> some s!"line {lineOf i}: `{c}{c}` without an operand"
      else
        if isName lw then out := lw :: out
        if isName rw then out := rw :: out
      i := i + 2
    else if isId c && (i == 0 || !isId t[i-1]!) then
      let (w, e) := wordFwd i
      let before := if i > 0 then t[i-1]! else ' '
      if before == '\'' || before == '`' then
        pure ()   -- based-number digits / macro name
      else if w.startsWith "$" then
        if !(benignSysTasks.contains w || pureSysFuncs.contains w) then
          bad := bad <|> some s!"line {lineOf i}: system task `{w}`"
      else if w == "assign" || w == "force" || w == "deassign" || w == "release" then
        bad := bad <|> some s!"line {lineOf i}: procedural `{w}`"
      else if isName w && !stmtKeywords.contains w then
        let k := spFwd e
        if chAt k == '(' then
          bad := bad <|> some s!"line {lineOf i}: call to `{w}`"
        else if chAt k == ';' then
          -- `name;` is a task call unless it ends a declaration/assignment
          let mut p := i
          while p > 0 && isSp t[p-1]! do p := p - 1
          let pc := if p > 0 then t[p-1]! else ' '
          let (pw, _) := wordBack p
          let ternary := Id.run do
            let mut q := p
            let mut found := false
            while q > 0 && t[q-1]! != ';' do
              q := q - 1
              if t[q]! == '?' then found := true
            return found
          -- `c ? a : b;` is a ternary, `case: name;` a call
          let isCall :=
            if pc == ';' || pc == ')' then true
            else if pc == ':' then !ternary
            else pw == "begin" || pw == "else" || pw == "end"
          if isCall then
            bad := bad <|> some s!"line {lineOf i}: call to task `{w}`"
      i := e
    else
      i := i + 1
  return (out.eraseDups, bad)

/-- Tag the names declared by `items` as signed (`wire signed …`): the
    lowering needs it to tell `>>>` (arithmetic only on a signed operand)
    from a logical shift. -/
def markSigned (isSigned : Bool) (items : List SVModuleItem) : List SVModuleItem :=
  if !isSigned then items else
  items ++ items.filterMap fun it => match it with
    | .wireDecl n _ _ | .regDecl n _ _ | .packedArrayDecl n _ _ => some (.signedDecl n)
    | _ => none

mutual

/-- Parse the items inside one branch of a generate if/else block.
    Collects items until we see `end` at depth 0. -/
partial def parseGenerateBranchItems : P (List SVModuleItem) := do
  keyword "begin"
  let mut items : List SVModuleItem := []
  let mut done := false
  while !done do
    match ← attempt (keyword "end") with
    | some _ => done := true
    | none =>
      match ← attempt parseModuleItems with
      | some itemGroup => items := items ++ itemGroup
      | none =>
        -- Skip unrecognized token
        let _ ← nextChar; pure ()
  pure items

/-- Parse a generate if/else if/else/endgenerate block.
    Returns generateBlock with condition, if-body, and else-body.
    Chained `else if` is represented by nesting: else-body contains another generateBlock. -/
partial def parseGenerateBlock : P (List SVModuleItem) := do
  -- Already consumed "generate" keyword
  -- Expect: if (COND) begin ... end [else [if (COND) begin ... end]* [begin ... end]] endgenerate
  keyword "if"
  lparen; let cond ← parseExpr; rparen
  let ifItems ← parseGenerateBranchItems
  -- Check for else / else if
  let elseItems ← match ← attempt (keyword "else") with
    | some _ =>
      match ← attempt (keyword "if") with
      | some _ =>
        -- else if: parse condition and branches, wrap as nested generateBlock
        lparen; let cond2 ← parseExpr; rparen
        let ifItems2 ← parseGenerateBranchItems
        let elseItems2 ← match ← attempt (keyword "else") with
          | some _ => parseGenerateBranchItems
          | none => pure []
        pure [SVModuleItem.generateBlock cond2 ifItems2 elseItems2]
      | none =>
        -- plain else
        parseGenerateBranchItems
    | none => pure []
  keyword "endgenerate"
  pure [SVModuleItem.generateBlock cond ifItems elseItems]

partial def parseModuleItems : P (List SVModuleItem) := do
  match ← attempt (keyword "assign") with
  | some _ =>
    let lhs ← parseExpr; eqSign; let rhs ← parseExpr; semi
    pure [SVModuleItem.contAssign lhs rhs]
  | none =>
    -- Accept both `wire …;` (Verilog-95 style) and `logic …;`
    -- (SystemVerilog style, used by Sparkle's own emitter).
    let wireKw ← do
      match ← attempt (keyword "wire") with
      | some _ => pure (some ())
      | none => attempt (keyword "logic")
    match wireKw with
    | some _ =>
      let isSigned := (← attempt (keyword "signed")).isSome
      let w ← parseOptWidth
      -- extra packed dimensions: wire [A:B][C:D]… name  (firtool mux tables)
      let mut extraDims : List (Nat × Nat) := []
      let mut moreDims := true
      while moreDims do
        match ← parseOptWidth with
        | some d => extraDims := extraDims ++ [d]
        | none => moreDims := false
      if !extraDims.isEmpty then
        let dims := (w.map (· :: extraDims)).getD extraDims
        let n ← identifier
        let init ← match ← attempt eqSign with
          | some _ => let e ← parseExpr; pure (some e)
          | none => pure none
        semi
        return markSigned isSigned [SVModuleItem.packedArrayDecl n dims init]
      let n ← identifier
      -- Unpacked array dimension: `logic [w-1:0] Mem [0:N];` — Sparkle's
      -- OWN memory emission.  Only the `reg` arm accepted this, so the
      -- parser could not re-parse its own emitted memories (firtool
      -- writes `reg`, which is why the corpus never noticed; the metric
      -- recorded rtNodes=0 "not measured" and the gap stayed silent).
      match ← attempt (do
        let _ ← lbracket
        let lo ← token digits
        colon
        let hi ← token digits
        rbracket
        pure (hi.toNat! - lo.toNat! + 1)) with
      | some size =>
        semi
        pure [SVModuleItem.regDecl n w (some size)]
      | none =>
      match ← attempt eqSign with
      | some _ => let e ← parseExpr; semi; pure (markSigned isSigned [SVModuleItem.wireDecl n w (some e)])
      | none =>
        -- Check for additional comma-separated names
        let mut items := [SVModuleItem.wireDecl n w none]
        let mut cont := true
        while cont do
          match ← attempt comma with
          | some _ => let n2 ← identifier; items := items ++ [SVModuleItem.wireDecl n2 w none]
          | none => cont := false
        semi; pure (markSigned isSigned items)
    | none => match ← attempt (keyword "reg") with
      | some _ =>
        let isSigned := (← attempt (keyword "signed")).isSome
        let w ← parseOptWidth; let n ← identifier
        match ← attempt lbracket with
        | some _ =>
          -- Array dimension: try [lo:hi] with numeric values
          let arrSize ← match ← attempt (do
            let lo ← token digits
            colon
            let hi ← token digits
            rbracket
            pure (hi.toNat! - lo.toNat! + 1)) with
          | some size => pure size
          | none =>
            -- Parameterized — skip until ]
            let mut depth : Nat := 1
            while depth > 0 do
              match ← attempt rbracket with
              | some _ => depth := depth - 1
              | none => match ← attempt lbracket with
                | some _ => depth := depth + 1
                | none => let _ ← nextChar; pure ()
            pure 32  -- default
          semi
          pure [SVModuleItem.regDecl n w (some arrSize)]
        | none =>
          -- Optional initializer `reg foo = expr;`: the power-on value.
          let mut items := [SVModuleItem.regDecl n w none]
          match ← attempt (token (matchStr "=")) with
          | some _ => items := items ++ [SVModuleItem.regInit n (← parseExpr)]
          | none => pure ()
          let mut cont := true
          while cont do
            match ← attempt comma with
            | some _ =>
              let n2 ← identifier
              items := items ++ [SVModuleItem.regDecl n2 w none]
              match ← attempt (token (matchStr "=")) with
              | some _ => items := items ++ [SVModuleItem.regInit n2 (← parseExpr)]
              | none => pure ()
            | none => cont := false
          semi; pure (markSigned isSigned items)
      | none => match ← attempt (keyword "integer") with
        | some _ =>
          let items ← parseMultiNames (SVModuleItem.integerDecl ·)
          pure items
        | none => match ← attempt (keyword "localparam") with
          | some _ =>
            let p ← parseParamDecl true; semi; pure [SVModuleItem.paramDecl p]
          | none => match ← attempt (keyword "parameter") with
            | some _ =>
              let p ← parseParamDecl false; semi; pure [SVModuleItem.paramDecl p]
            | none => match ← attempt (keyword "generate") with
              | some _ => parseGenerateBlock
              | none => match ← attempt (keyword "initial") with
                | some _ =>
                  -- Parse initial block — extract $readmemh if present
                  keyword "begin"
                  let mut items : List SVModuleItem := []
                  let mut d : Nat := 1
                  while d > 0 do
                    -- Check for $readmemh("file", mem);
                    match ← attempt (do
                      let _ ← token (matchStr "$readmemh")
                      lparen
                      -- Parse filename string: "filename"
                      let _ ← token (matchStr "\"")
                      let mut filename : List Char := []
                      let mut readingName := true
                      while readingName do
                        let c ← nextChar
                        if c == '"' then readingName := false
                        else filename := filename ++ [c]
                      ws; comma
                      let memName ← identifier
                      rparen; semi
                      pure (String.ofList filename, memName)) with
                    | some (filename, memName) =>
                      items := items ++ [SVModuleItem.readmemh filename memName]
                    | none =>
                      let hitBegin ← attempt (keyword "begin")
                      if hitBegin.isSome then d := d + 1
                      else
                        let hitEnd ← attempt (keyword "end")
                        if hitEnd.isSome then d := d - 1
                        else let _ ← nextChar; pure ()
                  pure items
                | none => match ← attempt (keyword "task") with
                | some _ =>
                  let n ← identifier; semi
                  -- Skip task body until endtask (tasks are not synthesizable)
                  let mut depth : Nat := 1
                  while depth > 0 do
                    match ← attempt (keyword "endtask") with
                    | some _ => depth := depth - 1
                    | none => let _ ← nextChar; pure ()
                  pure [SVModuleItem.taskDecl n []]
                | none =>
                  -- Try module instantiation: moduleName instName ( .port(expr), ... );
                  match ← attempt (do
                    let modName ← identifier
                    -- Parse optional #(.param(val), ...) parameter overrides
                    let mut paramOvr : List (String × SVExpr) := []
                    match ← attempt (token (matchStr "#")) with
                    | some _ =>
                      lparen
                      let mut pcont := true
                      while pcont do
                        match ← attempt (do dot; let pn ← identifier; lparen; let pe ← parseExpr; rparen; pure (pn, pe)) with
                        | some (pn, pe) =>
                          paramOvr := paramOvr ++ [(pn, pe)]
                          match ← attempt comma with | some _ => pure () | none => pcont := false
                        | none => pcont := false
                      rparen
                    | none => pure ()
                    let instName ← identifier
                    lparen
                    let mut conns : List (String × SVExpr) := []
                    let mut cont := true
                    while cont do
                      dot; let pName ← identifier; lparen
                      -- `.port ()` — unconnected output (firtool: `(/* unused */)`
                      -- once comments are skipped); omit the connection.
                      match ← attempt rparen with
                      | some _ => pure ()
                      | none =>
                        let pExpr ← parseExpr; rparen
                        conns := conns ++ [(pName, pExpr)]
                      match ← attempt comma with | some _ => pure () | none => cont := false
                    rparen; semi
                    pure (modName, instName, conns, paramOvr)
                  ) with
                  | some (modName, instName, conns, paramOvr) =>
                    pure [SVModuleItem.instantiation modName instName conns paramOvr]
                  | none =>
                  -- Try always block; on failure, skip balanced begin/end
                  match ← attempt parseAlwaysBlock with
                  | some item => pure [item]
                  | none =>
                    -- Skip past the always block by matching begin/end
                    -- balance, recording what it assigns: lowering fails if
                    -- a skipped block drives a signal that is used.
                    let startPos ← getPos
                    keyword "always"
                    let _ ← attempt (matchStr "_ff")
                    let _ ← attempt (matchStr "_comb")
                    ws
                    let _ ← attempt at_
                    -- Skip sensitivity list
                    match ← attempt lparen with
                    | some _ =>
                      let mut parenDepth : Nat := 1
                      while parenDepth > 0 do
                        match ← attempt rparen with
                        | some _ => parenDepth := parenDepth - 1
                        | none => let _ ← nextChar; pure ()
                    | none =>
                      let _ ← attempt (token (matchStr "*"))
                    -- Skip body by matching begin/end
                    keyword "begin"
                    let mut depth : Nat := 1
                    while depth > 0 do
                      match ← attempt (keyword "begin") with
                      | some _ => depth := depth + 1
                      | none =>
                        match ← attempt (keyword "end") with
                        | some _ => depth := depth - 1
                        | none => let _ ← nextChar; pure ()
                    let st ← get
                    let (targets, bad) := analyzeSkipped st.chars startPos st.pos
                    pure [SVModuleItem.skippedAlways targets bad]

end  -- mutual

-- ============================================================================
-- Top-level module parsing
-- ============================================================================

partial def parseModule : P SVModule := do
  keyword "module"
  let name ← identifier
  -- Optional parameter list: #(parameter ...)
  let params ← match ← attempt (token (matchStr "#")) with
    | some _ =>
      lparen
      let mut ps : List SVParam := []
      let mut cont := true
      while cont do
        keyword "parameter"
        let p ← parseParamDecl false
        ps := ps ++ [p]
        match ← attempt comma with
        | some _ => pure ()
        | none => cont := false
      rparen; pure ps
    | none => pure []
  let ports ← parsePortList
  semi
  let itemGroups ← many parseModuleItems
  let items := itemGroups.toList.flatMap id
  keyword "endmodule"
  pure { name, params, ports, items }

-- ============================================================================
-- Public API
-- ============================================================================

def parse (input : String) : Except String SVDesign :=
  let preprocessed := preprocess input
  Lexer.run (do ws; let modules ← many1 parseModule; pure { modules := modules.toList }) preprocessed

def parseModuleFromString (input : String) : Except String SVModule :=
  let preprocessed := preprocess input
  Lexer.run (do ws; parseModule) preprocessed

end Tools.SVParser.Parser
