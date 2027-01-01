/-
  Experimental C-like front end, part 1: lexer, untyped AST and parser.

  The language is described in notes/seq/c-like-frontend-design.md.  It looks
  like a small part of C but is not C: there are no integer promotions, and
  only fixed-width unsigned variables, assignment, `if`, `while` and a final
  `return` exist.  Everything else is refused with a message naming it.
-/

namespace Sparkle.CLike

/-! ### Tokens -/

inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | ty (w : Nat)          -- `uintN_t`, N ∈ {8, 16, 32, 64}
  | kw (s : String)       -- `if`, `else`, `while`, `return`
  | sym (s : String)
  deriving Repr, BEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"identifier `{s}`"
  | .num n => s!"number {n}"
  | .ty w => s!"`uint{w}_t`"
  | .kw s => s!"`{s}`"
  | .sym s => s!"`{s}`"

/-- Keywords of C that the language does not have. -/
def refusedWords : List String :=
  ["for", "do", "switch", "case", "default", "break", "continue", "goto", "struct", "union",
   "enum", "typedef", "int", "char", "short", "long", "unsigned", "signed", "float", "double",
   "void", "bool", "_Bool", "const", "volatile", "static", "extern", "sizeof"]

/-- Symbols tried longest first.  The refused ones lex so that the error names them. -/
def symbols : List String :=
  ["<<=", ">>=", "==", "!=", "<=", ">=", "<<", ">>", "&&", "||", "++", "--", "+=", "-=", "*=", "/=",
   "%=", "&=", "|=", "^=", "->",
   "(", ")", "{", "}", ";", ",", "=", "<", ">", "+", "-", "*", "/", "%", "&", "|", "^", "~", "!",
   "[", "]", "?", ":", "."]

def refusedSymbols : List (String × String) :=
  [("++", "`++` (write `x = x + 1;`)"), ("--", "`--` (write `x = x - 1;`)"),
   ("+=", "compound assignment `+=`"), ("-=", "compound assignment `-=`"),
   ("*=", "compound assignment `*=`"), ("/=", "compound assignment `/=`"),
   ("%=", "compound assignment `%=`"), ("&=", "compound assignment `&=`"),
   ("|=", "compound assignment `|=`"), ("^=", "compound assignment `^=`"),
   ("<<=", "compound assignment `<<=`"), (">>=", "compound assignment `>>=`"),
   ("/", "division `/`"), ("%", "remainder `%`"), ("[", "arrays (`[`)"), ("]", "arrays (`]`)"),
   ("?", "the conditional operator `?:`"), (":", "`:`"), (".", "`.` (structures)"),
   ("->", "`->` (pointers)")]

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `uintN_t` → `some N` -/
def uintWidth? (s : String) : Option Nat :=
  if s.startsWith "uint" && s.endsWith "_t" then
    ((s.drop 4).dropEnd 2).toString.toNat?
  else none

partial def lex (src : String) : Except String (Array Tok) :=
  go src.toList #[]
where
  go : List Char → Array Tok → Except String (Array Tok)
  | [], acc => .ok acc
  | c :: cs, acc =>
    if c.isWhitespace then go cs acc
    else if c == '/' && cs.head? == some '/' then
      go (cs.dropWhile (· != '\n')) acc
    else if c == '/' && cs.head? == some '*' then
      skipBlock (cs.drop 1) acc
    else if c == '#' then .error "preprocessor lines (`#`) are not supported"
    else if c.isDigit then
      if c == '0' && (cs.head? == some 'x' || cs.head? == some 'X') then
        let ds := (cs.drop 1).takeWhile (fun d => d.isDigit || ('a' ≤ d.toLower && d.toLower ≤ 'f'))
        if ds.isEmpty then .error "hex literal without digits" else
        let v := ds.foldl (fun a d =>
          a * 16 + (if d.isDigit then d.toNat - '0'.toNat else d.toLower.toNat - 'a'.toNat + 10)) 0
        let rest := (cs.drop 1).drop ds.length
        match rest.head? with
        | some d => if isIdChar d then .error s!"literal suffixes are not supported (`{d}`)"
                    else go rest (acc.push (.num v))
        | none => go rest (acc.push (.num v))
      else
        let ds := (c :: cs).takeWhile Char.isDigit
        let rest := (c :: cs).drop ds.length
        let v := ds.foldl (fun a d => a * 10 + (d.toNat - '0'.toNat)) 0
        match rest.head? with
        | some d => if isIdChar d then .error s!"literal suffixes are not supported (`{d}`)"
                    else go rest (acc.push (.num v))
        | none => go rest (acc.push (.num v))
    else if isIdStart c then
      let w := (c :: cs).takeWhile isIdChar
      let s := String.ofList w
      let rest := (c :: cs).drop w.length
      if let some n := uintWidth? s then
        if n == 8 || n == 16 || n == 32 || n == 64 then go rest (acc.push (.ty n))
        else .error s!"type `{s}` is not supported (only uint8_t, uint16_t, uint32_t, uint64_t)"
      else if s == "if" || s == "else" || s == "while" || s == "return" then
        go rest (acc.push (.kw s))
      else if refusedWords.contains s then
        .error s!"`{s}` is not supported in this C-like language"
      else go rest (acc.push (.ident s))
    else
      let s := String.ofList (c :: cs)
      match symbols.find? (fun sym => s.startsWith sym) with
      | some sym =>
        match refusedSymbols.lookup sym with
        | some what => .error s!"{what} is not supported in this C-like language"
        | none => go ((c :: cs).drop sym.length) (acc.push (.sym sym))
      | none => .error s!"unexpected character `{c}`"
  skipBlock : List Char → Array Tok → Except String (Array Tok)
  | '*' :: '/' :: cs, acc => go cs acc
  | _ :: cs, acc => skipBlock cs acc
  | [], _ => .error "unterminated comment"

/-! ### Untyped AST -/

/-- Binary operators of the unified expression grammar (values and conditions). -/
inductive BinOp where
  | add | sub | mul | and | or | xor | shl | shr
  | lt | le | gt | ge | eq | ne
  | land | lor
  deriving Repr, BEq, Inhabited

def BinOp.show : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .and => "&" | .or => "|" | .xor => "^"
  | .shl => "<<" | .shr => ">>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .eq => "==" | .ne => "!=" | .land => "&&" | .lor => "||"

/-- An expression as parsed; values and conditions are separated by the checker. -/
inductive Raw where
  | lit (n : Nat)
  | var (x : String)
  | cast (w : Nat) (e : Raw)
  | bnot (e : Raw)                 -- `~`
  | lnot (e : Raw)                 -- `!`
  | bin (op : BinOp) (a b : Raw)
  deriving Repr, BEq, Inhabited

inductive PStmt where
  | decl (w : Nat) (x : String) (e : Raw)
  | assign (x : String) (e : Raw)
  | ite (c : Raw) (t e : List PStmt)
  | while (c : Raw) (body : List PStmt)
  | ret (e : Raw)
  deriving Repr, Inhabited

structure PFunc where
  name : String
  retW : Nat
  params : List (String × Nat)
  body : List PStmt
  deriving Repr, Inhabited

/-! ### Parser (recursive descent over the token array) -/

abbrev P := StateT Nat (Except String)

def peekAt (ts : Array Tok) : P (Option Tok) := do return ts[← get]?
def advance : P Unit := modify (· + 1)

def expectSym (ts : Array Tok) (s : String) : P Unit := do
  match ← peekAt ts with
  | some (.sym s') => if s == s' then advance else throw s!"expected `{s}`, found `{s'}`"
  | some t => throw s!"expected `{s}`, found {t.show}"
  | none => throw s!"expected `{s}`, found the end of the source"

def isSym (ts : Array Tok) (s : String) : P Bool := do
  match ← peekAt ts with
  | some (.sym s') => return s == s'
  | _ => return false

def ident (ts : Array Tok) : P String := do
  match ← peekAt ts with
  | some (.ident s) => advance; return s
  | some t => throw s!"expected an identifier, found {t.show}"
  | none => throw "expected an identifier, found the end of the source"

/-- Binary operator levels, loosest first (C precedence). -/
def levels : List (List (String × BinOp)) :=
  [[("||", .lor)], [("&&", .land)], [("|", .or)], [("^", .xor)], [("&", .and)],
   [("==", .eq), ("!=", .ne)], [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)],
   [("<<", .shl), (">>", .shr)], [("+", .add), ("-", .sub)], [("*", .mul)]]

mutual
partial def parseUnary (ts : Array Tok) : P Raw := do
  match ← peekAt ts with
  | some (.sym "~") => advance; return .bnot (← parseUnary ts)
  | some (.sym "!") => advance; return .lnot (← parseUnary ts)
  | some (.sym "-") => throw "unary `-` is not supported (values are unsigned)"
  | some (.sym "*") => throw "pointers (`*`) are not supported"
  | some (.sym "&") => throw "pointers (`&`) are not supported"
  | some (.sym "(") =>
    advance
    match ← peekAt ts with
    | some (.ty w) =>
      advance; expectSym ts ")"
      return .cast w (← parseUnary ts)
    | _ =>
      let e ← parseBin ts levels
      expectSym ts ")"
      return e
  | some (.num n) => advance; return .lit n
  | some (.ident x) =>
    advance
    if ← isSym ts "(" then throw s!"function calls are not supported (`{x}(…)`)"
    if ← isSym ts "=" then throw "assignment inside an expression is not supported"
    return .var x
  | some t => throw s!"expected an expression, found {t.show}"
  | none => throw "expected an expression, found the end of the source"

partial def parseBin (ts : Array Tok) : List (List (String × BinOp)) → P Raw
  | [] => parseUnary ts
  | ops :: rest => do
    let mut lhs ← parseBin ts rest
    repeat
      match ← peekAt ts with
      | some (.sym s) =>
        match ops.lookup s with
        | some op => advance; lhs := .bin op lhs (← parseBin ts rest)
        | none => break
      | _ => break
    return lhs
end

def parseExpr (ts : Array Tok) : P Raw := do
  let e ← parseBin ts levels
  if ← isSym ts "," then throw "the comma operator is not supported"
  return e

mutual
partial def parseBlock (ts : Array Tok) : P (List PStmt) := do
  expectSym ts "{"
  let mut out := #[]
  repeat
    if ← isSym ts "}" then advance; break
    if (← peekAt ts).isNone then throw "expected `}`, found the end of the source"
    out := out.push (← parseStmt ts)
  return out.toList

partial def parseStmt (ts : Array Tok) : P PStmt := do
  match ← peekAt ts with
  | some (.ty w) =>
    advance
    if ← isSym ts "*" then throw "pointers (`*`) are not supported"
    let x ← ident ts
    if ← isSym ts "[" then throw "arrays are not supported"
    if ← isSym ts ";" then throw s!"declaration of `{x}` without an initializer (write `uint{w}_t {x} = …;`)"
    expectSym ts "="
    let e ← parseExpr ts
    expectSym ts ";"
    return .decl w x e
  | some (.ident x) =>
    advance
    if ← isSym ts "(" then throw s!"function calls are not supported (`{x}(…)`)"
    expectSym ts "="
    let e ← parseExpr ts
    expectSym ts ";"
    return .assign x e
  | some (.kw "if") =>
    advance; expectSym ts "("
    let c ← parseExpr ts
    expectSym ts ")"
    unless ← isSym ts "{" do throw "the body of `if` must be a block `{ … }`"
    let t ← parseBlock ts
    match ← peekAt ts with
    | some (.kw "else") =>
      advance
      unless ← isSym ts "{" do throw "the body of `else` must be a block `{ … }` (write `else { if … }`)"
      return .ite c t (← parseBlock ts)
    | _ => return .ite c t []
  | some (.kw "while") =>
    advance; expectSym ts "("
    let c ← parseExpr ts
    expectSym ts ")"
    unless ← isSym ts "{" do throw "the body of `while` must be a block `{ … }`"
    let b ← parseBlock ts
    if b.isEmpty then throw "a `while` with an empty body is not supported"
    return .while c b
  | some (.kw "return") =>
    advance
    let e ← parseExpr ts
    expectSym ts ";"
    return .ret e
  | some (.kw "else") => throw "`else` without `if`"
  | some (.sym ";") => throw "empty statements (`;`) are not supported"
  | some (.sym "{") => throw "a block without `if`/`while` is not supported"
  | some t => throw s!"expected a statement, found {t.show}"
  | none => throw "expected a statement, found the end of the source"
end

def parseFunc (ts : Array Tok) : P PFunc := do
  let retW ← match ← peekAt ts with
    | some (.ty w) => advance; pure w
    | some t => throw s!"expected the return type `uintN_t`, found {t.show}"
    | none => throw "empty source"
  let name ← ident ts
  expectSym ts "("
  let mut ps := #[]
  unless ← isSym ts ")" do
    repeat
      match ← peekAt ts with
      | some (.ty w) =>
        advance
        if ← isSym ts "*" then throw "pointers (`*`) are not supported"
        let x ← ident ts
        if ← isSym ts "[" then throw "arrays are not supported"
        ps := ps.push (x, w)
      | some t => throw s!"expected a parameter type `uintN_t`, found {t.show}"
      | none => throw "expected a parameter, found the end of the source"
      if ← isSym ts "," then advance else break
  expectSym ts ")"
  let body ← parseBlock ts
  if let some t ← peekAt ts then
    throw s!"only one function per source; found {t.show} after it"
  return { name, retW, params := ps.toList, body }

def parse (src : String) : Except String PFunc := do
  let ts ← lex src
  let (f, _) ← (parseFunc ts).run 0
  return f

end Sparkle.CLike
