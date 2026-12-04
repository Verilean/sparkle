/-
  Reset-kind controls for the SystemVerilog parser (notes/ved/VED-RESET-PARSER.md).

  The parser keeps the whole sensitivity list; lowering classifies it ONCE into
  (clock, reset kind).  Every accepted and every refused case of the note's
  Controls section is listed here.  Refused cases check the message, accepted
  cases check parse, lower and the kind.
-/

import Tools.SVParser
import Sparkle.Backend.Verilog

open Tools.SVParser.AST
open Tools.SVParser.Parser
open Tools.SVParser.Lower
open Sparkle.IR.AST
open Sparkle.IR.Type

namespace Tests.SVParser.ResetKindCheck

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- One module: header, a body line for the always block (`alw`), footer. -/
def modSrc (alw : String) (extraDecls : String := "") : String :=
s!"module m (
    input clk,
    input rst,
    input rst_n,
    input wake,
    input [7:0] d,
    output [7:0] q
);
    reg [7:0] r;
    {extraDecls}
    assign q = r;
{alw}
endmodule
"

def regAlways (sens : String) (cond : String) : String :=
s!"    always @({sens}) begin
        if ({cond}) r <= 8'd0;
        else r <= d;
    end"

def lowerSrc (src : String) : Except String Module := do
  let m ← parseModuleFromString src
  lowerModule m

/-- (register, clock, reset signal, kind) of every register in the lowered body. -/
def regs (m : Module) : List (String × String × String × ResetKind) :=
  m.body.filterMap fun s => match s with
    | .register n c (r, k) _ _ => some (n, c, r, k)
    | _ => none

def kindEq : ResetKind → ResetKind → Bool
  | .synchronous, .synchronous => true
  | .asynchronous, .asynchronous => true
  | _, _ => false

/-- Accepted: exactly one register `r` with the given clock, reset signal, kind. -/
def accepts (name src clk rst : String) (kind : ResetKind) : IO Bool := do
  match lowerSrc src with
  | .error e => IO.eprintln s!"FAIL {name}: refused: {e}"; pure false
  | .ok m =>
    match regs m with
    | [(_, c, r, k)] =>
      if c == clk && r == rst && kindEq k kind then pure true
      else IO.eprintln s!"FAIL {name}: got clock {c} reset {r} kind {repr k}"; pure false
    | l => IO.eprintln s!"FAIL {name}: {l.length} registers"; pure false

/-- Refused: lowering fails and the message contains every fragment. -/
def refuses (name src : String) (frags : List String) : IO Bool := do
  match lowerSrc src with
  | .ok _ => IO.eprintln s!"FAIL {name}: accepted, expected refusal"; pure false
  | .error e =>
    if frags.all (has e ·) then pure true
    else IO.eprintln s!"FAIL {name}: message lacks {frags}: {e}"; pure false

def check (name : String) (ok : Bool) : IO Bool := do
  unless ok do IO.eprintln s!"FAIL {name}"
  pure ok

def memSrc (sens : String) : String :=
modSrc s!"    always @({sens}) begin
        if (rst) cnt <= 8'd0;
        else if (wr) mem[a] <= d;
    end" "reg [7:0] cnt; reg [7:0] mem [0:15]; wire wr = d[0]; wire [3:0] a = d[7:4];"

def memReadSrc (sens : String) : String :=
modSrc s!"    always @({sens}) begin
        rd <= mem[a];
        if (rst) cnt <= 8'd0;
        else cnt <= d;
    end" "reg [7:0] cnt; reg [7:0] rd; reg [7:0] mem [0:15]; wire [3:0] a = d[7:4];"

def parsedSens (src : String) : Option (List (List SVSensitivity)) :=
  match parseModuleFromString src with
  | .ok m => some (m.items.filterMap fun it => match it with
      | .alwaysBlock s _ => some s
      | _ => none)
  | .error _ => none

def main : IO UInt32 := do
  let mut results : Array Bool := #[]
  -- ---------------- parse: every edge kept, both separators ----------------
  results := results.push (← check "parse or-list"
    (parsedSens (modSrc (regAlways "posedge clk or posedge rst" "rst"))
      == some [[.posedge "clk", .posedge "rst"]]))
  results := results.push (← check "parse comma-list"
    (parsedSens (modSrc (regAlways "posedge clk, posedge rst" "rst"))
      == some [[.posedge "clk", .posedge "rst"]]))
  results := results.push (← check "parse sync list"
    (parsedSens (modSrc (regAlways "posedge clk" "rst"))
      == some [[.posedge "clk"]]))
  results := results.push (← check "parse three edges kept"
    (parsedSens (modSrc (regAlways "posedge clk or posedge rst or negedge wake" "rst"))
      == some [[.posedge "clk", .posedge "rst", .negedge "wake"]]))
  results := results.push (← check "parse star"
    (parsedSens (modSrc "    always @* begin r = d; end") == some [[.star]]))
  -- ---------------- accepted ----------------
  results := results.push (← accepts "sync active-high"
    (modSrc (regAlways "posedge clk" "rst")) "clk" "rst" .synchronous)
  results := results.push (← accepts "sync active-low"
    (modSrc (regAlways "posedge clk" "!rst_n")) "clk" "_rst_rst_n_inv" .synchronous)
  results := results.push (← accepts "async active-high"
    (modSrc (regAlways "posedge clk or posedge rst" "rst")) "clk" "rst" .asynchronous)
  results := results.push (← accepts "async active-high, comma"
    (modSrc (regAlways "posedge clk, posedge rst" "rst")) "clk" "rst" .asynchronous)
  results := results.push (← accepts "async active-low (checked against rst_n)"
    (modSrc (regAlways "posedge clk or negedge rst_n" "!rst_n")) "clk" "_rst_rst_n_inv" .asynchronous)
  results := results.push (← accepts "async active-low, ~"
    (modSrc (regAlways "posedge clk or negedge rst_n" "~rst_n")) "clk" "_rst_rst_n_inv" .asynchronous)
  results := results.push (← accepts "reversed order"
    (modSrc (regAlways "posedge rst or posedge clk" "rst")) "clk" "rst" .asynchronous)
  results := results.push (← accepts "duplicate clock edge normalised"
    (modSrc (regAlways "posedge clk or posedge clk" "rst")) "clk" "rst" .synchronous)
  results := results.push (← accepts "duplicate clock + reset edge normalised"
    (modSrc (regAlways "posedge clk or posedge rst or posedge clk" "rst")) "clk" "rst" .asynchronous)
  results := results.push (← accepts "no reset"
    (modSrc "    always @(posedge clk) begin\n        r <= d;\n    end") "clk" "_no_rst" .synchronous)
  -- memory write in a synchronous block is fine
  results := results.push (← check "memory write in a sync block"
    (match lowerSrc (memSrc "posedge clk") with
     | .ok m => m.body.any (fun s => match s with | .memory .. => true | _ => false)
     | .error _ => false))
  -- ---------------- refused, message checked ----------------
  results := results.push (← refuses "three edges"
    (modSrc (regAlways "posedge clk or posedge rst or posedge wake" "rst"))
    ["more than two events", "posedge wake"])
  results := results.push (← refuses "both polarities of rst"
    (modSrc (regAlways "posedge clk or posedge rst or negedge rst" "rst"))
    ["both polarities", "rst"])
  results := results.push (← refuses "two edges, no reset detected"
    (modSrc "    always @(posedge clk or posedge wake) begin\n        r <= d;\n    end")
    ["posedge clk", "posedge wake", "no reset check"])
  results := results.push (← refuses "edge on an unrelated signal"
    (modSrc (regAlways "posedge clk or posedge wake" "rst"))
    ["posedge clk", "posedge wake", "neither is the detected reset 'rst'"])
  results := results.push (← refuses "mismatched polarity (negedge rst, if (rst))"
    (modSrc (regAlways "posedge clk or negedge rst" "rst"))
    ["negedge rst", "disagrees", "active-high"])
  results := results.push (← refuses "mismatched polarity (posedge rst_n, if (!rst_n))"
    (modSrc (regAlways "posedge clk or posedge rst_n" "!rst_n"))
    ["posedge rst_n", "disagrees", "active-low"])
  results := results.push (← refuses "negedge clock"
    (modSrc (regAlways "negedge clk" "rst"))
    ["negedge clk", "rising-edge"])
  results := results.push (← refuses "negedge clock with async reset"
    (modSrc (regAlways "negedge clk or posedge rst" "rst"))
    ["negedge clk", "rising-edge"])
  results := results.push (← refuses "star mixed with an edge"
    (modSrc (regAlways " * or posedge clk" "rst"))
    ["'*'", "mixed"])
  results := results.push (← refuses "edge mixed with star"
    (modSrc (regAlways "posedge clk or *" "rst"))
    ["'*'", "mixed"])
  results := results.push (← refuses "clock and reset share a name"
    (modSrc (regAlways "posedge rst" "rst"))
    ["share the name 'rst'"])
  results := results.push (← refuses "clock and reset share a name, duplicated"
    (modSrc (regAlways "posedge rst or posedge rst" "rst"))
    ["share the name 'rst'"])
  results := results.push (← refuses "memory write block with an async reset edge"
    (memSrc "posedge clk or posedge rst")
    ["memory 'mem'", "asynchronous reset event", "posedge rst"])
  results := results.push (← refuses "memory write block with an extra (third) edge"
    (memSrc "posedge clk or posedge rst or posedge wake")
    ["more than two events", "posedge wake"])
  results := results.push (← refuses "memory read block with an async reset edge"
    (memReadSrc "posedge clk or posedge rst")
    ["memory 'mem'", "asynchronous reset event"])
  results := results.push (← check "memory read in a sync block"
    (match lowerSrc (memReadSrc "posedge clk") with
     | .ok m => m.body.any (fun s => match s with | .memory .. => true | _ => false)
     | .error _ => false))
  -- ---------------- round trip: the kinds parse to different trees ----------------
  let ok := results.all id
  IO.println s!"reset-kind check: {results.filter id |>.size}/{results.size} ok"
  pure (if ok then 0 else 1)

end Tests.SVParser.ResetKindCheck

def main : IO UInt32 := Tests.SVParser.ResetKindCheck.main
