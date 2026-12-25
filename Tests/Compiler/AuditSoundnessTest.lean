/-
  Regressions for the review of PR #266:

  * P1: extra memory read/write ports are reachability and inlining roots.
    Before the fix a wire used only as extra-port write data / address / enable
    (or a register feeding such a wire) was pruned and the memory statement
    named an undeclared wire.
  * P2: the simulation equivalence check is a common-clock synchronous model;
    a register clocked by anything but the one top-level clock input is
    unsupported, and a clock/reset contract change is never "equivalent".
  * P2: instance connections are classified by the child's port directions.
-/
import Sparkle.IR.Audit

namespace Sparkle.Tests.Compiler.AuditSoundness

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Audit Sparkle.IR.Optimize

def w8 := HWType.bitVector 8

def memBase (name : String) (wires : List Port) (extraW : List (Expr × Expr × Expr))
    (extraR : List (Expr × String)) (more : List Stmt) : Module :=
  { name := name
    inputs := [⟨"clk", .bit⟩, ⟨"rst", .bit⟩, ⟨"a", .bitVector 4⟩, ⟨"d", w8⟩, ⟨"we", .bit⟩]
    outputs := [⟨"o", w8⟩]
    wires := [⟨"rd", w8⟩] ++ wires
    body := more ++
      [.memory "m" 4 8 "clk" (.ref "a") (.ref "d") (.ref "we") (.ref "a") "rd" false extraW extraR,
       .assign "o" (.ref "d")] }

/-- The reviewer's probe: x feeds two extra write ports as data. -/
def writeData : Module :=
  memBase "extra_w_data" [⟨"x", w8⟩]
    [(.ref "a", .ref "x", .ref "we"), (.ref "a", .ref "x", .ref "we")] []
    [.assign "x" (.op .xor [.ref "d", .const 1 8])]

/-- A deeper cone behind the address, data and enable of two extra write ports
    (shared, so the single-use inliner cannot fold it into one port). -/
def writeCone : Module :=
  memBase "extra_w_cone" [⟨"x", w8⟩, ⟨"y", w8⟩, ⟨"ad", .bitVector 4⟩, ⟨"en", .bit⟩]
    [(.ref "ad", .ref "y", .ref "en"), (.ref "ad", .ref "y", .ref "en")] []
    [.assign "x" (.op .xor [.ref "d", .const 1 8]),
     .assign "y" (.op .add [.ref "x", .const 3 8]),
     .assign "ad" (.op .xor [.ref "a", .const 5 4]),
     .assign "en" (.op .and [.ref "we", .ref "d_lsb"]),
     .assign "d_lsb" (.slice (.ref "d") 0 0)]

def writeConeFix : Module :=
  { writeCone with wires := writeCone.wires ++ [⟨"d_lsb", .bit⟩] }

/-- A wire used only as the address of two extra READ ports; the output shows
    their read data. -/
def readCone : Module :=
  let m := memBase "extra_r_cone" [⟨"ra2", .bitVector 4⟩, ⟨"rd2", w8⟩, ⟨"rd3", w8⟩]
    [] [(.ref "ra2", "rd2"), (.ref "ra2", "rd3")]
    [.assign "ra2" (.op .xor [.ref "a", .const 9 4])]
  { m with body := m.body.map fun
      | .assign "o" _ => .assign "o" (.op .xor [.ref "rd2", .ref "rd3"])
      | s => s }

/-- An extra read port whose read data nobody reads, address behind a wire. -/
def unreadExtraRead : Module :=
  memBase "extra_r_unread" [⟨"ra2", .bitVector 4⟩, ⟨"rd2", w8⟩, ⟨"rd3", w8⟩]
    [] [(.ref "ra2", "rd2"), (.ref "ra2", "rd3")]
    [.assign "ra2" (.op .xor [.ref "a", .const 9 4])]

/-- A register that is live only because it feeds an extra write port. -/
def regFed : Module :=
  memBase "extra_w_reg" [⟨"r", w8⟩, ⟨"x", w8⟩]
    [(.ref "a", .ref "x", .ref "we"), (.ref "a", .ref "x", .ref "we")] []
    [.register "r" "clk" ("rst", .synchronous) (.op .add [.ref "d", .const 1 8]) 0,
     .assign "x" (.op .xor [.ref "r", .const 1 8])]

def regCount (m : Module) : Nat :=
  m.body.filter (fun | .register .. => true | _ => false) |>.length

def memCases : List (String × Module × Nat) :=
  [("extra write data (reviewer probe)", writeData, 0),
   ("extra write addr/data/enable cones", writeConeFix, 0),
   ("extra read address cone", readCone, 0),
   ("unread extra read port", unreadExtraRead, 0),
   ("register feeding an extra write", regFed, 1)]

-- instances ------------------------------------------------------------

def sink : Module :=
  { name := "sink", inputs := [⟨"inputOnly", w8⟩], outputs := [], wires := [], body := [] }
def source : Module :=
  { name := "source", inputs := [], outputs := [⟨"q", w8⟩], wires := []
    body := [.assign "q" (.const 1 8)] }
def top (body : List Stmt) (wires : List Port := []) : Module :=
  { name := "top", inputs := [], outputs := [⟨"o", w8⟩], wires := wires, body := body }
def design (m : Module) : Design := { topModule := "top", modules := [m, sink, source] }

def clockM (clk : String) (kind : ResetKind := .synchronous) : Module :=
  { name := "clock_change"
    inputs := [⟨"clk", .bit⟩, ⟨"rst", .bit⟩, ⟨"a", w8⟩]
    outputs := [⟨"o", w8⟩]
    wires := [⟨"off", .bit⟩]
    body := [.assign "off" (.const 0 1), .register "o" clk ("rst", kind) (.ref "a") 0] }

def isEq : EqResult → Bool | .equal .. => true | _ => false
def isMismatch : EqResult → Bool | .mismatch _ => true | _ => false
def isSkipped : EqResult → Bool | .skipped _ => true | _ => false

def main : IO UInt32 := do
  let mut ok := true
  let mut check := fun (b : Bool) (msg : String) => do
    IO.println s!"  {if b then "✓" else "✗"} {msg}"
    return b
  IO.println "=== extra memory ports are roots ==="
  for (nm, m, regs) in memCases do
    let pre := wellFormed m
    let o := optimizeModule m
    let post := wellFormed o
    ok := (← check (pre.isEmpty && post.isEmpty && regCount o == regs)
      s!"{nm}: input {pre.length} violations, optimized {post.take 2}, registers {regCount o}/{regs}") && ok
    -- the per-phase check passes as well
    ok := (← check (match optimizeChecked m with | .ok _ => true | .error e => (dbgTrace e fun _ => false))
      s!"{nm}: every phase well-formed") && ok
  IO.println "=== clock/reset contract of the equivalence check ==="
  let r1 := checkEquivalent (clockM "clk") (clockM "off")
  ok := (← check (isMismatch r1) s!"clk vs constant-zero clock: {r1.render}") && ok
  let r2 := checkEquivalent (clockM "off") (clockM "off")
  ok := (← check (isSkipped r2) s!"both clocked by a constant wire: {r2.render}") && ok
  let r3 := checkEquivalent (clockM "clk") (clockM "clk")
  ok := (← check (isEq r3) s!"control, same clock input: {r3.render}") && ok
  let r4 := checkEquivalent (clockM "clk" .asynchronous) (clockM "clk" .asynchronous)
  ok := (← check (isSkipped r4) s!"asynchronous reset: {r4.render}") && ok
  let r5 := checkEquivalent (clockM "clk") (clockM "clk" .asynchronous)
  ok := (← check (isMismatch r5) s!"reset kind changed: {r5.render}") && ok
  let two : Module := { clockM "clk" with
    inputs := (clockM "clk").inputs ++ [⟨"clk2", .bit⟩]
    outputs := [⟨"o", w8⟩, ⟨"p", w8⟩]
    body := (clockM "clk").body ++ [.register "p" "clk2" ("rst", .synchronous) (.ref "a") 0] }
  let r6 := checkEquivalent two two
  ok := (← check (isSkipped r6) s!"two clock inputs: {r6.render}") && ok
  IO.println "=== instance connections use child port directions ==="
  -- reviewer probe: output only connected to a child INPUT
  let probe := top [.inst "sink" "u" [("inputOnly", .ref "o")]]
  let e1 := wellFormed probe (some (design probe))
  ok := (← check (e1.any (·.endsWith "output `o` has no driver")) s!"output only on a child input is undriven: {e1}") && ok
  let e1' := wellFormed probe
  ok := (← check (e1'.any isPartial) s!"without a design: reported partial: {e1'}") && ok
  -- control: a child output drives o
  let good := top [.inst "source" "u" [("q", .ref "o")]]
  let e2 := wellFormed good (some (design good))
  ok := (← check e2.isEmpty s!"child output drives o: {e2}") && ok
  -- two child outputs on one name
  let dup := top [.inst "source" "u1" [("q", .ref "o")], .inst "source" "u2" [("q", .ref "o")]]
  let e3 := wellFormed dup (some (design dup))
  ok := (← check (e3.any (·.endsWith "`o` has 2 drivers")) s!"two child outputs on one name: {e3}") && ok
  -- child output into a wire that is read: fine; wire read but fed only to a child input: undriven
  let chain := top [.inst "source" "u" [("q", .ref "t")], .inst "sink" "s" [("inputOnly", .ref "t")],
                    .assign "o" (.ref "t")] [⟨"t", w8⟩]
  let e4 := wellFormed chain (some (design chain))
  ok := (← check e4.isEmpty s!"source -> wire -> sink and output: {e4}") && ok
  let undr := top [.inst "sink" "s" [("inputOnly", .ref "t")], .assign "o" (.ref "t")] [⟨"t", w8⟩]
  let e5 := wellFormed undr (some (design undr))
  ok := (← check (e5.any (·.endsWith "`t` is read but has no driver")) s!"wire only on a child input is undriven: {e5}") && ok
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.Compiler.AuditSoundness
