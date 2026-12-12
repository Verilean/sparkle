/-
  VerilatorSimTest — the Verilator backend (`X.Sim.loadVerilator`, emitted
  by `#sim`) must load and agree with the JIT cycle by cycle.

  The design is namespaced (its Lean name has dots, so the Verilog top and
  ports are sanitized), has a registered 8-bit accumulator with an enable
  (outputs are compared in the same cycle on both backends: `read` after
  `step` shows the values before the clock edge), a 72-bit input, and a
  72-bit registered output.  `#sim` packs the pair into one 80-bit output
  port, `{acc, wr}` (acc in bits 79..72), read as ⌈80/32⌉ = 3 slots.

  Before the repair the backend could not be used at all: no `.so` was
  produced, the loader looks up `jit_vtable` which the wrapper did not
  export, dotted names failed, and wide ports did not compile.

  Both backends are also compared with a small Nat model (registers read
  before their update), so an error the two backends share is caught.

  Raw drives (`RawPorts`, a hand-written SystemVerilog module): through
  the raw JIT API a 1-bit port gets 2, a 5-bit port 0x3f and the last word
  of a 72-bit port 0xffffffff; the wrapper must mask each to its width.
  The `.sv` path and the build directory are relative, and the directory
  is built twice (reuse).

  Exit 0 on success.  Without `verilator` on PATH the test is skipped
  (exit 0) unless `REQUIRE_VERILATOR=1`, which CI sets.
  Run:  lake exe verilator-sim-test
-/

import Sparkle
import Sparkle.Core.JIT
import Sparkle.Core.SimVerilator

open Sparkle.Core.Domain
open Sparkle.Core.Signal

namespace Sparkle.Tests.VerilatorSim

abbrev D := defaultDomain

def vtop (en : Signal D Bool) (a : Signal D (BitVec 8)) (w : Signal D (BitVec 72)) :
    Signal D (BitVec 8 × BitVec 72) :=
  let acc := Signal.loop fun acc => Signal.register 0#8 (Signal.mux en (acc + a) acc)
  let wr := Signal.register 0#72 (w + w)
  bundle2 acc wr

#sim vtop

/-- Inputs per cycle: (en, a, w). -/
def stimulus : List (Bool × Nat × Nat) :=
  [(true, 3, 0), (true, 5, 2 ^ 70 + 7), (false, 9, 2 ^ 71 + 2 ^ 64 + 1),
   (true, 200, 2 ^ 72 - 1), (true, 100, 0x123456789ABCDEF012), (false, 1, 5),
   (true, 255, 2 ^ 65), (true, 1, 2 ^ 63)]

/-- Nat model of `vtop`: outputs after step k are the registers before the
    k-th update.  Slots of the packed 80-bit port `{acc, wr}`, low word first. -/
def model : List (List Nat) := Id.run do
  let mut acc := 0; let mut wr := 0
  let mut out : List (List Nat) := []
  for (en, a, w) in stimulus do
    let v := acc * 2 ^ 72 + wr
    out := out ++ [[v % 2 ^ 32, (v / 2 ^ 32) % 2 ^ 32, v / 2 ^ 64]]
    if en then acc := (acc + a) % 256
    wr := (w + w) % 2 ^ 72
  return out

def rawSv : String :=
  "module RawPorts(input clk, input rst, input en, input [4:0] b, input [71:0] w,\n" ++
  "                output [4:0] ob, output [71:0] ow, output oen);\n" ++
  "  reg [4:0] rb; reg [71:0] rw; reg ren;\n" ++
  "  always @(posedge clk) begin\n" ++
  "    if (rst) begin rb <= 5'd0; rw <= 72'd0; ren <= 1'b0; end\n" ++
  "    else begin rb <= b; rw <= w; ren <= en; end\n" ++
  "  end\n" ++
  "  assign ob = rb; assign ow = rw; assign oen = ren;\n" ++
  "endmodule\n"

open Sparkle.Core.JIT in
/-- Drive `RawPorts` with dirty raw values from a relative directory; the
    outputs one step later must be the masked values. -/
def rawRun : IO Bool := do
  let dir := ".lake/build/verilator-sim-test"
  IO.FS.createDirAll dir
  let sv := s!"{dir}/RawPorts.sv"
  IO.FS.writeFile sv rawSv
  let ins : List Sparkle.Core.Sim.Verilator.PortSpec :=
    [{ name := "en", width := 1 }, { name := "b", width := 5 }, { name := "w", width := 72 }]
  let outs : List Sparkle.Core.Sim.Verilator.PortSpec :=
    [{ name := "ob", width := 5 }, { name := "ow", width := 72 }, { name := "oen", width := 1 }]
  let mut ok := true
  -- build 0: absolute build directory (checks only the masking);
  -- builds 1 and 2: the same relative directory, the second a reuse
  let absDir := (← IO.FS.realPath dir).toString
  for (pass, objDir) in [(0, s!"{absDir}/obj-abs"), (1, s!"{dir}/obj"), (2, s!"{dir}/obj")] do
    let r ← (Sparkle.Core.Sim.Verilator.of sv "RawPorts" ins outs (objDir := objDir)).toBaseIO
    match r with
    | .error e =>
      ok := false
      IO.println s!"  FAIL build {pass} ({objDir}): {(toString e).take 200}"
    | .ok sim =>
      let h := sim.handle
      JIT.reset h
      -- input slots: en 0, b 1, w 2..4 (low word first)
      let drive (en b w0 w1 w2 : UInt64) : IO Unit := do
        JIT.setInput h 0 en; JIT.setInput h 1 b
        JIT.setInput h 2 w0; JIT.setInput h 3 w1; JIT.setInput h 4 w2
        JIT.evalTick h
      drive 2 0x3f 0xffffffff 0xffffffff 0xffffffff
      drive 0 0 0 0 0
      -- output slots: ob 0, ow 1..3, oen 4; read = registers before this edge
      let mut got : List Nat := []
      for i in [:5] do
        got := got ++ [(← JIT.getOutput h i.toUInt32).toNat]
      let want := [0x1f, 0xffffffff, 0xffffffff, 0xff, 0]
      if got != want then
        ok := false
        IO.println s!"  FAIL raw drive (build {pass}): got {got} want {want}"
      JIT.destroy h
  IO.println s!"{if ok then "ok  " else "FAIL"} raw drives masked to port width, relative build directory reused"
  return ok

end Sparkle.Tests.VerilatorSim

open Sparkle.Tests.VerilatorSim in
def main : IO UInt32 := do
  let found ← (do
      let r ← IO.Process.output { cmd := "which", args := #["verilator"] }
      pure (r.exitCode == 0)) <|> pure false
  if !found then
    if (← IO.getEnv "REQUIRE_VERILATOR") == some "1" then
      IO.println "FAIL verilator not found and REQUIRE_VERILATOR=1"
      return 1
    IO.println "SKIP verilator not found"
    return 0
  let j ← vtop.Sim.load
  let v ← vtop.Sim.loadVerilator
  let vs : vtop.Sim.Simulator := { handle := v.handle }
  Sparkle.Core.Sim.Sim.reset j
  Sparkle.Core.Sim.Sim.reset vs
  let mut ok := true
  let mut n := 0
  for (en, a, w) in stimulus do
    let inp : vtop.Sim.SimInput := default
    let inp := { inp with _gen_en := if en then 1#1 else 0#1, _gen_a := BitVec.ofNat 8 a,
                          _gen_w := BitVec.ofNat 72 w }
    Sparkle.Core.Sim.Sim.step j inp
    Sparkle.Core.Sim.Sim.step vs inp
    -- compare the raw output slots of the packed 80-bit port
    let mut gj : List Nat := []
    let mut gv : List Nat := []
    for i in [:3] do
      gj := gj ++ [(← Sparkle.Core.JIT.JIT.getOutput j.handle i.toUInt32).toNat]
      gv := gv ++ [(← Sparkle.Core.JIT.JIT.getOutput v.handle i.toUInt32).toNat]
    let want := model[n]!
    if gj != want || gv != want then
      ok := false
      IO.println s!"  FAIL cycle {n}: jit {gj} verilator {gv} model {want}"
    n := n + 1
  Sparkle.Core.Sim.Sim.destroy j
  Sparkle.Core.Sim.Sim.destroy vs
  IO.println s!"{if ok then "ok  " else "FAIL"} verilator == jit == model: {stimulus.length} cycles"
  let raw ← rawRun
  return if ok && raw then 0 else 1
