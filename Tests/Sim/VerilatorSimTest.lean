/-
  VerilatorSimTest — the Verilator backend (`X.Sim.loadVerilator`, emitted
  by `#sim`) must load and agree with the JIT cycle by cycle.

  The design is namespaced (its Lean name has dots, so the Verilog top and
  ports are sanitized), has a registered 8-bit accumulator with an enable
  (outputs are compared in the same cycle on both backends: `read` after
  `step` shows the values before the clock edge), a 72-bit input, and a
  72-bit registered output (wider than 64 bits: ⌈72/32⌉ = 3 slots on both
  sides).

  Before the repair the backend could not be used at all: no `.so` was
  produced, the loader looks up `jit_vtable` which the wrapper did not
  export, dotted names failed, and wide ports did not compile.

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
    -- compare the raw output slots: acc (1 slot) and wr (72 bits: 3 slots)
    let mut gj : List Nat := []
    let mut gv : List Nat := []
    for i in [:4] do
      gj := gj ++ [(← Sparkle.Core.JIT.JIT.getOutput j.handle i.toUInt32).toNat]
      gv := gv ++ [(← Sparkle.Core.JIT.JIT.getOutput v.handle i.toUInt32).toNat]
    if gj != gv then
      ok := false
      IO.println s!"  FAIL cycle {n}: jit {gj} verilator {gv}"
    n := n + 1
  Sparkle.Core.Sim.Sim.destroy j
  Sparkle.Core.Sim.Sim.destroy vs
  IO.println s!"{if ok then "ok  " else "FAIL"} verilator == jit: {stimulus.length} cycles"
  return if ok then 0 else 1
